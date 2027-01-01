#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <unistd.h>
#include <sys/wait.h>
#include <openssl/sha.h>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <filesystem>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <string_view>
#include <vector>
#include <algorithm>
#include <chrono>
#include "json.hpp"
using namespace std; using json=nlohmann::json; namespace fs=std::filesystem;
template<class T> struct Map{
 int fd; T* p; uint64_t n;
 Map(const string& path){fd=open(path.c_str(),O_RDONLY);assert(fd>=0);struct stat st;assert(fstat(fd,&st)==0);assert(st.st_size%sizeof(T)==0&&st.st_size>0);n=st.st_size/sizeof(T);p=(T*)mmap(nullptr,st.st_size,PROT_READ,MAP_PRIVATE,fd,0);assert(p!=MAP_FAILED);}
 ~Map(){munmap(p,n*sizeof(T));close(fd);}
 T operator[](uint64_t i) const {assert(i<n);return p[i];}
};
struct Hash {SHA256_CTX c;Hash(){SHA256_Init(&c);}void add(string_view s){SHA256_Update(&c,s.data(),s.size());}string digest(){unsigned char h[32];SHA256_Final(h,&c);ostringstream o;for(auto x:h)o<<hex<<setw(2)<<setfill('0')<<int(x);return o.str();}};
string hashfile(const string& p){ifstream f(p,ios::binary);assert(f);Hash h;vector<char> buf(1<<20);while(f){f.read(buf.data(),buf.size());h.add(string_view(buf.data(),f.gcount()));}return h.digest();}
string quote(const string& s){string t="'";for(char c:s)t+=c=='\''?"'\\''":string(1,c);return t+"'";}
template<class T> void dumpvec(const string& p,const vector<T>& v){ofstream f(p,ios::binary);assert(f);f.write((const char*)v.data(),v.size()*sizeof(T));assert(f);}
void checknums(const json& j){assert(!j.is_number_float());if(j.is_object()||j.is_array())for(const auto& x:j)checknums(x);}
template<class T> void ref(json& x,const vector<T>& m){assert(x.is_number_unsigned()||x.is_number_integer());int64_t i=x.get<int64_t>();assert(i>=0&&uint64_t(i)<m.size());assert(int64_t(m[i])>=0);x=m[i];}
template<class T> void decl(json& x,const vector<T>& m){if(x.is_array()){for(auto& y:x)decl(y,m);}else if(x.is_object()){for(auto it=x.begin();it!=x.end();++it){auto k=it.key();if(k=="type"||k=="value"||k=="rhs")ref(it.value(),m);else decl(it.value(),m);}}}
template<class T> void expr(json& x,const vector<T>& m){ref(x["ie"],m);if(x.contains("app")){ref(x["app"]["fn"],m);ref(x["app"]["arg"],m);}else if(x.contains("lam")||x.contains("forallE")){auto& b=x[x.contains("lam")?"lam":"forallE"];ref(b["type"],m);ref(b["body"],m);}else if(x.contains("letE")){auto& b=x["letE"];ref(b["type"],m);ref(b["value"],m);ref(b["body"],m);}else if(x.contains("proj"))ref(x["proj"]["struct"],m);else assert(x.contains("sort")||x.contains("bvar")||x.contains("natVal")||x.contains("strVal")||x.contains("const"));}
struct Closure {vector<uint8_t> gm,em;uint64_t ne=0,ng=0;};
struct Fast {
 string p,out,source,checker,srcsha;Map<char> raw;Map<int32_t>A,B,C,NM,NG;Map<uint64_t> EO,GO,TO,GEO,GNO;Map<uint32_t>GE,GN,SUP,GC;Map<uint8_t>U;
 uint64_t seed,maxexpr,maxgroups;
 Fast(string source_,string p_,string out_,string checker_,string sha_,uint64_t me,uint64_t mg):p(p_+"/"),out(out_+"/"),source(source_),checker(checker_),srcsha(sha_),raw(source),A(p+"A.bin"),B(p+"B.bin"),C(p+"C.bin"),NM(p+"NAME.bin"),NG(p+"NG.bin"),EO(p+"EO.bin"),GO(p+"GO.bin"),TO(p+"TO.bin"),GEO(p+"GEO.bin"),GNO(p+"GNO.bin"),GE(p+"GE.bin"),GN(p+"GN.bin"),SUP(p+"SUPPORT.bin"),GC(p+"GROUPCOUNTS.bin"),U(p+"U.bin"),maxexpr(me),maxgroups(mg){ifstream f(p+"seed.txt");assert(f>>seed);assert(seed<GO.n&&GO.n+1==GEO.n&&GO.n+1==GNO.n&&GC.n==GO.n&&A.n==B.n&&A.n==C.n&&A.n==NM.n&&A.n==EO.n&&U.n==NG.n);}
 string_view row(uint64_t pos){assert(pos<raw.n);const char* x=raw.p+pos;const char* y=(const char*)memchr(x,'\n',raw.n-pos);assert(y);return string_view(x,y-x+1);}
 Closure close(uint64_t lo,uint64_t hi) {
  Closure c;c.gm.resize(GO.n);c.em.resize(A.n);vector<uint32_t> gs,es;
  auto pg=[&](uint32_t g){assert(g<GO.n);if(!c.gm[g]){c.gm[g]=1;c.ng++;gs.push_back(g);}};
  auto pe=[&](uint32_t e){assert(e<A.n);if(!c.em[e]){c.em[e]=1;c.ne++;es.push_back(e);}};
  auto name=[&](int32_t n,bool metadata){if(n<0)return;assert(uint64_t(n)<NG.n);int32_t g=NG[n];if(g<0){assert(metadata&&U[n]);return;}pg(g);};
  for(auto g=lo;g<hi;g++)pg(g);for(uint64_t i=0;i<SUP.n;i++)pg(SUP[i]);
  while(!gs.empty()||!es.empty()){
   while(!gs.empty()){auto g=gs.back();gs.pop_back();for(auto z=GEO[g];z<GEO[g+1];z++)pe(GE[z]);for(auto z=GNO[g];z<GNO[g+1];z++)name(GN[z],true);}
   if(!es.empty()){auto e=es.back();es.pop_back();for(auto q:{A[e],B[e],C[e]})if(q>=0)pe(q);name(NM[e],false);}
  }
  assert(bool(c.gm[seed])==(lo==seed&&hi==seed+1));return c;
 }
 void build(uint64_t lo,uint64_t hi,Closure&& cl){
  ostringstream n;n<<setw(7)<<setfill('0')<<lo<<"-"<<setw(7)<<hi;string base=out+n.str(),proj=base+".ndjson",bm=base+".groups.bin",imap=base+".inverse.bin",cfg=base+".config.json",log=base+".log";
  vector<uint32_t> inv,sel;inv.reserve(cl.ne);sel.reserve(cl.ng);
  vector<int32_t> mapping(A.n,-1);for(uint64_t k=0;k<A.n;k++)if(cl.em[k]){mapping[k]=inv.size();inv.push_back(k);}uint64_t named=0;
  for(uint32_t k=0;k<GO.n;k++)if(cl.gm[k]){sel.push_back(k);named+=GC[k];}
  assert(inv.size()==cl.ne&&sel.size()==cl.ng);for(auto k=lo;k<hi;k++)assert(cl.gm[k]);
  Hash orig,tab,projhash;ofstream f(proj,ios::binary);assert(f);uint64_t t=0,e=0,g=0;
  auto next=[&](){uint64_t pt=t<TO.n?TO[t]:UINT64_MAX,pe=e<inv.size()?EO[inv[e]]:UINT64_MAX,pg=g<sel.size()?GO[sel[g]]:UINT64_MAX;return min({pt,pe,pg});};
  for(uint64_t pos;(pos=next())!=UINT64_MAX;){auto line=row(pos);if(t<TO.n&&pos==TO[t]){f.write(line.data(),line.size());tab.add(line);projhash.add(line);t++;}
    else {auto j=json::parse(line);checknums(j);orig.add(j.dump()+"\n");if(e<inv.size()&&pos==EO[inv[e]]){expr(j,mapping);e++;}else{assert(g<sel.size()&&pos==GO[sel[g]]);decl(j,mapping);g++;}string b=j.dump()+"\n";f.write(b.data(),b.size());projhash.add(b);}}
  f.close();assert(f);mapping.clear();mapping.shrink_to_fit();cl.em.clear();cl.em.shrink_to_fit();
  // Independent second pass over the actual projection, restoring the original indices.
  ifstream r(proj,ios::binary);assert(r);Hash restored,tab2;string line;t=e=g=0;
  while(getline(r,line)){line+='\n';auto pos=next();assert(pos!=UINT64_MAX);
   if(t<TO.n&&pos==TO[t]){assert(line==row(pos));tab2.add(line);t++;}
   else {auto j=json::parse(line);checknums(j);if(e<inv.size()&&pos==EO[inv[e]]){assert(j["ie"]==e);expr(j,inv);e++;}else{assert(g<sel.size()&&pos==GO[sel[g]]);decl(j,inv);g++;}auto oj=json::parse(row(pos));checknums(oj);assert(j==oj);restored.add(j.dump()+"\n");}}
  assert(next()==UINT64_MAX&&t==TO.n&&e==inv.size()&&g==sel.size());auto origsha=orig.digest(),tabsha=tab.digest();assert(origsha==restored.digest()&&tabsha==tab2.digest());string ph=projhash.digest();
  assert(ph==hashfile(proj));dumpvec(bm,cl.gm);dumpvec(imap,inv);string bmsha=hashfile(bm),imsha=hashfile(imap);cl.gm.clear();cl.gm.shrink_to_fit();inv.clear();inv.shrink_to_fit();sel.clear();sel.shrink_to_fit();
  bool seedonly=lo==seed&&hi==seed+1;json conf={{"use_stdin",false},{"export_file_path",proj},{"permitted_axioms",json::array({"propext","Classical.choice","Quot.sound"})},{"unpermitted_axiom_hard_error",!seedonly},{"num_threads",2},{"nat_extension",true},{"string_extension",true}};ofstream(cfg)<<conf.dump(2);
  cout<<"REPLAY "<<n.str()<<" groups "<<cl.ng<<" expressions "<<cl.ne<<" bytes "<<fs::file_size(proj)<<endl;
  auto start=chrono::steady_clock::now();string cmd=(fs::exists("/usr/bin/time")?"/usr/bin/time -v -o "+quote(base+".time.log")+" ":"")+quote(checker)+" "+quote(cfg)+" > "+quote(log)+" 2>&1";int status=system(cmd.c_str());assert(status!=-1);int rc=WIFEXITED(status)?WEXITSTATUS(status):128+WTERMSIG(status);
  ifstream lf(log);string logtext((istreambuf_iterator<char>(lf)),{});if(rc==0){if(seedonly)assert(logtext.find("Skipped exported but unpermitted axioms [\"sorryAx\"]")!=string::npos);else assert(logtext.find("Skipped exported but unpermitted axioms")==string::npos);}
  json receipt={{"source_sha256",srcsha},{"lo",lo},{"hi",hi},{"group_count",GO.n},{"selected_groups",cl.ng},{"selected_named",named},{"expressions",cl.ne},{"projection_sha256",ph},{"inverse_identity_sha256",origsha},{"name_level_table_sha256",tabsha},{"group_bitmap_sha256",bmsha},{"inverse_map_sha256",imsha},{"checker_sha256",hashfile(checker)},{"exit",rc},{"elapsed_seconds",chrono::duration<double>(chrono::steady_clock::now()-start).count()},{"log_sha256",hashfile(log)},{"configuration",conf},{"status",rc==0?(seedonly?"ORIGINAL_POLICY_UNUSED_AXIOM_DECLARATION_ACCOUNTED":"STRICT_NANODA_PASS"):"FAILED"}};
  ofstream(base+".receipt.json")<<receipt.dump(2);cout<<"RESULT "<<n.str()<<" "<<rc<<endl;assert(rc==0);fs::remove(proj);fs::remove(imap);
 }
 void work(uint64_t lo,uint64_t hi){assert(lo<hi);if(lo<=seed&&seed<hi&&(lo!=seed||hi!=seed+1)){if(lo<seed)work(lo,seed);work(seed,seed+1);if(seed+1<hi)work(seed+1,hi);return;}auto cl=close(lo,hi);cout<<"CLOSURE "<<lo<<" "<<hi<<" "<<cl.ne<<" "<<cl.ng<<endl;if((cl.ne>maxexpr||cl.ng>maxgroups)&&hi-lo>1){cl=Closure{};auto mid=(lo+hi)/2;work(lo,mid);work(mid,hi);return;}build(lo,hi,std::move(cl));}
};
int main(int argc,char**argv){assert(argc==9);Fast f(fs::absolute(argv[1]).string(),fs::absolute(argv[2]).string(),fs::absolute(argv[3]).string(),fs::absolute(argv[4]).string(),argv[5],stoull(argv[7]),stoull(argv[8]));assert(hashfile(f.source)==f.srcsha);assert(hashfile(f.checker)=="8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8");auto inp=json::parse(ifstream(f.p+"input.json"));uint64_t lo=inp["lo"],hi=inp["hi"];assert(stoull(argv[6])==inp["lane"]);f.work(lo,hi);cout<<"LANE COMPLETE "<<argv[6]<<" "<<lo<<" "<<hi<<endl;}
