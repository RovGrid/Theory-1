#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <unistd.h>
#include <cstdint>
#include <vector>
#include <string>
#include <fstream>
#include <iostream>
#include <cassert>
#include <map>
using namespace std;
template<class T> struct Map {int fd; T* p; uint64_t n; Map(string path){fd=open(path.c_str(),O_RDONLY);assert(fd>=0);struct stat s;assert(fstat(fd,&s)==0);assert(s.st_size%sizeof(T)==0);n=s.st_size/sizeof(T);p=(T*)mmap(nullptr,s.st_size,PROT_READ,MAP_PRIVATE,fd,0);assert(p!=MAP_FAILED);} ~Map(){munmap(p,n*sizeof(T));close(fd);} T operator[](uint64_t i)const{assert(i<n);return p[i];}};
int main(int argc,char**argv){assert(argc==2);string p=string(argv[1])+"/";
Map<int32_t>A(p+"A.bin"),B(p+"B.bin"),C(p+"C.bin"),NM(p+"NAME.bin"),NG(p+"NG.bin");Map<uint64_t> EO(p+"EO.bin"),GO(p+"GO.bin"),GEO(p+"GEO.bin"),GNO(p+"GNO.bin");Map<uint32_t>GE(p+"GE.bin"),GN(p+"GN.bin");
assert(A.n==B.n&&A.n==C.n&&A.n==NM.n&&A.n==EO.n&&GO.n+1==GEO.n&&GO.n+1==GNO.n);vector<uint8_t> e(A.n),g(GO.n);ifstream is(p+"seed.txt");uint64_t k;while(is>>k){assert(k<g.size());g[k]=1;}
map<uint32_t,uint8_t> unknown;
// Bit 1=forbidden axiom dependency; bit 2=unresolved expression reference;
// bit 4=unresolved declaration metadata reference. Never silently treat missing as clean.
auto dep=[&](int32_t name,uint8_t kind)->uint8_t{if(name<0)return 0;assert(uint64_t(name)<NG.n);int32_t q=NG[name];if(q<0){unknown[name]|=kind;return kind;}assert(uint64_t(q)<g.size());return g[q];};
auto ex=[&](int32_t i)->uint8_t{if(i<0)return 0;assert(uint64_t(i)<e.size());return e[i];};
for(uint64_t round=0;;round++){uint64_t i=0,j=0,changed=0,ec=0;while(i<A.n||j<GO.n){if(i<A.n&&(j==GO.n||EO[i]<GO[j])){uint8_t v=e[i]|ex(A[i])|ex(B[i])|ex(C[i])|dep(NM[i],2);if(v!=e[i]){e[i]=v;ec++;}++i;}else{uint8_t v=g[j];for(uint64_t z=GEO[j];z<GEO[j+1];z++)v|=ex(GE[z]);for(uint64_t z=GNO[j];z<GNO[j+1];z++)v|=dep(GN[z],4);if(v!=g[j]){g[j]=v;changed++;}++j;}}
cout<<"ROUND "<<round<<" group_changed "<<changed<<" expr_changed "<<ec<<endl;if(!changed&&!ec)break;assert(round<3*(GO.n+A.n));}
ofstream o(p+"tainted.bin",ios::binary);o.write((char*)g.data(),g.size());ofstream u(p+"unresolved-names.tsv");for(auto v:unknown)u<<v.first<<"\t"<<int(v.second)<<"\n";uint64_t total=0,et=0,un=0;for(auto b:g){total+=bool(b&1);un+=bool(b&6);}for(auto b:e)et+=bool(b&1);cout<<"TAINT_GROUPS "<<total<<" OF "<<g.size()<<" TAINT_EXPR "<<et<<" OF "<<e.size()<<" UNRESOLVED_GROUPS "<<un<<" UNKNOWN_NAMES "<<unknown.size()<<endl;}
