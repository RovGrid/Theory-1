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
using namespace std;
template<class T> struct Map {int fd; T* p; uint64_t n; Map(string path){fd=open(path.c_str(),O_RDONLY);assert(fd>=0);struct stat s;assert(fstat(fd,&s)==0);assert(s.st_size%sizeof(T)==0);n=s.st_size/sizeof(T);p=(T*)mmap(nullptr,s.st_size,PROT_READ,MAP_PRIVATE,fd,0);assert(p!=MAP_FAILED);} ~Map(){munmap(p,n*sizeof(T));close(fd);} T operator[](uint64_t i)const{assert(i<n);return p[i];}};
int main(int argc,char**argv){assert(argc==2);string p=string(argv[1])+"/";
Map<int32_t>A(p+"A.bin"),B(p+"B.bin"),C(p+"C.bin"),NM(p+"NAME.bin"),NG(p+"NG.bin");Map<uint64_t> EO(p+"EO.bin"),GO(p+"GO.bin"),GEO(p+"GEO.bin"),GNO(p+"GNO.bin");Map<uint32_t>GE(p+"GE.bin"),GN(p+"GN.bin");
assert(A.n==B.n&&A.n==C.n&&A.n==NM.n&&A.n==EO.n&&GO.n+1==GEO.n&&GO.n+1==GNO.n);vector<uint8_t> e(A.n),g(GO.n);ifstream is(p+"seed.txt");uint64_t k;while(is>>k){assert(k<g.size());g[k]=1;}
auto dep=[&](int32_t name){if(name<0)return false;int32_t q=NG[name];assert(q>=0&&uint64_t(q)<g.size());return bool(g[q]);};
auto ex=[&](int32_t i){return i>=0&&e[i];};
for(uint64_t round=0;;round++){uint64_t i=0,j=0,changed=0,ec=0;while(i<A.n||j<GO.n){if(i<A.n&&(j==GO.n||EO[i]<GO[j])){bool v=ex(A[i])||ex(B[i])||ex(C[i])||dep(NM[i]);if(v&&!e[i]){e[i]=1;ec++;}++i;}else{bool v=g[j];for(uint64_t z=GEO[j];!v&&z<GEO[j+1];z++)v=ex(GE[z]);for(uint64_t z=GNO[j];!v&&z<GNO[j+1];z++)v=dep(GN[z]);if(v&&!g[j]){g[j]=1;changed++;}++j;}}
cout<<"ROUND "<<round<<" group_new "<<changed<<" expr_new "<<ec<<endl;if(!changed&&!ec)break;assert(round<GO.n+A.n);}
ofstream o(p+"tainted.bin",ios::binary);o.write((char*)g.data(),g.size());uint64_t total=0,et=0;for(auto b:g)total+=b;for(auto b:e)et+=b;cout<<"TAINT_GROUPS "<<total<<" OF "<<g.size()<<" TAINT_EXPR "<<et<<" OF "<<e.size()<<endl;}
