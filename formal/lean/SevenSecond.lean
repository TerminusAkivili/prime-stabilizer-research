import SevenPairs
namespace SevenSecond
open SevenPairs SevenSieve SevenHints
set_option maxHeartbeats 0
set_option maxRecDepth 300000
theorem a0b0 : Trials (trials 0 0) ((t0.drop 0).take 464) = true := by decide +kernel
theorem a0b1 : Trials (trials 0 1) ((t0.drop 464).take 484) = true := by decide +kernel
theorem a0b2 : Trials (trials 0 2) ((t0.drop 948).take 424) = true := by decide +kernel
theorem a0b3 : Trials (trials 0 3) ((t0.drop 1372).take 364) = true := by decide +kernel
theorem a0b4 : Trials (trials 0 4) ((t0.drop 1736).take 256) = true := by decide +kernel
theorem a0b5 : Trials (trials 0 5) ((t0.drop 1992).take 244) = true := by decide +kernel
theorem a0b6 : Trials (trials 0 6) ((t0.drop 2236).take 176) = true := by decide +kernel
theorem a0b7 : Trials (trials 0 7) ((t0.drop 2412).take 144) = true := by decide +kernel
theorem a0b8 : Trials (trials 0 8) ((t0.drop 2556).take 160) = true := by decide +kernel
theorem a0b9 : Trials (trials 0 9) ((t0.drop 2716).take 128) = true := by decide +kernel
theorem a0b10 : Trials (trials 0 10) ((t0.drop 2844).take 120) = true := by decide +kernel
theorem a0b11 : Trials (trials 0 11) ((t0.drop 2964).take 80) = true := by decide +kernel
theorem a0b12 : Trials (trials 0 12) ((t0.drop 3044).take 64) = true := by decide +kernel
theorem a0b13 : Trials (trials 0 13) ((t0.drop 3108).take 48) = true := by decide +kernel
theorem a0b14 : Trials (trials 0 14) ((t0.drop 3156).take 32) = true := by decide +kernel
theorem a0b15 : Trials (trials 0 15) ((t0.drop 3188).take 12) = true := by decide +kernel
theorem a1b1 : Trials (trials 1 1) ((t1.drop 0).take 316) = true := by decide +kernel
theorem a1b2 : Trials (trials 1 2) ((t1.drop 316).take 424) = true := by decide +kernel
theorem a1b3 : Trials (trials 1 3) ((t1.drop 740).take 208) = true := by decide +kernel
theorem a1b4 : Trials (trials 1 4) ((t1.drop 948).take 304) = true := by decide +kernel
theorem a1b5 : Trials (trials 1 5) ((t1.drop 1252).take 112) = true := by decide +kernel
theorem a1b6 : Trials (trials 1 6) ((t1.drop 1364).take 176) = true := by decide +kernel
theorem a1b7 : Trials (trials 1 7) ((t1.drop 1540).take 16) = true := by decide +kernel
theorem a1b8 : Trials (trials 1 8) ((t1.drop 1556).take 108) = true := by decide +kernel
theorem a1b9 : Trials (trials 1 9) ((t1.drop 1664).take 76) = true := by decide +kernel
theorem a1b10 : Trials (trials 1 10) ((t1.drop 1740).take 32) = true := by decide +kernel
theorem a1b11 : Trials (trials 1 11) ((t1.drop 1772).take 8) = true := by decide +kernel
theorem a1b12 : Trials (trials 1 12) ((t1.drop 1780).take 20) = true := by decide +kernel
theorem a1b13 : Trials (trials 1 13) ((t1.drop 1800).take 4) = true := by decide +kernel
theorem a1b14 : Trials (trials 1 14) ((t1.drop 1804).take 8) = true := by decide +kernel
theorem a1b15 : Trials (trials 1 15) [] = true := by decide +kernel
theorem a2b2 : Trials (trials 2 2) ((t2.drop 0).take 256) = true := by decide +kernel
theorem a2b3 : Trials (trials 2 3) ((t2.drop 256).take 208) = true := by decide +kernel
theorem a2b4 : Trials (trials 2 4) ((t2.drop 464).take 196) = true := by decide +kernel
theorem a2b5 : Trials (trials 2 5) ((t2.drop 660).take 148) = true := by decide +kernel
theorem a2b6 : Trials (trials 2 6) ((t2.drop 808).take 80) = true := by decide +kernel
theorem a2b7 : Trials (trials 2 7) ((t2.drop 888).take 40) = true := by decide +kernel
theorem a2b8 : Trials (trials 2 8) ((t2.drop 928).take 192) = true := by decide +kernel
theorem a2b9 : Trials (trials 2 9) ((t2.drop 1120).take 152) = true := by decide +kernel
theorem a2b10 : Trials (trials 2 10) ((t2.drop 1272).take 16) = true := by decide +kernel
theorem a2b11 : Trials (trials 2 11) ((t2.drop 1288).take 8) = true := by decide +kernel
theorem a2b12 : Trials (trials 2 12) ((t2.drop 1296).take 20) = true := by decide +kernel
theorem a2b13 : Trials (trials 2 13) ((t2.drop 1316).take 12) = true := by decide +kernel
theorem a2b14 : Trials (trials 2 14) [] = true := by decide +kernel
theorem a2b15 : Trials (trials 2 15) [] = true := by decide +kernel
theorem a3b3 : Trials (trials 3 3) ((t3.drop 0).take 208) = true := by decide +kernel
theorem a3b4 : Trials (trials 3 4) ((t3.drop 208).take 196) = true := by decide +kernel
theorem a3b5 : Trials (trials 3 5) ((t3.drop 404).take 148) = true := by decide +kernel
theorem a3b6 : Trials (trials 3 6) ((t3.drop 552).take 80) = true := by decide +kernel
theorem a3b7 : Trials (trials 3 7) ((t3.drop 632).take 40) = true := by decide +kernel
theorem a3b8 : Trials (trials 3 8) ((t3.drop 672).take 108) = true := by decide +kernel
theorem a3b9 : Trials (trials 3 9) ((t3.drop 780).take 68) = true := by decide +kernel
theorem a3b10 : Trials (trials 3 10) ((t3.drop 848).take 64) = true := by decide +kernel
theorem a3b11 : Trials (trials 3 11) ((t3.drop 912).take 32) = true := by decide +kernel
theorem a3b12 : Trials (trials 3 12) ((t3.drop 944).take 80) = true := by decide +kernel
theorem a3b13 : Trials (trials 3 13) ((t3.drop 1024).take 48) = true := by decide +kernel
theorem a3b14 : Trials (trials 3 14) [] = true := by decide +kernel
theorem a3b15 : Trials (trials 3 15) [] = true := by decide +kernel
theorem a4b4 : Trials (trials 4 4) ((t4.drop 0).take 144) = true := by decide +kernel
theorem a4b5 : Trials (trials 4 5) ((t4.drop 144).take 120) = true := by decide +kernel
theorem a4b6 : Trials (trials 4 6) ((t4.drop 264).take 80) = true := by decide +kernel
theorem a4b7 : Trials (trials 4 7) ((t4.drop 344).take 40) = true := by decide +kernel
theorem a4b8 : Trials (trials 4 8) ((t4.drop 384).take 160) = true := by decide +kernel
theorem a4b9 : Trials (trials 4 9) ((t4.drop 544).take 152) = true := by decide +kernel
theorem a4b10 : Trials (trials 4 10) ((t4.drop 696).take 32) = true := by decide +kernel
theorem a4b11 : Trials (trials 4 11) ((t4.drop 728).take 24) = true := by decide +kernel
theorem a4b12 : Trials (trials 4 12) [] = true := by decide +kernel
theorem a4b13 : Trials (trials 4 13) [] = true := by decide +kernel
theorem a4b14 : Trials (trials 4 14) [] = true := by decide +kernel
theorem a4b15 : Trials (trials 4 15) [] = true := by decide +kernel
theorem a5b5 : Trials (trials 5 5) ((t5.drop 0).take 116) = true := by decide +kernel
theorem a5b6 : Trials (trials 5 6) ((t5.drop 116).take 80) = true := by decide +kernel
theorem a5b7 : Trials (trials 5 7) ((t5.drop 196).take 40) = true := by decide +kernel
theorem a5b8 : Trials (trials 5 8) ((t5.drop 236).take 108) = true := by decide +kernel
theorem a5b9 : Trials (trials 5 9) ((t5.drop 344).take 68) = true := by decide +kernel
theorem a5b10 : Trials (trials 5 10) ((t5.drop 412).take 120) = true := by decide +kernel
theorem a5b11 : Trials (trials 5 11) ((t5.drop 532).take 96) = true := by decide +kernel
theorem a5b12 : Trials (trials 5 12) [] = true := by decide +kernel
theorem a5b13 : Trials (trials 5 13) [] = true := by decide +kernel
theorem a5b14 : Trials (trials 5 14) [] = true := by decide +kernel
theorem a5b15 : Trials (trials 5 15) [] = true := by decide +kernel
theorem a6b6 : Trials (trials 6 6) ((t6.drop 0).take 80) = true := by decide +kernel
theorem a6b7 : Trials (trials 6 7) ((t6.drop 80).take 40) = true := by decide +kernel
theorem a6b8 : Trials (trials 6 8) ((t6.drop 120).take 192) = true := by decide +kernel
theorem a6b9 : Trials (trials 6 9) ((t6.drop 312).take 152) = true := by decide +kernel
theorem a6b10 : Trials (trials 6 10) ((t6.drop 464).take 32) = true := by decide +kernel
theorem a6b11 : Trials (trials 6 11) ((t6.drop 496).take 24) = true := by decide +kernel
theorem a6b12 : Trials (trials 6 12) [] = true := by decide +kernel
theorem a6b13 : Trials (trials 6 13) [] = true := by decide +kernel
theorem a6b14 : Trials (trials 6 14) [] = true := by decide +kernel
theorem a6b15 : Trials (trials 6 15) [] = true := by decide +kernel
theorem a7b7 : Trials (trials 7 7) ((t7.drop 0).take 40) = true := by decide +kernel
theorem a7b8 : Trials (trials 7 8) ((t7.drop 40).take 108) = true := by decide +kernel
theorem a7b9 : Trials (trials 7 9) ((t7.drop 148).take 68) = true := by decide +kernel
theorem a7b10 : Trials (trials 7 10) ((t7.drop 216).take 128) = true := by decide +kernel
theorem a7b11 : Trials (trials 7 11) ((t7.drop 344).take 96) = true := by decide +kernel
theorem a7b12 : Trials (trials 7 12) [] = true := by decide +kernel
theorem a7b13 : Trials (trials 7 13) [] = true := by decide +kernel
theorem a7b14 : Trials (trials 7 14) [] = true := by decide +kernel
theorem a7b15 : Trials (trials 7 15) [] = true := by decide +kernel
theorem a8b8 : Trials (trials 8 8) [] = true := by decide +kernel
theorem a8b9 : Trials (trials 8 9) [] = true := by decide +kernel
theorem a8b10 : Trials (trials 8 10) [] = true := by decide +kernel
theorem a8b11 : Trials (trials 8 11) [] = true := by decide +kernel
theorem a8b12 : Trials (trials 8 12) [] = true := by decide +kernel
theorem a8b13 : Trials (trials 8 13) [] = true := by decide +kernel
theorem a8b14 : Trials (trials 8 14) [] = true := by decide +kernel
theorem a8b15 : Trials (trials 8 15) [] = true := by decide +kernel
theorem a9b9 : Trials (trials 9 9) [] = true := by decide +kernel
theorem a9b10 : Trials (trials 9 10) [] = true := by decide +kernel
theorem a9b11 : Trials (trials 9 11) [] = true := by decide +kernel
theorem a9b12 : Trials (trials 9 12) [] = true := by decide +kernel
theorem a9b13 : Trials (trials 9 13) [] = true := by decide +kernel
theorem a9b14 : Trials (trials 9 14) [] = true := by decide +kernel
theorem a9b15 : Trials (trials 9 15) [] = true := by decide +kernel
theorem a10b10 : Trials (trials 10 10) [] = true := by decide +kernel
theorem a10b11 : Trials (trials 10 11) [] = true := by decide +kernel
theorem a10b12 : Trials (trials 10 12) [] = true := by decide +kernel
theorem a10b13 : Trials (trials 10 13) [] = true := by decide +kernel
theorem a10b14 : Trials (trials 10 14) [] = true := by decide +kernel
theorem a10b15 : Trials (trials 10 15) [] = true := by decide +kernel
theorem a11b11 : Trials (trials 11 11) [] = true := by decide +kernel
theorem a11b12 : Trials (trials 11 12) [] = true := by decide +kernel
theorem a11b13 : Trials (trials 11 13) [] = true := by decide +kernel
theorem a11b14 : Trials (trials 11 14) [] = true := by decide +kernel
theorem a11b15 : Trials (trials 11 15) [] = true := by decide +kernel
theorem a12b12 : Trials (trials 12 12) [] = true := by decide +kernel
theorem a12b13 : Trials (trials 12 13) [] = true := by decide +kernel
theorem a12b14 : Trials (trials 12 14) [] = true := by decide +kernel
theorem a12b15 : Trials (trials 12 15) [] = true := by decide +kernel
theorem a13b13 : Trials (trials 13 13) [] = true := by decide +kernel
theorem a13b14 : Trials (trials 13 14) [] = true := by decide +kernel
theorem a13b15 : Trials (trials 13 15) [] = true := by decide +kernel
theorem a14b14 : Trials (trials 14 14) [] = true := by decide +kernel
theorem a14b15 : Trials (trials 14 15) [] = true := by decide +kernel
theorem a15b15 : Trials (trials 15 15) [] = true := by decide +kernel
def index : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),(1,15),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(2,12),(2,13),(2,14),(2,15),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(3,12),(3,13),(3,14),(3,15),(4,4),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(4,12),(4,13),(4,14),(4,15),(5,5),(5,6),(5,7),(5,8),(5,9),(5,10),(5,11),(5,12),(5,13),(5,14),(5,15),(6,6),(6,7),(6,8),(6,9),(6,10),(6,11),(6,12),(6,13),(6,14),(6,15),(7,7),(7,8),(7,9),(7,10),(7,11),(7,12),(7,13),(7,14),(7,15),(8,8),(8,9),(8,10),(8,11),(8,12),(8,13),(8,14),(8,15),(9,9),(9,10),(9,11),(9,12),(9,13),(9,14),(9,15),(10,10),(10,11),(10,12),(10,13),(10,14),(10,15),(11,11),(11,12),(11,13),(11,14),(11,15),(12,12),(12,13),(12,14),(12,15),(13,13),(13,14),(13,15),(14,14),(14,15),(15,15)]
theorem cover : CoversList indices := by
  rw [show indices = index by decide +kernel]
  unfold index
  refine SevenPairs.add a0b0 ?_
  refine SevenPairs.add a0b1 ?_
  refine SevenPairs.add a0b2 ?_
  refine SevenPairs.add a0b3 ?_
  refine SevenPairs.add a0b4 ?_
  refine SevenPairs.add a0b5 ?_
  refine SevenPairs.add a0b6 ?_
  refine SevenPairs.add a0b7 ?_
  refine SevenPairs.add a0b8 ?_
  refine SevenPairs.add a0b9 ?_
  refine SevenPairs.add a0b10 ?_
  refine SevenPairs.add a0b11 ?_
  refine SevenPairs.add a0b12 ?_
  refine SevenPairs.add a0b13 ?_
  refine SevenPairs.add a0b14 ?_
  refine SevenPairs.add a0b15 ?_
  refine SevenPairs.add a1b1 ?_
  refine SevenPairs.add a1b2 ?_
  refine SevenPairs.add a1b3 ?_
  refine SevenPairs.add a1b4 ?_
  refine SevenPairs.add a1b5 ?_
  refine SevenPairs.add a1b6 ?_
  refine SevenPairs.add a1b7 ?_
  refine SevenPairs.add a1b8 ?_
  refine SevenPairs.add a1b9 ?_
  refine SevenPairs.add a1b10 ?_
  refine SevenPairs.add a1b11 ?_
  refine SevenPairs.add a1b12 ?_
  refine SevenPairs.add a1b13 ?_
  refine SevenPairs.add a1b14 ?_
  refine SevenPairs.add a1b15 ?_
  refine SevenPairs.add a2b2 ?_
  refine SevenPairs.add a2b3 ?_
  refine SevenPairs.add a2b4 ?_
  refine SevenPairs.add a2b5 ?_
  refine SevenPairs.add a2b6 ?_
  refine SevenPairs.add a2b7 ?_
  refine SevenPairs.add a2b8 ?_
  refine SevenPairs.add a2b9 ?_
  refine SevenPairs.add a2b10 ?_
  refine SevenPairs.add a2b11 ?_
  refine SevenPairs.add a2b12 ?_
  refine SevenPairs.add a2b13 ?_
  refine SevenPairs.add a2b14 ?_
  refine SevenPairs.add a2b15 ?_
  refine SevenPairs.add a3b3 ?_
  refine SevenPairs.add a3b4 ?_
  refine SevenPairs.add a3b5 ?_
  refine SevenPairs.add a3b6 ?_
  refine SevenPairs.add a3b7 ?_
  refine SevenPairs.add a3b8 ?_
  refine SevenPairs.add a3b9 ?_
  refine SevenPairs.add a3b10 ?_
  refine SevenPairs.add a3b11 ?_
  refine SevenPairs.add a3b12 ?_
  refine SevenPairs.add a3b13 ?_
  refine SevenPairs.add a3b14 ?_
  refine SevenPairs.add a3b15 ?_
  refine SevenPairs.add a4b4 ?_
  refine SevenPairs.add a4b5 ?_
  refine SevenPairs.add a4b6 ?_
  refine SevenPairs.add a4b7 ?_
  refine SevenPairs.add a4b8 ?_
  refine SevenPairs.add a4b9 ?_
  refine SevenPairs.add a4b10 ?_
  refine SevenPairs.add a4b11 ?_
  refine SevenPairs.add a4b12 ?_
  refine SevenPairs.add a4b13 ?_
  refine SevenPairs.add a4b14 ?_
  refine SevenPairs.add a4b15 ?_
  refine SevenPairs.add a5b5 ?_
  refine SevenPairs.add a5b6 ?_
  refine SevenPairs.add a5b7 ?_
  refine SevenPairs.add a5b8 ?_
  refine SevenPairs.add a5b9 ?_
  refine SevenPairs.add a5b10 ?_
  refine SevenPairs.add a5b11 ?_
  refine SevenPairs.add a5b12 ?_
  refine SevenPairs.add a5b13 ?_
  refine SevenPairs.add a5b14 ?_
  refine SevenPairs.add a5b15 ?_
  refine SevenPairs.add a6b6 ?_
  refine SevenPairs.add a6b7 ?_
  refine SevenPairs.add a6b8 ?_
  refine SevenPairs.add a6b9 ?_
  refine SevenPairs.add a6b10 ?_
  refine SevenPairs.add a6b11 ?_
  refine SevenPairs.add a6b12 ?_
  refine SevenPairs.add a6b13 ?_
  refine SevenPairs.add a6b14 ?_
  refine SevenPairs.add a6b15 ?_
  refine SevenPairs.add a7b7 ?_
  refine SevenPairs.add a7b8 ?_
  refine SevenPairs.add a7b9 ?_
  refine SevenPairs.add a7b10 ?_
  refine SevenPairs.add a7b11 ?_
  refine SevenPairs.add a7b12 ?_
  refine SevenPairs.add a7b13 ?_
  refine SevenPairs.add a7b14 ?_
  refine SevenPairs.add a7b15 ?_
  refine SevenPairs.add a8b8 ?_
  refine SevenPairs.add a8b9 ?_
  refine SevenPairs.add a8b10 ?_
  refine SevenPairs.add a8b11 ?_
  refine SevenPairs.add a8b12 ?_
  refine SevenPairs.add a8b13 ?_
  refine SevenPairs.add a8b14 ?_
  refine SevenPairs.add a8b15 ?_
  refine SevenPairs.add a9b9 ?_
  refine SevenPairs.add a9b10 ?_
  refine SevenPairs.add a9b11 ?_
  refine SevenPairs.add a9b12 ?_
  refine SevenPairs.add a9b13 ?_
  refine SevenPairs.add a9b14 ?_
  refine SevenPairs.add a9b15 ?_
  refine SevenPairs.add a10b10 ?_
  refine SevenPairs.add a10b11 ?_
  refine SevenPairs.add a10b12 ?_
  refine SevenPairs.add a10b13 ?_
  refine SevenPairs.add a10b14 ?_
  refine SevenPairs.add a10b15 ?_
  refine SevenPairs.add a11b11 ?_
  refine SevenPairs.add a11b12 ?_
  refine SevenPairs.add a11b13 ?_
  refine SevenPairs.add a11b14 ?_
  refine SevenPairs.add a11b15 ?_
  refine SevenPairs.add a12b12 ?_
  refine SevenPairs.add a12b13 ?_
  refine SevenPairs.add a12b14 ?_
  refine SevenPairs.add a12b15 ?_
  refine SevenPairs.add a13b13 ?_
  refine SevenPairs.add a13b14 ?_
  refine SevenPairs.add a13b15 ?_
  refine SevenPairs.add a14b14 ?_
  refine SevenPairs.add a14b15 ?_
  refine SevenPairs.add a15b15 ?_
  intro q h
  contradiction
#print axioms cover
end SevenSecond
