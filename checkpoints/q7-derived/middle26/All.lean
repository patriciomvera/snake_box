import T000
import T010
import T020
import T030
import T040
import T050
import T060
import T070
import T080
import T090
import T100
import T110
import T120
import T130
import T140
import T150
import T160
import T170
import T180
import T190
namespace Cert26
def data := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++ b38 ++ b39 ++ b40 ++ b41 ++ b42 ++ b43 ++ b44 ++ b45 ++ b46 ++ b47 ++ b48 ++ b49 ++ b50 ++ b51 ++ b52 ++ b53 ++ b54 ++ b55 ++ b56 ++ b57 ++ b58 ++ b59 ++ b60 ++ b61 ++ b62 ++ b63 ++ b64 ++ b65 ++ b66 ++ b67 ++ b68 ++ b69 ++ b70 ++ b71 ++ b72 ++ b73 ++ b74 ++ b75 ++ b76 ++ b77 ++ b78 ++ b79 ++ b80 ++ b81 ++ b82 ++ b83 ++ b84 ++ b85 ++ b86 ++ b87 ++ b88 ++ b89 ++ b90 ++ b91 ++ b92 ++ b93 ++ b94 ++ b95 ++ b96 ++ b97 ++ b98 ++ b99 ++ b100 ++ b101 ++ b102 ++ b103 ++ b104 ++ b105 ++ b106 ++ b107 ++ b108 ++ b109 ++ b110 ++ b111 ++ b112 ++ b113 ++ b114 ++ b115 ++ b116 ++ b117 ++ b118 ++ b119 ++ b120 ++ b121 ++ b122 ++ b123 ++ b124 ++ b125 ++ b126 ++ b127 ++ b128 ++ b129 ++ b130 ++ b131 ++ b132 ++ b133 ++ b134 ++ b135 ++ b136 ++ b137 ++ b138 ++ b139 ++ b140 ++ b141 ++ b142 ++ b143 ++ b144 ++ b145 ++ b146 ++ b147 ++ b148 ++ b149 ++ b150 ++ b151 ++ b152 ++ b153 ++ b154 ++ b155 ++ b156 ++ b157 ++ b158 ++ b159 ++ b160 ++ b161 ++ b162 ++ b163 ++ b164 ++ b165 ++ b166 ++ b167 ++ b168 ++ b169 ++ b170 ++ b171 ++ b172 ++ b173 ++ b174 ++ b175 ++ b176 ++ b177 ++ b178 ++ b179 ++ b180 ++ b181 ++ b182 ++ b183 ++ b184 ++ b185 ++ b186 ++ b187 ++ b188 ++ b189 ++ b190 ++ b191 ++ b192 ++ b193 ++ b194 ++ b195 ++ b196
theorem combine {a b : List Entry} (x : a.all test = true) (y : b.all test = true) :
    (a ++ b).all test = true := by rw [List.all_append,x,y]; rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem ok : data.all test = true := (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine p0 p1) p2) p3) p4) p5) p6) p7) p8) p9) p10) p11) p12) p13) p14) p15) p16) p17) p18) p19) p20) p21) p22) p23) p24) p25) p26) p27) p28) p29) p30) p31) p32) p33) p34) p35) p36) p37) p38) p39) p40) p41) p42) p43) p44) p45) p46) p47) p48) p49) p50) p51) p52) p53) p54) p55) p56) p57) p58) p59) p60) p61) p62) p63) p64) p65) p66) p67) p68) p69) p70) p71) p72) p73) p74) p75) p76) p77) p78) p79) p80) p81) p82) p83) p84) p85) p86) p87) p88) p89) p90) p91) p92) p93) p94) p95) p96) p97) p98) p99) p100) p101) p102) p103) p104) p105) p106) p107) p108) p109) p110) p111) p112) p113) p114) p115) p116) p117) p118) p119) p120) p121) p122) p123) p124) p125) p126) p127) p128) p129) p130) p131) p132) p133) p134) p135) p136) p137) p138) p139) p140) p141) p142) p143) p144) p145) p146) p147) p148) p149) p150) p151) p152) p153) p154) p155) p156) p157) p158) p159) p160) p161) p162) p163) p164) p165) p166) p167) p168) p169) p170) p171) p172) p173) p174) p175) p176) p177) p178) p179) p180) p181) p182) p183) p184) p185) p186) p187) p188) p189) p190) p191) p192) p193) p194) p195) p196)
#print axioms ok
end Cert26
