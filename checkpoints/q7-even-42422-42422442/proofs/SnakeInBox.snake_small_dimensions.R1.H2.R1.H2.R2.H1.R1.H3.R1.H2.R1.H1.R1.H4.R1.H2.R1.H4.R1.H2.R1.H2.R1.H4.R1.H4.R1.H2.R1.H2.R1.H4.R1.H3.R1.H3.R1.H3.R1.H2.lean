import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s17329 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116558836432926) (lf 90117) (lf 90117)) (node (lf 90673421238059478307651596) (lf 1130538760896692312) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 134705007206549) (lf 3178761)) (node (node (lf 11476770955) (lf 954858784151896110) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025317) (lf 9002839851673342902292) (lf 134702591025317) (lf 134702591025317)) (lf 6241755165) (lf 3547567)) (node (node (lf 5838725143) (lf 1135023662652096584) (lf 5838725143) (lf 5838725143)) (lf 4094009373) (lf 16577798375) (lf 878300893853155356)) (node (node (lf 10773348923200854310916) (lf 1130531059349127182) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 12027736550504384708614) (lf 16577880243) (lf 85768349646864))) (node (node (node (lf 7158066364012550996100) (lf 12080971828) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060943) (lf 7305658325498614562824) (lf 61026184060943) (lf 61026184060943)) (lf 9076798002144061571270) (lf 3490073)) (node (node (lf 94568470126724) (lf 864790090944610356) (lf 94568470126724) (lf 94568470126724)) (node (lf 101717107957927) (lf 7305739412282139934768) (lf 101717107957927) (lf 101717107957927)) (lf 1826975) (lf 3359063)) (node (node (lf 3825393673) (lf 117661971955796) (lf 3825393673) (lf 3825393673)) (lf 4362592303) (lf 15638257833) (lf 138549740724348)) (node (node (lf 10846928735012479320070) (lf 1130522263792844822) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 5167996939) (lf 9298262528114529304756) (lf 6443073552))) (node (node (node (lf 1105927) (lf 16912810108) (lf 1105927) (lf 1105927)) (node (lf 97318524526761) (lf 8560262102494514708488) (lf 97318524526761) (lf 97318524526761)) (lf 14564376788) (lf 3227943)) (node (node (lf 26939175854089) (lf 864791190456238134) (lf 26939175854089) (lf 26939175854089)) (node (lf 106115288719541) (lf 8560172056890246201400) (lf 106115288719541) (lf 106115288719541)) (lf 1990891) (lf 3506539)) (node (node (lf 1269907) (lf 1130480481410842632) (lf 1269907) (lf 1269907)) (lf 12819226783) (lf 16980484325) (lf 107214463926324)) (node (node (lf 8486322024707295297670) (lf 1130511270421233712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1826959) (lf 1024123) (lf 98966515908636))) (node (node (node (lf 11208351879) (lf 963864884700430380) (lf 11208351879) (lf 11208351879)) (node (lf 12282388627) (lf 9076770938758344933388) (lf 12282388627) (lf 12282388627)) (lf 1810587) (lf 3359031)) (node (node (lf 5704491029) (lf 1144019866924679232) (lf 5704491029) (lf 5704491029)) (lf 1564851) (lf 15906676933) (lf 3539325)) (node (node (lf 12819095703) (lf 639588121155059724) (lf 12819095703) (lf 12819095703)) (lf 1663171) (lf 1958063) (lf 116553870311459)) (node (node (lf 8560081976655523119240) (lf 972885282054144068) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 64327403610181) (lf 115457101795695841518534718) (lf 10469769244)))) (node (node (node (node (lf 1138821) (lf 10603986974) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 1130538761970434152) (lf 130303739076749) (lf 130303739076749)) (lf 9003002017000365523092) (lf 3490059)) (node (node (lf 1155085) (lf 1144009971320029230) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759972) (lf 7305658333195195957270) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 16980353181) (lf 3162439)) (node (node (lf 118208171532435) (lf 139646433230920) (lf 118208171532435) (lf 118208171532435)) (lf 12953559221) (lf 16040911047) (lf 89620667432988)) (node (node (lf 125905692598437) (lf 1130500273425743892) (lf 125905692598437) (lf 125905692598437)) (lf 48933166964805) (lf 64329148440629) (lf 10603446288))) (node (node (node (lf 4630618117) (lf 105564391342144) (lf 4630618117) (lf 4630618117)) (node (lf 7010555477762724118670) (lf 7305703361494888349704) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 9076798002144061472918) (lf 3473693)) (node (node (lf 9961448974183116652550) (lf 1135006070465953844) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135802102669463) (lf 7969876242132420296752) (lf 135802102669463) (lf 135802102669463)) (lf 942181) (lf 3408225)) (node (node (lf 5972860937) (lf 139652204838996) (lf 5972860937) (lf 5972860937)) (lf 4228309023) (lf 109412288176133265261412394) (lf 864785697394393132)) (node (node (lf 88859811120685952352403462) (lf 1130537656955863062) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 59928551661581) (lf 13798732086116386390070) (lf 786448))) (node (node (node (lf 4764803079) (lf 810742497369554988) (lf 4764803079) (lf 4764803079)) (node (lf 11879702697) (lf 7969633027961332547596) (lf 11879702697) (lf 11879702697)) (lf 761931) (lf 3375405)) (node (node (lf 1225005488064806920) (lf 100062001201206) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 105565532897460) (lf 8560181070686570725444) (lf 105565532897460) (lf 105565532897460)) (lf 1876069) (lf 3309933)) (node (node (lf 10478164980977407000588) (lf 1130494775062216712) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 4362543153) (lf 1135037413930598572) (lf 100066497658934)) (node (node (lf 128104447402149) (lf 1130537658700693552) (lf 128104447402149) (lf 128104447402149)) (lf 14966907023) (lf 2089211) (lf 105563585773596))) (node (node (node (lf 1122313) (lf 1144008871808598060) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 7969786151448175050766) (lf 1482805) (lf 1482805)) (lf 1826971) (lf 3359035)) (node (node (lf 117108525670547) (lf 116561118134336) (lf 117108525670547) (lf 117108525670547)) (lf 2056371) (lf 15369543845) (lf 3506559)) (node (node (lf 12886196380) (lf 792710508485935116) (lf 12886196380) (lf 12886196380)) (lf 97926681115943860034904130) (lf 1958121) (lf 1135023665269669972)) (node (node (lf 1400875) (lf 1130534361507938372) (lf 1400875) (lf 1400875)) (lf 102762974726248130400632900) (lf 9408965512754617893054) (lf 11275583518)))) (node (node (node (node (lf 1138823) (lf 139648580960286) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486540) (lf 7231763262812585050120) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 65426915254295) (lf 3408145)) (node (node (lf 42334217707533) (lf 117659421818926) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424645268) (lf 7969876235535350530084) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6510338079) (lf 3391821)) (node (node (lf 118209782210711) (lf 1135023662652096588) (lf 118209782210711) (lf 118209782210711)) (lf 12685058221) (lf 15503777959) (lf 10940039198)) (node (node (lf 99517413499013) (lf 1130522263658627092) (lf 99517413499013) (lf 99517413499013)) (lf 48933166964745) (lf 139104664576181) (lf 1144008871808172048))) (node (node (node (lf 10000343173) (lf 1376328) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959783715618958) (lf 7305739390291907379208) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 53332287348809) (lf 3408159)) (node (node (lf 10671480971) (lf 954862083492184116) (lf 10671480971) (lf 10671480971)) (node (lf 9076653869361651925158) (lf 7969885249331675054128) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1892581) (lf 3514795)) (node (node (lf 1261056277933637640) (lf 138552827412566) (lf 1261056277933637640) (lf 1261056277933637640)) (lf 8523341855) (lf 1941613) (lf 107213927055404)) (node (node (lf 100616656707719) (lf 1130511269750145062) (lf 100616656707719) (lf 100616656707719)) (lf 12249124504285601153036) (lf 140204310192311) (lf 711654509474201628))) (node (node (node (lf 2617434119) (lf 864785692898099244) (lf 2617434119) (lf 2617434119)) (node (lf 12953460905) (lf 7969660049559096819724) (lf 12953460905) (lf 12953460905)) (lf 1007711) (lf 3359023)) (node (node (lf 10134659219) (lf 963870382258569270) (lf 10134659219) (lf 10134659219)) (node (lf 516147) (lf 9002983993249698086980) (lf 516147) (lf 516147)) (lf 7315693637) (lf 3482023)) (node (node (lf 14832345229) (lf 1130512367248523272) (lf 14832345229) (lf 14832345229)) (lf 12953559225) (lf 1648386740300070958) (lf 105564055797824)) (node (node (lf 97318121808009) (lf 1130522266074546232) (lf 97318121808009) (lf 97318121808009)) (lf 14430150867) (lf 8389566573) (lf 954848888547278876))) (node (node (node (lf 92368171745412) (lf 9371756733043346669614) (lf 92368171745412) (lf 92368171745412)) (node (lf 93091568025198314593337380) (lf 8560181040999756775438) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 9224371956932425629850) (lf 3277117)) (node (node (lf 810733704834072708) (lf 9371909865326282195008) (lf 810733704834072708) (lf 810733704834072708)) (lf 9224227824150015983770) (lf 7986815079) (lf 1335312)) (node (node (lf 1573020) (lf 1130504670935449612) (lf 1573020) (lf 1573020)) (lf 116561454579844) (lf 1941681) (lf 1597536)) (node (node (lf 15772000427) (lf 1130522267014070342) (lf 15772000427) (lf 15772000427)) (lf 119311307530389) (lf 8389402689) (lf 98966650126366)))) (node (node (node (node (lf 1204363) (lf 95668786692142) (lf 1204363) (lf 1204363)) (node (lf 26941189349415) (lf 6124994647185017716744) (lf 26941189349415) (lf 26941189349415)) (lf 119311441649815) (lf 3375385)) (node (node (lf 774704907278172292) (lf 138550143057966) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 30239992635415) (lf 8560081975002093977638) (lf 30239992635415) (lf 30239992635415)) (lf 1827031) (lf 3391829)) (node (node (lf 963870385950048390) (lf 138546787385420) (lf 963870385950048390) (lf 963870385950048390)) (lf 16980091053) (lf 1621353597059760200) (lf 105564391891008)) (node (node (lf 8412490009117514285188) (lf 1130500273559961622) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 57729259970569) (lf 1135041812513980628) (lf 12214255632))) (node (node (node (lf 11074117765) (lf 14228455508) (lf 11074117765) (lf 11074117765)) (node (lf 26941189365777) (lf 7969876220142187741192) (lf 26941189365777) (lf 26941189365777)) (lf 6510288981) (lf 3178789)) (node (node (lf 11745353871) (lf 12080382004) (lf 11745353871) (lf 11745353871)) (node (lf 35737953558581) (lf 8707908134668730171440) (lf 35737953558581) (lf 35737953558581)) (lf 1876131) (lf 3211625)) (node (node (lf 221203) (lf 17046683744) (lf 221203) (lf 221203)) (lf 17114341567) (lf 13429788191944845590572) (lf 1144008874291871788)) (node (node (lf 6715398561535624495238) (lf 1130534359494672422) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1663119) (lf 1144050111280234678) (lf 95667980976156))) (node (node (node (lf 10134560903) (lf 11543314476) (lf 10134560903) (lf 10134560903)) (node (lf 7717969971) (lf 6789149493632830849036) (lf 7717969971) (lf 7717969971)) (lf 1827037) (lf 3391797)) (node (node (lf 7748434236364146507923) (lf 1144014369366736950) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548467) (lf 9002983994349209714758) (lf 1548467) (lf 1548467)) (lf 15906709733) (lf 3449251)) (node (node (lf 10551960965571011592206) (lf 1130533257969762312) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 565315) (lf 1958119) (lf 13086851144)) (node (node (lf 128104447385737) (lf 1130537659237564472) (lf 128104447385737) (lf 128104447385737)) (lf 14430134419) (lf 1139548160517701820) (lf 1134992876326453276))) (node (node (node (lf 11275411588) (lf 9371765740242601426990) (lf 11275411588) (lf 11275411588)) (node (lf 134702322573461) (lf 9076842997451894620174) (lf 134702322573461) (lf 134702322573461)) (lf 8389402717) (lf 3440961)) (node (node (lf 954862087519248516) (lf 139650862661696) (lf 954862087519248516) (lf 954862087519248516)) (lf 4362575901) (lf 7986798663) (lf 774708756574732316)) (node (node (lf 1368227) (lf 1130500273023090702) (lf 1368227) (lf 1368227)) (lf 12027736550504451858498) (lf 16577896691) (lf 17047249022)) (node (node (lf 26941055131685) (lf 1130537660177088582) (lf 26941055131685) (lf 26941055131685)) (lf 134704738771141) (lf 3293443) (lf 105563719991326))))) (node (node (node (node (node (lf 90119) (lf 963857188119035934) (lf 90119) (lf 90119)) (node (lf 95119232770189) (lf 1130533264412213352) (lf 95119232770189) (lf 95119232770189)) (lf 9003002018649834406084) (lf 3293449)) (node (node (lf 11476787339) (lf 95663954657326) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025301) (lf 7969876226739257507860) (lf 134702591025301) (lf 134702591025301)) (lf 8389369885) (lf 3178821)) (node (node (lf 5838921751) (lf 1144030862041055304) (lf 5838921751) (lf 5838921751)) (lf 8389107757) (lf 15638257863) (lf 89620667269148)) (node (node (lf 10773348927598900822020) (lf 1130537656418992142) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 15503909063) (lf 16309182643) (lf 10469212176))) (node (node (node (lf 872488965) (lf 864791195288076342) (lf 872488965) (lf 872488965)) (node (lf 25841409253391) (lf 7969741112153366380552) (lf 25841409253391) (lf 25841409253391)) (lf 8191327264458147414166) (lf 3375389)) (node (node (lf 1171471) (lf 105565196386356) (lf 1171471) (lf 1171471)) (node (lf 135802102669491) (lf 7969822198936891752496) (lf 135802102669491) (lf 135802102669491)) (lf 17114587295) (lf 3359067)) (node (node (lf 5972877321) (lf 14227865684) (lf 5972877321) (lf 5972877321)) (lf 4362592287) (lf 15638241449) (lf 139649252352126)) (node (node (lf 10847144912193109418018) (lf 1130531059885998102) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1925323) (lf 1135041811574325428) (lf 622608))) (node (node (node (lf 1006706695) (lf 17047027838) (lf 1006706695) (lf 1006706695)) (node (lf 106114751783085) (lf 8707836055084459556872) (lf 106114751783085) (lf 106114751783085)) (lf 1777878) (lf 3260711)) (node (node (lf 26939175837705) (lf 105565330604086) (lf 26939175837705) (lf 26939175837705)) (node (lf 101717107974313) (lf 7969885253729721565240) (lf 101717107974313) (lf 101717107974313)) (lf 1990851) (lf 3178861)) (node (node (lf 1269899) (lf 1130481580922486792) (lf 1269899) (lf 1269899)) (lf 17114325167) (lf 15906676909) (lf 98966986031156)) (node (node (lf 97318121824421) (lf 1130512369932877872) (lf 97318121824421) (lf 97318121824421)) (lf 1958031) (lf 1040507) (lf 819740900531290140))) (node (node (node (lf 11208417415) (lf 117659287601196) (lf 11208417415) (lf 11208417415)) (node (lf 16308953267) (lf 7969660050658608447502) (lf 16308953267) (lf 16308953267)) (lf 1827027) (lf 3408183)) (node (node (lf 5704687637) (lf 12885524544) (lf 5704687637) (lf 5704687637)) (lf 1564843) (lf 15906676901) (lf 3359103)) (node (node (lf 14966579351) (lf 666609718919331852) (lf 14966579351) (lf 14966579351)) (lf 1728707) (lf 16040943791) (lf 10939531340)) (node (node (lf 8560118005452542083208) (lf 1130522266879852612) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 48933972254741) (lf 1148555360443678942) (lf 1134992876326617116)))) (node (node (node (node (lf 1204357) (lf 1134993975838244894) (lf 1204357) (lf 1204357)) (node (lf 6936768500368374268044) (lf 1130537662727225452) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1761367) (lf 3244303)) (node (node (lf 42332338626571) (lf 11677564974) (lf 42332338626571) (lf 42332338626571)) (node (lf 9002857885867424759956) (lf 7969786155846221561878) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1826911) (lf 3211591)) (node (node (lf 118209782145171) (lf 16912449608) (lf 118209782145171) (lf 118209782145171)) (lf 12953559213) (lf 16040911015) (lf 10940022812)) (node (node (lf 99517145063557) (lf 1130504671472320532) (lf 99517145063557) (lf 99517145063557)) (lf 57729259987013) (lf 68727329169461) (lf 1376272))) (node (node (node (lf 4630683653) (lf 12886278208) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959783715651750) (lf 7969786148149640167432) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 9076798001593970114710) (lf 3490077)) (node (node (lf 9961448981879765196810) (lf 954862082686812212) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 135801968418967) (lf 8560172052492199690288) (lf 135801968418967) (lf 135801968418967)) (lf 876647) (lf 3440993)) (node (node (lf 5973155849) (lf 14362083414) (lf 5973155849) (lf 5973155849)) (lf 8523341879) (lf 16040960235) (lf 878307491996762156)) (node (node (lf 100617059377319) (lf 1130538756467507222) (lf 100617059377319) (lf 100617059377319)) (lf 12249124504285601153092) (lf 13798700558169410289718) (lf 138546787385360))) (node (node (node (lf 1543626759) (lf 98967589650476) (lf 1543626759) (lf 1543626759)) (node (lf 12953460911) (lf 6051198665889813790732) (lf 12953460911) (lf 12953460911)) (lf 1007709) (lf 3391789)) (node (node (lf 1225005488064790536) (lf 12214435894) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 101717040857256) (lf 8560262135479863541828) (lf 101717040857256) (lf 101717040857256)) (lf 7315726437) (lf 3162479)) (node (node (lf 10478164998020038606868) (lf 1130500272620437512) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 11806208975238779568176) (lf 1957999) (lf 12215148598)) (node (node (lf 101716168335497) (lf 1130538758212337712) (lf 101716168335497) (lf 101716168335497)) (lf 16040648847) (lf 2056435) (lf 954848888547246108))) (node (node (node (lf 1140924423) (lf 138550008840236) (lf 1140924423) (lf 1140924423)) (node (lf 31339638464533) (lf 7305793436785970806798) (lf 31339638464533) (lf 31339638464533)) (lf 1728715) (lf 3391803)) (node (node (lf 99516339626117) (lf 963875879816708160) (lf 99516339626117) (lf 99516339626117)) (lf 1400987) (lf 9003074085041038983332) (lf 3178881)) (node (node (lf 1294492) (lf 1130500272888872972) (lf 1294492) (lf 1294492)) (lf 97926681079912863791333380) (lf 1958065) (lf 14362894422)) (node (node (lf 3154485291) (lf 1130537660042870852) (lf 3154485291) (lf 3154485291)) (lf 102762089264516544363790356) (lf 8523849825) (lf 94568603549726)))) (node (node (node (node (lf 1204359) (lf 94569275064364) (lf 1204359) (lf 1204359)) (node (lf 8707709974640019669132) (lf 7305550239107557474312) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 65426780905495) (lf 3457297)) (node (node (lf 42334217805837) (lf 11677728814) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 7969885242734605287460) (lf 1499191) (lf 1499191)) (lf 8523604055) (lf 3457357)) (node (node (lf 819742003734659206) (lf 117654187327564) (lf 819742003734659206) (lf 819742003734659206)) (lf 12685058205) (lf 9076870068535266164902) (lf 1144021518340046878)) (node (node (lf 125906229502117) (lf 1130531059751780372) (lf 125906229502117) (lf 125906229502117)) (lf 57729259986953) (lf 139104664461525) (lf 11677319184))) (node (node (node (lf 11074084997) (lf 138549740404808) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959233624260750) (lf 7969822176946659196936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 6510288983) (lf 3440927)) (node (node (lf 96217938911367) (lf 116560312827956) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653869361651925142) (lf 8560181059691454447664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1925349) (lf 3195235)) (node (node (lf 1261056277933621256) (lf 139652339056726) (lf 1261056277933621256) (lf 1261056277933621256)) (lf 12953575607) (lf 68726792478797) (lf 954870334929666092)) (node (node (lf 127005875314855) (lf 1130512369261789222) (lf 127005875314855) (lf 127005875314855)) (lf 12249124504285601103884) (lf 135805189939383) (lf 11275567132))) (node (node (node (lf 4764917767) (lf 105564659515436) (lf 4764917767) (lf 4764917767)) (node (lf 864788446912544936) (lf 8781316788803793485836) (lf 864788446912544936) (lf 864788446912544936)) (lf 680011) (lf 3457327)) (node (node (lf 12013707411) (lf 117659958689846) (lf 12013707411) (lf 12013707411)) (node (lf 417835) (lf 8560262136579375169606) (lf 417835) (lf 417835)) (lf 7315693605) (lf 3195253)) (node (node (lf 8117414155484147122316) (lf 972862740790706184) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12953559217) (lf 17114718443) (lf 107215269396544)) (node (node (lf 128104984289445) (lf 1130531062167699512) (lf 128104984289445) (lf 128104984289445)) (lf 16309199059) (lf 114852565098911132447113276) (lf 963856087936237596))) (node (node (node (lf 9195012228) (lf 7084369475098456277038) (lf 9195012228) (lf 9195012228)) (node (lf 93091568025198314593337364) (lf 9076689875064563744782) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1810525) (lf 3350935)) (node (node (lf 954848892909928580) (lf 12885688384) (lf 954848892909928580) (lf 954848892909928580)) (lf 1548349) (lf 7047274567) (lf 1597456)) (node (node (lf 303139) (lf 1130512367516958732) (lf 303139) (lf 303139)) (lf 125357547602052) (lf 1908913) (lf 16912769148)) (node (node (lf 11745452171) (lf 1130531063107223622) (lf 11745452171) (lf 11745452171)) (lf 134704470319301) (lf 1729451534465105984) (lf 819742000042917918)))) (node (node (node (node (lf 1335435) (lf 11678318638) (lf 1335435) (lf 1335435)) (node (lf 26941189349391) (lf 7305586267904576503816) (lf 26941189349391) (lf 26941189349391)) (lf 135804250415255) (lf 3408153)) (node (node (lf 85771370446980) (lf 139649654702126) (lf 85771370446980) (lf 85771370446980)) (node (lf 65424633159703) (lf 7969876236634862157862) (lf 65424633159703) (lf 65424633159703)) (lf 17114587351) (lf 3424597)) (node (node (lf 963870386419851398) (lf 139646433230924) (lf 963870386419851398) (lf 963870386419851398)) (lf 16980091037) (lf 1621353597059760200) (lf 11275624544)) (node (node (lf 8412526037914533249156) (lf 1130504671606538262) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 57730333745161) (lf 1135041812513980596) (lf 12885426192))) (node (node (node (lf 13221601413) (lf 14362673238) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622097) (lf 8560172030501967134728) (lf 35737416622097) (lf 35737416622097)) (lf 5973385289) (lf 3227941)) (node (node (lf 783713206178758790) (lf 1135006070466150452) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3825655861) (lf 9076843016143592292400) (lf 3825655861) (lf 3825655861)) (lf 1925351) (lf 3260777)) (node (node (lf 221195) (lf 1144052852273938528) (lf 221195) (lf 221195)) (lf 12819292335) (lf 13429720636300764741676) (lf 107214061240366)) (node (node (lf 8486322024707362447522) (lf 1130537658029604902) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1827015) (lf 1144050110474928310) (lf 9371729701549977747484))) (node (node (node (lf 11208302727) (lf 94564443062316) (lf 11208302727) (lf 11208302727)) (node (lf 12282405043) (lf 7969786150348663422988) (lf 12282405043) (lf 12282405043)) (lf 1810643) (lf 3424565)) (node (node (lf 1220629) (lf 138550679928886) (lf 1220629) (lf 1220629)) (lf 1548459) (lf 16443580645) (lf 3187075)) (node (node (lf 10551960982613777399830) (lf 1130534357481406472) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 581699) (lf 16040911023) (lf 117660831105096)) (node (node (lf 101716705222793) (lf 1130538758749208632) (lf 101716705222793) (lf 101716705222793)) (lf 8929188018558074372242) (lf 9335178535360133824700) (lf 954848889352650780))) (node (node (node (lf 1006739467) (lf 864786792409727022) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447589) (lf 9002686729286012026900) (lf 103916265447589) (lf 103916265447589)) (lf 6510321693) (lf 3473729)) (node (node (lf 1237015) (lf 622664) (lf 1237015) (lf 1237015)) (lf 4094074925) (lf 7986798631) (lf 878296495806578716)) (node (node (lf 1400995) (lf 1130504671069667342) (lf 1400995) (lf 1400995)) (lf 12027664485213765386246) (lf 16443662547) (lf 1144052856904466556)) (node (node (lf 59926672416805) (lf 1130538759688732742) (lf 59926672416805) (lf 59926672416805)) (lf 119311307415701) (lf 3326211) (lf 10603790366))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 117658348077086) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 1130534363923857512) (lf 130303739125925) (lf 130303739125925)) (lf 8117540287063797563540) (lf 3326217)) (node (node (lf 13624500363) (lf 11677532206) (lf 13624500363) (lf 13624500363)) (node (lf 134702322458773) (lf 9002983966861419020308) (lf 134702322458773) (lf 134702322458773)) (lf 16980353237) (lf 3195205)) (node (node (lf 47832447049751) (lf 117654187327560) (lf 47832447049751) (lf 47832447049751)) (lf 8389107741) (lf 15638257831) (lf 107212853313564)) (node (node (lf 99517413531813) (lf 1130485979774369812) (lf 99517413531813) (lf 99517413531813)) (lf 14430036103) (lf 2007157) (lf 1144000075715018768))) (node (node (node (lf 2483101701) (lf 12215189558) (lf 2483101701) (lf 2483101701)) (node (lf 61026049777679) (lf 8560036922513145774088) (lf 61026049777679) (lf 61026049777679)) (lf 9076798002144061571222) (lf 3391773)) (node (node (lf 25839664226315) (lf 954862082686779444) (lf 25839664226315) (lf 25839664226315)) (node (lf 105015777091751) (lf 8560118009296671146032) (lf 105015777091751) (lf 105015777091751)) (lf 1585320401457348696) (lf 3318163)) (node (node (lf 5973155863) (lf 1144030862041153620) (lf 5973155863) (lf 5973155863)) (lf 8523358271) (lf 128108541542568) (lf 810742501865848876)) (node (node (lf 10847144907794593103878) (lf 1130533258909286422) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1663115) (lf 2023543) (lf 14227767312))) (node (node (node (lf 1543577607) (lf 783720899605282860) (lf 1543577607) (lf 1543577607)) (node (lf 11879702701) (lf 8781623031379431981064) (lf 11879702701) (lf 11879702701)) (lf 1777876) (lf 3309863)) (node (node (lf 1224988445433233416) (lf 100062001168438) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 106115288719529) (lf 8560181064089500958776) (lf 106115288719529) (lf 106115288719529)) (lf 1990819) (lf 3195245)) (node (node (lf 1286173) (lf 1130484879457419272) (lf 1286173) (lf 1286173)) (lf 17114325151) (lf 16980484269) (lf 12080930868)) (node (node (lf 101716168335525) (lf 1130531061630828592) (lf 101716168335525) (lf 101716168335525)) (lf 16040681671) (lf 1007723) (lf 100066027552796))) (node (node (node (lf 13355901063) (lf 11543511084) (lf 13355901063) (lf 13355901063)) (node (lf 16308920467) (lf 7305658328797149446158) (lf 16308920467) (lf 16308920467)) (lf 1827019) (lf 3424567)) (node (node (lf 29139004465157) (lf 1135012667535753280) (lf 29139004465157) (lf 29139004465157)) (lf 2056383) (lf 16443547845) (lf 3383707)) (node (node (lf 8191210140077751713934) (lf 1130485979237498892) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1613893) (lf 17114718383) (lf 1335372)) (node (node (lf 8560118009301034123400) (lf 1130531062973005892) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 64327672045637) (lf 1148555360443547838) (lf 138548935098396)))) (node (node (node (node (lf 1335429) (lf 1144001175227203614) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488486564) (lf 1130537662861443182) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 65426915254343) (lf 3326223)) (node (node (lf 24740957921293) (lf 116559910174766) (lf 24740957921293) (lf 24740957921293)) (node (lf 9002839869819446395028) (lf 9002983967960930648086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6510338135) (lf 3293511)) (node (node (lf 100615985488007) (lf 17046683720) (lf 100615985488007) (lf 100615985488007)) (lf 12953559197) (lf 16577781959) (lf 13087506460)) (node (node (lf 125906229469349) (lf 1130511268542185492) (lf 125906229469349) (lf 125906229469349)) (lf 40136939708425) (lf 13724936101522781798452) (lf 139649252048912))) (node (node (node (lf 4630814725) (lf 1144019869743693888) (lf 4630814725) (lf 4630814725)) (node (lf 8781442908838841073806) (lf 8560081958509419560968) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1777753) (lf 3522845)) (node (node (lf 9961448981879765196806) (lf 98962489573428) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 135801968320663) (lf 8707746005082144538672) (lf 135801968320663) (lf 135801968320663)) (lf 942187) (lf 3473761)) (node (node (lf 1261038683465875464) (lf 1135024762163822678) (lf 1261038683465875464) (lf 1261038683465875464)) (lf 4228243487) (lf 15906726059) (lf 107213927022636)) (node (node (lf 96218610196615) (lf 1130500274633703462) (lf 96218610196615) (lf 96218610196615)) (lf 12249052438445024641036) (lf 135805995245751) (lf 16912449552))) (node (node (node (lf 2617368583) (lf 819749696624312364) (lf 2617368583) (lf 2617368583)) (node (lf 106114751766697) (lf 6493920523659648335884) (lf 106114751766697) (lf 106114751766697)) (lf 778323) (lf 3457325)) (node (node (lf 1204243) (lf 954863183003811894) (lf 1204243) (lf 1204243)) (node (lf 105565532881064) (lf 8707836088069808390212) (lf 105565532881064) (lf 105565532881064)) (lf 7852597349) (lf 3285391)) (node (node (lf 10478164998020038606860) (lf 1130504670667014152) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 12953575609) (lf 1648378493627318318) (lf 13087719478)) (node (node (lf 128105521160359) (lf 1130511270958104632) (lf 128105521160359) (lf 128105521160359)) (lf 1071978770662473870) (lf 2056427) (lf 10469572636))) (node (node (node (lf 4899086345) (lf 139649520484396) (lf 4899086345) (lf 4899086345)) (node (lf 64325255864357) (lf 8560172033800502018062) (lf 64325255864357) (lf 64325255864357)) (lf 2056403) (lf 3440955)) (node (node (lf 117108525670533) (lf 117660629778496) (lf 117108525670533) (lf 117108525670533)) (lf 2056363) (lf 1892455) (lf 107213926793232)) (node (node (lf 12886196380) (lf 828739301008433164) (lf 12886196380) (lf 12886196380)) (lf 97926681115941660810297348) (lf 1941737) (lf 1144031966183538774)) (node (node (lf 11745468587) (lf 1130538759554515012) (lf 11745468587) (lf 11745468587)) (lf 102762974726248130400632852) (lf 8523849793) (lf 95668115193886)))) (node (node (node (node (lf 1335431) (lf 11544100908) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488437388) (lf 7969633025762309292040) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 103366625961301253300994070) (lf 3358995)) (node (node (lf 95118293049483) (lf 1135002771931267118) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339772698647) (lf 7231916401692590342182) (lf 31339772698647) (lf 31339772698647)) (lf 6376054815) (lf 3490125)) (node (node (lf 963857191810515078) (lf 14362001484) (lf 963857191810515078) (lf 963857191810515078)) (lf 16980091061) (lf 1908841) (lf 94569275613228)) (node (node (lf 125906229436549) (lf 1130538756333289492) (lf 125906229436549) (lf 125906229436549)) (lf 57730333745221) (lf 139104664461493) (lf 954862082686615568))) (node (node (node (lf 13221568645) (lf 139649252048968) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 8560117987306438590472) (lf 1450033) (lf 1450033)) (lf 5973401673) (lf 3473695)) (node (node (lf 10671480967) (lf 963869282746941492) (lf 10671480967) (lf 10671480967)) (node (lf 9076653868811560468630) (lf 9076689893756261417008) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1990885) (lf 3342691)) (node (node (lf 237595) (lf 9372081014206750490710) (lf 237595) (lf 237595)) (lf 12953575599) (lf 68726792478765) (lf 94568939520044)) (node (node (lf 127005875364007) (lf 1130522264866586662) (lf 127005875364007) (lf 127005875364007)) (lf 1663175) (lf 1144050111280365782) (lf 94568469331996))) (node (node (node (lf 4765048839) (lf 9371810775139363586092) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 6493929530858903093260) (lf 1466419) (lf 1466419)) (lf 679963) (lf 3244337)) (node (node (lf 12013723795) (lf 12214599734) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558540946620442) (lf 8707836089169320017990) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7852564549) (lf 3252619)) (node (node (lf 1302559) (lf 1130522262853320712) (lf 1302559) (lf 1302559)) (lf 12953526449) (lf 1958123) (lf 12886237248)) (node (node (lf 101716168319113) (lf 1130533261190987832) (lf 101716168319113) (lf 101716168319113)) (lf 14295916691) (lf 1139548161054703804) (lf 85768350040092))) (node (node (node (lf 92368171745412) (lf 819750794525327406) (lf 92368171745412) (lf 92368171745412)) (node (lf 101716973740197) (lf 9002983963562884136974) (lf 101716973740197) (lf 101716973740197)) (lf 6510321749) (lf 3375425)) (node (node (lf 954862087519248530) (lf 1144019866924875840) (lf 954862087519248530) (lf 954862087519248530)) (lf 4362575925) (lf 7047274535) (lf 734173611149213724)) (node (node (lf 319523) (lf 1130531059214909452) (lf 319523) (lf 319523)) (lf 1026937276495052932) (lf 130857723297968) (lf 16913031292)) (node (node (lf 15772016811) (lf 1130533262130511942) (lf 15772016811) (lf 15772016811)) (lf 134705007239381) (lf 3195139) (lf 100066161770526)))) (node (node (node (node (lf 1597579) (lf 1135002774884286510) (lf 1597579) (lf 1597579)) (node (lf 26941189316623) (lf 7969732104954111623176) (lf 26941189316623) (lf 26941189316623)) (lf 118211661586583) (lf 3424537)) (node (node (lf 94567463469188) (lf 819754094670823476) (lf 94567463469188) (lf 94567463469188)) (node (lf 93694038668630720082395158) (lf 7969885243834116915238) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14967038111) (lf 3490133)) (node (node (lf 1543675913) (lf 16912449612) (lf 1543675913) (lf 1543675913)) (lf 1564735) (lf 197919140266056) (lf 1376419)) (node (node (lf 8412526040113556504708) (lf 1130511268676403222) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1663051) (lf 1135041812513849524) (lf 6443040784))) (node (node (node (lf 11074183301) (lf 1376352) (lf 11074183301) (lf 11074183301)) (node (lf 35737416605713) (lf 7969885227341442498568) (lf 35737416605713) (lf 35737416605713)) (lf 6510288969) (lf 3162407)) (node (node (lf 9346855575561) (lf 138550545711156) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362543159) (lf 7305793459875714990136) (lf 4362543159) (lf 4362543159)) (lf 1990887) (lf 3309929)) (node (node (lf 1286299) (lf 139654889193596) (lf 1286299) (lf 1286299)) (lf 12819292319) (lf 16980484331) (lf 95668451147822)) (node (node (lf 8486285992611741450374) (lf 1130538757541249062) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1958087) (lf 9372058511608756486326) (lf 810733699665920028))) (node (node (node (lf 13355786375) (lf 11543347244) (lf 13355786375) (lf 13355786375)) (node (lf 12148170899) (lf 8781623033578455236620) (lf 12148170899) (lf 12148170899)) (lf 1810635) (lf 3506485)) (node (node (lf 29139004465171) (lf 139650191573046) (lf 29139004465171) (lf 29139004465171)) (lf 1548443) (lf 15638241445) (lf 3219847)) (node (node (lf 10551960982613777399822) (lf 1130537656016338952) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1614019) (lf 2089199) (lf 1597512)) (node (node (lf 6789194545579406164104) (lf 891820488761327684) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1744981) (lf 2089087) (lf 116558702215196))) (node (node (node (lf 80396297311661228071944203) (lf 105564793733166) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 103916265447573) (lf 7969741118750436147220) (lf 103916265447573) (lf 103916265447573)) (lf 6241820749) (lf 3506497)) (node (node (lf 3691175955) (lf 138546787221576) (lf 3691175955) (lf 3691175955)) (lf 4094074909) (lf 6912794663) (lf 783715955829489692)) (node (node (lf 1466531) (lf 1130511268139532302) (lf 1466531) (lf 1466531)) (lf 12027736542807803314182) (lf 16443662515) (lf 810733698323546128)) (node (node (lf 59926672416781) (lf 1130531064315183192) (lf 59926672416781) (lf 59926672416781)) (lf 134704738771093) (lf 3514795) (lf 1144001175227007006))))) (node (node (node (node (node (lf 1106053) (lf 9371909846634584522782) (lf 1106053) (lf 1106053)) (node (lf 130304007577765) (lf 1130537662458789992) (lf 130304007577765) (lf 130304007577765)) (lf 9003002018649834406036) (lf 3358987)) (node (node (lf 7453250302387237781643) (lf 1135002771931070510) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936804533563976614036) (lf 9076770943156391444500) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14832803997) (lf 3293509)) (node (node (lf 100615985488019) (lf 786504) (lf 100615985488019) (lf 100615985488019)) (lf 95509714830349899516968988) (lf 16577847527) (lf 954852741669879836)) (node (node (lf 95119098552453) (lf 1130494775867523092) (lf 95119098552453) (lf 95119098552453)) (lf 1035945575395639430) (lf 68727329415253) (lf 86867861291024))) (node (node (node (lf 4630585349) (lf 1144014372185554998) (lf 4630585349) (lf 4630585349)) (node (lf 91276186993368266130636814) (lf 7231916385199915925512) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 9076770979996205891734) (lf 3440925)) (node (node (lf 25840603766799) (lf 98962489540660) (lf 25840603766799) (lf 25840603766799)) (node (lf 101717107859607) (lf 7305793455477668479024) (lf 101717107859607) (lf 101717107859607)) (lf 843877) (lf 3375457)) (node (node (lf 3825377289) (lf 138552693194836) (lf 3825377289) (lf 3825377289)) (lf 4228309039) (lf 7449976939) (lf 878300894926897196)) (node (node (lf 10847144912192639614982) (lf 1130534358420930582) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 42336231399437) (lf 69826975031351) (lf 14362001424))) (node (node (node (lf 2617319431) (lf 95669054717996) (lf 2617319431) (lf 2617319431)) (node (lf 106114751783081) (lf 9002983960264349253640) (lf 106114751783081) (lf 106114751783081)) (lf 778333) (lf 3326247)) (node (node (lf 1225005488064806924) (lf 12214403126) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 106115288703145) (lf 7969885260326791331908) (lf 106115288703145) (lf 106115288703145)) (lf 8929278100447367282850) (lf 3244397)) (node (node (lf 10478020865789331144716) (lf 1130485978969063432) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1581121) (lf 139104127590573) (lf 107214598111286)) (node (node (lf 92919941079177) (lf 1130533260654116912) (lf 92919941079177) (lf 92919941079177)) (lf 13624729743) (lf 2072827) (lf 864776896805077020))) (node (node (node (lf 13356032135) (lf 1135001672419639340) (lf 13356032135) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 8560036925811680657422) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 2056415) (lf 3506487)) (node (node (lf 99516339626131) (lf 954868680561950784) (lf 99516339626131) (lf 99516339626131)) (lf 1466539) (lf 16443547813) (lf 3441023)) (node (node (lf 12953313437) (lf 1130494775330652172) (lf 12953313437) (lf 12953313437)) (lf 46734412161093) (lf 1958125) (lf 14228676692)) (node (node (lf 8560118009301034107016) (lf 1130533261996294212) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 64327135043605) (lf 1148555359906676926) (lf 139648446742556)))) (node (node (node (node (lf 1597573) (lf 138549069316126) (lf 1597573) (lf 1597573)) (node (lf 8707655931444491223180) (lf 7969624018563054534664) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 48934106488855) (lf 3375377)) (node (node (lf 42333143965709) (lf 963865984212058158) (lf 42333143965709) (lf 42333143965709)) (node (lf 9002857884217955877012) (lf 9076770944255903072278) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8523620447) (lf 3342663)) (node (node (lf 118208171532423) (lf 14227767372) (lf 118208171532423) (lf 118208171532423)) (lf 16980123837) (lf 16577781927) (lf 107212987498526)) (node (node (lf 125905424130181) (lf 1130512368053829652) (lf 125905424130181) (lf 125905424130181)) (lf 57730333745223) (lf 139104664576213) (lf 11543085072))) (node (node (node (lf 9463472261) (lf 11275075656) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959783715651726) (lf 7231952413996934955016) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 5973401685) (lf 3359007)) (node (node (lf 96217938911371) (lf 12080218164) (lf 96217938911371) (lf 96217938911371)) (node (lf 7010591510958326464662) (lf 9076680886557006659632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 106994141370981130044981282) (lf 3490145)) (node (node (lf 1261056277933637652) (lf 1144031961552781398) (lf 1261056277933637652) (lf 1261056277933637652)) (lf 8523341871) (lf 9224444023324234301610) (lf 94568939356204)) (node (node (lf 127005338443943) (lf 1130504672680280102) (lf 127005338443943) (lf 127005338443943)) (lf 12249124496039062568972) (lf 140204310323415) (lf 17046683664))) (node (node (node (lf 4764852231) (lf 100067101294636) (lf 4764852231) (lf 4764852231)) (node (lf 12953460909) (lf 6789068428839538032652) (lf 12953460909) (lf 12953460909)) (lf 778315) (lf 3506477)) (node (node (lf 82814444134824463330082835) (lf 116560447045686) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1007677) (lf 8781623064364780814404) (lf 1007677) (lf 1007677)) (lf 7047258181) (lf 3342703)) (node (node (lf 10537312397) (lf 1130511267736879112) (lf 10537312397) (lf 10537312397)) (lf 12953575601) (lf 1648386740300103726) (lf 107215269199936)) (node (node (lf 101716705222821) (lf 1130512370469748792) (lf 101716705222821) (lf 101716705222821)) (lf 5839167571) (lf 2072701) (lf 1134992876326420508))) (node (node (node (lf 9740205138888510980100) (lf 98967723868206) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93089501971846011145191444) (lf 9002893891570336563214) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 2056395) (lf 3506491)) (node (node (lf 117110136348821) (lf 9298122889031309770816) (lf 117110136348821) (lf 117110136348821)) (lf 2056347) (lf 7449944167) (lf 13086818320)) (node (node (lf 1573022) (lf 828739305504964620) (lf 1573022) (lf 1573022)) (lf 125358554259650) (lf 15906709681) (lf 1335392)) (node (node (lf 11611234443) (lf 972886381565771846) (lf 11611234443) (lf 11611234443)) (lf 134704738771155) (lf 8523620417) (lf 810734800788160542)))) (node (node (node (node (lf 1597575) (lf 819750800967778350) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 8559928836122088685576) (lf 1433647) (lf 1433647)) (lf 135804250415303) (lf 3391763)) (node (node (lf 95118293049477) (lf 1144009971320225838) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424767508519) (lf 7305703377987562766374) (lf 65424767508519) (lf 65424767508519)) (lf 8523603999) (lf 3539277)) (node (node (lf 963870386419851410) (lf 786508) (lf 963870386419851410) (lf 963870386419851410)) (lf 12684992669) (lf 197919140266084) (lf 98967322124340)) (node (node (lf 6641602578041397330052) (lf 1130494776001740822) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 48933166948361) (lf 139104664330421) (lf 12080021520))) (node (node (node (lf 10000375941) (lf 1376332) (lf 10000375941) (lf 10000375941)) (node (lf 35737416622125) (lf 7305793433487435923464) (lf 35737416622125) (lf 35737416622125)) (lf 53332287332425) (lf 3490079)) (node (node (lf 11745222791) (lf 117659824472116) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 9002983982254581809200) (lf 1515577) (lf 1515577)) (lf 1876163) (lf 3178857)) (node (node (lf 253979) (lf 16912449632) (lf 253979) (lf 253979)) (lf 12953575583) (lf 68726792233005) (lf 11544059948)) (node (node (lf 127005338427527) (lf 1130531060959739942) (lf 127005338427527) (lf 127005338427527)) (lf 1958091) (lf 1144050111280365750) (lf 9371720694350722990108))) (node (node (node (lf 9597689991) (lf 94564443029548) (lf 9597689991) (lf 9597689991)) (node (lf 3691421747) (lf 6789077436038792790028) (lf 3691421747) (lf 3691421747)) (lf 104576584825608356753915930) (lf 3375413)) (node (node (lf 14161207443) (lf 1135007169977778230) (lf 14161207443) (lf 14161207443)) (node (lf 1564861) (lf 8781623065464292442182) (lf 1564861) (lf 1564861)) (lf 6778560549) (lf 3277175)) (node (node (lf 10551816850382935736334) (lf 1130531058946473992) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 869299194305118384) (lf 16040943791) (lf 13087801408)) (node (node (lf 128105521160357) (lf 1130534360702631992) (lf 128105521160357) (lf 128105521160357)) (lf 16309215443) (lf 1139548161054572732) (lf 10469605404))) (node (node (node (lf 11275411590) (lf 100067235512366) (lf 11275411590) (lf 11275411590)) (node (lf 134702322573477) (lf 8707908115977032499214) (lf 134702322573477) (lf 134702322573477)) (lf 6510321741) (lf 3408193)) (node (node (lf 954862087049461892) (lf 138551351017536) (lf 954862087049461892) (lf 954862087049461892)) (lf 4362575917) (lf 7449927719) (lf 92369916755996)) (node (node (lf 1351843) (lf 1130485979371716622) (lf 1351843) (lf 1351843)) (lf 1630279) (lf 7986913395) (lf 17046986878)) (node (node (lf 8633859947400709554314) (lf 1130534361642156102) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 121510599237781) (lf 3219847) (lf 864777996316704798)))) (node (node (node (node (lf 1335443) (lf 1144009974139043886) (lf 1335443) (lf 1335443)) (node (lf 61026184060967) (lf 7231871349203642138632) (lf 61026184060967) (lf 61026184060967)) (lf 135804116066455) (lf 3473689)) (node (node (lf 94568470126730) (lf 100067638165556) (lf 94568470126730) (lf 94568470126730)) (node (lf 93696104730989123407855638) (lf 7231952435987167510576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2089183) (lf 3539285)) (node (node (lf 3825393685) (lf 17046683724) (lf 3825393685) (lf 3825393685)) (lf 4362592311) (lf 197919140249672) (lf 1597608)) (node (node (lf 1368103) (lf 1130512368188047382) (lf 1368103) (lf 1368103)) (lf 7181279307) (lf 1103514964915290292) (lf 589840))) (node (node (node (lf 13221798021) (lf 139649252048992) (lf 13221798021) (lf 13221798021)) (node (lf 1369129474381414416) (lf 8560181037701221892104) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 14564376788) (lf 3211559)) (node (node (lf 26939175854093) (lf 139650057355316) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362543157) (lf 7969876246530466807864) (lf 4362543157) (lf 4362543157)) (lf 1892547) (lf 3342697)) (node (node (lf 1302683) (lf 137999849668635) (lf 1302683) (lf 1302683)) (lf 17114325175) (lf 15906726061) (lf 11678277678)) (node (node (lf 8486322021408760414342) (lf 1130504673351368752) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1630351) (lf 2056315) (lf 810733701276532764))) (node (node (node (lf 10134610055) (lf 116559775957036) (lf 10134610055) (lf 10134610055)) (node (lf 16308936883) (lf 9002983962463372509196) (lf 16308936883) (lf 16308936883)) (lf 2056413) (lf 3522869)) (node (node (lf 3557007381) (lf 12885491776) (lf 3557007381) (lf 3557007381)) (lf 2056381) (lf 16443613413) (lf 3416479)) (node (node (lf 10671546511) (lf 1130538755527983112) (lf 10671546511) (lf 10671546511)) (lf 1630403) (lf 17114718383) (lf 139651063988296)) (node (node (lf 8560118009301034123428) (lf 1130512371275055172) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 64327135158341) (lf 8523800687) (lf 117658213859356))) (node (node (node (lf 9597722763) (lf 9371810776238875213870) (lf 9597722763) (lf 9597722763)) (node (lf 101716973625493) (lf 7969786154746709934100) (lf 101716973625493) (lf 101716973625493)) (lf 6241820701) (lf 3522881)) (node (node (lf 3691241495) (lf 14227767368) (lf 3691241495) (lf 3691241495)) (lf 8389107765) (lf 16040927463) (lf 810737553593761820)) (node (node (lf 1351717) (lf 1130512367651176462) (lf 1351717) (lf 1351717)) (lf 98531217821732469624815622) (lf 16577880275) (lf 954848888546885648)) (node (node (lf 90671650296583557193433100) (lf 1130533263338471512) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 134705007206597) (lf 3547567) (lf 10603823134))))))
set_option maxRecDepth 524288 in
private def p17329 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17e635885f88d1b1ac435746738d621a72338c6b10d29188635886208bf719cc2fd460d8ce61832302c6730c09001635280048cdf1a94346466d8da21a4a309c6d10c25196e36c865a8c131b7c30446078dbe181a335c6df0d21115e3728456819f1b94067407d8dca01f2330c6e50cc10c1e36683068c2f1b3436b45298d8214a2257c6b5095d115e3518456860f19c418342d58cde0b5230ac66d05a9182633582d4819f185406746078c2e033a03ec60700f917e6304807c800b17e400245fb8bf60012596c05516c92c960bb8b3e96370154596414380ca050a06cc14101b107de0bd81f68bc717242f145e58b9217920dec179037906ee0bc81ba82a704f40a9419d82ee06720cdc177033506660bb8198837305e40dc437186ba0dc2297c5cd0a5d175e2e385d68bab171c2ea438786be0e1a133c17d04cd0f6e1b183da832f05dc0cb4165827e05922edc5c70bb50dce1ae837286df0d741b746dd8a1a1b721ffc06307fd2c4e19f8b1a8143172405046c780ce1b1a1f1c35d16250de6279835b16aa0de210ac39507c5069e27a8175164a069a107c20f05b608525d5c07b01512d1e1af8417168d2ea60aa816e974f13845bb4aeb86762baa315c62b05aa1ac433746478ce6191a590c34102dd0a8615082f083b7076c03843e380562c8457d83e2964b2c9428d4ba588d610aa34cc6df0d310f8e1ac84cf07c52bce579834a881f0d6c20740d78af611c406b83da86db0d641b64ba382ea069a5c1c17509ea2e0a5d0c31505e107060318179055a07025cfc4f306f90006000806e8acb05e42b2440f881e0dfa5a6c17516991596153856496c313d45b04b9d899e13bc28c4b9b818601ba5b1cb630d312d462798b509733191c25786730d690fc61f8847087930f2423846dd86be019420f838682d30d1c0b446c58dba1b1229dc1fd09a20ea429d4b978a9a191c33986ce8cd31b9433482d496c305d45b04b95862a0a1a5c9c29516c92e460188072971f05e42b24b8d87fa11125c5c03100e12df602a8b7c96bf01545af8b2e86eb0d741ba4b8988d611942104b87805e01c25c2c02f00e52e0e14a81a6970311ac2104b7786ba2dda5bfc28307fa167a5bec40d16b22cbe0ba8b2e96f7087c40f453b8a4e14ea5bcc40b0b712d665ac868c96ef00ec1b9411782be045a5bac49908e12d7e5af864696e7053c01b809a96e301241be4b6f8afa0bc2359c6dd0d6612ba0dfc179037d2db60ba8047165f13ec5974b6b86b2009c1b64b698c4a18c25b3c02708512d960ba84fd034d0ffe28283fe96c71b7c35484a496c308740d24b5f8ce61a3c5964b5d829e00dc2f3440d86b613e4206837e8d7f1afc3234b5b8d0a1a2a5acc6a50c892d5e265851a96ab2d3c28d4b538a362d461be8b4f8d121ada5a6c21f034910a61ac84d507c20db21bdc35b06f5109e213846308512d2e1e8842487c70f8c1b646db89ca0fe436d4b33806e053c5994b4985360a4235fc6730d7e145a301c6a50c052d1e286805d070d2d1601785ba9687136c292429182ea0a42581c03300ba01d236ac6410c171b5430545a38016001c089429189ea01440d3428d85220b64146456580ce2c0a08dc3430ac9045e08d8013022d16762d184b50b391936368864c968313cc28d4b3f89d2067259ec07f01312cee19d82ae9673034407b4b3780fe02ea2ddc07f013916e62dc84bd0b752cd60bc81c18a1e07021d9c33507651b9e14f86e70ccb1b6433241ef841a08540f7809a966701fc04d46d38dba1b4a598c17b03de0082597c297034d2cb627e837d86b60df2595c35b00aa0dfa594c25b05e12c9e0bc850b098d195636a8654964b18f435b469b8db21a6a36dc35d006a0dd22bfc4c70b9615fc238436b86b20daa344c6db0d1106060b9818096470164039457b8b9615ec2384b21899e0e5428d4b1f83da020c05d4b1d8b2e175a2f3c0d101e5028625183450bcd027e04f800901412c6e2e4849b0b6217922fbc137065203fc0ad44498b26163c26343b383da090c11743af875e11241d945d98b920ce42f340f98b8e175c2ec857909be131a07ac24b0ae901e607a800b01f101de03c800700ed17d600285f70be9187636c861c9633106422143ff82f20a9c0e681be82870d7c0a143f387e60ffc238426384c60bc258bc25b05612c5656d87d701221ed2365c0d1023117a62e485e8883b1b6c36543bb876a0eec20e8470962713a401f83728d0f1a943434b0f82be044c00c80ba828710641c340878286021a584c3bf161d18be584862e962317242f34b0f877a08ba586c17903812c2e05c822e96131b943534b0781da03a401045658b92127c2b285e68d8f05e428881c08cbf1b5436345ff8bfe197a582c5c70bb11a1636e8684960714440df46a18dca1a82580c6250d51192e36f864a95ff091c1ab4afd8cb61b643134afb8d0a1b7435c4af983da08aa57bc5070b6d2bd60bd817d05e12b9618f8ae495e719dc312c6df0c492bc60c2831104152bbe13986770cb31b7c32c4aed86c20d8c2384aeb84b62ba60f6831105e12b9e09a848302952b9612b829e8c7318e431ec6db0c7919fe2ff867e8ca71b4432946518dca1942571c6e50c5d18de35886368dc71b9437145fd8bfa18aa570c135011a053456fc0c715bb189436f861095b72b6c42e808f0f1d2b6e04680930f45) (ReplayFast.packedGroup 6 0xa3262cc17d18a531462e681f105e1194609b8ae30ca231443344c49892e3122574c0b518b10976196815c8167050412e8ae8815f02cc0574c65987624e2631c64d0c51318624f855d1621317e2cc828a98bb039c075802098b70af446a4c5981620082056c2e705b60bac05640af815e008262bc8d102021fca62ac3a30a5d314e12e802098a3089c14c8156989f06b4059822c989b08f44094c4b845606fc11740ad95ea02b41784c379126219448b81eb186d211611d823d108906fe03081be84bf097c1784c49814e057232fc65f0c7531061888c40988f2bb45984c45814603ec5aa4c43810607da620c20d187f09d417845e989460d142f44c3d81de054a61dcbd302dd30de29b8c369847029c6114c3989062fd261bc0910401193e10083b10ce2193a61ac5550ab2131a616c18503cd064e1888245032607b410645578aae156c26340c7865a031a615c4f516ad09c617d8270984b09146154bcd899a303a0acc49502b1171617e8bcc8aa3011c2a840cf8272033a294c5c50a51181e09c86068bf304ec2fc407d827601f2606c30118192d9e1828c248dcb0e5c5b3402b80561b922bec4a1185909e6271857c81a709e40694bf389122fca34ac0670d292c9601f8b24981b12046064af389022bcc6064c3387c62e9c10540ed81da054a59dc1ab167530c617b823d069530be23f8bf4983f120460f4c2d868202e40b24c2b835e156c57c455f8abe0282352c1110d4930a60ae8a1b0191309e24a810102b52a2619d8a888bcb128c1a285e497a71574050407f845608bc03f8bd2984b120c0a64c2381fe055a610c0611669307e047814c983b0a1c0738b308daf0d1436b457d807208240ce40d381a615f2368c0470da1306e20b85b898330acc36346a380aa1a8a60bc02d09ae0602351c4fd0d451df607180e10ef90dae267836a833300e40cc4c158822234a0ccc4e304120662609c0fd0be90dbe272836e977318e40c049ef892e05723cdc7a90f5e17bc3cd49e180ce2ee228fc64d0cf5115e56d8782874f0e9c22b44e1809a147a01ac4e1006a0dca4eec9dd07220e344f049dd93ba0e5c4f74231807a08c21b7c3f906dd13062608548982301241ad4c0f89e2146a25dc4bb0a911b261d4839906d51a1e364868706d52e5e09e813f02d51bee5cb81a48ddb1cc437d808f0dd9056608081588ba7121418a85d2981b024c0a64c0b86c60d7c2114c098cca19e2603c47b17993016084810f0041109e213842b07a21112118c2850461300e0f9822e9803150429e84c697ff16442ca84c697fb123424788f097f712f4258859e97f311ec5fa4bf788d611942124ba589322e941e64bf5860202340a64bf38636175a5f8c3cf085e0fb25f2c48917c92fbe17b823717dd08c6273819c845b08c4171822c97df07ac10043438abe0d0c58841bb8a1e06ea5f6c3d901b12fae1878b0497d301840dc4be78dba1a54158467389361762331c3a5010d197630486630539195e27384e30bb5115613986570cba19a4339845507d92f9618d8b0497c7192c32c8be284e30b4c0fc827085a30b441394be384020b4c1394be1889a0fb25efc5430a7e131a5eec6650c652f6e272837297b3142c0dd43d584c20f5406c419b8416138c0cd4bd787a2108a5eac5eb120d2f4e030802097a315145824bcf8af6167a5e6c0df02952f2e19a822e87df0fbc2384bc984ae19a25e3c12d178b189430d4bc3807a065a544c1ab0451031e04880a7047205740638a1b8c2618d250cca89143601540298a1894372a24510805114352a26022804700922a225d0c59f0b32096c5d046e587ce1b9236fc40b05261b7a5e0c6690c9208025dfc3fb06e92d36178857d8afa099a153c063054e06fa1bac4e906e92bae0fb82f089671304259859e8acb07142b24375807e0dd22a8c2250da10f062748b7687730ee41e084708793072457543c7878e0f222a7c4f7169912ae2a784ab0aa12ef612d82b2977713742924bb98a2206f21c0c40b07012ede028829517452ed602a84f5099e0e2c5a94bb389ce066a5d8c4ff0a492dd61e88b74975f015427e8b4c975b00cc5914b93829e05aa575c50509ba06fc0de819b15d606625c1c295034d2d9602e807280e300cc0384b6180ae01ca59fc663053d0fde27e8055043e1a8a1f8c3f707e1103e029840e8a5b14b459f4afb86660d5a2a6c5ab0c2e1aea056c1f5098d02ae57d84a6800702b400180aa844308842a64b558942059259fc08103ed2c760288b82961f053c03c4ae58d122c6a570c4cd0a351b9626a836c8dbf2e8c5ac835a8db3040c1ad46a589420cf40b2451f843a1a9228ec5010a49129e28f84a70a391b5e25181648dab01345b046d189ea0692366c4cf0a311b0628483868d6b013410e81a50daa02b2357cb1b16b22cb2027c04f0d5d1a8e3518b1a8d6313841b946af963613f410e86a28d4b02a436a81a48d471a3c32381a48d3b149c5cb46958a220e1a06bcaed01ad1a4e1808ae08d23017c587468180aa2e4a2e9c5c71639052e09a814a82af04dc0ab415d826e05720c1c5c10ba505ce0b98182829b04d40a64147826a051a0a4c13502910da61ac836886ff0ae4572415b826e056a0acc13702b106a60ba81a8834305d40d0435b86b60dfa0d2c1750349068e0ba81a28bc3170c2f0438186b60e02316c6810c59)) (q (ReplayFast.packedGroup 6 0xb1442886370dd20d5c16c82db0562319c1154851858a091c19884970a5a056c05180fb10a22a2243dc3290cc22b8c14e8157033e028c114485185ce2cea422c31f186117ee03680ca81cb198433481e90afa02e407d8229033e0a7206ec0dd01ca17ea328c0df15cd0dfe328837e901b120c2e2465198120d2a2cac6270cb609ba2c8c031002603c2082c105092a0a7c5ee815a8363092c63b40e78422083401c8bb2815f006c006809a8107235449c85a71255016602c808301ce06c4328816f107a2fcc2ca859117ca1dc4124813d062a171c1a08af5091230042ab81af0a4202bc1168153168a16ec0c581e08ca305c40d8c1b10ca1200e008800701391946041833501ce0c541ab82471079179624b833102b5157e18a8597090a176a296c33113dd09d62d18b2281cf039c0b780830abe096a073c0e70496020a073c0830236039c12d40eb817203aa0dbc10301fe200a075c5610459039e0d880e70236020a073c27504b502be29580eb01ce02bc601822d036e0082295c17b02f208aa1d1c3a316e90eae0d7822c821b169c2f04107821a041c010427581060c2463b425f8b96097a12dc845126d020e40685c7062a21441d5813d02de020c1a280a195ea0282041c85102de20341d5813d00b20c542e380830a56096c19e82f109120c545f28bf30a5a09d2295c89319223254428880d0756122418a8083056e2f945f985310506054c044865111e50286244813d17ca179429580a090a306c4041480d901a2f4c49b83ab101a059c422c9390bda23ca406c083036205ba1d5c083036205c2143c3d1040b2e9c20441b387b211c20b1c6330c3a04ba0aec28709ce0a2a041c3ab18762034428815d027a122402c83ab05c22f9442283130ba62fcc041857110f6035e6388906810714f42c884df0b8e20f43b88c5b067a2e8457a81f71802020c04281b3193208140b180d690f711145514851927221142f68936908b0eac479483f80ca0462170c84505c221ea406c3ab02dd056657181588757322c1d543e98c6e0b521d5c15d02ce20240ae831302ce32441d58893101a029c1f4825106ae0ccc42886350c260324036890687d3224c053815d02ce203464883ab1846312441f43ab8472224a0efc43b06ce0fa422983aa80b7077c0f3805b1619308e31a861318d60322428cc4918462362338c671076119261ab833702d50b8611d823910a105760ae8170851b318c100415d986e057418a85d502d60cdc2b8835682bb05743f04289868e05c20aec15d02e107fe02f811282bb224c1848135186e0164170886718e60c0411c81eb051209540ff8c9b10ce07ac11c83270cd2170c0ae893a83ff0c043118649028e0a340ff428986020a24145817f01b6323a170c893061204d461b85c1060a3244046823903d630e431186290c9a07fc0bf828904aa0b8412d8669192a32341288c92991f323c0a34c93826a17041828c93011a07ac61c86230c5219340ff817f051209543348c611929324e02c8812851b036c1464c3782e2322c61b8c9306120cdc1ab82511079326e12d88d6986f1f844498c910472016449b8301187218a43268c36993312740888164992f14342db4c95864e0cbc46c4c939922224c2cb880d10121f8405382391926249423f8692992731243188625185e248a648c05910c9323e63181fe991b0ce41ab480d865a0cbc4064c8b86723182639c867011a1f8a02cc05908a231ca644c53117c931ce6398170990f114c1f6424183da09041064c8595ba032a0a5c47f0295311e0b1810d020e311a17cc47f05f2052e070814a9907015c02d822884ef0b9c13b820c8bcb171c2f280a10946141c07c4c7d8412054a63bc33506ad31ce188883d049a31be1638357030a0b1c126831105c20b8c19b8c7c84eb0a0c0a94061862209d40304c65866a090c1ab4c558622064463b4c1d8a8a15d23a9c095010d150e1828c1e80b331944798059069a150c02c833705c60b84188875310792bc65ef8c55098d1d4e0c28c7c8a870d3c02cc75302de2bc42a1805895e3091402c475383623072102c25b055d016663288f300b206c6163883c80c308141784059990631941888c1d0ea61d446378829030a016412d81b1050e05c40758af080b330740b78c65183a320c6378829030a01640304c6f983a320c637818503ba05bc02ccc7318ca1d443a9817100b22bc60c2831115e131be6328c1d1051314e5748b54983b320c188835695e3314c57882e7183901860f3850500c22c32031c45908ba0f32030c06100c52c7e58f8b370421016602c8c6e98e706141888031005e31ca30fc6130c3d2f1e28085b695cf0c145e38ae69907320c41e406380c62d52641cc65049a23ca629c09718a53206017820a98ff017c58f4c538622053c04a8c53050d31f61438b9315e129a652d8a2b017a29a259ac1e703be016c59a4c65868e319263dc6610c3131e6122854383da2c2a0c9c54303252c2e1a08b0a98ef025c1054c7581fe0a7a632cc65126d31ce57882e7050d31c621d8922987b121c61e4c6f80ae2d52632c5ed18c931b624b85f6974b018c5d24c6b80da20ba634c2e7051d2c2e2b08b0a98cf16942a585e082bb225443381eb02ba2f4c40541f583ea3152328cc310a3f147c5f744518a8a2f920aecae3014e1944228815c81f32bb407c428d82fe) (ReplayFast.packedGroup 6 0x27ec1c589ec83b3047c4c741a188ce11b421584f305d20b9415781a103b227c44e789b3133e27ec14a8c148453087c43b41d9871e26d44e88a0113fe015459784cb0d7d06860d0838b071e278a0d0c9f1072a277a029c5c90b7100d626584cd13c200d45054051975a07640e889c503aa274c1a481d9038e26dc0ea89d313460a5417282ed03a200cc17482af16c208a44e28981043a0b7c1ab8872805307640e381d103aa014c4e280290c7a274c4db8051175a268a028c0510d020a542a789f30342327c502405380521a2431e81d503a2071c17282e90d462eb4157805309ea1b5458d897700a22edc2a7897b13ae274420783cb139d25de2e584670b9211b44cd8977134226ac1df899f084601542de854f0a0e269a4d0c9a1052e2df460b4b1b8daa13d45cc899b12ee2c6c4d58297165a305e0d1899f043e0f2c4d34b1b968e2c6c4cf4b9989ea2edc5a489db168e2c6c4e74053838e2eb40148689132e2d7c27989b300a60df25afc03316c92d5e286841f0b79272e348897a9373106c2da48c7939e01544d74881877a26e2351c2e505d226b44df86a30562272c14b88c68d4718f44df8b1d13321a2458d86dd138500a60e881c703b21adc01489c5135a13d428d8b57099e271c01a89c080531adc34181d5038e076425389d3136e00a44f98b5f03b2071c35b84a7136e1a0c01489f30d460764504802913e6071c4db85cb0b92087c50286af05262bda43ac5cd0b9605dc1ae84e9098d00a60ec81c7136e07540e885cd05da11bc177846705ca117c236817706be305c4f28875141215fc5a384e7031227f42018a0707c210a40148975168a08a44c0821d110121d60ec81c703a2075460b89e506b20d7c4db89d30b9a172c17282e902ee169427d8297056221d426384c909c6139c5018a070aee2e645028c9d193f08741e58980993b26dc14b84fb00ba068c32186170b56102c3604b99843e149c5cc4875936e0a5c17682e50a1221d260bc35f136e274c2e682ed08de172c177846705ca117c174817709d215fc2638a090562142414b88758456281410f887489e713cc27a89b286e700cc274837293ff00d44ff4bc393e627941c6895693c3133c26689ea8c7318e460b418183f6060219dc4ff0a160782166c4f50a35058e07f85f70576058a159cb8f13c22f0c19d83b3059a0aca1b6c02709a20db25cdc0231735326e023806e965713f45954687875200a4343853a95b32b542e88ad895230e345484c99948617445234c958292324e58084a4983b0c3c2ea4b6388ea12345b18bf0980f11ec3c14ac195820e641c98aa6862304f4030845f0621158e1278c1c8a570bf460341f58ac607d203fc52b00fd2f8e17d8be295e70c045794be780ca2f9a132c14104c93246194833110f1209e2fb882698fb0c94190831f10f13166180814c95e314342de4807891e12442468806958b0fe414543238646309a12ec0a704b915e624c842288c7118c2bc4a698a22131a518c43d121928565348c91142a030c5244a2f945e0e2c5184ac195560e345594a4195820e3456241f1898e07c45784311862209fc63e4a2d947231645204a29945a289c1c58a28992302fc0608a0e90ab08e442a4c8f8d8e1a9434a4b8197020f3263bc019001602722edc4890bb530f61898c3c8f3f10f43cf4c3f80da04c2569c363098612fc2db84208cbf197c29c4acb987e2b2c1c68ad298b30e2c51e4c3f87260e6456340d98626317462c80d8898311ec23b84750fa109de1888276896b12d426047d982ee30fa0acc1590d4d12ee25884ba87eb11e423d84770fb10026004800701750fbe1fa83ee98eb238c4298c0d0f9130fe0bc81dc82b718bc0ad427b84f630fa634c4dd09b607bc107820d006e31a2639c439087a23fa472c47908ee2392638c4391001317e21c88e8922311e423b8475122103660a9802108b603622bcc46b07990576145857902ba317a545ca8b1456047453f4c6b886610e44904c67886623b2111c32d026e088a631c4c3096e167a133c13f04ce059262dc4850892175a111cae30cc219a40ab82230539315e12b8bc881f304f407c46e9861a1ba20dbc1b718ad03e624480f897bb0ca45ee4c5389ce166a624c4c7001e0672155c4e70b41099e06a82f083ff099c0ff40a1868a04f42e4831b0141035615580d485730c7c15c458189362c42133c019002602ea06ac0d50b02099a082c25706520412614c485160921ee09a81370f610c5e07f887a81db121c18b809701d9183e0538c288193183c0644c37865e31223edc0df0fb52d2e24e8b4a81cb0d040724c23822215f25ccc1751732068a604c48716e9300e10c829c87b3127409e8c53029e0f6406c82e908e115fe286857e835706ac12480ea97bb18cc3328bb291b30ca419888d8979307ac17d86089767095c15d8c7486ff0aec13942b985720dfa225c2bb053d0b661938bc884df037c17e81350b2a09bc22582d895fb2bf42e2459585fa037c2ca85c48b07160c1ec82668dcf151407385d4821b0cac08685a702061b9a132c5cb04ca0bc25d3c0190016026a249c2bb04dd0436249810c96770f0c2ba47db81c61f6a573c33705960d5a551c0bd02592a2618f832511b127be57e814690a30ccc374c2c506ad140e28184c68c2b15e45fd85b685b3196c30a42478662125c12383350356))) (q (q (ReplayFast.packedGroup 6 0x140427f82b112be08ac114895a850b04e44a889490b9a172c2e484c7050a257c15789b900a10abe27e80550b9617242da86df0b6d0a164a4820785ca0ba42d2829705621d3209cc5cd0b960d7c28140f380a600d401483e301e625244a78bb512a204e402683bf128504ee1e5895a827300a45da895109ea172c2e481390d6e18f45978ba312be0a4c5ab4139899e13d428b40f3834e03ca002c139027624fc0ba8004834f0e4c253839300922d42079c3e3005214540f28053006a03cc4d884f5034e2db431e86b707fa15c44f341a793be1b744f640f3899e0e6407986850d72146c16684ef110213ca079c03500a60a14157839901e6081c0d389bb0056261a0d3c399099e172c2e48047034e0a4c0938373131e106c57840f3899e0e645b583dd006a014c14282af0b9a171c0bb803d01a2144c023812b034e0a4c07b80f3031a06142a4856b13ea053c14a89728ad7173423782ef08ce117c1af883f0afe1064500451381a200f42e6846f05de119c22f8177136626f41af857f031a03da157c399099e0b9417485a509e20ac428d86b90d6e1a1431e8b6d136626ec03286e5005626d44c384190d950a161cc84cf0b96171c273828509e2146c35c86b70d0a18f45b58b6d07ba0aba142c4e70732133c2e6846f0b960bbc233845f0b8e05dc289835f098e15fc276851b0d721a145b5820707ba0a142d045138732133c2e585c713660b3435c868516d60f742cc44a98b9a11bc177846708be27b44ef835f0afd0dce095812713210abe2d08285024e261a103c1271329069609589f082bb1afc5b64123824e263a029c05307c62732029c9af00a6273c09189d3099e00a44a6838d09fa011c5a941238052253402989cf071a26bc0bb81d309ba26fc0ae84ff024505762e685cb0eba131a091c3f713ad014e2e685cb02ee0d7c02989d309ba140a029c9af006a00a44a6805313b613ec17482e505620d7c28a839903ca048c28489d70d9a011c35b863d034a154410b89ca8247133c27d8029129a0d640ba85cd0b9605dc26384e309ce06344ea89d906e615dc35c86b30a4e15ac4eb40538b96172420f850d0b6900d601485cb05ca172417482af006a074c029894d135e274c4cd84f5040e276c254815d139a1b3411889cf0a1a048c2de841713a108c627a80470d6e18f434486d916590576014894d03a6274c25480470b9a11bc177846708be05dc1ae84e90afe273c5a88029129a074c4e984a90b96171c11889d902ba0614629423189ea2b820aecb2505be171c1748231024627441fc815c89530e641c989cd139e143443a42078052014c4a689af133600d40e989d305be0ba45a4863d0d6e081c254839b073227444e68bbf164a2b141ba44a9979a2764118811d13150dce2e585c707322f3462989d8840f00d40e9805313a626bc4cd8b490c7a1adc27a820707fa275214ac02309961b22029c03503a6014c1b98507006a014c28984f106e60a542538517073212a42d5829716da190c30b85df0b5116ae1f189b0852b1adc31e8b6d0529144e029803506e604842b589a6882304844d2437383a600a44ab8949128e2d2431e86b70c86185c14b84f50052145c25484cf099a16ac4a7895d08220dd41fc8954823f0ef44ad4053806a074c17482e5055e00a42e585c900a6047c64b895e823f0a541b9850d023d0dce023835f0b9a172c2e4817710ea131c26483730a0e19bc2de84170a2519be5c189aa8a27172c23385c908da16dc21245078242268a1b9c5cb0b920dcc50489e50b7a0e5c20b89fc86e7172c2e4839b073227b44f184170b79014e17482e5055e00a40298372881f0e4c1cc89de86e7172c2e483730b6e257a1b9c1210b9617242db89aa80a700a40298949052b04844cb40538052014c283895f023f04844d540538052286401a81d305d20b9415785c90a26014c14a8947134616e44cf8393096213b42e584670b8e11b4205842306b61a2c33786850d7a2b844d4859907f20f744ce84cf16d5014e27681d30052119c2368ba30c8a19bc029840b08460dcc014835b081e0e4c4d18bc3023e0dd4209c3fb1325103e0148957128e0e2c08f894f177e25121fec4cb0a2d0dce4cf812112a100d601481e50a4200d2114c2970451074614b85c70b92230c46d81a18bda237201ac17705d20b94157802903ca137401a85cd0b9621d4263835f05d20b9415781a1038e07440ecc95f13f60e344f641d18e9a0a5c14d899a838f25244d9838d13610686233846d06be10ac17482e5055e17243a3875b0ebe169c4ed89bd052a26aa028c05112aa27c41c689e280a301444a7839113bd01461c4839712a100d62e585c9178d00a62e582e50b920ba40e381d103aa00a40288bad055e068464b803505d20b9415784670b9211b421185b8806b2d1c1b9887506ea0fec01a89cf03b2267a01acb4706e60fec36d80350a0e0ff44df8989023e26621fec4f30d7e0ff44d789d7118e153a1fec3fd132e047c4c343fd80aa1a044cc854f134d0dce17482e5055e0dcc1c5899d1362273414a89c113620bb42e582e50b922bdc115822913d10dce279841283432eb4028802903aa071c233846d16be13cc21581a106e6103c1fe8413939e26cc4cf89df163a133c35f43fd871626744d889cd163a0a542098643023e10fc30b898d0b560ff42bb89ea881f) (ReplayFast.packedGroup 6 0x3444ec89d1015610a2068cb3906e50336052804f000a00040e289df139a1444090812b133a050c4f140a9877e25f2052c04f000a00040e2817709d201544e78023034901562e685cb06be29a2027c0050002070c0e480290b9a172c0bb895712a20d7c28884c709c6129c35b841d023e252c4ab895909de149c1df8221128500fe17682e50b7608ba002c029000a00040e2803f038625344a582df05ca0d5c1a488de804700040e281c305be0ba4011403f80020724014800512ae07140e182df05d20e2c1c7894f12aa008e0118374800b0ddc00081c50386072401482df05d2069c002839117860dd44fe802387f20fec145803e800b00040e481a700920ddc00280550d1e18140278023078225d202ac00510ea13b45b84005800207240d381c513a601241bb89e5004e013c300868900920df41bd84f9081628240028506809f00040e181c9138a07144e9828501860304093812112ea26044c989a302be2e4a01ac0270d7a180c03780c3018225c42dd897a800b172c2e4850f055a16f2000c029006a073c0008005135a25241f189b1073201544d980a50d721a1402740a5899e2d02027c005000200a44a483e313620e6401a81cf135a045c4dd808b07ba1af4301804e80ab0e6402a89b5022e26ec03e89bd179a1ae435e86850c06022c1ee804e80fb172c2e480a480ab0d7c1cc85cd08de0bbc233845f02ee01544de857f09ce26ec05586e480ab0e6426780270b96171c2788c0f042a1ae44c3868504fe022c21483dd055626ea027c0270056261c01e827f00f203dc0688997008a053c03780c312cd0016014800109ea001401a81cf129601f435b863d0daa250c06682930d121ae408b895d099a013c4aa805512a202a41ca80cf87c6253a054c95d052602a44af857706be255434281750b9a172c22f85c708da05dc0678875098e253c20184e306b20f844ac86b3124e14cc1b440cf92960bb417285090456256c10f88848153172c2e48c9680ab172402a838f081a2cac5bc895e809f00040148005006a13d40e7894b00fa1adc31e86d51286033434480a912be2d244a380cf12a201541c0804e819f10641e5894b05da0b942e4822b12b6087c44d85a7112103360d18b2d043e04ec4a840a981520a4c1548291128d02a62e585c918362bdc4a88baf12b5029628684170b6901f6000803507c6045c03e408b899e0e645b5400587c600d408b80050c7a1adc000807d89ea278428b4005808e000401a81d7039e00141cc83930116062c05289c113be153c03e40a58d62029436a8575077a02a2052c9c3077a15d2045c08b007e2702045c54f007e277c03ec3bd13d100fe592803f05da0b7c0e84005806a172c2e380f3008e00d40e7800107c6022c2a786d509ea2e8c14986d1042e029403e8005141a260c1e589f90d2208c44d4407d808e00d40e7800107c6022c35b854f0daa27a44be83cb15ca277a002c047006a073c00083e30116029435e860317361ae434286c50d76278436882190daa13d45d1832702ea0adc2df8359004e0dac5b5802b07ca0f7c2148c9b000a08ec11c807d0d6609642bb85870b1214e406683a10bea03f43038b3e819b074c1d882d50d2e0c1c316814880fb00d40e7800107c6022c05286bd0c06009c35c86850852011c4f08b6b07be0f94015836b06b22e6c36986d10432153c36a84f5174605d415b84ad073e03340e985310a66199c2c6825703ca2d24097861900fa033c2fa41e582fe00043688035039e0f8c0458219056e13d40238ba3064e1af430180271936095c137823917660a7c07d810305da11bc16f82e508be171c0bb886b0eea1f944078931030e0f6410841d38c4217e4609812e819b0e7c3388528814b2784166408b89ea011c36881751382133c08b89c90a36133c01383590d721af4342860306d62dac015806f07ba262401e827f01ee03342fa80a5011625e4599896a822f172c2e380f38502314a054c3c312fd013e1498116800302a401a81d70052255c4db81cf138a011c02789f3077a0efc502898109ee153c060864509c2180c000404f87ee013c0798a04815300d40eb802912ae26dc02381cf138a0f8c4f28bc3072e27f41de8a05043e153c320860b077e260406080a900f625d40e98b191345074e0018155023a2e4c4c941d187821ac410840f387862602029c6dd178500d610381d301e6014c01a85cd0b9617240bb81e510ea27941ac81d106be131c26484e309ce06245018a07055e107c2da42af936e05d417285c705d20ac450484fb052e2db42bb864711b6213c29a84ae83a3081c07981e510ea26dc01489f317860abc0e841e583a603cc10389b700a600d42e481d10a1a27cc0f285b905261abc1c8844313f90a164f9802900de2f0c1c8812706ea104c4fe41e5883604ac4fe41d181e6081c4db802903ca014c17282e90562282412881d0840f1484103422986ae0742103c17709ba04e40e98053006a00a42e685cb05ca0ba443a84c7040e26cc1148051050a0ac44fd82970e990a162e585c9137108a62e585c9045216d420d81a4845326cc17282e9056227ec14b8746840f081c1c6875c840f172c2e489b109fa081c4f685b50b6e102c20d829300a22cb45ac8c10840f081c4d841d381e6014c01a802902ee255c0e984dd045221d414242299292252c17682e505d2)) (q (ReplayFast.packedGroup 6 0x2c145f582dd0eae11c42f7849b0ef100ae02a85cf06be0d740288017001e00740258a39147a013c2b685730ad22f945218a2b148a149c0168a1d0792288c01586c30a76026c507402d89a200b40fd865f030101361af835d009a0e241c78a3a80ab1dc438f843d00a901763ba85f10bd61d5c645877880ab12dc261804f0ada15cc029859b19321dd2029c7750be217ac3ab8779058e0c24646404f86be0d74516404d946e0e5451f404b86be0d744ee8952808b087c021c69d0a9d010610e8a1e807f1db4605835f15a604443894035896e130c2cd875d06be0e5c56c877480670a94150402b8c7a2eba014cac11451008e42185eb1081001648685eb12150006000883100020b7c17282e9000a008c01484dd07c614740ec8bb1006a14140e3802b12b615b44ac803312ba045c2b982b104522532019c5df007d00ae01183e3006600a4002800109ba2ec428e81d9071a27a42ef802b13d615b401f89e68057008c1f180330052001400084dd176214740ec82df05ca045c2b98357005500fe2e385c90ba224f201ac02900022eea019c02307c60014014800109ba14740ec85cd0b96171c2e48177176227dc2ef80330a0a131c5a1856d0ef627e42e889f48067008c1f180050052000426e851d03b22ec44fb85df038e15cc4fb82ed05ca17241158b7b138500ae2e4838d13d227044e685df069220b2014c029004600141f18bc28053001401183e3004f103c4a8838b129d008e0008076800b00140148026800b00ac011800507c62792015c005073600ac1f1800113c600cc4f5803513622e3c34a8293077a102c20b89e913da13bc28b85770a9900d627a83bd13d2145c35b863d0aa202a2019c35f06ee17342e5817709ce045c02a84c7095227344d884ed02b900ae002835f06ee00042e6846f05de0b7c23382e508be0ba40bb84c9099601542bf85ab07c6278425489e7022e15c415889cd06ae270414b83491045009e067800582ee172c2e6835f004e131c28484ed00aa00141cc84cf005225244ad83bf12860894026802b12961afc36a402b8ae2256429386fa805300045814027800a0e541cc84e709c6133c1ac83bf004e0104032806700ba251c4a4895512b225744a184f5077a256c2938225005201f44af402982ea15dc14d84af0c8e06a2013c4b1077e139c27184cf06b20d9416f845f08da0e1c1de8027006600f401c819512aa25644ae894312b6251420481531282050c20b84ef0a4e0f9c1d4807b128e257c3e888ab0ec2012c2bb80dd095d009e25883bf09c60d941af800105da11bc16f846705ca05dc013895502860594014808702de05ac06c8197049e0842014c4b1077e050c172846702ca139c22f846d02d6053c2048444804f000403a40058002008c0028b0312ad008e0bb84dd027100161cb8365000227f401180270052268c03e8a09171e26dc14d82ed05ca0ef41df8a05046600144c0402980fa0b9417482b5077e0ef403e800113460ba408e899304fe0aca013c07d1412045c503857709aa0d641b2800100ca050c20c85650d8213b41df89b7140a26040ba8047044a009c14981a90c7e1904359860b0a4e280c0cc8975017a2eaa013c45f08da1b2c204843e804701a400082ed05ca0ba44e9804500a601940a1841914121b042888be7077e28144db823313020a5c002c225102d000617682e505d200a400081c90386071401380050a221a5443a802b006a255c1cb802313f900d634a851105da0b941748399072a008c4aa402b8d2a144417682e505d2253c4f2839b13c6008e5848143082e3062002c027000a00040e4802912a227cc1cd839913e2008c4ef4027800a00040e281c9009e033401a89cf13e6009c27184e7031e06344fa89f901e6129c35c8685011600ac1ee8b39131d009e05280cd00020724002803513e6133c0e189c3038a273c02780270156030c068818b01ee03f44fb8b9d0d7a180c03781210082010c4cf803f12fe057c59b40fd8b9a172c59389c3139e0b7c172835706921d3a07bc9f50b9a172c4b9868703fa0ea44fb8731164d034605580c3006a00144fa80cd000207244f984cf0386270c2e685cb02ee067462480390a1625cc34389f6818700040e18005006a07244f981c5139e033402782ed05be084425386b90d0a022c09083dd024e267c5ae898e815700040e48005006a27cc0e289cf009e03340e180290b9a171c05586b90d0a022c09083dd024e267c2a4898f185a061c59c40ab800a00d400081c9094e27ca052c035000a00040e189c3009e030c4b981c913e607144e780cd0052172c2e380a5015630b425386b90d0a022c09083dd133e16845ae89f907ce263a055c035000a013c00081c31386030c4b98039018225fc0e289cf167a053c09140a5806a001402780010386270c0618973007203044bf81890b7500d60bb800100aa06340c784e709c6144406680a5009e07140e181c908be11b401a89c5137e27244e380f30286100c055403582ee000402a818d031e062427384e30a220334052804f038a07240688035000207240e2804f02ee015427380a5019a14440c7818d01a2011628389d2806b00d407b8410806b266c0228035173a0ef44eb40f781e604844d440f3894e1ae4342808b00560a5409083dd130a2c3c4b240d188be11b40a18403015603444e940ab804e) (ReplayFast.packedGroup 6 0x6660cc8728831b06340488195069e05bc3948345033317bc39c40998316003400a804d03b601a411a809900920634065818d0c2218940e481990e861c945fc86fe83931d8c381872f08f631620ccc6110c4a071c37c81710e1203ce187819901e61bd437e80c78922031a0e3c2fd183d062e0068015009a076c03482351716026402486f70e361c5c23d82fd031502660be81771729013604c804d02e205bc0ca83450e361c642f7872283870a0c1644199827e171c0cc41a9857a1d2a0d3c2130ae2082a0c5c18b190a05320d2c2370695044e3788099834a0adc04c81a70352071c13e80db172e1cdc3a582f7047a211418f86750cee19e457186250c3a07240a781c30e96005400f81130e2203fc52a8aa302ad07260c681470e15071e0d481a7172e01340e3831502de070e0e180590bde1dda0e3c773034a0adc04c81a70352071c006801b0e6e1d2c42286770c4a30e4385809d1879071e25c84c502fa05dc2cc828f06261cdc0e386250cee21143a541c7838e30bc38541c78e0e30e43b441c38b920d1457a41a9809a1d520d3c099034a01341644099809a1d540d282c3009a1cdc11e8099034e1ddc19f81950307060c3b741a78bde1dba04cc745001a007c00d8099031a1c2c07880df149901262448048809b01340d382c70e39069e38e81a5834a1f62026c737009a0ce41998335066e0c743a287770e221d2c39f85c3026e095c5e48631186e1bc20d1c76f03461dca026c04d0b92069c0d1876e834f01342e38772834717ac3bb418f8e4617ac38d404d82f605f4026830f034501363788b9715ea0c3418482f3001a007c0bb801b013203c40d3818f0dee1c5c390871516ce120c06f862d0dc20d4402641a7834a05e40bb835103b90696006801500e5068e5cb82f083330cdc1878af4832f0eec5c041818b4e06020cac13d0b8e0c6c57a418f8e2a023437b418d8e16062e046873683071d542f887728303095c22541758a7a05d4588845908ca2c1416d852e82eb0b5c1718b0508ba14ba0b9c5af02550576048808f0f6d026e02c879c80230044003809a82b71204070802d06ce18a4313866d0d360eb422983ea828711f40ef413b8922097209cc08d051a2fe2095c49b0bc5049e248815b0949003e00781f08247003c62d4121801e3172083c00f020d047e0078c34823b003c57440ad801e02b203fc00f00fd045e0078bde81ef003c2ab40d9801e3012067c00f1801030e0078bfe814b003c5834075801e2cc2033c00f0891017600784c68043003c010404f8b96117c2e3846d0b3616742728404808701cc0188152807f2f2433b403582a61014203803b17b500b607081488057247c2f788e2801f003c06c8770804b0b0458b4017866a090c57c400f8ee2017400b824f001e00d42a28c1d014a0c2c0f782810c91005e08b80170e1900761288850802f00ac3b88117009e019c06780170de61294354862517ea1bb403a802d003a174c39940178ee2005c245848f0922123406180f7007e04fc0218024805700ac3ae4117806a013a07ec331184d03de00b875e81e70cd457f40cf8b8e17240678770819b0bb406640d9802e0362023c309008d037621c802c81b31d5c2f7877881a3123c03a40cf8ef217ac3ba40cd80020832021c36106ba0d8c1f883ef0085009e0138bc28187123c2488712817b000417682df0486083205dc47b00e902ae33686ac815310cc0378322804b111401240a5863201942a28c2918c501f621c84a51602052a00ec7410e4e3034380401786be005c1b0801d093e15741e68bd3023602ea03dc0e302c501d62528b010a5501be31784a480cf11ec23b870480970cb4307403597e62f942a2831b0912012c0a9816700ce06c401a848b00de2e34012406f8dde1cb43ac870f018e1cea033cbf3063612240258153096e130c5bf80250eb9019618c85450ba9015618c8bd0808b01145208a3480a71214028c54517d501365278a4d149609b40fd81828097003c00e84510139012618d8152808f0b0457d4045945e0e4c1cc8abc8087121420440358b8e04f42448aec805b038464a4025802e003c0398024805710f43b8402586ba0d7c015804d096e12fc292804b06ba0d7c015804d13ba014400b800f0ada15cc2b48067004a01bc1e4802d071a012454d8acd159e13f4022402d86be2a7456a8ad7008e087c27b8042804b0d741af802b009a15cc03385690ada012c0128055039a01941a4807500f60e3426b8ad515ae05cc0fd85270c7600b432a85cf047e00d4029805880f70d741af802b009a01540e6806500ea15cc0338349004a15b40258acd09a607ec0b9863b0caa01b411f4055805600941ae835f009a15cc03385690ada012c03d838d00922a6c5668055159d01ee1af835d158e2a7456a8ad7008e07ec31c854e80eb09a41ae835f005601342b980670ad215b4025834904da09ac03a838d006a2b5456b85cf0a4e00b203ac4b709860d745688a83159a167c200859b03f62fac58283190e5501be025802b06be0d745488a9280cf012c015835f06ba2aa41c68ab080cb012c015835f06ba2b0c1c68abe80ab134c0fd8bb90a9d012e025804f80ba1dc2025c02b06be0d74026856d00a2012a026cacb07220e6c1cb8ac880570d741af805100aa00ac026856d00970d841b18771086210dc3b58767090a)))) (q (q (q (ReplayFast.packedGroup 6 0x9fe18581c919160334108820f076e0b8c6048357088a07540dc8a1484fb129403786a715c617dc43b427b849e094a13ccb050baa12145fd42618b8e098212cc2a304b109862428b74833711dc23a890e82f711ec06e407596aa04240ca83a500e9017e21c88388013057c004830b0d2231fc02f817b163e2cdc0cd414f830e3202074c0e902a5042e1338261084103e6352816b0042053c08580f88463078419d8b0c84170754118820e80e301c4105426f8d4a05aa0e0c49d0382323c210426d90f206a443841bb903e17ac40e41b9887210f448185eb120104ee3638be917b206e40dd8ba480df1244037813a84d722242f5888684d320d42f5883284c7320c5c3426188da160c178425b87ae160c12ccc5100b9094e129854517ca05c2129cc3b0291091612b80df06fd01f623d807c847f10f4093423389360d0a118c02f03dd089618c845b07ae175c1128b04836723f43e781c7115105060a081b282fb1df43bf80df0f29021e21c87a480eb043c06c8075010d04865a5817d0a1a0482018c0310091025623185788043025401042258a8e167a110c439125102f60f68245041500ce01981b5022602f210fc7af042b17ac3d64207902217ac40741198442041c0fd8051090a08541878081040e1e9c3ef89150232080441d411982321294247893284030934163864883fb123c06e41198d5218940e388b68103020441d40d3806607c404ec0f7045502060408235020e07ec2448bf300a2087c09e830f0b8e21440fe81b1058e034c63b809d0451034e0fd8107061e07f40d882c7066a020411a885109122fcc028821f027a171c02480d305e202760f482211256080404e41158ada04a204ec805116e218c4698933026e17dc17d82570652170c1f440819076041c0fd8bf309122fac112830f03fa06c408c824b043e014463b8803022a053c09e85c710a208a4040809d005e110c125853d0ada07840d78199042a2a2a114c34d058e2d32112c83b020e01240fd8bf3061e07f40d8828304960cd4244805117d6087c09e85c710a2034c17881e9020e07ec187824b10a214c43d38c8b100a04dc45b893310c6234c48a825705f6170c1988091178107f6495810703f61224028821f03fa1e9a110cc8b03f5068e0488be281d303a40d180a4843f059c0fd421598d624aa0fdc17103f623ac0b789130f4e016445a8107014224bc192821518f2218411e8091057e30c433d86130bf6241210ac107014224bc19289130f4e016445a888f042a218404882bf186219dc10cc64b19122fba10ac451020d07ee0b881070f4e23b42f7821503f60862055c477086e0d9c25280ab075d0866244805503f9085608380a11265008604b80208427038c097420788f611dc3e94205814205ba0a6c2fd029908062458343100d07f64488863100a031c48a41fb823624ca0f8c5cb04c506fe5cb84d9061603cc0f683b3002e14fc0e68505037e01742e5803283c707ac11c820083bf2b74062415b811e10ec0ad41d18a5a286c062410783be24b40e881e311d617b45e9892e815f0cf45aa80af020e11bc176875283bf07c40e881e317a6077a0f8c1e303a207c2057c107015e0e943a941f191de17bc5e9893483cb17ac49941cf839e24d20f1c1d102dd077e2f585f111e1076e5b4852a83b303fc09341d183a2322c49941d38ac2005a0e8c92b039f17ac49841c9891201420e1c6310c6618243328c0283532f742fb41a380ea198a0ccc30f024105d62a98174831717a41e884a303161b5a0cac49d01b20592077c3d1090e165c2af80ef040a30f20c7c5b300cd06361e3842a8017012424482870015062e1e5842a8253078c1aa81e0815b040c05640cb8252032a0c1c67f0bfe0b441a5417d893a2f5a0bdc3091651052612d814902f317c42f7893c8293096c0a488f68133080c04c417780b21eaa0b0c1310c3e032a0a4c5eb11f1048e45c89230b1624da04dc09b114d003e00780df01c61f2a007c7bd01c22292006c00d001d04860068122823f003409040f1801a03c2083c00d020d0476006811e822f003408e4113801a045a07bc00d01ed036600680d8819f003406740c3801a030a052c00d0149019e006806680bb003402e4021801a008200fcb6f0bad00360a481610e3a044c1858b97003e00340d14161829209440b0800d031e1c820b0c14906a6007c234855d0bb105260c1800d801a1bc205bc1ad016e08b208cc28104f103e61308bec80170c6c2ed40078016001c08c401588ca0052016c47f005903ce1858c64804b0ccc012403f85c600fa066c2df019903c62e380f8815f0bac623400f823e003a056c2f50571018600080608133000413d404d86661ba201fc2ed0159007e0bd817d0b920ce4178401b89f61ad2006c00d063205ec0bb854504262f94057401588d60f14210400d801a006c04e85c7009a0054187834f15ea11842b88bea802b05bc01f8015009a05e40bb8171032a012419e801f03c6070c5f9403f82e201341298b210329007e2b78be4802b01340bc800d002a007c03481db0316026406d876501e6016439a874301e202440ca831d069e1d440b782bf067a05841a08a5714b225bc4b68c310e921cf414c803e81e708d423b818d0196184430986250cf605240cc817101e61be20ccc195063a0d3c0b7833d068a06643aa81a91861) (ReplayFast.packedGroup 6 0x21fa019c02716c900c608f8048805f067401e80390091009e0178030804312641308bce8037094c00d8243061607b401982330042214402386e7043d008600d823304a62e5c121830b066a0d5c0f6856118f2005c0b5802100c6312c25e80270595018608885b10315006e129801b00a600cc645821e803702541298033012e00cc00d8253049e01045cb809506160cdc0b38357180e087c2a28061041e02243c6848f0f4a03743c1401b812a094c019801b012f05ac0e4821e80370254129824f00660c2c24e8167043e1514032822504f2111400d8851022209bc5a184230796158a00dc03304a6093c0b38079010e05f404a821f00ca111453f8225093a055430a8a8708421094363869114fa006c53140959916094a030c0610502175203fc61b0c3a1a643558be1094901c62e683a2808309341858c6e806701c4129800104862e5c185833501e60254031823303da025c0b58027059600cc12981d30001009e0e480f3066a090c0f6830b032601041888c5501ee044c05e807f002e06fc059851116ee009c002409783e2097c165409584a60c2c00080f3066a01c40b581d3004330940f681c5035a02f4120802104ca044a038cc790001018e0f68c8303da098c038400f923e24f42a187e68013018c44d4001801e00240b58253000219cc0e4802280c717ac44c400f84a60c2c13d8851001205ac00086730392081c0068491001e07fc24c83bf04fa10b45eb81b8801f002412980010ce605ac0e4820709220034185827b10a2003c13a8095070a01cc07681b904f9003e12980010ce600240b581c9040e0c2c13d8851001e018c04ac491001a0254216827c80c7003407d806b00de3244093400f89320e141c183b5001e054401081410b96044c066400f830a121c07680e88013018c007815f04a60c2c13d8167093a00043398009077e109c04b85630045025e2b68c690a390026007815f093a018c129830b04f60cdc1ab8b97000219cc57383bf084e00242d9811d022615d426d80650045018e0078253061609ec19b835702ce000433988510402025c06881d500ae15141fa8b8500c6069a04bc25302ce0c2c100827b10a2003c0af833706ae0adc24e80010ce603e41fa806b012e07a416983bf084e308408a817f006e042a07cc67300a20194029845b088a185421240378bd60262007c2530d4a0c2c13d8167000219cc0078ae700ee210c2f580370ba6210201bc4c1088a31cc50a8089006d003e1298337093a0594352830b04f60d5c0b380010ce60804007820b164615140a783f500c701ac07c400f84a6000413d816706160cdc1ab849d02ca080407d82b700c6130409d848f18e61294355861d025e30fc007406384a6000413d816706160cdc1ab86a5040219cc02983f500d6025c0f480630aea075c106406387a20cdc24e816502121a945cb830b1866058420c8063079a11bc1d28229032a10240c38b73034d058619b849d02ca070450a8209022904ee0b38673121a1f9c48f815b125104561858115041904762d685b304b1042e45f85950fcd03e60f4809680bb148c02e40098666172c2d68009084d034602b830b163e059c1054097813217ac3f3889b026a025a04cc7e5117a034449e40978b8217ac45f88dd0fce14ac12b82ff064e18aa000c3c30001022e410852b0f6501d6442806f0ff50106066830b18820d5a01bc8430f6607f441c40298bd62472008c439121d00062b4804100ee0ef4020827b04a60c2c0008649172e01d400880f902760b2c64585550ab2159c045820d03de0b9c01b803b051e030c1348029042206ea045c34d013101d6020827b04a60c2c000864902d60d343528ae700ea06442b3820e808315a4020406b887a0012020c253061609ec4288001012e00442ac8b0d19162e9c04482010c9212645cb83bd076e159c5c280cd046205fc0c4820307c604741eb847108e605ac066830b10a20adc205833702ca0bc40858267045203ec12a842d088a01941ee8041005230fc108861d0d56129424787bb0b2a21c2020c26b02c2010403581310c3618940d98b670f9901ae03580c104b6022c26786830d0a1a2435c8b9f0a3229cc27d8a6484b729e45338a7104fe29da020c25b0182010212dca6d14de29ac266837882c3096c0b0806b0506022c26786830d0a1a2435c8b9f0a322ad427d8a9685072a645598ab9157609fe27d835b16b60db212dca27152a2abc5538aab155a01ac27d835b169e30aa108c21104b609fc10e8a170716284a13fca210716289212dc0c107320e345384211842201045084211818229b41c98a6a812f000413d82530ace0c2c108820f05c6061c03a816a800315a400082530392322c13d8167172e081c006825b012e0ef41db856700ee033460481b906e21114037826b00da28b2136c33303e1096e00082530392322c13d8b97076e159c03b80cd181206160dc8445142900062b4800080b7109c21080fb085a049a006c47908ee2472000c25304f6059c0e48c8b040e0c2c428855909322e5c2a5805b000206240c2800d077a0edc1eb8c0904da11142d2842080b7094c13d827f061621442ac8b9700b60b1c2b38097061621442ac81c90932033410683b705c630240a8859d06e211c4275825a84ff094c13d8b970ace09fa136c491122206e403784a50d4e09b437183310bc1)) (q (ReplayFast.packedGroup 6 0x1fc02f82c7005e01a4639849108ee129409386a901fe19ac34c88cf00c6227a034c24b00ce031c2ad852103c208b403480a303a1017e23b82cb0ba6017c0ec882480ff0cc4048816b17e616145f2853d0a8214c418781b1056e171c1258335092211dc02682c101a60b9c084882100be20e407184a500fe1a9c354813315c62f8c060852c82130cd423b8067018e16cc15a80fb047e20c207cc01b10da006c23b833101f2213c07f810b024d03e60b5824b0036013440a40f38002092c23b816b01e6042446e80ff065203e2084c4770bd60cc446d80ff01f301ac09340f3809a008a06ac86d0bd621aa065c16f000211dc3d7833101961e6407f879f024d032e123878a818f174c0cc81b5035e0b2a03bc1cb00ed030e40885ef0ff100562e28c0d1095000600a8c8b0001018e1d880e3190d0006000888b08ee000400a800900360c3c44d8793108e123c03187b902ce2fcc3f685850662030c43785d3111a10e409380ff10ee007440d40c3866204dc04885c305f6206c00e887718da03fc12b82bb0c6218d431b812705aa19643098271019609ca031c30f181a018c313888d0cb6174c242886f0bae206c2c2825110a203c443b4001800211dc00d885d002a030c0438167009708e423b84470ffe012c03688fa818711dc3d1408788ee11ec3eb403d81f2217c3da8025811e03840bd802d089e113431486270cda1a6c0124001802a322c0004025876200f41f640018002247c00a8001004a021c06a80910472031c061816717ca14c404b87fc81870054000802501aa1f9c043823903d6006c0a280c3013e14c45f58485181a08843148613012217ec222883504a2296a06ac0010f5d021e00d886c804b000448f80150002021c00d821f10da081c11c81eb004a059c3f340258602009429b893c810f000400d805b843e031c436401181fe0044093403d8a620422012cc0d01260a32000c05b0036000424780150f46217411c81eb004a00f43ff81670fae0c04061853117d6121403e890e807b232c09b8c370c6218940428bf5115e1f5c077890f087201ba012c85d047200943ff81670d4a1f5c0518692804b0ccc42e81eb04720c3c19785c3026e30dc05386310c6a18943298bf5044e1f5c0cf813d09122f945f9853d0a82021c01285b30079021e42e85c7115e00845e483a504aa2baa02dc5eb123a000600a800102ce0004197848f002a102c06a81c917ca14c402d808701e61fac63882390122025c03a40f3818e03e4037408797ca150429e8bf3091200540e4830d027a1e2404380f3007a049c07d80ff0f320ccc16085b3177903ce3d280210b3e1e5c1d280e303ee058c136879880b72f9429e85310392171c24c80ef001603cc0cc839d00b6044c3f587f103d608e404882fb0c9d044e063806f021710f442c405b87a21e243cb805b0b4a16cc0d4879881ab17ac07481150429021619785c318ad000608580010226123c00a816b0232021406a87b50fba08e421c84a50d5a184c2fd87cc81ab05ec42f8239181a18a430985fb11fd021618785c7066e04fc2e9848504c2021458285d700e20e74178853100ce0ec41c1866b0d521294216812101aa2e2208cc001022617ac2ee87e510d608e460686290c2617ec0024115901e031c43541138122023c3da410b865e123c2ee85c3002a087c00d878f0f06171c18781eb181a0c0409a86250bfa0b54354825502161e2409f833705e2021404384a4810b121413080710109042e0aa816a8213161460e40f98872217a005c5c701e60e94242813d00e20e0c1c28067001503de0ae878501261e4201ac46b006903ce09e8c0881e30bf412240cd86560332074c01b0231037624c8196806b117401a40d188662d8a066c1030301030e18081388153125405440bd863603c204ac5c7027e30241d2849902221a9405a8094810b02140fb40b38be2247201ec3150186175a00ac015017a17c444c80bd0bde005444d803d016502f643e8015807a005405e8149017a17c44078b13064217c448e88db08ee03fc093843d121502f62f780b31022124419085ef005611dc05e84850ba6015445f886d057e0bd411b834b0cfa1a3451884a4817b11dc2f782210199005600a88e5007a1fe40a4832d1626230c07f8127087a237a00ac03d017a0054015816d0912015442980c70f350336037879a802b238c05e832d08ee034409e848917e62f9426f80cd08ee2c4c19684911186228c07f81a90042049c2d2842d002a04aa066cb1301de317c06640d1962612440688c5f11861f242e985f703b6228a068c47716260cb4066c12701fe230a05ec03d0ff1002e052800a816715740ba849b025616040b982d701e205b201ec03d01132f4c0a4406388ee018a01ec5c7093a04fc129808902e20c6c5f28bf309be14f401e833d02221a9405880b5188602540f88ba0807b00f43cd40958912171c1e880a500e206340c7800a811302840b840638126037201ec01b00c6214c01e823910f900f600d806310a60224048803d012a05c45f2853111be025e21e80970bf502562ee8148807b006c03188530112025401e88f8812f11dc30886130cd61ab41d8844f094902560a4887d17a6031c3fc4089987600aa031c01b187631f40a485ef0056237444d886d012208ec15e8c3115e619dc10c87e6807b08140b8403990aa) (ReplayFast.packedGroup 6 0x322c000c003000a001c002800d0636000423980030056066c2eb80550ba621743d18593009600bc445801f106d003600680018002000c48f4001800a000c000800782ce00aa000c0010866000c03887fe800300140008080800b021c0078003000a00ac001891f0002000c00885d308821f5c219890f01c2008c2dc88cb0206169c5478a87000e179a011c309003a20da002c00f000600ac0018004802714c40f1400580220c3c48f8005115e188c33080cd106e007446540118052247a007c001122a000e00183470022004c102800e80330afc17a834a801f004c00780028027004400c8be50a62122402a8013000617bc1a380011266018c2198023091a17bc23b84a50d4e1aa4350864b0cd62fbc1d8889b073a114c250857d0ac202e407d802d0799008e048879a8033004400185ef08ee00043f38933091a10cc25280bb0d5222fc31285d305f224a2009c001000617bc23b893301522042008c01117a6000400185f10025005617b83210349004e23b89310152203a008c1790005003e5e981688007000c5e9816f1916000a004cc7b00fd000e00180010012003c008816717fa018c6338be50a622fcc244813d08ee004c3cd8091094a1aa4335884307620e74250857b019e005401c809711c1005612481af01d5004e03188ed18ce2f942988bf3091204f42e38477091e1e6c04884a50d4e1aa4330864b0cd60ec41ce84a108e215ec00a85d307b600640098c770061005604888a305f60334461805f03c621f2008c003001e004447c800100120c6c00a8080803f2f9429e8bf30636015c0d84015886611dc40887af020201bc093889b065206c446e82c5108500460008003001e11dc00880c318ce01c447640118002201c0048bf30b0a2f94298831b08ee020421980150ba6004425286a70d522b8c335869901fa007c400814300e900562198001100e11dc25286a715c6198407e87f1019a1fa400e87f4802310cc23b80710f11003e0008003001e24cc246843308ee0094436400f8002000c0048477091e008c219800f192631d2007c433091e0004004830f013e00542e98441007a003c01b82510f6610cc23b8010806f192402382c70b7229842d38824802b0004004830f0866123c00a8433091e11dc3e084a50d4e1aa43308625019a1f1400e808a802b11dc64980148047123c47688630fbe0c3c1808c0d0c4e01f432d8921107612142e9801d0bae22dc469858501e1003e0488456801303540a4800f08660024246816708ee008c012c0110fcd008e23b85eb0fca00466498c0c80130524007816b061a081c080843308ee004402d8009024e092c19488dd10a2008a008c101086611dc035400f83ca073a001c06901d2003c02a848500ca16142a28be500061f2447480e101a1000e007854517ca000402a848518d601942c284770006010441c878b004a1eca001c48d08ee129400887dd00061f02008c6a90d32189435385c5002222ca007c47700020524083821f02ce123421984a50d5218940078433029200dc020802280d301a42a28be502d501c6080806b8662049a034c001100e11dc0a48207049e01ac0e7843300e201ac1038069039d01ae1038149049e201c23b81e5086601ac038c33503da158411780a302b21292035c20703ca01a6080843308ee00241968126805b0ddc20a4011826a0f3c0a5802d01c2004202fc1ab1055006e0768487015e057c05a80b1022e02941ea401187d60b3c1d3400381c60342000c01100060004119802a802300041198003123e006c0008003091e17ac48e830f036200440b380710fae243c56d817a8023000400185eb123a0c3c0d8801b049605ac5f98be50a7a1504008819b00d2017a008c0030bd62474000816b17ca150429e87ff06622fcc18781b1003601ac465805f002101ae001800102d6092c034c04d106d017e07782cb005e015a002c7d70b8a22ba001c00100be000c00281710ac202e42be8233093a04fc0a485c717e62f94244853d108601a405e8067088a0372002c05f0002000c24785ef02e202e400d823302921e6c03188df17e62f9404885310a7a20ac055806900ce23a2001c05f000215f407d85610172006c119834102aa085c1258167161603ac04f82db06ae0adc03580f714620014038844514ba292425586cf0c1a000c03b8a14800b28c406a87e7043e00146068bc5187d01ae24780010ac2092c02f80eb0afa0d0458582db06ae0ffc2ba82b702ce03ec00d823308ee01ac0388c73007a129435486ab0c4a187460681310f0601b43e6406b8bd612ec03582a7058e026201ec477007a1e3a03fc2bb042501c6125813f090a01c406380ea80bf0004119816f0002017c00d801f840e2e5c0b587eb10222fcc2c28be50a7a150418781b1056e12242e3833508ee170c3f4801d058e1fd43f8802f0656095c17d805718e220042cf80e3003e07a422a405f8002046c02f816e80d309242ad83aa80c721b42f7885280bf0004248801b08ee03cc187816b03622f945f985410a7a017c0318069058e00bc02b8221094a1a9c57185f711b9015e125833500ce031c2ad852103c208b41158057168a07cc052804880d3124423b82cb0ba6088425286a715c6209a031c16b04960134421405f819600045cb80f301f202440b58bf30b0a2f9429e85410a620c3c0d8801b0662))) (q (q (ReplayFast.packedGroup 6 0xc0c3da402785ea00c200fc327003d003e17a800e804b00ac127830b0c91008e0368058802b16445c8401382360aec0204001805211142ce807902460004542400d85ee024400a867b0c9a004c5f240018002008c0594005807600140a1800d01d605c4050879a801b050c002800d004a01a4023816f0142011408d4025800a05c2006c143000a00ec0b88451001a006611e80ce801b00f45f98be501e6018c29e8027004a08d40068049005a095c15d80a1012e002408681150a96019c62782c9035e0062024c0dd047a03a2023c03d0081011600181fb007202b2013c11d047a0352012c06b00bd00660ee802700e5001601d8005023202645e9804701ae02ac043816702760bf406f8019028e188c33080cd0006040200cc08f028100160ae803b004a072403280510b0a11cc022800501fa012407b4005839200dc00c805108e601942c28049000a039a024cafd01e1011601281c900a211cc02980650b0a00ec01b80f90242049c0958117038e037c313869b17e2000c0a64025804a00ec0b14025828a05ac08d8037004a03a406881c70c461984645800300fa03340844025806e057c1808145004a027c09a830f068e095c15d80df010a051c31385fd0cb609cc2c28c1d0bae121403c8a4f12c60d54526823903f20b54195812f0dd61074255856714a500ee5d4814302ba00ec24b85dd02aa05ac08d807b008100ee645808280670ca409b866903d20c5a016c00303f500960128133012602ba012c091011a02ea010c52100b9002e2f6810a800700940ae80030042121c02a800d17ca059c04a82c9027e09841d2800b02c215c42b6802d021e036405280270092079c01d804500ad00b6012800317ca00dc2b6857102ba00842438055001a2fcc0b380950592002c1e88161093a15f42bc842b00c60dbc59a806e804b000c0b3808880432f4c0018025091200dc0b3816102ba127409f8445005201645f98be500da2fec2598541017a00845fb8b89022200cc1648a32804b000c0b38148800700dc0ae8003004a1a940518019005a018418280710136039c0368c1f011e077a038c80d0c52184c0388bd500ed01c60368139011e0312016c15d0082057403c8019004a0444001802d01be173c091859d14f604942228a84805b057403c8019004a05c400185cf01be048c2ce8a8100570b14025402582e205540b1813902be000c08d8037057605c419b8059011e2034314861300da031462286508007000c09c402381c20392001c00302bd001602980e502b6026a001c0190006008c0a18037013e0bf460f86270c3a18a430986230902023c09a8bd3004a17ec002807500ee01c408f81eb0059001617e8171049625a403b8005023d00965e980df006e0bf411a802b0afa02e40b8802501f60adc096806d018201dc08f8961000b0cac002402b846a00dc0b88337061e192415b809d01f600ac096409d806e2d5405180c5005701b4038823900e9008e01b8003003212040478c230d4a05c40518023061e007401580cb0472031a011c4810296008c0694003813a050c0b8824f061605742a280650c9209e4001409d806e00640a182fd183e189c32d80650b0a03c408d4019851202740614003849e31e419b813f0d4a044400e80b51676000c0de801880df01bc02b4165877e15e2002c1350576095c00285c482c703bc04ec1670161021606f89ef02c501ee025807b04ae03fc19482bb0bee18cc332829d033e18c4244830d00aa2c142eb854104a20ca409b82570226020c067858f0b860bec0428609015207a419a809c80f70f74014807a82c7095c06f849282c301a415f815f8082057601e8036800300043ed401180020042091c0010245026e000809a82b300040db4157800221ea0a8c00111b1053e0008a88829b0004468414b800222520a1c001126d05060008918827700043f141398002245a099c0010f4104be00085f2825700043e1412780022272090c0011191047e00088c4823b0004460411b8002235208cc00111ad045e00088cc822b000447341138002248a085c001124904260008860820700044954101800224b207ec0010f6103e600087f281ef00043f740f380021fda077c001101103ae000878681d3000442440e7800222b2072c0011161037600088a081af000445d40d580022132069c00110cd0346000885a819f000443240cb80022062063c0011025030e00087c6817700043ea40b380021efa058c0010fc102be0008780815700043d540a98002224a04cc0011015025e00088f48117000448d4087800224ea041c001127101fe000889680fb000443440778002242203ac001110501c6000885680df2a9454f838b154101ae0008c4c80d30004479406380020b8202fc0011051016e28f801480b300044834057800220ba025c0011079011e00081768083000445c403d8002016201cc001010500de00087a880630afc0c1402f8ac2028c5e5402d8b860b62015cadf0299000e1738002805331cc06b4025861e06c2011c2390d25007e09b80ff0386055c10e821b0cb90046008892a80330ad426d811c80130334081842f0011004621a8906801f0afc5778018801b0c6c2448657005d001e5b4825c800b0394311400384ee039a000c00d000200141028003000a001a006c00d17a60002006c00502d9001e05988e2800b) (ReplayFast.packedGroup 4 0xee2004c15d000a2ea4186800f008200342438561049602dc00485cf0ada002c19a8017045604a425d84b509c600fa005c011056e002c0a8819f023603fc12b829d0cce18dc2f2808280232ea418681b0801f2ea41868045036100365d4815d02aa012c00285cf061a092c2b08037004602dc22280290b3a048c5238ab717222e14039815314be168c22d80bf151a29d40b281588017322c5d4400180a6002c000815d02ce00dc58a809f000600dc02b8443004600445288015141d002e0008167004900060b880690002002c054801b019e052401b8161001a04e2005c1ab009500265c280428003002c2e7800902ba0002004c1670011002e0048143061e0074025400982ba01040348171022605bc004805901c60afc17a80370292122418d80550bae2f942c285310016009c34f800f064a0d2c0678139034619da007c03700fa022c23e809117e2016c0fd8c230151002e00c8036801301640028009034201640b78005001200b40a7800b04ae00dc2c585ed01c6003c63c8048805b06840a7803704ae00ec2f6810b0b16038c007400982de016408a8097023a00240164059991630ea02bc0b101be011a029c33f18c1001e0038bf480a301340b5403b847600ea024c097047a01f2022c15d059500ee2f6807e80630944025402b860a)) (q (ReplayFast.packedGroup 3 0x240b5400d8016322c00680ef000a00f4006804102d6046c12b800f01020bfc011801301fe004430c812d0262036c071842d0226121c07683d1080e2f6c202401181fe17040058031044602a419a8032801f00f40208013081600e40778105023500360058003800a059c02380b1101a020c08d86230cc203340018102801705bc00080050b9e0222004c14502c6012c0aa8ba9006201440ae8041006e008c0ae80090152001417f85c10026046c05380ff04ae002c11180c88017095c15d801e801305540b580091752012c125804c80132ea409e800d090e003c00880090496158407a81f5039a008411685cb07a6) (q (ReplayFast.packedGroup 2 0x126401e804105fe004c011830d027a095c07f80110c3204b409880db01c610b4089848707a210142038035009e0fca001c0050b82002c6458009007a00c405881570056120c0778041019e020c08d815117ea125c12b86230bfa001c16a8ae3015207a4017852c8003002c645800100050026005800d0002) (ReplayFast.packedGroup 1 0x6e012c000800b0062014400080ef023600142e780010016322c001800f020e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17329 : (runProg 6 (evenMask 217) (s17329,get4 s17329 0) p17329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  intro h12 h20 h60 h64 h76 h80 h103 h104 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s17329 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5295 u60 60) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1119,Z6648,Z1119,Z1119⟩,Z2181,Z3351⟩,⟨⟨(R u65 Z226 65),(R Z5544 u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1348,Z7245,Z1348,Z1348⟩,(R u45 Z2338 45),Z3620⟩,⟨⟨(R u12 Z519 12),(R Z5772 u100 100),(R u12 Z519 12),(R u12 Z519 12)⟩,(R u29 Z1508 29),(R u113 Z2603 113),Z4140⟩,⟨⟨(R Z906 u20 20),Z6148,(R Z906 u20 20),(R Z906 u20 20)⟩,(R Z1791 u39 39),(R u113 Z2934 113),(R (R Z4763 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5349 u20 20) u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1158,Z6809,Z1158,Z1158⟩,Z2236,Z3437⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z5603 u112 112),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1388,Z7634,Z1388,Z1388⟩,(R u109 (R u103 Z2423 103) 109),Z3716⟩,⟨⟨(R u12 Z573 12),(R (R Z5840 u60 60) u124 124),(R u12 Z573 12),(R u12 Z573 12)⟩,(R u29 Z1555 29),(R u120 Z2661 120),(R Z4306 u20 20)⟩,⟨⟨(R Z957 u20 20),Z6268,(R Z957 u20 20),(R Z957 u20 20)⟩,(R u45 Z1880 45),Z2997,(R (R (R Z4871 u72 72) u102 102) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5415 u20 20) u60 60) u124 124),Z88,Z88⟩,⟨Z1228,Z6863,Z1228,Z1228⟩,(R (R (R Z2291 u76 76) u112 112) u124 124),Z3501⟩,⟨⟨Z359,(R Z5658 u112 112),Z359,Z359⟩,⟨Z1440,Z7691,Z1440,Z1440⟩,(R u113 Z2515 113),Z3808⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5956,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u93 Z1593 93),(R u120 Z2771 120),(R Z4436 u102 102)⟩,⟨⟨Z988,Z6456,Z988,Z988⟩,(R u104 (R u103 Z2012 103) 104),(R u45 (R u29 Z3115 29) 45),(R (R Z5124 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5494 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1292 93),Z7020,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2317 109),Z3572⟩,⟨⟨(R u12 Z472 12),(R Z5716 u100 100),(R u12 Z472 12),(R u12 Z472 12)⟩,(R u93 Z1489 93),(R u113 Z2554 113),Z3879⟩,⟨⟨(R u80 Z756 80),Z6031,(R u80 Z756 80),(R u80 Z756 80)⟩,(R u113 (R u65 Z1704 65) 113),(R u120 (R u103 Z2823 103) 120),(R Z4593 u102 102)⟩,⟨⟨Z1038,Z6542,Z1038,Z1038⟩,Z2150,Z3237,(R (R (R Z5184 u60 60) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5304 u60 60) u112 112) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1140,Z6668,Z1140,Z1140⟩,Z2187,Z3368⟩,⟨⟨Z247,(R Z5550 u100 100),Z247,Z247⟩,⟨Z1355,Z7323,Z1355,Z1355⟩,(R u109 Z2365 109),Z3642⟩,⟨⟨Z551,(R (R Z5782 u100 100) u112 112),Z551,Z551⟩,(R u93 Z1527 93),(R u113 Z2613 113),(R Z4170 u112 112)⟩,⟨⟨Z922,Z6188,Z922,Z922⟩,Z1820,Z2956,(R (R (R Z4781 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5368 u20 20) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1195,Z6820,Z1195,Z1195⟩,Z2240,Z3455⟩,⟨⟨(R Z323 u39 39),(R Z5615 u100 100),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1396,Z7645,Z1396,Z1396⟩,(R u49 Z2492 49),Z3759⟩,⟨⟨(R u12 Z580 12),(R (R Z5851 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,(R u29 Z1565 29),Z2705,Z4326⟩,⟨⟨Z962,Z6284,Z962,Z962⟩,Z1943,(R Z3021 u60 60),(R (R (R (R Z4895 u60 60) u72 72) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5438 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u120 Z1234 120),Z6894,(R u120 Z1234 120),(R u120 Z1234 120)⟩,(R u45 Z2299 45),Z3527⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z5675 u102 102) u112 112),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R (R Z1462 u76 76) u124 124),Z7735,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,Z2522,Z3816⟩,⟨⟨(R Z693 u16 16),Z5980,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u64 Z1624 64),(R Z2785 u102 102),(R Z4494 u112 112)⟩,⟨⟨Z1019,Z6484,Z1019,Z1019⟩,(R u103 Z2021 103),(R u109 (R u93 Z3147 93) 109),(R (R Z5145 u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5502 u112 112),Z141,Z141⟩,⟨Z1307,Z7111,Z1307,Z1307⟩,(R u109 Z2321 109),Z3589⟩,⟨⟨Z492,(R (R Z5735 u60 60) u124 124),Z492,Z492⟩,(R u93 Z1495 93),(R u113 Z2558 113),Z3885⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z6055,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,Z1733,(R u120 (R u104 Z2872 104) 120),Z4666⟩,⟨⟨Z1042,Z6556,Z1042,Z1042⟩,Z2157,Z3263,(R (R (R Z5205 u20 20) u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5311 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1145,Z6738,Z1145,Z1145⟩,Z2199,Z3393⟩,⟨⟨Z263,(R (R Z5574 u60 60) u124 124),Z263,Z263⟩,⟨Z1359,Z7524,Z1359,Z1359⟩,(R u45 Z2386 45),Z3672⟩,⟨⟨Z557,(R Z5800 u102 102),Z557,Z557⟩,(R u93 Z1531 93),(R u113 Z2617 113),(R (R Z4242 u60 60) u124 124)⟩,⟨⟨Z926,Z6208,Z926,Z926⟩,Z1827,Z2979,(R Z4812 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z5379 u20 20) u60 60) u100 100) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1199,Z6830,Z1199,Z1199⟩,Z2247,Z3462⟩,⟨⟨(R u103 Z341 103),(R Z5633 u112 112),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1408,Z7653,Z1408,Z1408⟩,(R u113 Z2506 113),Z3763⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z5860 u60 60) u124 124),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,(R u29 Z1569 29),Z2734,(R Z4336 u102 102)⟩,⟨⟨Z970,Z6412,Z970,Z970⟩,(R Z1948 u40 40),Z3044,(R Z5068 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5459 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u120 Z1245 120),Z6910,(R u120 Z1245 120),(R u120 Z1245 120)⟩,(R u45 Z2304 45),Z3536⟩,⟨⟨(R u65 Z434 65),(R Z5693 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1473 29),Z7751,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2528 49),Z3830⟩,⟨⟨(R u80 Z712 80),Z5996,(R u80 Z712 80),(R u80 Z712 80)⟩,(R u80 Z1644 80),(R (R Z2812 u39 39) u56 56),(R Z4534 u112 112)⟩,⟨⟨Z1027,Z6508,Z1027,Z1027⟩,(R u109 Z2110 109),(R u64 Z3169 64),(R Z5158 u102 102)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z5520,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1329,Z7139,Z1329,Z1329⟩,(R u109 Z2328 109),Z3602⟩,⟨⟨(R Z506 u76 76),Z5742,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u93 Z1499 93),(R u49 Z2577 49),(R (R (R Z4038 u60 60) u72 72) u124 124)⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),Z6060,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112)⟩,(R (R Z1760 u100 100) u102 102),(R u120 (R u104 Z2882 104) 120),(R (R (R Z4700 u60 60) u112 112) u124 124)⟩,⟨⟨(R u93 Z1077 93),Z6576,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2166,(R u64 Z3280 64),(R (R Z5244 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5335 u20 20) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1149,Z6766,Z1149,Z1149⟩,Z2224,Z3432⟩,⟨⟨(R Z294 u72 72),(R (R Z5584 u60 60) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1374,Z7572,Z1374,Z1374⟩,(R u109 (R u103 Z2419 103) 109),Z3708⟩,⟨⟨(R Z562 u76 76),(R (R Z5809 u102 102) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,(R u93 Z1535 93),(R (R Z2651 u20 20) u56 56),(R Z4270 u20 20)⟩,⟨⟨Z932,Z6248,Z932,Z932⟩,Z1834,(R Z2993 u124 124),(R (R (R Z4846 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5400 u20 20) u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1204,Z6841,Z1204,Z1204⟩,(R u12 Z2255 12),Z3488⟩,⟨⟨(R u103 Z346 103),(R (R (R Z5644 u60 60) u112 112) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1414,Z7673,Z1414,Z1414⟩,(R u113 Z2510 113),Z3794⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z5867 u60 60) u112 112) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R u93 Z1583 93),(R Z2756 u56 56),Z4366⟩,⟨⟨Z983,Z6436,Z983,Z983⟩,(R u104 (R u103 Z2007 103) 104),(R Z3048 u124 124),(R (R Z5112 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5470 u60 60) u100 100) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1267 29),Z6960,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u109 Z2313 109),Z3564⟩,⟨⟨Z455,(R Z5701 u112 112),Z455,Z455⟩,⟨(R u93 Z1485 93),Z7779,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2549 113),Z3861⟩,⟨⟨(R Z746 u16 16),Z6012,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u49 (R u1 Z1669 1) 49),(R u120 (R u103 Z2819 103) 120),(R (R Z4556 u100 100) u102 102)⟩,⟨⟨Z1031,Z6524,Z1031,Z1031⟩,(R u109 Z2122 109),(R Z3208 u128 128),(R Z5163 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z5531,(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1343,Z7161,Z1343,Z1343⟩,(R u45 Z2332 45),Z3616⟩,⟨⟨(R Z511 u76 76),(R (R Z5751 u60 60) u124 124),(R Z511 u76 76),(R Z511 u76 76)⟩,(R u29 Z1503 29),(R u49 Z2589 49),Z4130⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6124,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z1786 u39 39),(R u113 Z2921 113),(R (R Z4728 u60 60) u124 124)⟩,⟨⟨Z1096,Z6592,Z1096,Z1096⟩,Z2176,Z3325,(R (R Z5265 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5298 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1127,Z6656,Z1127,Z1127⟩,Z2183,Z3357⟩,⟨⟨(R u65 Z232 65),(R (R Z5546 u100 100) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1349,Z7250,Z1349,Z1349⟩,(R u45 Z2339 45),Z3632⟩,⟨⟨(R u12 Z522 12),(R Z5773 u100 100),(R u12 Z522 12),(R u12 Z522 12)⟩,(R u29 Z1509 29),(R u113 Z2604 113),(R Z4154 u102 102)⟩,⟨⟨(R Z907 u20 20),Z6160,(R Z907 u20 20),(R Z907 u20 20)⟩,(R u103 Z1808 103),(R u113 Z2939 113),(R (R (R Z4765 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5352 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1160,Z6811,Z1160,Z1160⟩,Z2237,Z3451⟩,⟨⟨Z300,(R (R Z5605 u60 60) u124 124),Z300,Z300⟩,⟨Z1390,Z7636,Z1390,Z1390⟩,(R u109 Z2424 109),Z3733⟩,⟨⟨(R u12 Z574 12),(R (R (R Z5844 u60 60) u112 112) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,(R u29 Z1556 29),(R u120 Z2667 120),(R Z4310 u20 20)⟩,⟨⟨(R Z958 u20 20),Z6272,(R Z958 u20 20),(R Z958 u20 20)⟩,(R u109 (R u103 Z1911 103) 109),(R Z2998 u124 124),(R (R (R (R Z4873 u60 60) u72 72) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5416 u20 20) u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1229,Z6864,Z1229,Z1229⟩,(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),Z3503⟩,⟨⟨Z365,(R (R Z5660 u60 60) u124 124),Z365,Z365⟩,⟨Z1441,Z7698,Z1441,Z1441⟩,(R u113 Z2518 113),Z3810⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5960,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u93 Z1594 93),(R u120 Z2773 120),(R Z4450 u112 112)⟩,⟨⟨Z1016,Z6460,Z1016,Z1016⟩,(R u104 (R u103 Z2013 103) 104),(R u45 (R u29 Z3121 29) 45),(R Z5133 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5496 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1293 93),Z7046,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2318 109),Z3574⟩,⟨⟨(R u12 Z475 12),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u12 Z475 12),(R u12 Z475 12)⟩,(R u93 Z1490 93),(R u113 Z2555 113),Z3880⟩,⟨⟨(R u80 Z757 80),Z6035,(R u80 Z757 80),(R u80 Z757 80)⟩,(R u113 (R u65 Z1705 65) 113),(R u103 Z2829 103),(R (R Z4602 u102 102) u112 112)⟩,⟨⟨Z1039,Z6544,Z1039,Z1039⟩,Z2151,(R Z3258 u128 128),(R Z5185 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5305 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1142,Z6680,Z1142,Z1142⟩,Z2189,Z3385⟩,⟨⟨Z251,(R (R (R Z5556 u60 60) u102 102) u124 124),Z251,Z251⟩,⟨Z1356,Z7336,Z1356,Z1356⟩,Z2382,Z3644⟩,⟨⟨Z554,(R (R (R Z5786 u60 60) u100 100) u124 124),Z554,Z554⟩,(R u93 Z1528 93),(R u113 Z2614 113),(R (R Z4178 u60 60) u124 124)⟩,⟨⟨Z923,Z6192,Z923,Z923⟩,Z1821,Z2965,(R (R (R (R Z4796 u20 20) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5370 u20 20) u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1196,Z6822,Z1196,Z1196⟩,Z2241,Z3456⟩,⟨⟨(R Z324 u39 39),(R Z5618 u102 102),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1402,Z7646,Z1402,Z1402⟩,(R u49 Z2495 49),Z3760⟩,⟨⟨(R u12 Z585 12),(R (R (R Z5854 u60 60) u112 112) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,(R u29 Z1566 29),(R u113 Z2708 113),Z4328⟩,⟨⟨Z967,Z6288,Z967,Z967⟩,(R Z1945 u40 40),(R Z3023 u60 60),(R (R Z4896 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5440 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u120 Z1236 120),Z6903,(R u120 Z1236 120),(R u120 Z1236 120)⟩,(R u45 Z2300 45),Z3528⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R (R Z5677 u60 60) u102 102) u124 124),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R (R Z1463 u76 76) u124 124),Z7748,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,(R u49 Z2523 49),Z3818⟩,⟨⟨(R Z694 u16 16),Z5984,(R Z694 u16 16),(R Z694 u16 16)⟩,(R Z1627 u16 16),Z2787,(R (R Z4502 u60 60) u124 124)⟩,⟨⟨Z1023,Z6488,Z1023,Z1023⟩,(R u103 Z2022 103),(R u109 (R u93 Z3150 93) 109),(R Z5150 u100 100)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z5506 u60 60) u124 124),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1321,Z7128,Z1321,Z1321⟩,(R u109 Z2322 109),Z3591⟩,⟨⟨Z502,(R Z5738 u112 112),Z502,Z502⟩,(R u93 Z1496 93),Z2574,Z3887⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),Z6056,(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,Z1735,(R u120 (R u104 Z2876 104) 120),(R (R Z4684 u60 60) u124 124)⟩,⟨⟨(R u29 Z1044 29),Z6560,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2158,(R u64 Z3267 64),(R (R Z5219 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5322 u20 20) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1146,Z6739,Z1146,Z1146⟩,Z2209,Z3395⟩,⟨⟨Z267,(R (R (R Z5578 u60 60) u112 112) u124 124),Z267,Z267⟩,⟨Z1360,Z7532,Z1360,Z1360⟩,(R u45 Z2394 45),Z3675⟩,⟨⟨(R Z559 u76 76),(R (R Z5802 u102 102) u112 112),(R Z559 u76 76),(R Z559 u76 76)⟩,(R u93 Z1532 93),Z2626,Z4252⟩,⟨⟨Z927,Z6212,Z927,Z927⟩,Z1828,Z2989,(R (R (R Z4823 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5380 u20 20) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1200,Z6832,Z1200,Z1200⟩,(R u12 Z2249 12),Z3463⟩,⟨⟨Z343,(R (R Z5635 u60 60) u124 124),Z343,Z343⟩,⟨Z1409,Z7654,Z1409,Z1409⟩,(R u113 Z2507 113),Z3767⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z5861 u60 60) u124 124),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,(R u93 Z1580 93),Z2742,Z4344⟩,⟨⟨Z971,Z6416,Z971,Z971⟩,(R Z1950 u40 40),Z3045,(R (R (R Z5085 u20 20) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5461 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1248 u72 72),Z6913,(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R u45 Z2306 45),Z3540⟩,⟨⟨(R u65 Z440 65),(R (R Z5695 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1477 29),Z7776,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2529 49),Z3843⟩,⟨⟨Z722,Z6002,Z722,Z722⟩,(R u80 Z1646 80),(R u120 Z2815 120),(R Z4536 u112 112)⟩,⟨⟨Z1028,Z6512,Z1028,Z1028⟩,(R u109 Z2115 109),Z3183,(R Z5159 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z5521,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1330,Z7143,Z1330,Z1330⟩,Z2329,Z3613⟩,⟨⟨(R Z507 u76 76),(R (R (R Z5744 u60 60) u112 112) u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,Z1500,(R u49 Z2578 49),(R (R (R Z4040 u60 60) u72 72) u124 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6068,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R Z1761 u100 100) u102 102),(R u120 (R u104 Z2885 104) 120),(R (R Z4722 u60 60) u124 124)⟩,⟨⟨(R u93 Z1082 93),Z6580,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2170,(R u64 (R Z3288 u56 56) 64),(R Z5253 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5337 u20 20) u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1151,Z6770,Z1151,Z1151⟩,Z2225,Z3433⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z5585 u60 60) u124 124),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1380,Z7590,Z1380,Z1380⟩,(R u109 Z2420 109),Z3710⟩,⟨⟨(R Z563 u76 76),(R (R Z5810 u102 102) u112 112),(R Z563 u76 76),(R Z563 u76 76)⟩,(R u93 Z1536 93),(R (R Z2652 u20 20) u60 60),(R (R Z4294 u20 20) u112 112)⟩,⟨⟨Z933,Z6252,Z933,Z933⟩,Z1838,(R Z2994 u124 124),(R (R (R Z4856 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5405 u20 20) u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1209,Z6842,Z1209,Z1209⟩,(R u12 Z2257 12),Z3491⟩,⟨⟨(R Z347 u72 72),(R Z5645 u112 112),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u12 Z1416 12),Z7676,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u113 Z2511 113),Z3797⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5868 u112 112),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,(R u93 Z1590 93),(R Z2757 u56 56),(R Z4384 u100 100)⟩,⟨⟨Z984,Z6440,Z984,Z984⟩,(R u104 (R u103 Z2008 103) 104),(R Z3050 u124 124),Z5114⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5476 u102 102) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1281 93),Z6975,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2314 109),Z3566⟩,⟨⟨Z459,(R (R Z5705 u60 60) u124 124),Z459,Z459⟩,(R u93 Z1486 93),(R u113 Z2550 113),Z3866⟩,⟨⟨(R Z747 u16 16),Z6016,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u49 (R u1 Z1675 1) 49),(R u120 Z2820 120),(R Z4568 u100 100)⟩,⟨⟨Z1032,Z6528,Z1032,Z1032⟩,Z2133,Z3209,(R Z5173 u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5537 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1344,Z7185,Z1344,Z1344⟩,(R u45 Z2333 45),Z3617⟩,⟨⟨Z512,(R (R (R (R Z5758 u60 60) u100 100) u102 102) u124 124),Z512,Z512⟩,(R u29 Z1505 29),(R u49 Z2590 49),Z4132⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6128,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z1787 u39 39),(R u113 Z2927 113),Z4732⟩,⟨⟨Z1108,Z6596,Z1108,Z1108⟩,Z2177,Z3327,(R (R (R Z5274 u60 60) u100 100) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5300 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,Z6660,Z1128,Z1128⟩,Z2184,Z3359⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5548 u60 60) u100 100) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1353,Z7275,Z1353,Z1353⟩,(R u109 Z2361 109),Z3633⟩,⟨⟨Z531,(R (R Z5774 u100 100) u112 112),Z531,Z531⟩,(R u29 Z1510 29),(R u113 Z2605 113),(R Z4156 u102 102)⟩,⟨⟨Z920,Z6172,Z920,Z920⟩,(R u103 Z1809 103),Z2946,(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5360 u20 20) u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,Z6812,Z1167,Z1167⟩,Z2238,Z3452⟩,⟨⟨Z303,(R Z5610 u100 100),Z303,Z303⟩,⟨Z1391,Z7637,Z1391,Z1391⟩,(R (R Z2457 u16 16) u40 40),Z3756⟩,⟨⟨(R u12 Z575 12),(R Z5846 u112 112),(R u12 Z575 12),(R u12 Z575 12)⟩,(R u29 Z1557 29),(R (R Z2678 u100 100) u124 124),Z4318⟩,⟨⟨(R Z959 u20 20),Z6276,(R Z959 u20 20),(R Z959 u20 20)⟩,(R u109 (R u103 Z1912 103) 109),Z2999,(R (R (R Z4886 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5426 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u120 Z1231 120),Z6865,(R u120 Z1231 120),(R u120 Z1231 120)⟩,(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),Z3505⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z5667 u100 100) u112 112),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1444,Z7699,Z1444,Z1444⟩,(R u113 Z2519 113),Z3811⟩,⟨⟨Z671,Z5964,Z671,Z671⟩,(R u93 Z1595 93),(R u120 Z2775 120),(R (R Z4458 u60 60) u124 124)⟩,⟨⟨Z1017,Z6472,Z1017,Z1017⟩,(R u103 Z2015 103),(R u45 (R u29 Z3125 29) 45),(R (R Z5135 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5500 u60 60) u112 112) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1299 93),Z7098,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2319 109),Z3575⟩,⟨⟨Z476,(R Z5723 u102 102),Z476,Z476⟩,(R u93 Z1492 93),(R u113 Z2556 113),Z3881⟩,⟨⟨Z776,Z6040,Z776,Z776⟩,Z1712,(R u103 Z2833 103),(R (R (R Z4610 u60 60) u102 102) u124 124)⟩,⟨⟨Z1040,Z6548,Z1040,Z1040⟩,Z2153,(R Z3260 u128 128),(R (R Z5190 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5306 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1143,Z6692,Z1143,Z1143⟩,Z2197,Z3390⟩,⟨⟨Z261,(R (R Z5569 u60 60) u124 124),Z261,Z261⟩,⟨Z1357,Z7380,Z1357,Z1357⟩,(R u45 Z2383 45),Z3649⟩,⟨⟨Z555,(R (R (R Z5787 u60 60) u100 100) u124 124),Z555,Z555⟩,(R u93 Z1529 93),(R u113 Z2615 113),(R (R Z4180 u60 60) u124 124)⟩,⟨⟨Z924,Z6196,Z924,Z924⟩,Z1822,(R Z2968 u60 60),(R (R Z4798 u20 20) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5372 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1197,Z6823,Z1197,Z1197⟩,Z2242,Z3458⟩,⟨⟨(R Z325 u39 39),(R (R Z5620 u102 102) u112 112),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1406,Z7647,Z1406,Z1406⟩,(R u49 Z2499 49),Z3761⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z5855 u112 112),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,(R u29 Z1567 29),(R u113 Z2714 113),(R Z4332 u100 100)⟩,⟨⟨Z968,Z6404,Z968,Z968⟩,(R Z1946 u40 40),Z3041,(R (R (R Z4901 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5449 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1238,Z6905,Z1238,Z1238⟩,(R u45 Z2302 45),Z3531⟩,⟨⟨Z406,(R Z5688 u112 112),Z406,Z406⟩,⟨(R (R Z1465 u76 76) u124 124),Z7749,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,(R u49 Z2524 49),Z3823⟩,⟨⟨(R Z695 u16 16),Z5988,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u80 Z1638 80),(R (R Z2810 u39 39) u56 56),(R (R Z4504 u60 60) u124 124)⟩,⟨⟨Z1024,Z6496,Z1024,Z1024⟩,(R u103 Z2029 103),(R u109 (R u93 Z3151 93) 109),(R (R (R Z5154 u60 60) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5507 u60 60) u124 124),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1322,Z7131,Z1322,Z1322⟩,(R u109 Z2323 109),Z3593⟩,⟨⟨Z503,(R (R Z5740 u60 60) u124 124),Z503,Z503⟩,(R u93 Z1497 93),Z2575,(R Z3992 u72 72)⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),Z6057,(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,Z1736,(R u120 (R u104 Z2878 104) 120),Z4692⟩,⟨⟨(R u93 Z1070 93),Z6564,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2159,(R u64 Z3268 64),(R (R Z5232 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5324 u20 20) u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1147,Z6741,Z1147,Z1147⟩,Z2211,Z3401⟩,⟨⟨Z281,(R Z5579 u112 112),Z281,Z281⟩,⟨Z1368,Z7568,Z1368,Z1368⟩,(R u45 Z2395 45),Z3677⟩,⟨⟨(R Z560 u76 76),(R (R (R Z5804 u60 60) u102 102) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,(R u93 Z1533 93),Z2628,(R Z4254 u20 20)⟩,⟨⟨Z929,Z6228,Z929,Z929⟩,Z1832,Z2990,(R Z4831 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5381 u20 20) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1201,Z6833,Z1201,Z1201⟩,(R u12 Z2251 12),Z3464⟩,⟨⟨(R u103 Z344 103),(R Z5638 u112 112),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1412,Z7658,Z1412,Z1412⟩,(R u113 Z2508 113),Z3774⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5862,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u93 Z1581 93),Z2743,(R Z4350 u112 112)⟩,⟨⟨Z980,Z6424,Z980,Z980⟩,(R u104 (R u103 Z2004 103) 104),(R Z3046 u124 124),(R (R Z5099 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5463,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1254,Z6920,Z1254,Z1254⟩,(R u45 Z2308 45),Z3547⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5699 u60 60) u112 112) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1483 29),Z7777,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2530 49),Z3854⟩,⟨⟨Z724,Z6004,Z724,Z724⟩,(R u80 Z1649 80),(R u120 (R u103 Z2816 103) 120),(R (R Z4542 u60 60) u124 124)⟩,⟨⟨Z1029,Z6516,Z1029,Z1029⟩,(R u109 Z2116 109),(R Z3206 u128 128),(R (R Z5160 u102 102) u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5522 u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1335,Z7155,Z1335,Z1335⟩,(R u45 Z2330 45),Z3614⟩,⟨⟨(R Z508 u76 76),(R Z5746 u112 112),(R Z508 u76 76),(R Z508 u76 76)⟩,(R u29 Z1501 29),(R u49 Z2579 49),Z4122⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6080,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1762 u100 100),(R (R u120 Z2888 120) u128 128),(R (R Z4724 u60 60) u124 124)⟩,⟨⟨(R u93 Z1083 93),Z6584,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2174,Z3319,(R (R Z5255 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5338 u20 20),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1154,Z6799,Z1154,Z1154⟩,Z2230,Z3434⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z5593 u112 112),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1381,Z7598,Z1381,Z1381⟩,(R u109 Z2421 109),Z3713⟩,⟨⟨(R u12 Z567 12),(R (R (R Z5814 u60 60) u102 102) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,Z1553,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z4302 u20 20) u60 60) u124 124)⟩,⟨⟨Z934,Z6256,Z934,Z934⟩,Z1871,(R Z2995 u124 124),(R (R (R Z4863 u72 72) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5409 u20 20) u60 60) u112 112) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1215,Z6849,Z1215,Z1215⟩,(R u12 Z2260 12),Z3498⟩,⟨⟨Z354,(R (R Z5650 u60 60) u124 124),Z354,Z354⟩,⟨(R u12 Z1419 12),Z7688,(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u113 Z2512 113),Z3799⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5872 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u93 Z1591 93),(R u120 Z2762 120),(R Z4402 u112 112)⟩,⟨⟨Z985,Z6444,Z985,Z985⟩,(R u104 (R u103 Z2009 103) 104),Z3051,(R Z5117 u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1286 93),Z7018,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2315 109),Z3569⟩,⟨⟨Z465,(R (R Z5706 u60 60) u124 124),Z465,Z465⟩,(R u93 Z1487 93),(R u113 Z2552 113),Z3868⟩,⟨⟨(R Z748 u16 16),Z6020,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u113 (R u65 Z1695 65) 113),(R u120 (R u103 Z2821 103) 120),(R (R (R Z4580 u60 60) u100 100) u124 124)⟩,⟨⟨Z1036,Z6534,Z1036,Z1036⟩,Z2136,Z3211,(R (R Z5175 u60 60) u124 124)⟩⟩,⟨⟨⟨Z218,(R (R Z5539 u60 60) u124 124),Z218,Z218⟩,⟨Z1345,Z7220,Z1345,Z1345⟩,(R u45 Z2334 45),Z3618⟩,⟨⟨(R u12 Z515 12),(R (R Z5759 u100 100) u102 102),(R u12 Z515 12),(R u12 Z515 12)⟩,(R u29 Z1506 29),(R u49 Z2591 49),Z4134⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6132,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z1788 u39 39),(R u113 Z2928 113),(R Z4755 u72 72)⟩,⟨⟨Z1111,Z6632,Z1111,Z1111⟩,Z2178,Z3337,(R Z5276 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5302,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1134,Z6664,Z1134,Z1134⟩,Z2185,Z3361⟩,⟨⟨Z244,(R Z5549 u100 100),Z244,Z244⟩,⟨Z1354,Z7276,Z1354,Z1354⟩,(R u109 Z2362 109),Z3639⟩,⟨⟨Z550,(R (R (R (R Z5780 u60 60) u100 100) u112 112) u124 124),Z550,Z550⟩,Z1526,(R u113 Z2612 113),Z4162⟩,⟨⟨Z921,Z6184,Z921,Z921⟩,(R Z1815 u100 100),Z2952,(R (R Z4779 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5362 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1169,Z6819,Z1169,Z1169⟩,Z2239,Z3454⟩,⟨⟨Z308,(R (R Z5612 u100 100) u112 112),Z308,Z308⟩,⟨Z1394,Z7643,Z1394,Z1394⟩,(R u49 Z2490 49),Z3758⟩,⟨⟨(R u12 Z579 12),(R (R Z5850 u60 60) u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,(R u29 Z1564 29),(R u49 Z2682 49),Z4320⟩,⟨⟨(R Z960 u20 20),Z6280,(R Z960 u20 20),(R Z960 u20 20)⟩,Z1931,Z3018,(R (R (R Z4891 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5428 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1232,Z6866,Z1232,Z1232⟩,(R u45 Z2297 45),Z3506⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R (R Z5669 u60 60) u100 100) u124 124),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1450,Z7734,Z1450,Z1450⟩,(R u113 Z2521 113),Z3813⟩,⟨⟨(R Z692 u16 16),Z5968,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1606,Z2778,(R Z4476 u100 100)⟩,⟨⟨Z1018,Z6476,Z1018,Z1018⟩,(R u103 Z2016 103),(R u109 (R u93 Z3141 93) 109),(R Z5143 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5501 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1304,Z7101,Z1304,Z1304⟩,(R u109 Z2320 109),Z3578⟩,⟨⟨Z491,(R Z5733 u112 112),Z491,Z491⟩,(R u93 Z1493 93),(R u113 Z2557 113),Z3883⟩,⟨⟨(R u80 Z806 80),Z6052,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1723,(R u120 (R u104 Z2869 104) 120),(R (R Z4664 u60 60) u124 124)⟩,⟨⟨Z1041,Z6552,Z1041,Z1041⟩,Z2156,(R Z3261 u128 128),(R (R Z5191 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5310 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1144,Z6724,Z1144,Z1144⟩,Z2198,Z3392⟩,⟨⟨Z262,(R Z5572 u112 112),Z262,Z262⟩,⟨Z1358,Z7381,Z1358,Z1358⟩,(R u45 Z2385 45),Z3651⟩,⟨⟨Z556,(R (R (R Z5799 u60 60) u102 102) u124 124),Z556,Z556⟩,(R u93 Z1530 93),(R u113 Z2616 113),(R Z4216 u100 100)⟩,⟨⟨Z925,Z6200,Z925,Z925⟩,Z1826,Z2978,(R (R (R Z4810 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5377 u20 20) u100 100) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1198,Z6829,Z1198,Z1198⟩,(R u12 Z2246 12),Z3460⟩,⟨⟨Z340,(R (R (R Z5622 u60 60) u102 102) u124 124),Z340,Z340⟩,⟨Z1407,Z7650,Z1407,Z1407⟩,(R u49 Z2505 49),Z3762⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z5856 u112 112),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,(R u29 Z1568 29),Z2731,(R Z4334 u102 102)⟩,⟨⟨Z969,Z6408,Z969,Z969⟩,(R Z1947 u40 40),Z3042,(R (R (R Z4902 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5451 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u120 Z1242 120),Z6906,(R u120 Z1242 120),(R u120 Z1242 120)⟩,(R u45 Z2303 45),Z3533⟩,⟨⟨Z429,(R (R Z5690 u60 60) u124 124),Z429,Z429⟩,⟨(R u29 Z1472 29),Z7750,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u49 Z2525 49),Z3825⟩,⟨⟨(R u80 Z708 80),Z5992,(R u80 Z708 80),(R u80 Z708 80)⟩,(R u80 Z1640 80),(R (R Z2811 u39 39) u56 56),(R Z4516 u100 100)⟩,⟨⟨Z1026,Z6500,Z1026,Z1026⟩,(R u45 Z2084 45),Z3158,(R Z5155 u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5518 u60 60) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1328,Z7134,Z1328,Z1328⟩,(R u109 Z2325 109),Z3595⟩,⟨⟨Z504,Z5741,Z504,Z504⟩,(R u93 Z1498 93),(R u49 Z2576 49),(R (R Z4012 u72 72) u100 100)⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),Z6059,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112)⟩,(R (R Z1759 u100 100) u102 102),(R u120 Z2879 120),(R (R (R Z4698 u60 60) u112 112) u124 124)⟩,⟨⟨(R u93 Z1076 93),Z6574,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2165,(R u64 Z3274 64),(R Z5242 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5328 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1148,Z6742,Z1148,Z1148⟩,Z2223,Z3403⟩,⟨⟨Z290,(R Z5580 u112 112),Z290,Z290⟩,⟨Z1369,Z7569,Z1369,Z1369⟩,(R u45 Z2398 45),Z3679⟩,⟨⟨(R Z561 u76 76),(R (R (R (R Z5808 u60 60) u102 102) u112 112) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,(R u93 Z1534 93),(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z4262 u20 20)⟩,⟨⟨Z930,Z6244,Z930,Z930⟩,Z1833,Z2991,(R (R (R Z4835 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5387 u20 20) u60 60) u102 102) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1203,Z6839,Z1203,Z1203⟩,Z2253,Z3465⟩,⟨⟨(R u103 Z345 103),(R (R Z5640 u60 60) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1413,Z7670,Z1413,Z1413⟩,(R u113 Z2509 113),Z3793⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5866 u60 60) u112 112) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u93 Z1582 93),Z2754,(R (R Z4358 u60 60) u124 124)⟩,⟨⟨Z981,Z6428,Z981,Z981⟩,(R u104 (R u103 Z2006 103) 104),(R Z3047 u124 124),Z5101⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5468 u100 100) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1255 29),Z6921,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2312 45),Z3563⟩,⟨⟨(R u65 Z447 65),(R Z5700 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1484 93),Z7778,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2532 49),Z3855⟩,⟨⟨(R Z745 u16 16),Z6008,(R Z745 u16 16),(R Z745 u16 16)⟩,(R Z1654 u128 128),(R u120 Z2817 120),(R (R Z4544 u60 60) u124 124)⟩,⟨⟨Z1030,Z6520,Z1030,Z1030⟩,(R u109 Z2121 109),(R Z3207 u128 128),(R (R (R Z5162 u60 60) u102 102) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R (R Z5529 u60 60) u124 124),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1342,Z7158,Z1342,Z1342⟩,(R u45 Z2331 45),Z3615⟩,⟨⟨(R Z509 u76 76),(R (R Z5750 u60 60) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,(R u29 Z1502 29),(R u49 Z2588 49),(R Z4126 u20 20)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6108,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1765,(R u49 Z2895 49),(R (R Z4726 u60 60) u124 124)⟩,⟨⟨Z1091,Z6588,Z1091,Z1091⟩,Z2175,Z3320,(R Z5263 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5339 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1155,Z6808,Z1155,Z1155⟩,Z2235,Z3436⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z5595 u60 60) u124 124),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1383,Z7633,Z1383,Z1383⟩,(R u109 (R u103 Z2422 103) 109),Z3715⟩,⟨⟨(R u12 Z568 12),(R (R (R Z5815 u60 60) u102 102) u124 124),(R u12 Z568 12),(R u12 Z568 12)⟩,(R u29 Z1554 29),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z4304 u20 20) u60 60) u124 124)⟩,⟨⟨Z936,Z6260,Z936,Z936⟩,(R u45 Z1879 45),(R Z2996 u124 124),(R (R (R (R Z4865 u60 60) u72 72) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5411 u20 20) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1227 u20 20) u56 56),Z6850,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,(R (R (R Z2290 u76 76) u100 100) u112 112),Z3500⟩,⟨⟨Z356,(R (R Z5651 u60 60) u124 124),Z356,Z356⟩,⟨(R u12 Z1425 12),Z7690,(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u113 Z2513 113),Z3800⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5902,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u93 Z1592 93),(R u120 Z2764 120),(R (R Z4410 u60 60) u124 124)⟩,⟨⟨Z986,Z6452,Z986,Z986⟩,(R u104 (R u103 Z2010 103) 104),Z3105,(R Z5122 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5491 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1287 93),Z7019,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2316 109),Z3570⟩,⟨⟨(R u12 Z471 12),(R (R (R Z5714 u60 60) u100 100) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,(R u93 Z1488 93),(R u113 Z2553 113),Z3875⟩,⟨⟨(R u80 Z755 80),Z6024,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u113 (R u65 Z1701 65) 113),(R u120 Z2822 120),(R Z4588 u100 100)⟩,⟨⟨Z1037,Z6536,Z1037,Z1037⟩,Z2144,(R u64 Z3216 64),(R (R Z5180 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5541,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1347,Z7231,Z1347,Z1347⟩,(R u45 Z2336 45),Z3619⟩,⟨⟨(R u12 Z518 12),(R (R (R Z5771 u60 60) u100 100) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,(R u29 Z1507 29),(R u113 Z2602 113),Z4138⟩,⟨⟨Z883,Z6136,Z883,Z883⟩,Z1789,(R u113 Z2933 113),(R Z4761 u72 72)⟩,⟨⟨Z1116,Z6636,Z1116,Z1116⟩,Z2179,Z3339,(R (R (R Z5282 u60 60) u102 102) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17329 ok17329)
