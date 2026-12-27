import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s9536 : Store4 := (node (node (node (node (node (lf 1106053) (lf 1990891) (lf 1106053) (lf 1106053)) (node (lf 1220745) (lf 66528440164409) (lf 1220745) (lf 1220745)) (node (lf 846771849111306380) (lf 1008906382558543900) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1614019) (lf 891803996086911014) (lf 1614019) (lf 1614019))) (node (node (lf 13221601413) (lf 6912794663) (lf 13221601413) (lf 13221601413)) (node (lf 8191210140077751713934) (lf 9445872513899808129212) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 134702322573461) (lf 138553498910844) (lf 134702322573461) (lf 134702322573461)) (node (lf 15772262603) (lf 738671712278970388) (lf 15772262603) (lf 15772262603))) (node (node (lf 11342520453) (lf 9224444023324234301610) (lf 11342520453) (lf 11342520453)) (node (lf 95119098552453) (lf 3309861) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115288703145) (lf 1117015867118256212) (lf 106115288703145) (lf 106115288703145)) (lf 999917328870719638)) (node (node (lf 12013723795) (lf 136905641320629) (lf 12013723795) (lf 12013723795)) (node (lf 128105521160359) (lf 3309943) (lf 128105521160359) (lf 128105521160359)) (node (lf 4094074909) (lf 108862054170694) (lf 4094074909) (lf 4094074909)) (lf 15101305037))) (node (node (node (lf 1335431) (lf 8929278100447367282850) (lf 1335431) (lf 1335431)) (node (lf 237595) (lf 1121531563521933496) (lf 237595) (lf 237595)) (node (lf 1062952877763625100) (lf 1144037461124431900) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 11953940565910645915652) (lf 1107986673805738040) (lf 11953940565910645915652) (lf 11953940565910645915652))) (node (node (lf 2617434119) (lf 16577847527) (lf 2617434119) (lf 2617434119)) (node (lf 1843357) (lf 141304359002337) (lf 1843357) (lf 1843357)) (node (lf 9002857885867424645268) (lf 1135030263614505014) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1062970472097464516) (lf 882795696448110628) (lf 1062970472097464516) (lf 1062970472097464516))) (node (node (lf 112711552835723) (lf 130307497500845) (lf 112711552835723) (lf 112711552835723)) (node (lf 1324114368157466630) (lf 3350935) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 16711622825) (lf 10403020936) (lf 16711622825) (lf 16711622825)) (lf 9076798001593970114710)) (node (node (lf 14295408787) (lf 9298276040563618382004) (lf 14295408787) (lf 14295408787)) (node (lf 128105521160329) (lf 3506559) (lf 128105521160329) (lf 128105521160329)) (node (lf 12685058221) (lf 107762542559300) (lf 12685058221) (lf 12685058221)) (lf 15101321375))) (node (node (node (lf 1597587) (lf 15906709733) (lf 1597587) (lf 1597587)) (node (lf 1269907) (lf 1040507) (lf 1269907) (lf 1269907)) (node (lf 1071961176664260750) (lf 1135030262003892254) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 963880284776317062) (lf 17181016200) (lf 963880284776317062) (lf 963880284776317062))) (node (node (lf 10134560903) (lf 136904835915945) (lf 10134560903) (lf 10134560903)) (node (lf 319523) (lf 9482770506747171569856) (lf 319523) (lf 319523)) (node (lf 65424767508503) (lf 16913006716) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309182611) (lf 130852890722340) (lf 16309182611) (lf 16309182611))) (node (node (lf 918828892453707914) (lf 140203773452463) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 127005338443943) (lf 3260743) (lf 127005338443943) (lf 127005338443943)) (node (lf 2056381) (lf 108862054137926) (lf 2056381) (lf 2056381)) (lf 1827027)) (node (node (lf 10671546515) (lf 113038991888536552793096246) (lf 10671546515) (lf 10671546515)) (node (lf 1044936279962468488) (lf 13423370432) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12953575599) (lf 828747553654112278) (lf 12953575599) (lf 12953575599)) (lf 942181))) (node (node (node (lf 9463472261) (lf 15906676933) (lf 9463472261) (lf 9463472261)) (node (lf 10537312397) (lf 2056427) (lf 10537312397) (lf 10537312397)) (node (lf 12282388627) (lf 138553498861692) (lf 12282388627) (lf 12282388627)) (node (lf 110514274869385) (lf 17180983384) (lf 110514274869385) (lf 110514274869385))) (node (node (lf 11208351879) (lf 1117020816129425608) (lf 11208351879) (lf 11208351879)) (node (lf 1466531) (lf 3162391) (lf 1466531) (lf 1466531)) (node (lf 9076626847213796245654) (lf 1835212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 65426915254343)) (node (node (lf 86871016292486) (lf 16577880243) (lf 86871016292486) (lf 86871016292486)) (node (lf 101716168335525) (lf 3293529) (lf 101716168335525) (lf 101716168335525)) (node (lf 1466539) (lf 85222084411412) (lf 1466539) (lf 1466539)) (lf 9224371956932425629850)) (node (node (lf 118209782210711) (lf 9372063017957968363702) (lf 118209782210711) (lf 118209782210711)) (node (lf 15772016811) (lf 138553498820732) (lf 15772016811) (lf 15772016811)) (node (lf 17114325167) (lf 140754333909014) (lf 17114325167) (lf 17114325167)) (lf 1925351)))) (node (node (node (node (lf 1138821) (lf 1925315) (lf 1138821) (lf 1138821)) (node (lf 1515669) (lf 141303956300009) (lf 1515669) (lf 1515669)) (node (lf 1062952877763674276) (lf 12886179868) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1630403) (lf 91269867700262) (lf 1630403) (lf 1630403))) (node (node (lf 13221798021) (lf 16040927463) (lf 13221798021) (lf 13221798021)) (node (lf 1581215) (lf 9335178535360133824700) (lf 1581215) (lf 1581215)) (node (lf 6936804533563976614036) (lf 15033860148) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 130305886871749) (lf 738672811790598166) (lf 130305886871749) (lf 130305886871749))) (node (node (lf 13490266249) (lf 139104127639725) (lf 13490266249) (lf 13490266249)) (node (lf 125905692598437) (lf 3260711) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953526453) (lf 1117015867252473942) (lf 12953526453) (lf 12953526453)) (lf 1108007568553951382)) (node (node (lf 14161436819) (lf 139104664576181) (lf 14161436819) (lf 14161436819)) (node (lf 128104447402121) (lf 3187075) (lf 128104447402121) (lf 128104447402121)) (node (lf 8389107765) (lf 10403020888) (lf 8389107765) (lf 8389107765)) (lf 16980353229))) (node (node (node (lf 1597575) (lf 7852564549) (lf 1597575) (lf 1597575)) (node (lf 253979) (lf 1153058410315186360) (lf 253979) (lf 253979)) (node (lf 131403384938639) (lf 123156577894430) (lf 131403384938639) (lf 131403384938639)) (node (lf 8412634141899923931268) (lf 127556503429188) (lf 8412634141899923931268) (lf 8412634141899923931268))) (node (node (lf 4764917767) (lf 16040911047) (lf 4764917767) (lf 4764917767)) (node (lf 1843393) (lf 141304359002305) (lf 1843393) (lf 1843393)) (node (lf 1499191) (lf 1671360) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 891802895702868004) (lf 14430150867) (lf 14430150867))) (node (node (lf 112711552835717) (lf 139104127393965) (lf 112711552835717) (lf 112711552835717)) (node (lf 10847144912192639614982) (lf 3178821) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1548467) (lf 10403037320) (lf 1548467) (lf 1548467)) (lf 1549304248486510676)) (node (node (lf 14295408773) (lf 9298276040562678857908) (lf 14295408773) (lf 14295408773)) (node (lf 828755251310133384) (lf 123158389817372) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16980091053) (lf 15838961806) (lf 16980091053) (lf 16980091053)) (lf 14967038111))) (node (node (node (lf 7158066364012550996100) (lf 16443580645) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1269899) (lf 2072827) (lf 1269899) (lf 1269899)) (node (lf 12282405043) (lf 15033958568) (lf 12282405043) (lf 12282405043)) (node (lf 1035937878814244998) (lf 140748495323172) (lf 1035937878814244998) (lf 1035937878814244998))) (node (node (lf 11208302727) (lf 136904835899561) (lf 11208302727) (lf 11208302727)) (node (lf 1351843) (lf 1157564759124213952) (lf 1351843) (lf 1351843)) (node (lf 65424633159703) (lf 17047224446) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610181) (lf 140753998299254) (lf 64327403610181) (lf 64327403610181))) (node (node (lf 918828892453707908) (lf 139654017663206) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 127005875314855) (lf 3293511) (lf 127005875314855) (lf 127005875314855)) (node (lf 1564851) (lf 10402988120) (lf 1564851) (lf 1564851)) (lf 1826971)) (node (node (lf 14429708439) (lf 136905775538359) (lf 14429708439) (lf 14429708439)) (node (lf 1044936279962452104) (lf 15033958563) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 17114341567) (lf 891797948437413910) (lf 17114341567) (lf 17114341567)) (lf 1892581))) (node (node (node (lf 10000343173) (lf 16443547813) (lf 10000343173) (lf 10000343173)) (node (lf 1288081174635470874) (lf 14020088513050675216444) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 16308920467) (lf 1835180) (lf 16308920467) (lf 16308920467)) (node (lf 128106595147913) (lf 140753864032372) (lf 128106595147913) (lf 128106595147913))) (node (node (lf 13355835527) (lf 1049465172316979368) (lf 13355835527) (lf 13355835527)) (node (lf 1315106069256880132) (lf 3277079) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 9076653869361651826838) (lf 16644833400) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 48934106488855)) (node (node (lf 1204243) (lf 9224480056519836713138) (lf 1204243) (lf 1204243)) (node (lf 92919941079177) (lf 3318163) (lf 92919941079177) (lf 92919941079177)) (node (lf 1466523) (lf 85222218629142) (lf 1466523) (lf 1466523)) (lf 8389369941)) (node (node (lf 7896026205551422750854) (lf 9372063017957968232630) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103915460010125) (lf 138553499082876) (lf 103915460010125) (lf 103915460010125)) (node (lf 1153027620231151800) (lf 127554355945508) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1990887)))) (node (node (node (node (lf 1204357) (lf 1925283) (lf 1204357) (lf 1204357)) (node (lf 1515657) (lf 141303956283625) (lf 1515657) (lf 1515657)) (node (lf 1062944631225090188) (lf 15033663516) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728707) (lf 1107976778201088038) (lf 1728707) (lf 1728707))) (node (node (lf 7231862348606289805445) (lf 15638257863) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1843359) (lf 14093884496544902398014) (lf 1843359) (lf 1843359)) (node (lf 9002857885867424759972) (lf 1117015864970772532) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 130306960629957) (lf 747687707626749988) (lf 130306960629957) (lf 130306960629957))) (node (node (lf 900812293645844612) (lf 130307900154029) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 125906229502117) (lf 3309863) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953526441) (lf 1135043460572610680) (lf 12953526441) (lf 12953526441)) (lf 1108003719927611542)) (node (node (lf 7748434236364146507923) (lf 136905641205941) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716168319113) (lf 3219847) (lf 101716168319113) (lf 101716168319113)) (node (lf 8389107741) (lf 15838961804) (lf 8389107741) (lf 8389107741)) (lf 8523603999))) (node (node (node (lf 1204363) (lf 7852564517) (lf 1204363) (lf 1204363)) (node (lf 1286299) (lf 1153058410180968632) (lf 1286299) (lf 1286299)) (node (lf 855780147877691534) (lf 12886196254) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12027736550504384708614) (lf 140754334302278) (lf 12027736550504384708614) (lf 12027736550504384708614))) (node (node (lf 4765048839) (lf 16040911015) (lf 4765048839) (lf 4765048839)) (node (lf 123158188507292) (lf 141304358969537) (lf 123158188507292) (lf 123158188507292)) (node (lf 31339772698647) (lf 15034056896) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 90169483657252) (lf 16309215443) (lf 16309215443))) (node (node (lf 774704907278172292) (lf 1135037413930598604) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 100617059377319) (lf 3195205) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548459) (lf 85222218596374) (lf 1548459) (lf 1548459)) (lf 1810643)) (node (node (lf 7822230220957683957892) (lf 69827109511223) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1044936279962468516) (lf 15033983150) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8523341855) (lf 747682760227078164) (lf 8523341855) (lf 8523341855)) (lf 140752589668572))) (node (node (node (lf 4630683653) (lf 15638241477) (lf 4630683653) (lf 4630683653)) (node (lf 10478164998020038606868) (lf 2089211) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12148170899) (lf 15034056872) (lf 12148170899) (lf 12148170899)) (node (lf 1035945575395639430) (lf 140749837500472) (lf 1035945575395639430) (lf 1035945575395639430))) (node (node (lf 13355786375) (lf 128108474212521) (lf 13355786375) (lf 13355786375)) (node (lf 1368227) (lf 1157564758855778496) (lf 1368227) (lf 1368227)) (node (lf 7010591510958326464662) (lf 138553499058300) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972254741) (lf 140753999036534) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 96217938911371) (lf 16577896691) (lf 96217938911371) (lf 96217938911371)) (node (lf 8486322021408760414342) (lf 3342663) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1564843) (lf 15838961800) (lf 1564843) (lf 1564843)) (lf 1728667)) (node (node (lf 100615985488019) (lf 136905775440055) (lf 100615985488019) (lf 100615985488019)) (node (lf 11745468587) (lf 15033983168) (lf 11745468587) (lf 11745468587)) (node (lf 12819292335) (lf 85222218203158) (lf 12819292335) (lf 12819292335)) (lf 1925349))) (node (node (node (lf 10000375941) (lf 7986798663) (lf 10000375941) (lf 10000375941)) (node (lf 10671546511) (lf 1711436586065559612) (lf 10671546511) (lf 10671546511)) (node (lf 8929043885775664726162) (lf 15033958574) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 128106595131529) (lf 140753998250102) (lf 128106595131529) (lf 128106595131529))) (node (node (lf 11342520455) (lf 16040960235) (lf 11342520455) (lf 11342520455)) (node (lf 10773348927598900822020) (lf 3490077) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12416639145) (lf 16913268860) (lf 12416639145) (lf 12416639145)) (lf 65426780905495)) (node (node (lf 1543675923) (lf 68727597867061) (lf 1543675923) (lf 1543675923)) (node (lf 128104447402149) (lf 3514795) (lf 128104447402149) (lf 128104447402149)) (node (lf 1400987) (lf 91269868126246) (lf 1400987) (lf 1400987)) (lf 6241820701)) (node (node (lf 1237141) (lf 9372063017957162926262) (lf 1237141) (lf 1237141)) (node (lf 130303739076749) (lf 123156577878044) (lf 130303739076749) (lf 130303739076749)) (node (lf 565315) (lf 828753601303609382) (lf 565315) (lf 565315)) (lf 1892547)))) (node (node (node (node (lf 1138823) (lf 1990851) (lf 1138823) (lf 1138823)) (node (lf 101165137297544) (lf 141303956283577) (lf 101165137297544) (lf 101165137297544)) (node (lf 1062952877763674252) (lf 1117015863360159772) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1459221259480481796) (lf 140754334040102) (lf 1459221259480481796) (lf 1459221259480481796))) (node (node (lf 1105927) (lf 15638257831) (lf 1105927) (lf 1105927)) (node (lf 1581213) (lf 1720444884831944766) (lf 1581213) (lf 1581213)) (node (lf 9002839869819446395028) (lf 123158188703798) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 130305886822541) (lf 828752500919566372) (lf 130305886822541) (lf 130305886822541))) (node (node (lf 9597722763) (lf 139104127590573) (lf 9597722763) (lf 9597722763)) (node (lf 8412526037914533249156) (lf 3326247) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 136902151184553) (lf 1144052858850623612) (lf 136902151184553) (lf 136902151184553)) (lf 1108007568553853078)) (node (node (lf 46732801187861) (lf 139104664461493) (lf 46732801187861) (lf 46732801187861)) (node (lf 128104447385737) (lf 3506557) (lf 128104447385737) (lf 128104447385737)) (node (lf 12953559213) (lf 90170356514852) (lf 12953559213) (lf 12953559213)) (lf 17114603743))) (node (node (node (lf 1597579) (lf 6778560549) (lf 1597579) (lf 1597579)) (node (lf 1302683) (lf 1024123) (lf 1302683) (lf 1302683)) (node (lf 1071961176664260774) (lf 15033679902) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12027736550504384708614) (lf 140754334695542) (lf 12027736550504384708614) (lf 12027736550504384708614))) (node (node (lf 9597689991) (lf 15503777959) (lf 9597689991) (lf 9597689991)) (node (lf 303139) (lf 1157564759124410592) (lf 303139) (lf 303139)) (node (lf 65424767508519) (lf 1835200) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 127554355839012) (lf 14430134419) (lf 14430134419))) (node (node (lf 918820095354028164) (lf 140203773485231) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 96218610196615) (lf 3293509) (lf 96218610196615) (lf 96218610196615)) (node (lf 1548443) (lf 91269868093478) (lf 1548443) (lf 1548443)) (lf 1810587)) (node (node (lf 10256777044238822162438) (lf 69826975031351) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1044928033423917192) (lf 109963377926198) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12953575607) (lf 747682760361295894) (lf 12953575607) (lf 12953575607)) (lf 843877))) (node (node (node (lf 4630814725) (lf 16443613413) (lf 4630814725) (lf 4630814725)) (node (lf 1279072875734867994) (lf 2056435) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 16308936883) (lf 1835176) (lf 16308936883) (lf 16308936883)) (node (lf 128106595147973) (lf 140750642806852) (lf 128106595147973) (lf 128106595147973))) (node (node (lf 10134610055) (lf 136904835670185) (lf 10134610055) (lf 10134610055)) (node (lf 1400995) (lf 3514795) (lf 1400995) (lf 1400995)) (node (lf 9076653869361651925158) (lf 1835208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1098999269653364932)) (node (node (lf 96217938911367) (lf 16443662515) (lf 96217938911367) (lf 96217938911367)) (node (lf 8486322024707295297670) (lf 3211609) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564827) (lf 10403037324) (lf 1564827) (lf 1564827)) (lf 1663131)) (node (node (lf 100615985488007) (lf 9372063017957968363734) (lf 100615985488007) (lf 100615985488007)) (node (lf 15772000427) (lf 15034024131) (lf 15772000427) (lf 15772000427)) (node (lf 12819226783) (lf 1107970730551590934) (lf 12819226783) (lf 12819226783)) (lf 1990885))) (node (node (node (lf 11074117765) (lf 7986798631) (lf 11074117765) (lf 11074117765)) (node (lf 14966579343) (lf 141304224719085) (lf 14966579343) (lf 14966579343)) (node (lf 64325255864357) (lf 1835182) (lf 64325255864357) (lf 64325255864357)) (node (lf 1044945627757707400) (lf 90169484083236) (lf 1044945627757707400) (lf 1044945627757707400))) (node (node (lf 13490004103) (lf 16040943819) (lf 13490004103) (lf 13490004103)) (node (lf 99517413531813) (lf 3490079) (lf 99517413531813) (lf 99517413531813)) (node (lf 136901614297257) (lf 17047486590) (lf 136901614297257) (lf 136901614297257)) (lf 1108007568553951430)) (node (node (lf 12013707411) (lf 68727329169461) (lf 12013707411) (lf 12013707411)) (node (lf 101716168335497) (lf 3285391) (lf 101716168335497) (lf 101716168335497)) (node (lf 9224227824150015983770) (lf 101165472776248) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 8389369885)) (node (node (lf 1237129) (lf 9372058511608756486326) (lf 1237129) (lf 1237129)) (node (lf 130304812884109) (lf 123156980531228) (lf 130304812884109) (lf 130304812884109)) (node (lf 581699) (lf 882796796832153638) (lf 581699) (lf 581699)) (lf 1892515)))))
set_option maxRecDepth 524288 in
private def p9536 : Prog := (q (q (ReplayFast.packedGroup 6 0x25c14b8046802f03d416e8019017e05a408180d10102048c00b823d006100ee1a3834504da00ea020c0bb017e0cd417d8169052a05cc02080eb01e60c8407a80cf02060b741088001012201641e44041817e0bec17c8169018a0204020803d0086049c0918213015e056408a802b03f20b7406ac01300920932062c0bf05f60be40b480ed01020104093812302b2045c08a802b05ba002c014832081770cd40b4817b02e20c8200ec0f3050a00e40938117022a007404b802881630a5c1044097817e08cc1188285041208f40134093857a058a03dc07b041201140698136812305e4048406f85ba0564091401780de005c093409184a2093c023403182a60564018408d83e2022e173802280f70a6407b815e80df0314132812680a7015c029406d82b20534092405380aa004a026c2370519011e0b482bf0772045c104404584e609d4104403f81ea040a01dc1e5023d00e60b4812a80470594011403783b604ea001c121000500d6066827a80630454014402f82ea0352015c159029602fc0814029821e04440238128804f05a408481248047077c04b40218496074200bc261041100560d181a503b1002e10b81828007017c063400180020d2c00083c100760d441a98037069a00e41a78221004e02c40c44001802a06440478059002a0644000800300160f140d38369002e0d9a00ac03f0052000400181d303aa002c0978015031600d40178031038200ac00b8368802b000c000812f002a000c005837b0716005e1078016802b00041e28003012602340268249047600f40018001078a024c046804d0492064c11d80e9008a024400a801305e202ac17b4015829e02340e98157039e023c0c780030126023402683c5049208e4097800b0122053c0e98157039e056c0ea808f050a0a0c0db8125037e04dc036807b05de00541b9836f06ee0dd40378370802b00540968133071100561c0838306fe0df41c2801506d9005e00b80208017023404980fd009900260058008804302ec16080528003000400c81908007008c1b2815d029e040c0eb808d039e024c001804d004206a2011c36503ae02440e78093003e008c1b5802f06a9008e01181a9078900ce0f2808a80530d240c88031006600d41ad836306c206ec042808106be0d74014835883230f041ab418f83da05ec0564183847a061a0c0c1810306067a0c5c091012608520c2c199032e03ba0bfc1850306070209cc0cd0271058e0b681e503c504ee0b1825f041504c605f812b053e040a095c0bf024904a601c8012823f05b411282bd011504260ac810281ab03340864095802e025416081b2819700ec0da40c784ae047204ac11f012902be10982850471025610680ae80ff06840de405d8436031a00ac1bb043a04c400a402b812a00cc015822f075500ae04a80cb07620eb4021817f006608b406a812b010201fc1d083a3005606ec10f812905a204240f7805d075e06741d441098056062200ac281002902561d6807f07460e9406581910756088408481bb031e0b540c580950275032611480c88323066c1d7413b810a0e9a06bc22b0329032e065839f003201fc1d783a3075a0eac0dd802b010202141d08045074e0e940968221043e04ec0c7404581c600cc0224029844200a2065c035032103260fa8276817b088c06b40b184420b540c580c8813708a40e3402d805a032a04ac02d0161022604480948117022c04d40af815e02f204bc089012d089614882a484170a3c14d418f82fe063a0f8c28f0539078e14882a680a3023c02841d185260a82032c09100c9072e14b825a818f02cc06341bd8532090208ec0b90239028604780a08373078c1514109805a0e92082c105029a04220c9c035032506d61158192831b08f4126412f843204ba0c5c2c9058d06260bf81bb031900a6014826a819704cc0de8269019505f6112820a816304b4065401582fa06d400a81cb05ae0b6417282db059a0b840c481f104e101be01680b080bb00540da805d031201bc16582e3057104be0c08021031502c60dc81d1016204ba10fc05d00dd08560fe81ff002507460e882d28317069c0c5420b842a082a04cc099003a013a06ac0b501a904be10f812e8417065c11c40f981f2057a065c0b10442032a0dcc17f043a06e40c641d185b60b120d9c17d041606cc0c441c784f2093c10441c5838a07440e341ab8356070a13ec01d01320f1a09dc12905a104e609c81530275032605880c884d702c402e812d019609a603782c302530b7c15d41278252052c093407380e607ac0e141f784d607dc134427b82ea04d20fdc27b03f609f21e4c17107850f1e023804e878b024c046804e80b3011c02c412f825e032a004c0090411061e05a822d041102ee0be818680a702bc05d405180e607ac050400380a2000c02942a183c60a82011c1810166008c0094191830606420c9c1830325035e11e825280d702d406b406980d201ac00943c381ea04420cac183032908be0c1822f03290b3e051833485830b3c16d82c08783023c0498058877f03d408743bd81ea0924061810283eb07ec100825283e707cc0fa825285cf0adc17343bb845209e212ec16104b90ee605b80b902bd0ede07a810685470a4c0b5824b0545097614781df04ba0a6a16ec0bf02d2040215fc0f502d2057a15ec2e905ba0afa15bc2b70579) (ReplayFast.packedGroup 6 0x6a419c401981da03ac11180430471003e01b831f0636000c0a5816b056600140068327002e003c070809d0106007400c82f500a500760688065036206bc13c80270769003e18f80370636000c0a5816b05660014006800100360bd4007801980960ce2007c3c70216005c0bb80f5005201c4071805700aa005c04f800f008e06c4032806903ee072c0fd81c102fa0e541cd8399072e02541c9400f846a0cda006c055002e05dc06683bf001604f40668019001e00d2002c31f063600dc001816b029605dc07a8005018200740a480210786043406880dd03ea0032010c31f063600dc001816b02960014060801d0292008418f831b002e03040bb83bf0016014c033809d03ea0acc078828b010208a413f81af00b900860b582b3066e036c06c80dd009a0a2c0c082550041007600b817701ea033409f802f006a0efc005807500a5006e03780f2802f05dc0ff820504a6006a006c2b300a209fc145400580ce01bc024400386360c7c00683b700da0c6c18f80f5001a0edc0bb802306360c7c01b8003056a03d40068101018202cc00282f5018605dc047805300b6011400b806100c6017c01083bf01360072010c0c30166011c19c401782ee03d400b80d1005a0efa006c31b001a000c01b82b500420ce202cc3b3007f0144013400d806e0c7c0bb831b01ea003401f8023007e0bd4047817705e603d419c83bd009609140298045008e08241df822301da013e04280ee801b000418d831f006e000c158817705e6003417a80f50186013c1e1810d01a2005c0fa809b023a018405081eb064e009c1d9401782ee023c00b80b102bd013e18d80c1063e00dc00182b1011e05dc179800d05ea03d40358053077e016c02283bb005a018c030805f003b0c7c0bb831b077e015c01b82b1064e027c02080e5003a070c06b404180ee039c043401d813e0724008c027073900360bb80cd077e07cc00280c10096063401f400582ee03341df800b01ea00bc02b8055000a004c02d802c80070c7c18d801d000601b41db400582ee03d4066802f023201041df4003800205dc07a8059000a0f0c08680d10006090c129400381ea05dc086808f0526057c01f80c101ba036406d80030372013c006811d04b20a22001c0c700060184043400580b2023c0bb80f50526057c0008011077e07d408e8005078e00840dc8285050e01de078806f80860cda008c001011e05dc07a829302be00441dc806b007e01b6125833880b3023c0bb8293077203d40af80cd027e00bc08c83bf003201060058052803b00dc17a801d06360c7c07a83b702ee0104011c0230785010618d831f01ea04041db833901ea023c0bb80b30182014c02282b30186011c12283bf00b2082200ec31b063e00dc020801c80d7015c02a8177011e03d406180c1009e004c022804680930524079401d85e60bd419c831f02ee023c18d80f5077a012c024806b078604340fa8183019e007401f8013002e036406d806100be021a035c31f063603d402583bd056605dc047805300b6011402383bf005a0184031805f063e05dc18d83bf056601640a4805d8566017413f828b00cf08dc19b405d83d6021c0e0804301950166118822902920a2a016c177011e005c0af8253070e08a4115809d071e0e340168378808f03d4068810b0412091403f4045852e046c0af404182ee03d4066802f077e015417a8045076e040411e80b30186030409f8040808b03d4017805700aa05dc06683bf027e023c00c83c7077a002c0fa804700890066060801901d5011e0ff820504a5011609f8013023201ea008c20700220472020c045001e04e201bc0a300620c3a015c02b05ce00da01ec14502f500ee0a3817a8073022c12e402b82c207740338088803f041c081801f00b9009e136826f0685008e086823d01a2094a00ec10d0222002c0c3401b816e02d40874017853203e2007c07700ea004a000c0010635001e011800702c50026183830104da0c22003c2b705d100060008169001202fc007803f0496001c196400f800e0c72004c313000f00040b48317028202fc003817101ea05ec09882dd0206045c123824b053e049c13e8099022204340078182800f05a40008317028202fc00b817b000e044c01c81230262098c13380b701ee01f401e80d305da0822003c001062e05a40a0801702f602fc004824b053e01b4093800705b9002605f81690056040c013812301ee098c133808101d603cc113800900d5005e05f814102d2054c0aa816f024604c416e8021000f001c04080ea801707f410182528003000401d8171065d001e04c800700d6020411380f280030cbc0a1801b00760074051831701ea05a405f81030002033c0bd803305ba02d405382eb002e0abc14a8059057e0f0c08b800b0122049c108808101e5006e0a1816902f6006c18b403182da00c201ec113026900ee18e801d0066029c17f401b817e03ac00d80ec8067077c0b2808c8037006c05f8169007a010c0408123024e02e40ac811500560a1410982dd047207f40fc80d4803702fc0b4801b003201ba00ec33502860072018c0930065007618c801d017e00c407580cd064100c605f816902260204091401d859e0c4417d82f9066a0ca405d804100760c8400bc17101ea0b7405f8031002e0072018c0bf02d203d4081800101da0efc1198231047a)) (q (ReplayFast.packedGroup 4 0xcf401c833a800f059c01e400582e60ab401d4003867e0c6c18f80f50002000c002831502d6092c00f81b8800b000c18c80050616001c17e40058006028c1894003806e02b418d800302d6052c18f8177006e03d41598017000a003406180c101f6002c06c80e5077e043402a805705ea004c0fa813d064e026c038809f0011002e159817701ea002c1e1802f021a0c9c06880db03ea09e401f839c8017030c00b82b302ee0044193800f077e002c0fa809b013e027402080810011003e15980db07210036002831f063600dc001816b02ee003c0068105003200541df823d04a6088c027401580320c6c18f8037000605ac002800f001a041400b82b302a2052c04780d1019a037c0708327013e0274041801d001207ec00a817f004a014a004c0010011005610c81fb04f208040d680150499006618d831f006e000c0b58005001e0034082817700320efc05e80ec80330c7c18d8037000605ac002800f001a0acc00d80e3072100261ce8009004e09b40d58345064a00ac1a0401182ee033401a8137077e01e4064400f802e0acc0bb80f5078600bc0f9800b03ea0c9c04d8058801b0c6c00180ff000a0c7c00b803702d60acc0a58177001a0c9c00783bf03e6002c0fa809b0032027404280ef044608e4129823f002201cc0e281cd030a) (q (ReplayFast.packedGroup 2 0x42005c00100660cc2001c0030002003c005830c801f003c008c03106650016000832a80070014001400f83ce000a006c2a90005002e0f480028013029400140078152000a002c1e103d90006055800080070cbc000c0a7065e000c18d800105560c5c0b9800680030c6c0018317060a00041918167000a) (ReplayFast.packedGroup 0 0x4800300020c32001c003000e00041814003800a000c000800b001a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9536 : (runProg 5 (evenMask 217) (s9536,get4 s9536 0) p9536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h40 h56 h64 h76 h80 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u7 := (R u40 (R u24 (R u8 Z363 8) 24) 40)
  have u6 := (R u40 (R u24 (R u8 Z369 8) 24) 40)
  have u4 := (R u40 (R u24 (R u8 Z372 8) 24) 40)
  have u16 := (R u40 (R u24 (R u8 Z373 8) 24) 40)
  have u12 := (R u76 Z565 76)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u24 (R u8 Z1211 8) 24) 56)
  have u22 := (R u56 (R u24 (R u8 Z1217 8) 24) 56)
  have u20 := (R u56 (R u24 (R u8 Z1220 8) 24) 56)
  have u32 := (R u56 (R u24 (R u8 Z1221 8) 24) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u39 := (R u56 (R u40 (R u8 Z2040 8) 40) 56)
  have u38 := (R u56 (R u40 (R u8 Z2046 8) 40) 56)
  have u36 := (R u56 (R u40 (R u8 Z2049 8) 40) 56)
  have u48 := (R u56 (R u40 (R u8 Z2050 8) 40) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u56 (R u40 (R u24 Z2850 24) 40) 56)
  have u54 := (R u56 (R u40 (R u24 Z2856 24) 40) 56)
  have u52 := (R u56 (R u40 (R u24 Z2859 24) 40) 56)
  have good : Claims4 f s9536 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2515 113),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 (R u76 Z602 76) 80),Z3062,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1142 u88 88),(R Z5133 u48 48),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6414,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩⟩,⟨⟨(R u65 Z68 65),(R u49 Z2591 49),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z776,Z3208,Z776,Z776⟩,⟨Z1343,(R (R Z5579 u23 23) u48 48),Z1343,Z1343⟩,⟨(R u109 Z1905 109),(R Z7039 u7 7),(R u109 Z1905 109),(R u109 Z1905 109)⟩⟩,⟨⟨(R u76 Z181 76),Z2731,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z921,Z3495,Z921,Z921⟩,⟨Z1450,(R Z5844 u48 48),Z1450,Z1450⟩,(R Z2237 u108 108)⟩,⟨⟨(R u65 Z446 65),Z2976,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1024,Z3856,Z1024,Z1024⟩,⟨(R u29 Z1506 29),(R Z6066 u6 6),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 Z2357 109)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u113 Z2521 113),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z3102 u108 108),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1147 u88 88),(R Z5186 u48 48),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1736 u36 36),Z6526,(R Z1736 u36 36),(R Z1736 u36 36)⟩⟩,⟨⟨(R u1 Z102 1),(R u113 Z2612 113),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u80 (R u76 Z816 76) 80),Z3293,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1359,(R Z5700 u48 48),Z1359,Z1359⟩,⟨(R Z1971 u104 104),(R Z7085 u7 7),(R Z1971 u104 104),(R Z1971 u104 104)⟩⟩,⟨⟨Z283,Z2779,Z283,Z283⟩,⟨(R (R Z959 u20 20) u23 23),Z3613,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u76 Z1459 76),(R (R Z5954 u4 4) u6 6),(R u76 Z1459 76),(R u76 Z1459 76)⟩,Z2241⟩,⟨⟨(R u76 Z489 76),Z2995,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1035,Z3885,Z1035,Z1035⟩,⟨(R u93 Z1531 93),(R Z6130 u7 7),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u109 Z2412 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u113 Z2549 113),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R u45 (R u29 Z3121 29) 45),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1198 u88 88),(R Z5305 u48 48),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1813 u103 103),(R (R (R Z6730 u4 4) u6 6) u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩⟩,⟨⟨(R u65 Z116 65),Z2663,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3313,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1370,(R (R (R Z5730 u32 32) u39 39) u103 103),Z1370,Z1370⟩,⟨(R u109 Z2128 109),(R (R Z7091 u7 7) u55 55),(R u109 Z2128 109),(R u109 Z2128 109)⟩⟩,⟨⟨(R Z297 u72 72),Z2831,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z969,Z3647,Z969,Z969⟩,⟨(R u93 Z1488 93),(R Z5994 u4 4),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2318 109)⟩,⟨⟨(R u76 Z539 76),Z3023,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R Z1040 u88 88),(R (R Z4516 u32 32) u36 36),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u93 Z1581 93),Z6250,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2492 49)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u113 Z2554 113),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u80 Z708 80),(R u109 (R u93 Z3151 93) 109),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1292 93),(R (R Z5410 u20 20) u48 48),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1848,(R (R (R Z6868 u4 4) u64 64) u108 108),Z1848,Z1848⟩⟩,⟨⟨(R u65 Z126 65),(R Z2675 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3422,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1410,(R (R (R (R Z5791 u38 38) u39 39) u48 48) u103 103),Z1410,Z1410⟩,Z2197⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R u113 Z2934 113),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1017,Z3730,Z1017,Z1017⟩,⟨(R u93 Z1493 93),(R Z6034 u6 6),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2328 109)⟩,⟨⟨Z557,Z3047,Z557,Z557⟩,⟨(R u93 Z1083 93),(R Z4702 u48 48),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u93 Z1594 93),(R Z6292 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2511 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2516 113),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u80 (R u76 Z603 76) 80),Z3083,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R Z1143 u88 88),(R (R (R Z5140 u32 32) u39 39) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6422 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨(R u65 Z71 65),(R u113 Z2602 113),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u80 (R u76 Z809 76) 80),Z3209,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1354,(R (R (R Z5627 u39 39) u48 48) u103 103),Z1354,Z1354⟩,⟨Z1956,(R Z7054 u7 7),Z1956,Z1956⟩⟩,⟨⟨(R u76 Z187 76),Z2769,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z922,Z3503,Z922,Z922⟩,⟨(R u76 Z1451 76),(R Z5854 u48 48),(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R Z2238 u108 108)⟩,⟨⟨(R u65 Z452 65),Z2979,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1025,Z3866,Z1025,Z1025⟩,⟨(R u29 Z1507 29),(R (R Z6074 u6 6) u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u109 Z2363 109)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u49 Z2530 49),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z3103 u108 108),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1193,(R (R Z5203 u20 20) u48 48),Z1193,Z1193⟩,⟨Z1761,(R Z6546 u52 52),Z1761,Z1761⟩⟩,⟨⟨(R u1 Z103 1),(R u113 Z2613 113),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u80 (R u76 Z822 76) 80),Z3294,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1360,(R (R (R (R Z5717 u32 32) u38 38) u39 39) u103 103),Z1360,Z1360⟩,⟨(R u109 Z2110 109),(R Z7086 u7 7),(R u109 Z2110 109),(R u109 Z2110 109)⟩⟩,⟨⟨Z292,Z2780,Z292,Z292⟩,⟨(R Z960 u20 20),Z3632,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1485 93),(R (R Z5958 u4 4) u7 7),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2266 u12 12) u36 36)⟩,⟨⟨(R u76 Z500 76),Z2998,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1036 u88 88),(R Z4172 u48 48),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u93 Z1535 93),(R (R Z6150 u7 7) u54 54),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u109 Z2421 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u113 Z2550 113),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1281 93),(R (R (R Z5368 u20 20) u32 32) u48 48),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1814 u103 103),(R (R Z6805 u4 4) u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩⟩,⟨⟨(R u65 Z117 65),Z2669,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z3314 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1380,(R (R (R Z5731 u32 32) u39 39) u103 103),Z1380,Z1380⟩,⟨Z2150,(R (R Z7172 u7 7) u64 64),Z2150,Z2150⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z2834 u103 103) u120 120),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z971,Z3649,Z971,Z971⟩,⟨(R u93 Z1489 93),(R (R Z6002 u4 4) u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2321 109)⟩,⟨⟨(R u76 Z545 76),Z3029,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R Z1041 u88 88),(R (R Z4534 u32 32) u48 48),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u93 Z1583 93),Z6258,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2506 113)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u113 Z2557 113),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z748 u7 7) u16 16),(R Z3181 u64 64),(R (R Z748 u7 7) u16 16),(R (R Z748 u7 7) u16 16)⟩,⟨(R u93 Z1299 93),(R (R (R (R Z5483 u22 22) u39 39) u48 48) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1854,(R (R Z6882 u4 4) u64 64),Z1854,Z1854⟩⟩,⟨⟨(R u65 Z127 65),(R Z2677 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z906 u20 20) u22 22),Z3427,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1411,(R (R (R Z5829 u39 39) u48 48) u103 103),Z1411,Z1411⟩,Z2198⟩,⟨⟨Z406,Z2942,Z406,Z406⟩,⟨Z1018,Z3756,Z1018,Z1018⟩,⟨(R u93 Z1494 93),(R Z6038 u6 6),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u45 Z2335 45)⟩,⟨⟨Z564,Z3048,Z564,Z564⟩,⟨Z1138,(R Z4704 u48 48),Z1138,Z1138⟩,⟨(R Z1654 u88 88),(R Z6378 u52 52),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2512 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u113 Z2517 113),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 (R u76 Z608 76) 80),Z3089,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R Z1144 u88 88),(R (R (R Z5167 u39 39) u48 48) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6442,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩⟩,⟨⟨Z87,(R u113 Z2604 113),Z87,Z87⟩,⟨(R u80 (R u76 Z810 76) 80),(R Z3234 u64 64),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1355,(R Z5644 u48 48),Z1355,Z1355⟩,⟨Z1967,(R Z7082 u7 7),Z1967,Z1967⟩⟩,⟨⟨(R Z190 u72 72),Z2770,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z927,Z3505,Z927,Z927⟩,⟨(R u76 Z1456 76),(R Z5866 u48 48),(R u76 Z1456 76),(R u76 Z1456 76)⟩,(R Z2239 u108 108)⟩,⟨⟨Z455,Z2987,Z455,Z455⟩,⟨Z1029,Z3868,Z1029,Z1029⟩,⟨(R u29 Z1510 29),(R (R Z6082 u6 6) u54 54),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u45 Z2398 45)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u49 Z2531 49),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z3104 u108 108),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1195 u88 88),(R (R (R Z5260 u32 32) u39 39) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1789 u36 36),(R Z6600 u64 64),(R Z1789 u36 36),(R Z1789 u36 36)⟩⟩,⟨⟨(R u1 Z104 1),(R u113 Z2614 113),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u80 (R Z827 u72 72) 80),Z3297,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1368,(R (R (R Z5720 u32 32) u38 38) u48 48),Z1368,Z1368⟩,⟨(R u109 Z2121 109),(R (R Z7088 u7 7) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨(R Z294 u72 72),(R Z2781 u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z967,Z3633,Z967,Z967⟩,⟨(R u93 Z1486 93),(R Z5966 u4 4),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2314 109)⟩,⟨⟨Z510,Z3006,Z510,Z510⟩,⟨(R Z1037 u88 88),(R (R Z4404 u23 23) u48 48),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u29 Z1569 29),Z6182,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u113 Z2551 113),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z694 u16 16),(R u109 (R u93 Z3147 93) 109),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1286 93),(R (R (R Z5385 u20 20) u38 38) u48 48),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1817 u103 103),(R (R Z6838 u4 4) u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩⟩,⟨⟨(R u65 Z118 65),Z2670,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z3315 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1407,(R (R Z5745 u32 32) u48 48),Z1407,Z1407⟩,⟨Z2151,(R (R Z7842 u52 52) u64 64),Z2151,Z2151⟩⟩,⟨⟨Z340,(R u113 Z2921 113),Z340,Z340⟩,⟨Z986,Z3651,Z986,Z986⟩,⟨(R u93 Z1490 93),(R (R Z6010 u4 4) u54 54),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2324 109)⟩,⟨⟨Z550,Z3034,Z550,Z550⟩,⟨(R u93 Z1070 93),(R (R Z4536 u32 32) u48 48),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u93 Z1590 93),(R Z6266 u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2507 113)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u49 Z2589 49),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u80 Z755 80),(R (R Z3182 u54 54) u64 64),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1304,(R (R (R Z5537 u23 23) u32 32) u48 48),Z1304,Z1304⟩,⟨Z1860,(R (R Z6883 u4 4) u64 64),Z1860,Z1860⟩⟩,⟨⟨(R u76 Z175 76),(R u113 Z2708 113),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z907 u20 20),Z3456,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u76 Z1447 76),(R (R (R Z5830 u39 39) u48 48) u103 103),(R u76 Z1447 76),(R u76 Z1447 76)⟩,Z2209⟩,⟨⟨(R u1 Z408 1),Z2959,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1019,Z3763,Z1019,Z1019⟩,⟨(R u93 Z1496 93),(R Z6050 u6 6),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 Z2336 45)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z3050,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1140,(R (R Z5083 u20 20) u48 48),Z1140,Z1140⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6406,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2513 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u113 Z2518 113),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u76 Z615 76) u108 108),Z3091,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R Z1145 u88 88),(R Z5184 u48 48),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6448 u64 64),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩⟩,⟨⟨Z88,(R u113 Z2605 113),Z88,Z88⟩,⟨(R u80 (R u76 Z815 76) 80),(R (R Z3235 u55 55) u64 64),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1357,(R (R Z5658 u32 32) u48 48),Z1357,Z1357⟩,⟨Z1969,(R Z7084 u7 7),Z1969,Z1969⟩⟩,⟨⟨(R u65 Z221 65),Z2778,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z933,Z3506,Z933,Z933⟩,⟨Z1457,(R Z5868 u48 48),Z1457,Z1457⟩,(R Z2240 u108 108)⟩,⟨⟨Z478,Z2990,Z478,Z478⟩,⟨Z1031,Z3878,Z1031,Z1031⟩,⟨(R u93 Z1528 93),(R Z6114 u7 7),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u109 Z2411 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u49 Z2532 49),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R u45 (R u29 Z3115 29) 45),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1196 u88 88),(R (R (R Z5287 u39 39) u48 48) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1791 u39 39),(R Z6712 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩⟩,⟨⟨(R u65 Z115 65),(R u113 Z2617 113),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z3311 u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1369,(R (R (R (R Z5727 u32 32) u39 39) u48 48) u103 103),Z1369,Z1369⟩,⟨(R u109 Z2122 109),(R (R Z7089 u7 7) u52 52),(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨(R Z295 u72 72),Z2828,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z968,Z3639,Z968,Z968⟩,⟨(R u93 Z1487 93),(R Z5978 u4 4),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2317 109)⟩,⟨⟨(R Z536 u12 12),Z3018,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1038 u88 88),(R Z4474 u36 36),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u93 Z1580 93),Z6242,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2490 49)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u113 Z2553 113),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z695 u6 6) u16 16),(R u109 (R u93 Z3150 93) 109),(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨(R u93 Z1287 93),(R (R (R (R Z5392 u20 20) u39 39) u48 48) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1847,(R (R Z6847 u4 4) u64 64),Z1847,Z1847⟩⟩,⟨⟨(R u65 Z125 65),Z2674,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3337,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1408,(R (R (R (R Z5763 u36 36) u39 39) u48 48) u103 103),Z1408,Z1408⟩,(R Z2183 u108 108)⟩,⟨⟨Z343,(R u113 Z2928 113),Z343,Z343⟩,⟨Z988,Z3726,Z988,Z988⟩,⟨(R u93 Z1491 93),(R (R Z6030 u6 6) u7 7),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2326 109)⟩,⟨⟨Z555,Z3046,Z555,Z555⟩,⟨(R u93 Z1077 93),(R (R Z4572 u36 36) u48 48),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u93 Z1593 93),Z6286,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2508 113)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u49 Z2590 49),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u80 Z759 80),Z3195,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1322,(R (R (R (R Z5561 u23 23) u39 39) u48 48) u103 103),Z1322,Z1322⟩,⟨(R Z1868 u108 108),(R (R Z6887 u6 6) u7 7),(R Z1868 u108 108),(R Z1868 u108 108)⟩⟩,⟨⟨(R u76 Z176 76),(R u113 Z2719 113),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z920,Z3465,Z920,Z920⟩,⟨Z1448,(R (R (R Z5831 u39 39) u48 48) u103 103),Z1448,Z1448⟩,(R Z2236 u108 108)⟩,⟨⟨(R u65 Z440 65),Z2965,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1023,Z3823,Z1023,Z1023⟩,⟨(R u93 Z1499 93),(R Z6058 u6 6),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u45 Z2339 45)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z3051,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1141,(R (R Z5110 u23 23) u48 48),Z1141,Z1141⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6410,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2514 113)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9536 ok9536)
