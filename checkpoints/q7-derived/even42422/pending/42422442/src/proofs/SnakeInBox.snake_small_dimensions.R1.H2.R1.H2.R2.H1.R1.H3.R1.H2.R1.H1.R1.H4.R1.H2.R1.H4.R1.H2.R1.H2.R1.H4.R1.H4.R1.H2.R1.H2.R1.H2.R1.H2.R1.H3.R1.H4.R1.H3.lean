import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s26505 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359035) (lf 8560181070686570725444) (lf 155653)) (node (lf 86440483642843358226989070) (lf 1135024764445442078) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 9371810785588483047582) (lf 134150821412896) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990885) (lf 78071231414286) (lf 1990885) (lf 1990885))) (node (node (lf 9740205143286557491204) (lf 918823944650850332) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637881009) (lf 864791196093300788) (lf 15637881009) (lf 15637881009)) (node (lf 99135754527527676485861384) (lf 138001863344196) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040943787) (lf 8560172037099036901396) (lf 16040943787) (lf 16040943787))) (node (node (lf 5436088329) (lf 139651399090243) (lf 5436088329) (lf 5436088329)) (node (lf 8781505959233624260750) (lf 139654889799752) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065127054) (lf 675614716802023432) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 139104664330421) (lf 1107982273275625504) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171532435) (lf 1008900885000323100) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655833) (lf 1044920335097200652) (lf 3825655833) (lf 3825655833)) (node (lf 48934106505241) (lf 7305577262904345001996) (lf 48934106505241) (lf 48934106505241)) (node (lf 3482023) (lf 1107975676206186532) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 3391821) (lf 9076861041537218084932) (lf 1335443)) (node (lf 319523) (lf 1144013272941756460) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 1098968479434702884) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 7231952417295469838350) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 123158389833758) (lf 1155085) (lf 1155085)) (node (lf 15772016811) (lf 1135024765921837108) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249731208) (lf 1071965573368102982) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1067481769849749676) (lf 936831191234117654) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 29138736029715) (lf 17047486659) (lf 29138736029715) (lf 29138736029715)) (node (lf 16308953267) (lf 1130480481410842632) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 6494001586253917896712) (lf 16309215443) (lf 16309215443)) (node (lf 1144050111280365750) (lf 108857557303328) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 48930482233367) (lf 139650862907420) (lf 48930482233367) (lf 48930482233367)) (node (lf 516139) (lf 1044920335231418382) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 1107962482066194444) (lf 1810635) (lf 1810635)) (node (lf 3277079) (lf 7674674293757002055728) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221568645) (lf 3162467) (lf 1107999865461997648) (lf 13221568645)) (node (lf 15369412773) (lf 1144030865128063020) (lf 15369412773) (lf 15369412773)) (node (lf 47833655336967) (lf 882802294390292528) (lf 47833655336967) (lf 47833655336967)) (node (lf 1892455) (lf 1071934784022446094) (lf 1892455) (lf 1892455))) (node (node (lf 918828891447050372) (lf 139651064365100) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390243469) (lf 1144030865799151670) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323595) (lf 1130533264412213352) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976881) (lf 891795195497594902) (lf 7449976881) (lf 7449976881))) (node (node (lf 99516071190661) (lf 1135002773809905688) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025301) (lf 891797947497889800) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 7674674271766769500168) (lf 134704470204565) (lf 134704470204565)) (node (lf 958553) (lf 1099005860212703264) (lf 958553) (lf 958553))) (node (node (lf 84122774184073) (lf 7379472335485979164702) (lf 84122774184073) (lf 84122774184073)) (node (lf 1400987) (lf 137998642118676) (lf 1400987) (lf 1400987)) (node (lf 6241755165) (lf 882782498684698636) (lf 6241755165) (lf 6241755165)) (node (lf 3522847) (lf 1062946276331159600) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617434119) (lf 900827138058944536) (lf 9076870070726705397868) (lf 2617434119)) (node (lf 12416508069) (lf 963875885051199534) (lf 12416508069) (lf 12416508069)) (node (lf 48933703852103) (lf 1130511270958104632) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911047) (lf 1107966880112705556) (lf 16040911047) (lf 16040911047))) (node (node (lf 2214715405) (lf 139650191089718) (lf 2214715405) (lf 2214715405)) (node (lf 61026049777679) (lf 123159665180758) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040730827) (lf 9076428662987640897544) (lf 16040730827) (lf 16040730827)) (node (lf 663601) (lf 1107975676205760544) (lf 663601) (lf 663601))) (node (node (lf 47830836387863) (lf 1135023664531144728) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669491) (lf 698139315498287116) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215052822) (lf 8560226073697495678984) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664527037) (lf 7231952429390097743908) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1269899) (lf 954868684722700318) (lf 1269899) (lf 1269899)) (node (lf 16980091053) (lf 90170355646496) (lf 16980091053) (lf 16980091053)) (node (lf 15101321375) (lf 9076861010750892507148) (lf 15101321375) (lf 15101321375)) (node (lf 3506477) (lf 9002902921859335503928) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 936856480538820676) (lf 1106053)) (node (lf 86441664369572064459407374) (lf 139654889455646) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115624304824) (lf 135248185573408) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 6493992582353198022670) (lf 1990887) (lf 1990887))) (node (node (lf 13490004101) (lf 123158389817372) (lf 13490004101) (lf 13490004101)) (node (lf 1044936280432230564) (lf 138551351476276) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 128107132035271) (lf 1130533261996294212) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742797) (lf 9076689878363098628116) (lf 7315742797) (lf 7315742797))) (node (node (lf 10035389090458612383756) (lf 123159530725460) (lf 10035389090458612383756) (lf 10035389090458612383756)) (node (lf 401455) (lf 138553499156556) (lf 401455) (lf 401455)) (node (lf 663629) (lf 882780298318970888) (lf 663629) (lf 663629)) (node (lf 1103514964915290292) (lf 101160975794208) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 6715326495144419672198) (lf 1008901984511967260) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639157) (lf 1098963530625744908) (lf 12416639157) (lf 12416639157)) (node (lf 5973286937) (lf 675616915825278988) (lf 5973286937) (lf 5973286937)) (node (lf 3211529) (lf 792724799788285990) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3391829) (lf 8707800060372300988486) (lf 872488965)) (node (lf 1466531) (lf 123158188621868) (lf 1466531) (lf 1466531)) (node (lf 97926681115943860034904130) (lf 1130511269750145062) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564517) (lf 8707691943194918322190) (lf 7852564517) (lf 7852564517))) (node (node (lf 5167620109) (lf 139648580476958) (lf 5167620109) (lf 5167620109)) (node (lf 26941055082509) (lf 900825490804768822) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663115) (lf 138002668650576) (lf 1663115) (lf 1663115)) (node (lf 7449960495) (lf 6493992586751244533782) (lf 7449960495) (lf 7449960495))) (node (node (lf 46732801187861) (lf 864776900562878488) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140480991253) (lf 698140414741495816) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610181) (lf 6789194527430081380360) (lf 64327403610181) (lf 64327403610181)) (node (lf 9372058511608756486326) (lf 1098987168514752544) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 18143619751945) (lf 1135017067729715228) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564861) (lf 1130534357884059662) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 6789194529629104635916) (lf 1827019) (lf 1827019)) (node (lf 3490073) (lf 7674728336952530599984) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 1062977062656868440) (lf 11074183301)) (node (lf 1368103) (lf 139653010522156) (lf 1368103) (lf 1368103)) (node (lf 12027736550504384708614) (lf 936845489918836784) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986864231) (lf 9076842997451894620174) (lf 7986864231) (lf 7986864231))) (node (node (lf 1171471) (lf 123156980588590) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 139653010604086) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301381) (lf 1071986464089030764) (lf 121510062301381) (lf 121510062301381)) (node (lf 909393) (lf 1044917583902081046) (lf 909393) (lf 909393))) (node (node (lf 117108525670533) (lf 864791194214252568) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 137997836812296) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098995421161226388) (lf 7305793433487435923464) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7852466233) (lf 1108019656671526944) (lf 7852466233) (lf 7852466233))) (node (node (lf 84122707067016) (lf 1144008873955655710) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548349) (lf 1130538756333289492) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 891789697939456012) (lf 15101304989) (lf 15101304989)) (node (lf 3260709) (lf 9076843016143592292400) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134560903) (lf 138548666195992) (lf 10134560903) (lf 10134560903)) (node (lf 11879637129) (lf 7527172397661583638574) (lf 11879637129) (lf 11879637129)) (node (lf 48933166964745) (lf 138001058037816) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 7305649324896429572116) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288457225) (lf 116561118134339) (lf 3288457225) (lf 3288457225)) (node (lf 91277957943850287122169870) (lf 17047486656) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027382927) (lf 8707502788712033533960) (lf 14027382927) (lf 14027382927)) (node (lf 16443662515) (lf 91265370996768) (lf 16443662515) (lf 16443662515))) (node (node (lf 84022336846697872777953286) (lf 139654889406488) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135801968418983) (lf 747682759690207244) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804653068487) (lf 1062924286098604040) (lf 135804653068487) (lf 135804653068487)) (node (lf 1139548160517701820) (lf 8560118002699601379364) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 85837127537679366701088780) (lf 139650862923806) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4228309023) (lf 101163324604448) (lf 4228309023) (lf 4228309023)) (node (lf 2089183) (lf 6051207674188580175886) (lf 2089183) (lf 2089183)) (node (lf 3457327) (lf 1044936275599753272) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1044942872669519940) (lf 1597573)) (node (lf 999903581552459926) (lf 1008901985585709100) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 565315) (lf 1130500274499485732) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 8560027918612425900046) (lf 1925315) (lf 1925315))) (node (node (lf 5033287691) (lf 139648446259228) (lf 5033287691) (lf 5033287691)) (node (lf 1044936280432214152) (lf 7896107282434980642868) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 114912455598217) (lf 936857584546742342) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639725) (lf 1098959680724205588) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 82814444134824463330082835) (lf 138552827101251) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953460911) (lf 139653010849876) (lf 12953460911) (lf 12953460911)) (node (lf 15101206729) (lf 1044909887320227848) (lf 15101206729) (lf 15101206729)) (node (lf 7986667575) (lf 1107986671322202144) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551489900678) (lf 1135006072613273628) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953526453) (lf 738675560569667598) (lf 12953526453) (lf 12953526453)) (node (lf 1007709) (lf 792710503452639244) (lf 1007709) (lf 1007709)) (node (lf 3244301) (lf 891803991590617126) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 1098987168514900038) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 7822320301741961707564) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747322053) (lf 137999850078246) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 8560172033800502018062) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049483) (lf 107215270019116) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926403915789) (lf 123158188703798) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 1071971070926241872) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718439) (lf 7305658333195195957270) (lf 17114718439) (lf 17114718439))) (node (node (lf 86321931657363) (lf 864778000074522648) (lf 86321931657363) (lf 86321931657363)) (node (lf 64325255864341) (lf 747682759421771784) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762089264516544363790356) (lf 792708307113869320) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913337) (lf 1107999865461932064) (lf 7986913337) (lf 7986913337))) (node (node (lf 48929945329673) (lf 1144026466007744540) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056381) (lf 1130494775867523092) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 7231952416195958210572) (lf 2056403) (lf 2056403)) (node (lf 3473693) (lf 9076680886557006659632) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1105927) (lf 3449251) (lf 1099008059235991640) (lf 1105927)) (node (lf 10847144912193109418018) (lf 1135006073821233198) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 127008023060679) (lf 1130531061630828592) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798631) (lf 675621313871790100) (lf 7986798631) (lf 7986798631))) (node (node (lf 9961448981879698046982) (lf 139649655005230) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8707709976289488486540) (lf 138551888445512) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301325) (lf 1130538762373087342) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315726417) (lf 747687700647411744) (lf 7315726417) (lf 7315726417))) (node (node (lf 7822230220957885309074) (lf 123158188458008) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1499191) (lf 1130533257969762312) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 8707745983091911983112) (lf 65426915254343) (lf 65426915254343)) (node (lf 7047159865) (lf 7231916400593078714404) (lf 7047159865) (lf 7047159865))) (node (node (lf 101165338624136) (lf 7379508364282998194206) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953559221) (lf 1130500273559961622) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 8560226075896518934540) (lf 16980353229) (lf 16980353229)) (node (lf 3211559) (lf 882806687940509752) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 774708756574732316) (lf 11208351879) (lf 11208351879)) (node (lf 15637733513) (lf 1135019267960963118) (lf 15637733513) (lf 15637733513)) (node (lf 44535120437257) (lf 1130534360702631992) (lf 44535120437257) (lf 44535120437257)) (node (lf 860233) (lf 9002803822876323872788) (lf 860233) (lf 860233))) (node (node (lf 5436219407) (lf 15033958563) (lf 5436219407) (lf 5436219407)) (node (lf 131403519221903) (lf 1144026468960534600) (lf 131403519221903) (lf 131403519221903)) (node (lf 13624729743) (lf 666607513789169672) (lf 13624729743) (lf 13624729743)) (node (lf 2007157) (lf 882802288551657504) (lf 2007157) (lf 2007157))) (node (node (lf 87421443301523) (lf 7526983236581629083676) (lf 87421443301523) (lf 87421443301523)) (node (lf 7010591510958326464662) (lf 1130504670935449612) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 8707908112678497615880) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1148555359906676926) (lf 882795692824231972) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 121506572181645) (lf 1135017067863932958) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575583) (lf 138001997414432) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095056) (lf 9076473702282449567758) (lf 123709958095056) (lf 123709958095056)) (node (lf 3424565) (lf 8707908139066776682552) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 1107993268392230980) (lf 1597575)) (node (lf 2214846493) (lf 7527082324569524437036) (lf 2214846493) (lf 2214846493)) (node (lf 1614019) (lf 90170356072484) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 747675609374965774) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 900806791725080606) (lf 11476787339) (lf 11476787339)) (node (lf 7181033515) (lf 1008918478797242420) (lf 7181033515) (lf 7181033515)) (node (lf 936859236700815496) (lf 1044943975603830854) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307497500845) (lf 738672804677025814) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013723795) (lf 16913268803) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 139654889914454) (lf 3691421747) (lf 3691421747)) (node (lf 7718215763) (lf 6789140484234552836104) (lf 7718215763) (lf 7718215763)) (node (lf 140204310323383) (lf 1044942872669356064) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 13745439023113) (lf 918839887569453084) (lf 13745439023113) (lf 13745439023113)) (node (lf 864792845495992472) (lf 882790748645785614) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 680011) (lf 1044912086343483404) (lf 680011) (lf 680011)) (node (lf 3440913) (lf 9003074048749571244070) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630814725) (lf 3277145) (lf 9003074066341757288518) (lf 4630814725)) (node (lf 12148121765) (lf 1008918478260371500) (lf 12148121765) (lf 12148121765)) (node (lf 8412670170696942895236) (lf 1130537658029604902) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 8560181040999756775438) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835717) (lf 123156846370860) (lf 112711552835717) (lf 112711552835717)) (node (lf 90673421238059478307651596) (lf 1135017069474545718) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827885064449117683724) (lf 138004547862616) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1144045712696983726) (lf 8560117995003019984918) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108525670547) (lf 7379472332187444281368) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740181) (lf 828747552714588168) (lf 101716973740181) (lf 101716973740181)) (node (lf 117112149942421) (lf 9002803816279254106120) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986815065) (lf 134148203937824) (lf 7986815065) (lf 7986815065))) (node (node (lf 48932092911641) (lf 1135024764311224348) (lf 48932092911641) (lf 48932092911641)) (node (lf 2056383) (lf 1130511268542185492) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 8560117989505461846028) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408159) (lf 9076689893756261417008) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 9003074085033454960744) (lf 4764803079)) (node (lf 15503581351) (lf 1008906383766503470) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453701) (lf 1130537658700693552) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 81369766297620) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671480967) (lf 139650057658420) (lf 10671480967) (lf 10671480967)) (node (lf 26941189316623) (lf 139651668508748) (lf 26941189316623) (lf 26941189316623)) (node (lf 8117504253868195217548) (lf 6789032397843495747592) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315529777) (lf 936838887815544864) (lf 7315529777) (lf 7315529777))) (node (node (lf 1237015) (lf 1008916277894905880) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 1130537656016338952) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 8560181037701221892104) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089211) (lf 8560081973902582349860) (lf 2089211) (lf 2089211))) (node (node (lf 221203) (lf 864791194616905758) (lf 221203) (lf 221203)) (node (lf 12685058221) (lf 1130531059885998102) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 1062926485121859596) (lf 6376054815) (lf 6376054815)) (node (lf 3375405) (lf 9076680890955053170744) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13356032135) (lf 105563585798172) (lf 13356032135) (lf 13356032135)) (node (lf 12416491657) (lf 1144031964773924910) (lf 12416491657) (lf 12416491657)) (node (lf 57730333810761) (lf 1130512371275055172) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449976939) (lf 8707691946493453205524) (lf 7449976939) (lf 7449976939))) (node (node (lf 3288604685) (lf 16913006659) (lf 3288604685) (lf 3288604685)) (node (lf 8781505959783715651750) (lf 1135024767264014408) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065159878) (lf 9002677715489687502856) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 139104664576213) (lf 1044931877552914464) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118208171548823) (lf 6641602571436743295004) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651826838) (lf 1130512367516958732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 639588115048153100) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293443) (lf 936838888352776228) (lf 3293443) (lf 3293443))) (node (node (lf 990895282651873420) (lf 1008922875367424030) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325175) (lf 138004279394336) (lf 17114325175) (lf 17114325175)) (node (lf 15101296848) (lf 828740400520101902) (lf 15101296848) (lf 15101296848)) (node (lf 3408183) (lf 9076861034940148318264) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 8707755023276515573828) (lf 155655)) (node (lf 86441664234464075638292494) (lf 1144031963700183070) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 106115557171377) (lf 138005084799008) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876163) (lf 1044913185855111182) (lf 1876163) (lf 1876163))) (node (node (lf 10268778631) (lf 918841536836894748) (lf 10268778631) (lf 10268778631)) (node (lf 15637815433) (lf 1135007173735530548) (lf 15637815433) (lf 15637815433)) (node (lf 114912455614661) (lf 1044942876092203076) (lf 114912455614661) (lf 114912455614661)) (node (lf 15772246187) (lf 9076680871163843870740) (lf 15772246187) (lf 15772246187))) (node (node (lf 5436219401) (lf 123158994116684) (lf 5436219401) (lf 5436219401)) (node (lf 1450033) (lf 1008922878454431820) (lf 1450033) (lf 1450033)) (node (lf 1071978770662473870) (lf 9076473698983914684424) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1135041812513980628) (lf 882806686598234144) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 100615985488007) (lf 1135001674566696988) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825639449) (lf 1130531059214909452) (lf 3825639449) (lf 3825639449)) (node (lf 5973401625) (lf 7674512144379207122956) (lf 5973401625) (lf 5973401625)) (node (lf 3514795) (lf 8707908128071660404772) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3440973) (lf 9003083072441500418116) (lf 1597587)) (node (lf 1351843) (lf 864791195556429868) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 792724804284579878) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 7305739393590442262542) (lf 7315693637) (lf 7315693637))) (node (node (lf 3020005387) (lf 138549405138974) (lf 3020005387) (lf 3020005387)) (node (lf 8633859947400709554314) (lf 138553498959924) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679563) (lf 1130534361642156102) (lf 1679563) (lf 1679563)) (node (lf 1135037413930401964) (lf 82469277925398) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 29139004497941) (lf 17047716003) (lf 29139004497941) (lf 29139004497941)) (node (lf 8929043885775664726162) (lf 698136016694919176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 6789149491433807593480) (lf 14430134419) (lf 14430134419)) (node (lf 1144050111280234678) (lf 1044943972181000224) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 31337759301641) (lf 7527172387765978988572) (lf 31337759301641) (lf 31337759301641)) (node (lf 1007679) (lf 1130531059349127182) (lf 1007679) (lf 1007679)) (node (lf 2056413) (lf 6493992581253686394892) (lf 2056413) (lf 2056413)) (node (lf 3408153) (lf 828759094365454384) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000375941) (lf 3309923) (lf 8707908152260916215888) (lf 10000375941)) (node (lf 99517413499013) (lf 1008923975818592300) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027664485213765386246) (lf 1130511270421233712) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449944167) (lf 1107963581578280974) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828892453707914) (lf 900827139535339566) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 130304007577765) (lf 1135024766056054838) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 1130534363923857512) (lf 114912724082829) (lf 114912724082829)) (node (lf 909417) (lf 8560181045397803286550) (lf 909417) (lf 909417))) (node (node (lf 117108257235077) (lf 864790094702608408) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322458773) (lf 1130512367248523272) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364932) (lf 828737104132898824) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 958521) (lf 1108013059601661984) (lf 958521) (lf 958521))) (node (node (lf 101715094462613) (lf 7527046288075924013086) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056363) (lf 1130531059751780372) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 8560172032700990390284) (lf 15101305045) (lf 15101305045)) (node (lf 3178789) (lf 1071953475720118320) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764917767) (lf 918841536568459288) (lf 9076897092324469669996) (lf 4764917767)) (node (lf 11208532105) (lf 123158188638254) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874311) (lf 1130512370469748792) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 6125057704176870785044) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288457229) (lf 139651064447030) (lf 3288457229) (lf 3288457229)) (node (lf 91276186993368266130636814) (lf 138552827969622) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027415695) (lf 639585916024897544) (lf 14027415695) (lf 14027415695)) (node (lf 111830139851395719213236274) (lf 828753594659684384) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 47832447000599) (lf 1135024764042788888) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505339063) (lf 1130484879725854732) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164807) (lf 8707800026287440527368) (lf 135804116164807) (lf 135804116164807)) (node (lf 1139548161054703836) (lf 7305739405685070168100) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1286173) (lf 963875883977457694) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 96767425511456) (lf 16980091037) (lf 16980091037)) (node (lf 1827031) (lf 6051198666989325418510) (lf 1827031) (lf 1827031)) (node (lf 3359023) (lf 9076689898154307928120) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 8560226106682844512324) (lf 1138821)) (node (lf 105014031999119) (lf 864786797509853228) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115624304816) (lf 138005219033120) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892547) (lf 6789140487533087719438) (lf 1892547) (lf 1892547))) (node (node (lf 13490135177) (lf 138549405122588) (lf 13490135177) (lf 13490135177)) (node (lf 1044931881714614408) (lf 139650863104052) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912455614601) (lf 1071964473856475204) (lf 114912455614601) (lf 114912455614601)) (node (lf 59930564993069) (lf 9002947938064399990804) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10035389090458612383752) (lf 138552693514324) (lf 10035389090458612383752) (lf 10035389090458612383752)) (node (lf 401453) (lf 139653010784332) (lf 401453) (lf 401453)) (node (lf 663625) (lf 891787497707929608) (lf 663625) (lf 663625)) (node (lf 1135041811574325428) (lf 1044936275599491104) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7895918115861830975622) (lf 1135002774078341148) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526455) (lf 1130538755796418572) (lf 12953526455) (lf 12953526455)) (node (lf 12691760790363645214744) (lf 8707538819708075819020) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260681) (lf 9076590809066900946982) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 1044943972181147718) (lf 1409359877)) (node (lf 1351717) (lf 138551351410732) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 891803996086911014) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 9076626824669780443150) (lf 6778560549) (lf 6778560549))) (node (node (lf 5167751181) (lf 783720904101576748) (lf 5167751181) (lf 5167751181)) (node (lf 59926672416805) (lf 918839889314283574) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 1044949473161969744) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 738672808166719510) (lf 7449927727) (lf 7449927727))) (node (node (lf 83417800140907063963435012) (lf 7379400274593406222360) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538930286629) (lf 85221278220296) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972254741) (lf 7231916385199915925512) (lf 48933972254741) (lf 48933972254741)) (node (lf 974965) (lf 1107994367903711264) (lf 974965) (lf 974965))) (node (node (lf 31338296188949) (lf 1144024266984456220) (lf 31338296188949) (lf 31338296188949)) (node (lf 1548467) (lf 85222083526676) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 7674638245168773726220) (lf 2056415) (lf 2056415)) (node (lf 3375389) (lf 882802289893998640) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 1071984262045827160) (lf 13221666949)) (node (lf 30239724199943) (lf 139654889570348) (lf 30239724199943) (lf 30239724199943)) (node (lf 14430052551) (lf 96767425839152) (lf 14430052551) (lf 14430052551)) (node (lf 7449927751) (lf 9003074035555431710734) (lf 7449927751) (lf 7449927751))) (node (node (lf 3154239499) (lf 123156979802158) (lf 3154239499) (lf 3154239499)) (node (lf 6936768500368374268044) (lf 139654889652278) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 1099008061853302892) (lf 130306155323589) (lf 130306155323589)) (node (lf 909361) (lf 1107967979624792086) (lf 909361) (lf 909361))) (node (node (lf 117110136348821) (lf 7896026202248525037592) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 1044920334828765192) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 7674728314962298044424) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 860249) (lf 6789149506826970382372) (lf 860249) (lf 860249))) (node (node (lf 101165338640532) (lf 1135002774212558878) (lf 101165338640532) (lf 101165338640532)) (node (lf 4094074925) (lf 1130494776001740822) (lf 4094074925) (lf 4094074925)) (node (lf 14832804045) (lf 8560181039900245147660) (lf 14832804045) (lf 14832804045)) (node (lf 3309861) (lf 9076861030542101807152) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 139648916717592) (lf 11208302727) (lf 11208302727)) (node (lf 15637815463) (lf 7822320302841473335342) (lf 15637815463) (lf 15637815463)) (node (lf 57729259986953) (lf 1130531062167699512) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 738671708655091732) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5435940873) (lf 116561320345684) (lf 5435940873) (lf 5435940873)) (node (lf 91277957943850287122137102) (lf 17047716032) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040845521) (lf 8781289765007005958152) (lf 16040845521) (lf 16040845521)) (node (lf 16577880275) (lf 1098969576328445984) (lf 16577880275) (lf 16577880275))) (node (node (lf 84023517438318590189256710) (lf 6346391615862070296604) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135801968418967) (lf 1130494775330652172) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 1071931485487562760) (lf 135804116066455) (lf 135804116066455)) (node (lf 9335178535360133824700) (lf 8707691955289546227748) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85837127663781805736280084) (lf 7527172388865490616350) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228243487) (lf 138001057775648) (lf 4228243487) (lf 4228243487)) (node (lf 1826975) (lf 6493929531958414721038) (lf 1826975) (lf 1826975)) (node (lf 3506479) (lf 1062950674377670712) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 1062957271447437380) (lf 1138823)) (node (lf 999903581552459918) (lf 1135002775152082988) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 581699) (lf 882795697320525860) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 9002749776382260445198) (lf 1925283) (lf 1925283))) (node (node (lf 9597722763) (lf 774708756708950046) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 1135017069340327988) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 1130517868967493702) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900154029) (lf 8707908119275567382548) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10134659219) (lf 139652338729027) (lf 10134659219) (lf 10134659219)) (node (lf 12953460909) (lf 139654889898068) (lf 12953460909) (lf 12953460909)) (node (lf 123709085556937) (lf 1062924286098145288) (lf 123709085556937) (lf 123709085556937)) (node (lf 140204310421719) (lf 891820483057057824) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7896026205551422750854) (lf 1144013271868014620) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288703129) (lf 747682759824424974) (lf 106115288703129) (lf 106115288703129)) (node (lf 778323) (lf 828739301008474124) (lf 778323) (lf 778323)) (node (lf 3162383) (lf 1044926379995103270) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630618117) (lf 3408215) (lf 1107994367903858758) (lf 4630618117)) (node (lf 10773348927599370608674) (lf 1135017068803457068) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412670172896167502018) (lf 1130531060959739942) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 9002893891570336563214) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479093899) (lf 900814494413422636) (lf 112710479093899) (lf 112710479093899)) (node (lf 90671650296583557193433100) (lf 138551351492662) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928551661581) (lf 127553751547992) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773452463) (lf 7305703369191469744150) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516071190675) (lf 7379409281792660979736) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987297813) (lf 1130494775062216712) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 8560081958509419560968) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974953) (lf 127550328864800) (lf 974953) (lf 974953))) (node (node (lf 48932092846101) (lf 1008922875233206300) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564851) (lf 792718756500865044) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 7305739392490930634764) (lf 1728667) (lf 1728667)) (node (lf 3490077) (lf 7674737344151785357360) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1108015258624950360) (lf 1006706695)) (node (lf 10847144907794593103878) (lf 864791195690647598) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503909063) (lf 1062946279485440048) (lf 15503909063) (lf 15503909063)) (node (lf 6912794663) (lf 738671705165398036) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911371) (lf 123157383241780) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709974640019669132) (lf 139651400073288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 1130538762775740532) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315726385) (lf 792723697592205344) (lf 7315726385) (lf 7315726385))) (node (node (lf 7822230218758660702340) (lf 138551351246872) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772698647) (lf 1071941932593037320) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 9002893888271801679880) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007731) (lf 7305703376888051138596) (lf 1007731) (lf 1007731))) (node (node (lf 1269787) (lf 1008905283181117470) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 1130504671606538262) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 8707800028486463782924) (lf 14832738461) (lf 14832738461)) (node (lf 3260711) (lf 8560172056890246201400) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355835527) (lf 878296495806578716) (lf 13355835527) (lf 13355835527)) (node (lf 12416589989) (lf 1008922876441165870) (lf 12416589989) (lf 12416589989)) (node (lf 57730333745221) (lf 1130537659237564472) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257865) (lf 7231952420594004721684) (lf 15638257865) (lf 15638257865))) (node (node (lf 2214699017) (lf 15033958467) (lf 2214699017) (lf 2214699017)) (node (lf 131403384971407) (lf 1135023667752370248) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040681615) (lf 6789068426640514777096) (lf 16040681615) (lf 16040681615)) (node (lf 7852679221) (lf 891809487940616224) (lf 7852679221) (lf 7852679221))) (node (node (lf 118207768879251) (lf 1008893188418813980) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925158) (lf 882790748511567884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108003719927611542) (lf 8781713103371979554824) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9408965512754617893054) (lf 8560172045895129923620) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 846763051944411276) (lf 1144024267118673950) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114341567) (lf 114359611818016) (lf 17114341567) (lf 17114341567)) (node (lf 15101313244) (lf 738668406630514702) (lf 15101313244) (lf 15101313244)) (node (lf 3506485) (lf 9003056044246666379320) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 8707908145663846449220) (lf 1204363)) (node (lf 2214846489) (lf 7822230229749414133804) (lf 2214846489) (lf 2214846489)) (node (lf 1630403) (lf 1044925283906158628) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 6789194530728616263694) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 900827138461597726) (lf 13624270987) (lf 13624270987)) (node (lf 11745468587) (lf 1135019268363616308) (lf 11745468587) (lf 11745468587)) (node (lf 8560226109437932765320) (lf 1130531063107223622) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127393965) (lf 792716001010778134) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161207443) (lf 16913268931) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 17047716064) (lf 12282405043) (lf 12282405043)) (node (lf 5704933395) (lf 7674584199774221926408) (lf 5704933395) (lf 5704933395)) (node (lf 140204310192311) (lf 1062957271447273504) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 48929945346069) (lf 954868684588482588) (lf 48929945346069) (lf 48929945346069)) (node (lf 516157) (lf 891797947900542990) (lf 516157) (lf 516157)) (node (lf 104576584825608356753915930) (lf 1062926485121400844) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3457297) (lf 9076861025044543668262) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 9076861042636729712710) (lf 9463472261)) (node (lf 11611185285) (lf 1135019267826745388) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172895966150788) (lf 1130538757541249062) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 9002902898769591320590) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552966797) (lf 123158389948460) (lf 112711552966797) (lf 112711552966797)) (node (lf 90673421238059478307602444) (lf 1144024268729286710) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947084) (lf 138004682096728) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976937) (lf 7305793441184017317910) (lf 7449976937) (lf 7449976937))) (node (node (lf 86321931657349) (lf 7527046284777389129752) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322573461) (lf 1130504670667014152) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470319253) (lf 9076590792574226530312) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986815033) (lf 135247849783328) (lf 7986815033) (lf 7986815033))) (node (node (lf 48932092846089) (lf 138553498763292) (lf 48932092846089) (lf 48932092846089)) (node (lf 1466539) (lf 891797948303196180) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 8707691942095406694412) (lf 1810525) (lf 1810525)) (node (lf 3440927) (lf 936845485422542896) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543626759) (lf 774708756306296856) (lf 9076861061328427384936) (lf 1543626759)) (node (lf 15503646887) (lf 1135007173332877358) (lf 15503646887) (lf 15503646887)) (node (lf 48933166964805) (lf 1107982275759226928) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 1044916484389994516) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745353871) (lf 139650056871988) (lf 11745353871) (lf 11745353871)) (node (lf 61026184060967) (lf 123159530963028) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898132620) (lf 7674476113383164837896) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 860241) (lf 90165859352608) (lf 860241) (lf 860241))) (node (node (lf 30238247673875) (lf 1135017067461279768) (lf 30238247673875) (lf 30238247673875)) (node (lf 65424633159703) (lf 1107970729612066824) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 8707754990291166740488) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056435) (lf 8781442902787499622436) (lf 2056435) (lf 2056435))) (node (node (lf 1286299) (lf 1144014371513876510) (lf 1286299) (lf 1286299)) (node (lf 12685058205) (lf 1062934734277804054) (lf 12685058205) (lf 12685058205)) (node (lf 15101321431) (lf 1107962482066653196) (lf 15101321431) (lf 15101321431)) (node (lf 3391789) (lf 891813887195267128) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122313) (lf 900809546141335580) (lf 1122313) (lf 1122313)) (node (lf 15637880997) (lf 138553498910766) (lf 15637880997) (lf 15637880997)) (node (lf 48933703852041) (lf 936856485035114564) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 9002839851673342902292) (lf 16040960235) (lf 16040960235))) (node (node (lf 5436088333) (lf 17047224387) (lf 5436088333) (lf 5436088333)) (node (lf 8781442908838841073806) (lf 1144031966518755400) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 999913480043151502) (lf 675614713043927048) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 139104664576181) (lf 1062946276330831904) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118207768879239) (lf 864785696924467228) (lf 118207768879239) (lf 118207768879239)) (node (lf 1515577) (lf 936833944040112140) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 6051171644292049518604) (lf 5973401685) (lf 5973401685)) (node (lf 3326211) (lf 8560226089090658467876) (lf 3326211) (lf 3326211))) (node (node (lf 8117414155484147122316) (lf 1135023664933797918) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819226783) (lf 129752774836256) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 882783596853854222) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424567) (lf 9076897063737167347768) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155659) (lf 3473723) (lf 9002902928456405270596) (lf 155659)) (node (lf 86441664369572614550798358) (lf 138553498779678) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 869299194305118384) (lf 135247849324571) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876131) (lf 1107963581577822222) (lf 1876131) (lf 1876131))) (node (node (lf 13490004103) (lf 954848888547205148) (lf 13490004103) (lf 13490004103)) (node (lf 15637880969) (lf 1144014372990271540) (lf 15637880969) (lf 15637880969)) (node (lf 128106595147973) (lf 1130531062973005892) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 891794095985967124) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5436219425) (lf 138552156643404) (lf 5436219425) (lf 5436219425)) (node (lf 3288719405) (lf 1135023668020805708) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 792708304429383688) (lf 1712209) (lf 1712209)) (node (lf 1135041812513980596) (lf 891813885987192864) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118208171532423) (lf 1144008873821437980) (lf 118208171532423) (lf 118208171532423)) (node (lf 1405154423445291032) (lf 1062934733606715404) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 5973385289) (lf 666609716570521612) (lf 5973385289) (lf 5973385289)) (node (lf 3547567) (lf 9076843009546522525732) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 936857580050448454) (lf 7158066364012550996100)) (node (lf 1368227) (lf 1144014372453400620) (lf 1368227) (lf 1368227)) (node (lf 55531042086981) (lf 1130504672680280102) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693605) (lf 828740402667782158) (lf 7315693605) (lf 7315693605))) (node (node (lf 3020005381) (lf 138549068849182) (lf 3020005381) (lf 3020005381)) (node (lf 1417261) (lf 139653010587700) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 1130538759688732742) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413527748780) (lf 1044917583901622294) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 46731190542357) (lf 17047715907) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 698139315229851656) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 7305658325498614562824) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1112522164304265398) (lf 1062958370958917664) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 48929945346057) (lf 7822320292945868685340) (lf 48929945346057) (lf 48929945346057)) (node (lf 417835) (lf 1062934733740933134) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 738667310608580620) (lf 1810587) (lf 1810587)) (node (lf 3424537) (lf 8707691961886615994416) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074117765) (lf 3342691) (lf 9003074071839315427408) (lf 11074117765)) (node (lf 125906229502117) (lf 1135024765384966188) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736542807803314182) (lf 891809493645049904) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274567) (lf 8707908115977032499214) (lf 7047274567) (lf 7047274567))) (node (node (lf 7527046286980775231620) (lf 918841538044854318) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915728511117) (lf 1144031965310795830) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713566560397) (lf 1130537662458789992) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449944145) (lf 9076689879462610255894) (lf 7449944145) (lf 7449944145))) (node (node (lf 117110136316053) (lf 7379508360984463310872) (lf 117110136316053) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 936833943771676680) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 990909030104334484) (lf 8707691939896383438856) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7852597337) (lf 1108015258624950304) (lf 7852597337) (lf 7852597337))) (node (node (lf 101715094462601) (lf 1008900885134540830) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056347) (lf 1062934734143586324) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 9076680866765797359628) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 1098975073886994480) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 954852741401444376) (lf 4765048839) (lf 4765048839)) (node (lf 15637733541) (lf 138551351427118) (lf 15637733541) (lf 15637733541)) (node (lf 44535120453641) (lf 936849887965347896) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 6493992585651732906004) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435940877) (lf 109964250579016) (lf 5435940877) (lf 5435940877)) (node (lf 91277957943850287122169894) (lf 139652339597398) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966988999) (lf 6493893499862860808200) (lf 14966988999) (lf 14966988999)) (node (lf 16577896691) (lf 891803990382395424) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650327059) (lf 138553498730520) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669479) (lf 85221546655756) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 9002947931467330224136) (lf 118211661586583) (lf 118211661586583)) (node (lf 1139548161054703804) (lf 7674674287159932289060) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 18143888187405) (lf 123158188507166) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 101158828113947) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 6493920524759159963662) (lf 17114587351) (lf 17114587351)) (node (lf 3408175) (lf 936849883469054008) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 8707800059272789360708) (lf 1204357)) (node (lf 122606218043535) (lf 7527055302971760164908) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115624272048) (lf 747687708499165220) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892515) (lf 7305649321597894688782) (lf 1892515) (lf 1892515))) (node (node (lf 900803497552822404) (lf 138548934631452) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1044936279761125512) (lf 7527172400960118521908) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128106595147913) (lf 1130537660042870852) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315497005) (lf 1044916484390453268) (lf 7315497005) (lf 7315497005))) (node (node (lf 10035389090458612367368) (lf 138552692867139) (lf 10035389090458612367368) (lf 10035389090458612367368)) (node (lf 11879702701) (lf 139654889832524) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 936823494652723208) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 1062950674377408544) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900690) (lf 7379508363183486566428) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719513) (lf 698139315632504846) (lf 106115288719513) (lf 106115288719513)) (node (lf 778333) (lf 9076473701182937939980) (lf 778333) (lf 778333)) (node (lf 3293449) (lf 8707691956389057855526) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3473749) (lf 1062958370959065158) (lf 2483101701)) (node (lf 29140078338053) (lf 139650863038508) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681115941660810297348) (lf 1130512369261789222) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 7305793436785970806798) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217805837) (lf 878297596391964716) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416781) (lf 954868686333313078) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162629) (lf 1130531063778312272) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718443) (lf 8560027923010472411158) (lf 17114718443) (lf 17114718443))) (node (node (lf 83418980840616371656237074) (lf 1008892088638734360) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 31339638464533) (lf 738675560167014408) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 7305703361494888349704) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913385) (lf 1044949469739221024) (lf 7986913385) (lf 7986913385))) (node (node (lf 48930482233365) (lf 1008918477186629660) (lf 48930482233365) (lf 48930482233365)) (node (lf 1548459) (lf 137998641659924) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 792710506137124876) (lf 1826971) (lf 1826971)) (node (lf 3391773) (lf 8560172052492199690288) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3539315) (lf 1099005860212703320) (lf 13221798021)) (node (lf 56628540203047) (lf 7822230230848925761582) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503794375) (lf 138000521166896) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 9076861011850404134926) (lf 7449927719) (lf 7449927719))) (node (node (lf 3154239495) (lf 123158389964846) (lf 3154239495) (lf 3154239495)) (node (lf 8707709976289488486564) (lf 963880284305670216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 1130537662727225452) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449747505) (lf 9076843001849941131286) (lf 7449747505) (lf 7449747505))) (node (node (lf 6641530511650192507012) (lf 1008906382290108440) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857884217955877012) (lf 1130531058946473992) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653250196) (lf 882780299661443080) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 860217) (lf 747687704002871332) (lf 860217) (lf 860217))) (node (node (lf 828746454143238280) (lf 1144009973467299870) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094074909) (lf 792718756635082774) (lf 4094074909) (lf 4094074909)) (node (lf 16980353237) (lf 8707754992490189996044) (lf 16980353237) (lf 16980353237)) (node (lf 3326245) (lf 7305793459875714990136) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 139648177823768) (lf 13355786375) (lf 13355786375)) (node (lf 12416508041) (lf 1135017068937674798) (lf 12416508041) (lf 12416508041)) (node (lf 48933703852101) (lf 1062950677531951160) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908841) (lf 747678907909849108) (lf 1908841) (lf 1908841))) (node (node (lf 3288604687) (lf 117660629778499) (lf 3288604687) (lf 3288604687)) (node (lf 97318524510351) (lf 7822338331533634011208) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966988943) (lf 9002650693891923230728) (lf 14966988943) (lf 14966988943)) (node (lf 16577880243) (lf 1107976775717404704) (lf 16577880243) (lf 16577880243))) (node (node (lf 84023517546404981246148614) (lf 6641539521041959993372) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505322663) (lf 792718755963994124) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951430) (lf 1098953083654438920) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1148555360443678942) (lf 9076626836764408348708) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 85837127663781805736280076) (lf 7822320294045380313118) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953575607) (lf 107762541953056) (lf 12953575607) (lf 12953575607)) (node (lf 17114587295) (lf 7305586271203111387150) (lf 17114587295) (lf 17114587295)) (node (lf 3375413) (lf 1098979471933505592) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1071964470836396100) (lf 1204359)) (node (lf 8191210140077751713934) (lf 1144009974406823980) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 614467) (lf 891802896575283236) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 9076536752677232869390) (lf 1990851) (lf 1990851))) (node (node (lf 11476770955) (lf 105563720015902) (lf 11476770955) (lf 11476770955)) (node (lf 3154485291) (lf 1144024268595068980) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035209) (lf 108862053744710) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127590605) (lf 9003056024455457079316) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013707411) (lf 16913268771) (lf 12013707411) (lf 12013707411)) (node (lf 105564995961004) (lf 138553499238486) (lf 105564995961004) (lf 105564995961004)) (node (lf 123159329734856) (lf 1107960283042938888) (lf 123159329734856) (lf 123159329734856)) (node (lf 140204310421687) (lf 936856480001851424) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1253401) (lf 1144014371379658780) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 792718756098211854) (lf 12416622745) (lf 12416622745)) (node (lf 778315) (lf 882782497342226444) (lf 778315) (lf 778315)) (node (lf 3375377) (lf 1071947978161979430) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3424599) (lf 8707908146763358076998) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 1144024268058198060) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7822338331541218279556) (lf 1062940781927301158) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 9076680867865308987406) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049477) (lf 918828892922937388) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238059478307651620) (lf 139650863120438) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114947140) (lf 138004279394392) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911023) (lf 792716003695263766) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108257235091) (lf 1008893188150378520) (lf 117108257235091) (lf 117108257235091)) (node (lf 93089501971846011145191444) (lf 792718755695558664) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400518164) (lf 8707655911099364409352) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974937) (lf 129749620555808) (lf 974937) (lf 974937))) (node (node (lf 31338296188937) (lf 1135023664799580188) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564843) (lf 1130504671472320532) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 7674674273965792755724) (lf 2056395) (lf 2056395)) (node (lf 3522845) (lf 891809489148756016) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 1108019656671527000) (lf 1543577607)) (node (lf 10847144912192639614982) (lf 7379517380278345973806) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486466154191170060422) (lf 1071953478740197424) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118569510) (lf 792714901499150356) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10671480971) (lf 138550546030644) (lf 10671480971) (lf 10671480971)) (node (lf 8707709976289488437388) (lf 123158994092108) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 630578716770140168) (lf 130305886822541) (lf 130305886822541)) (node (lf 893009) (lf 828752495148040224) (lf 893009) (lf 893009))) (node (node (lf 7822230220957683957892) (lf 139650862874648) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424767508519) (lf 1130534357481406472) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254295) (lf 7674737322161552801800) (lf 65426915254295) (lf 65426915254295)) (node (lf 1007723) (lf 7674638258362913259556) (lf 1007723) (lf 1007723))) (node (node (lf 237595) (lf 1135006072747491358) (lf 237595) (lf 237595)) (node (lf 12953559197) (lf 1130512368188047382) (lf 12953559197) (lf 12953559197)) (node (lf 16980353181) (lf 8781587004781436207116) (lf 16980353181) (lf 16980353181)) (node (lf 3309863) (lf 8707746009480191049784) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 783715955829489692) (lf 11208417415) (lf 11208417415)) (node (lf 11879620745) (lf 1135023666007539758) (lf 11879620745) (lf 11879620745)) (node (lf 48933166948361) (lf 1130538758749208632) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241481) (lf 7305739396888977145876) (lf 15638241481) (lf 15638241481))) (node (node (lf 3288440841) (lf 15033983168) (lf 3288440841) (lf 3288440841)) (node (lf 131403384938639) (lf 1144030867007111240) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966907023) (lf 666607517547266056) (lf 14966907023) (lf 14966907023)) (node (lf 7852564533) (lf 936845484885409824) (lf 7852564533) (lf 7852564533))) (node (node (lf 87421443301511) (lf 1134993977985187868) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651925142) (lf 1130511268005314572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553853078) (lf 9003074032256896827400) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3162371) (lf 891802892078989348) (lf 3162371) (lf 3162371))) (node (node (lf 990878240020267148) (lf 1008918477320847390) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292335) (lf 10402594848) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095056) (lf 747675606019473422) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522869) (lf 9076843020541638803512) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335435) (lf 3424585) (lf 9076843027138708570180) (lf 1335435)) (node (lf 2214830105) (lf 1008905284120641580) (lf 2214830105) (lf 2214830105)) (node (lf 1663171) (lf 1062939682415673380) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 792711605648752654) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624500363) (lf 918841536971112478) (lf 13624500363) (lf 13624500363)) (node (lf 11611234443) (lf 1135023666410192948) (lf 11611234443) (lf 11611234443)) (node (lf 1044945627757707400) (lf 1062958374113345606) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1135037413930598604) (lf 828744798566613014) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14161436819) (lf 17047486499) (lf 14161436819) (lf 14161436819)) (node (lf 12148170899) (lf 129752774959212) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 8707601867903835865096) (lf 14430150867) (lf 14430150867)) (node (lf 135805189939383) (lf 1107993268392067104) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 18143619768329) (lf 123158188490780) (lf 18143619768329) (lf 18143619768329)) (node (lf 499755) (lf 936833944174329870) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 1071933684510359564) (lf 1827037) (lf 1827037)) (node (lf 3358995) (lf 7231952435987167510576) (lf 3358995) (lf 3358995)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 1044949469739286608) (lf 10000343173)) (node (lf 15369347237) (lf 1144026467081486380) (lf 15369347237) (lf 15369347237)) (node (lf 1630279) (lf 828759098861748272) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 9076689875064563744782) (lf 16443547813) (lf 16443547813))) (node (node (lf 774704907278172292) (lf 138550009159724) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318390292621) (lf 1144026467752575030) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114897932) (lf 138005219033176) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909421) (lf 882787996242837526) (lf 909421) (lf 909421))) (node (node (lf 99516339658901) (lf 1135001674298261528) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 882790748243132424) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 7231952413996934955016) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986683961) (lf 1062977062656868384) (lf 7986683961) (lf 7986683961))) (node (node (lf 84628054252200188107210772) (lf 139653010391068) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1466523) (lf 936833944576983060) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 8781478918390379118604) (lf 6241820749) (lf 6241820749)) (node (lf 3473695) (lf 9002947953457562779696) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617368583) (lf 105563317362712) (lf 9076897090125446414440) (lf 2617368583)) (node (lf 8486322024707295297670) (lf 1144014372587618350) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 1130538758212337712) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 1062930883167911956) (lf 15638257831) (lf 15638257831))) (node (node (lf 783713206178758790) (lf 963877534855512118) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026184060943) (lf 138552693751892) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854107422429315212) (lf 630578720528236552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 860209) (lf 1044925280483049504) (lf 860209) (lf 860209))) (node (node (lf 47830433718291) (lf 1144024266716020760) (lf 47830433718291) (lf 47830433718291)) (node (lf 93696104730989123407855638) (lf 1130538755527983112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 9002902895471056437256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056427) (lf 9002803831672416895012) (lf 2056427) (lf 2056427))) (node (node (lf 1302683) (lf 900825489194156062) (lf 1302683) (lf 1302683)) (node (lf 16980091061) (lf 1130534358420930582) (lf 16980091061) (lf 16980091061)) (node (lf 1843423) (lf 8707908114877520871436) (lf 1843423) (lf 1843423)) (node (lf 3440941) (lf 8560181064089500958776) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1677795335) (lf 900805692213452828) (lf 1677795335) (lf 1677795335)) (node (lf 15637717129) (lf 139653010538542) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874249) (lf 1130517868833275972) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 7305793440084505690132) (lf 15906726091) (lf 15906726091))) (node (node (lf 5436219405) (lf 918844280247222339) (lf 5436219405) (lf 5436219405)) (node (lf 8781505959783715651726) (lf 138553499123784) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071971074081079438) (lf 6124994647185017716744) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 139104664461525) (lf 1071953475719790624) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118209782161559) (lf 7379472334386467536924) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772813337) (lf 85221547114508) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106603545) (lf 666609712812425228) (lf 48934106603545) (lf 48934106603545)) (node (lf 3350935) (lf 1044925280483475492) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 1144030864188538910) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 138004547862560) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 891790796242812942) (lf 1892581) (lf 1892581)) (node (lf 3178809) (lf 7674737355146901635140) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 9076689904751377694788) (lf 77978150488493595035746308)) (node (lf 86441664369572614550798350) (lf 139653010407454) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 869299194305118384) (lf 135250333057056) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925351) (lf 6125057700878335901710) (lf 1925351) (lf 1925351))) (node (node (lf 10268778629) (lf 123156242333724) (lf 10268778629) (lf 10268778629)) (node (lf 828759099600830600) (lf 123158188687412) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 110514274869385) (lf 1062957274601717828) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 8560181044298291658772) (lf 1941613) (lf 1941613))) (node (node (lf 10035244966473235529736) (lf 139651667558467) (lf 10035244966473235529736) (lf 10035244966473235529736)) (node (lf 3288719405) (lf 1135024767532449868) (lf 3288719405) (lf 3288719405)) (node (lf 5436448841) (lf 828737101985218568) (lf 5436448841) (lf 5436448841)) (node (lf 1135041812513849524) (lf 936849882931986464) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118209782210711) (lf 7822203199355556839452) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719541) (lf 1071941932861472780) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973385241) (lf 7305586270103599759372) (lf 5973385241) (lf 5973385241)) (node (lf 3178761) (lf 9076861023945032040484) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3375445) (lf 8560226107782356140102) (lf 1089541)) (node (lf 1400995) (lf 918839888643194924) (lf 1400995) (lf 1400995)) (node (lf 46734412128261) (lf 882796796832153638) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564549) (lf 8560117990604973473806) (lf 7852564549) (lf 7852564549))) (node (node (lf 3020136461) (lf 139648916766750) (lf 3020136461) (lf 3020136461)) (node (lf 59926403964965) (lf 139654889635892) (lf 59926403964965) (lf 59926403964965)) (node (lf 1925323) (lf 114359611883600) (lf 1925323) (lf 1925323)) (node (lf 1957999) (lf 1107967979624333334) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 5829873772398985314328) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579237) (lf 1130484879457419272) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 8707610875103090622472) (lf 1744981) (lf 1744981)) (node (lf 1144050110474928310) (lf 1071965570347876384) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 48932092846103) (lf 1008916278163341340) (lf 48932092846103) (lf 48932092846103)) (node (lf 94905178124558540946620442) (lf 1071941932995690510) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 8560036924712169029644) (lf 1827027) (lf 1827027)) (node (lf 3473689) (lf 7305793455477668479024) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221601413) (lf 3424615) (lf 9076861048134287851600) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 138553498894380) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 1130512369932877872) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 8781695092272004923406) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828892453707908) (lf 123156979630115) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130304007577741) (lf 138553498976310) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 1130538761970434152) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449944113) (lf 9076734915458884042774) (lf 7449944113) (lf 7449944113))) (node (node (lf 99516339626117) (lf 1135006072344838168) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 85221278679048) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364884) (lf 9002839845076273135624) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852597305) (lf 1108016358136594464) (lf 7852597305) (lf 7852597305))) (node (node (lf 101715094446217) (lf 1135001674700914718) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227824150015983770) (lf 1071941933398343700) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980386013) (lf 7674737324360576057356) (lf 16980386013) (lf 16980386013)) (node (lf 3227941) (lf 1107982273275953200) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597689991) (lf 138549405089816) (lf 9597689991) (lf 9597689991)) (node (lf 12416589991) (lf 139650863054894) (lf 12416589991) (lf 12416589991)) (node (lf 57730333745223) (lf 1130517868027969592) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 6789140490831622602772) (lf 16577781927) (lf 16577781927))) (node (node (lf 2214715401) (lf 112163273834572) (lf 2214715401) (lf 2214715401)) (node (lf 91277957880799342247591950) (lf 16913268928) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16040730823) (lf 639585919782993928) (lf 16040730823) (lf 16040730823)) (node (lf 16443662547) (lf 936839987327189024) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447049751) (lf 139653010358296) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669463) (lf 738675560435449868) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 1044909887320686600) (lf 135804116164759) (lf 135804116164759)) (node (lf 1139548161054572732) (lf 828752497295687716) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 85835946946058649289785356) (lf 138551351296030) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4228309039) (lf 101165472088096) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 675618011578810382) (lf 14967038111) (lf 14967038111)) (node (lf 3440943) (lf 8707800052675719594040) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 9002947964452679057476) (lf 1335429)) (node (lf 999886538786652302) (lf 7822203208151649861676) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115490054320) (lf 792723704772952100) (lf 106115490054320) (lf 106115490054320)) (node (lf 1990891) (lf 738668410120208398) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 139648916750364) (lf 1006739467) (lf 1006739467)) (node (lf 1044936280432230536) (lf 7822320306140008218676) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 128107132035269) (lf 1130538759554515012) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127639757) (lf 1062930883168370708) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1543675923) (lf 139652204494915) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 138553499222100) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206733) (lf 74772696530952) (lf 15101206733) (lf 15101206733)) (node (lf 7986798647) (lf 1098979471933243424) (lf 7986798647) (lf 7986798647))) (node (node (lf 7896026202252887867526) (lf 7527082315773431414812) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 85221680873486) (lf 12416639129) (lf 12416639129)) (node (lf 761931) (lf 738667307118886924) (lf 761931) (lf 761931)) (node (lf 3326217) (lf 882796792335859750) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 1071965570348023878) (lf 4630585349)) (node (lf 55528894341157) (lf 7527172396562072010796) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943859833552900) (lf 936839992360697894) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 882783598196326414) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000834017453136196747268) (lf 810742501865848876) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59927477723173) (lf 963875885588070454) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535388872717) (lf 1062963871671484496) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943791) (lf 8781388851895389683734) (lf 16040943791) (lf 16040943791))) (node (node (lf 83418980840616371656237060) (lf 1134992878205108248) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64325255864357) (lf 1130493675550572552) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 7674638242969750470664) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913369) (lf 1062963868517138464) (lf 7986913369) (lf 7986913369))) (node (node (lf 31337759285257) (lf 1135019266753003548) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548443) (lf 738675560972320788) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 8707655913298387664908) (lf 1728715) (lf 1728715)) (node (lf 3440925) (lf 9002893910262034235440) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 1108013059601662040) (lf 7231862348606289805445)) (node (lf 10846928735012479320070) (lf 1008905284254859310) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490512007) (lf 1044931880975925296) (lf 13490512007) (lf 13490512007)) (node (lf 7986798663) (lf 675621310113693716) (lf 7986798663) (lf 7986798663))) (node (node (lf 3154370575) (lf 138550143377454) (lf 3154370575) (lf 3154370575)) (node (lf 8707655931444491223180) (lf 123158725656648) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960662733) (lf 1108015261108060268) (lf 130306960662733) (lf 130306960662733)) (node (lf 893033) (lf 9076861016248450646038) (lf 893033) (lf 893033))) (node (node (lf 7822122132367603810436) (lf 900825488791502872) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857885867424645268) (lf 1062934733338279944) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 8560172030501967134728) (lf 1761367) (lf 1761367)) (node (lf 729145) (lf 6789194542823244169252) (lf 729145) (lf 729145))) (node (node (lf 101165338640520) (lf 864790095105261598) (lf 101165338640520) (lf 101165338640520)) (node (lf 4094009373) (lf 792716006044074006) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 9076689873965052117004) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 7674728341350577111096) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134610055) (lf 139651064201240) (lf 10134610055) (lf 10134610055)) (node (lf 15637880999) (lf 1008918478394589230) (lf 15637880999) (lf 15637880999)) (node (lf 57729796874309) (lf 1130533261190987832) (lf 57729796874309) (lf 57729796874309)) (node (lf 860263) (lf 792714904183635988) (lf 860263) (lf 860263))) (node (node (lf 5436088335) (lf 15033958435) (lf 5436088335) (lf 5436088335)) (node (lf 97318524477583) (lf 1135019269705793608) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040730767) (lf 5534689829625983565832) (lf 16040730767) (lf 16040730767)) (node (lf 16309182643) (lf 828759092217905184) (lf 16309182643) (lf 16309182643))) (node (node (lf 84023517546408279848181766) (lf 864778000342958108) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135801968320663) (lf 828747552983023628) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917328870719638) (lf 1107960283043397640) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1148555360443547838) (lf 7305793448880598712356) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 85837127663780156267462668) (lf 1008916278297559070) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575599) (lf 108862053597216) (lf 12953575599) (lf 12953575599)) (node (lf 123709958095056) (lf 675618015336906766) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391797) (lf 1107986671322464312) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 1098986069003272260) (lf 1335431)) (node (lf 18144022470681) (lf 7379508371979579588652) (lf 18144022470681) (lf 18144022470681)) (node (lf 680003) (lf 1130512369127571492) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 6494001589552452780046) (lf 1990819) (lf 1990819))) (node (node (lf 13624254603) (lf 900809546275553310) (lf 13624254603) (lf 13624254603)) (node (lf 3154468875) (lf 7822338320538517733428) (lf 3154468875) (lf 3154468875)) (node (lf 1044949476249747652) (lf 138001997561926) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127590573) (lf 9076861015148939018260) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161191059) (lf 16913268899) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 139653010866262) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 6493992579054663139336) (lf 5839167571) (lf 5839167571)) (node (lf 140204310323415) (lf 107758045659168) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 18143619768341) (lf 900825489059938332) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526425) (lf 1130504671069667342) (lf 12953526425) (lf 12953526425)) (node (lf 1007711) (lf 76971719786508) (lf 1007711) (lf 1007711)) (node (lf 3408145) (lf 8707908129171172032550) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630683653) (lf 3539287) (lf 9076843028238220197958) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 7822338316140471222316) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412634141899923931268) (lf 1071947981182058534) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 891790797451083790) (lf 15906676933) (lf 15906676933))) (node (node (lf 112710479093893) (lf 918841537910636588) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421184014633310388236) (lf 1008916279908171830) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344237589254090412032012) (lf 129752774836312) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718383) (lf 9076590800270807924758) (lf 17114718383) (lf 17114718383))) (node (node (lf 99516339626131) (lf 1134993977716752408) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593337364) (lf 1130500272620437512) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319301) (lf 8781442887394336833544) (lf 134704470319301) (lf 134704470319301)) (node (lf 974905) (lf 130849266401312) (lf 974905) (lf 974905))) (node (node (lf 48930482233353) (lf 1144030864054321180) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564827) (lf 882790749048438804) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 828739303156154380) (lf 1663131) (lf 1663131)) (node (lf 3359007) (lf 8560181059691454447664) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 8781713156148537688168) (lf 2617319431)) (node (lf 12282355879) (lf 7896026214343152943150) (lf 12282355879) (lf 12282355879)) (node (lf 1646665) (lf 1098975076504469552) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 828743699054985236) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911367) (lf 138550545244212) (lf 96217938911367) (lf 96217938911367)) (node (lf 1433647) (lf 138552156880972) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 6493884492663606050824) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 892977) (lf 891802890870751264) (lf 892977) (lf 892977))) (node (node (lf 7822230220957885309060) (lf 7822320290746845429784) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65424767508503) (lf 1098963530357309448) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 891787498916200456) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072827) (lf 792723700276658212) (lf 2072827) (lf 2072827))) (node (node (lf 253979) (lf 1144013272002232350) (lf 253979) (lf 253979)) (node (lf 16980123837) (lf 137998776336406) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 1044912086343942156) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 9002893914660080746552) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355901063) (lf 878297595318222876) (lf 13355901063) (lf 13355901063)) (node (lf 15637815461) (lf 1135024765519183918) (lf 15637815461) (lf 15637815461)) (node (lf 57729259970569) (lf 891820488761327684) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 828743701202665492) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5435924489) (lf 16913006755) (lf 5435924489) (lf 5435924489)) (node (lf 7010555477762724118670) (lf 1008923977697640520) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040648847) (lf 8707529810309797806088) (lf 16040648847) (lf 16040648847)) (node (lf 7852433461) (lf 96762929217568) (lf 7852433461) (lf 7852433461))) (node (node (lf 100615985504407) (lf 1144001177239928860) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076626847213796245654) (lf 891797947766325260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 9076861008551869251592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3187075) (lf 8560181053094384680996) (lf 3187075) (lf 3187075))) (node (node (lf 990895282651873428) (lf 1135019266887221278) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819292319) (lf 127553751547936) (lf 12819292319) (lf 12819292319)) (node (lf 15101313232) (lf 792711602964267022) (lf 15101313232) (lf 15101313232)) (node (lf 3359031) (lf 9003074058645175894072) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597579) (lf 3457353) (lf 9003074065242245660740) (lf 1597579)) (node (lf 303139) (lf 1135006073687015468) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 1071946881670430756) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 9076590795872761413646) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 123156242350110) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15772000427) (lf 1144030865664933940) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249747592) (lf 1130533262130511942) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1135037413930598572) (lf 891795194289324054) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1220629) (lf 17047486531) (lf 1220629) (lf 1220629)) (node (lf 16308936883) (lf 698134917183275016) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 9002749773083725561864) (lf 14295916691) (lf 14295916691)) (node (lf 1144050111280365782) (lf 936857579513495584) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 31338296188951) (lf 138551351279644) (lf 31338296188951) (lf 31338296188951)) (node (lf 516147) (lf 85221681332238) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 1098955282677235724) (lf 1810643) (lf 1810643)) (node (lf 3277077) (lf 7305739412282139934768) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 1098992666073038928) (lf 11074084997)) (node (lf 12148056197) (lf 1008922876306948140) (lf 12148056197) (lf 12148056197)) (node (lf 56630687899719) (lf 1130504673351368752) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369543845) (lf 1044913185855569934) (lf 15369543845) (lf 15369543845))) (node (node (lf 918820095354028164) (lf 139649520787500) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 130304007577771) (lf 1135023666544410678) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082885) (lf 1062977065811017832) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976913) (lf 9076680872263355498518) (lf 7449976913) (lf 7449976913))) (node (node (lf 117108525703317) (lf 6715398552731947221016) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702591025317) (lf 1130511267736879112) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 7305739390291907379208) (lf 121510330671253) (lf 121510330671253)) (node (lf 958569) (lf 1071984262045827104) (lf 958569) (lf 958569))) (node (node (lf 84628054252200188107194376) (lf 139654889439260) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2056371) (lf 85222083985428) (lf 2056371) (lf 2056371)) (node (lf 6241820701) (lf 7305793435686459179020) (lf 6241820701) (lf 6241820701)) (node (lf 3490079) (lf 1044931877553242160) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764852231) (lf 900809545872900120) (lf 9003083094431732973676) (lf 4764852231)) (node (lf 11879637157) (lf 954868685796442158) (lf 11879637157) (lf 11879637157)) (node (lf 40136939708425) (lf 882806692436803640) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 1098959680723746836) (lf 16577847527) (lf 16577847527))) (node (node (lf 1006739465) (lf 139650191876150) (lf 1006739465) (lf 1006739465)) (node (lf 34637770711055) (lf 139652205379668) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027415751) (lf 8707493781512778776584) (lf 14027415751) (lf 14027415751)) (node (lf 7047094321) (lf 1098968476816801824) (lf 7047094321) (lf 7047094321))) (node (node (lf 30238650343447) (lf 1135019266484568088) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 698136016963354636) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511405016791359471638) (lf 936823495189987336) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 139104664527069) (lf 9076590807967389319204) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269907) (lf 918839887703670814) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 1130538756467507222) (lf 12684992669) (lf 12684992669)) (node (lf 17114603743) (lf 9003074034455920082956) (lf 17114603743) (lf 17114603743)) (node (lf 3457325) (lf 8707755016679445807160) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4899151881) (lf 900827138327379996) (lf 4899151881) (lf 4899151881)) (node (lf 12416589961) (lf 139654889586734) (lf 12416589961) (lf 12416589961)) (node (lf 57730333745161) (lf 107762542116932) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726059) (lf 882786896731209748) (lf 15906726059) (lf 15906726059))) (node (node (lf 3288604681) (lf 138551888470088) (lf 3288604681) (lf 3288604681)) (node (lf 8781505959783715618958) (lf 139653010751560) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065159822) (lf 7305586267904576503816) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 139104664461493) (lf 1098975073886666784) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615985488019) (lf 7527046286976412385308) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655861) (lf 137998105247756) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 7231790286609372577804) (lf 5973401673) (lf 5973401673)) (node (lf 3449251) (lf 1062939679261392932) (lf 3449251) (lf 3449251))) (node (node (lf 18144022421519) (lf 1008923974879068190) (lf 18144022421519) (lf 18144022421519)) (node (lf 17114325151) (lf 130852286480416) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 936826793187606542) (lf 1925349) (lf 1925349)) (node (lf 3211577) (lf 891820484265033796) (lf 3211577) (lf 3211577)))))))
set_option maxRecDepth 524288 in
private def p26505 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd442a78724a2cb20648ac8252a2c71e3c8b0c8091036441a327c4130c9e1544223515f87fe17b4108515d858a0af41e3515b906a205a3d0c34102a505a6110819f06a605a43d08254a2b320f43ea51578c1e1ae28aac2c709aa03028a9c2db04a543de30787028c4f10443138529085915d620d848721ed15ce2b985a70ae94546372863b0c31453e295842ca0ef106483b416d80aa05b4000808090930d6c424514d8c9e155c223514b81021e3641e878c86f31994036845486ef0ddc1d98378a29300ec393416b80b607fc0b54849844221228a3c00d001206228a2c00903152126323806104a91e863e9834f90921e821a5c34f07560d2a8a1c5e3089615b28a0c5c3227f176c2f847078a261c1a85cc3fd217144f624786310ced44ee0c88e5703623c220c8c1af037639620c6c191002a063289cc4a309f51c2e089814c8e0f170c2f846a58e16180438346a38d4a17fc35147df90961f7a89bc6f715b944d614a82e8a26714e42dc5131812602f2897c6e50e0944b6372863b0e09084e1d783a90bc2084a895c0d5004944a61fa8370a24f185c01251258226062a891c5fd0bfe1ae2890c0ab1359447e1f88408846b087c01882b10469447604980dca237178c2dc472781260302391c7230c121c9a88cc3f10815422e0ee908b0b71445e112825d8cce097288ac59d0b4213e249ac4190b86171421d45f9875a0ed4189840a8bef17e42ce85f6900f0e9c40588068ff721443fd492da22a24b410c8934a22b086c10e8972a177254410d89e4853b0b3416a829d017d24c61fd90ba83f3076c0fc4929a22a24a410c8930a22b086c10e896ea227024c05f511183c2076c05f510f89e616e2886c227053a0092885d06d072e053240ac35504a91dde3bb88150889442600b8618a20f194c222c41308893fee7fd87470e8a3fba7fdcffb0ea24152882c41300ca111a881c31b078d4406398872f1fd143fe025814ea1fb0ebc2dc4ce181fa040c67047c58f8a43ee42a8788a1f3205442987869057214441550f7808210e287ac6190eb61bac2dc442b882210aa879c7c321e3214c40a50ef843a3952876c5a50b6e1362875c21f046943a6034808ca1cf03cc08080ff1b554396033806d09f5438e32b86768dcf1d6c37350e18822187c237842aa1bf0afc1e350dd8bba17c2373c6e70b71436e3808766a1b3044c0a740c78bda0ffc3b840c38186002c063507987ee41e286bc7590bca1c6c3b7476983ae0fa40af82048dfb1bf437c861884230774108458f8eb20fcc2ef876f0cbe0f5c2e387690cf6055a25ec5df217912e625c858f097942f63ac83f30ee13bce2ec81d7043605841018ee78aba1dfe3bf87ba9dcb26ec10e89649d43254410e899c881f17443b441578eae1d9c3b486e50c6a18620a8c151001a055a206c40f075210326ffc04b0869130e04b84c301811e9642887a49beb18c4219453d80aa015c02c805300a203cc07a853d1bfa3a7c7798ee505de09ac7918df50cce3cac39d82671e0937d61358f23044a099c12e8f0506de1cec7954de78c4208d229ec0f301ee0154029853d1d4213a46f3453d81ea03cc07b805700a6014429e8ef51bfe3b9c177826b109e099c796836f1e0e1cec798453d81ea03cc07b805700b2014c85e8df504ce13a41358e031c021d446fc45378a6e14f42dc50d58836122432d8454a1a70c6c1b950d187ba0f841234e49854a0c52715c113031d389e7138e491c861d447154e279c4e38fc39d8e249c4f1cf439c8e268ee71d643b94df589d237d2867c4190446013401245658a3a16e2272c4df09ca15942dc4ba997522e9c2dc50cd8c7e013421b4811907a2042865c8550f891f3637287248efb1df43e6409f83c2027a41cc849107143262e284a30a1e1362863c4e909ce0bf2862c75904ba198c3338772a187089412e47b3823206220a4c5130be1050e2e487b28273052409c8024826b04d40a18024a18331242748c44827f173c09f50bf8b96151285ecef51bee13a477950bb8bd6077406d8212a163076c85850b98eb217a435b8770909f0894334825c8f23213c3c850b787ae102a857c1db215d1e7e424879e8feb1b9438147858f0a1fd285ac5c707ba42ce3ab8768906b2154407483190b220c23edc8570fb51dfe3bf8834a153076c85450b18ba642be1ea81f8a15b204441e87ca8177174c05d50ab8fe221443d750a98baa0f8c0fc50a78cf61a7a84bc311212d429614d82f8a147196433b50a18bfa1c8284fd09f0e8a1d1c784509f9e161d24799509d9e1e3ce43a88f40a137197c3905099843227ca84bc397080942561138229078d424e3ab83e10d361daa848c72f0e5a3cca3c0c7810f3604223d6c8570f59423e1cc8eeea11b08e41ec82caa117046c10847ef90ae1fba844c41d083e16e2843c57b0a2e14ca842c5170ab9420e18d829b07b20f1a840c3db027a419283fc1f903ea0f6c0a9507d9b5203cc694507b871e073a83cc1dd02ee084283bc63b087141d63e187cf90a61f3a420c777108217ea3f4c84b0fd11f8e42c87e2a0e7044c012507183ba084a837c51d0a8d1ede42c87b68f7f20fc3df506d87220f4420240bb83b602ec3d9c3df03f11e0e3c187b2a0d7075405381ed20d304240fbc7ad10ae1e5a09fc1db027e07da833c60f0c0e0774108817902ee1c92832c1db03ed) (q (ReplayFast.packedGroup 6 0x35ee6bd8df301ca363a731c47908da3dca6f1c0691bc641ac7318d1b050609c41428f4b1c163d3c7b1805d236611847b34e6980ba466a733c66108a9381e70884631c19378e7318f6d2396346c84f8069239244040898de31daa09b47684de39c0e378c1368f6721b6399a703cf7521b639a26f1cd1b213e381c6f190db835a436a8e4c1c52391472e7318d1b04fe472670580ef1da93db6731806923323db40e2808c9dbb3b7476d87391dc1471e76e84791db546ee70784791c213db67b38f6d0e723da27aad15922d5398e7aa80691cc646ec141827120d63b42703ce071c1e3d5c8d98f4c9da337cc76b8ed11da6471602f91b2a387459c88351c18c6e10da8ddcf551db61d4476e4f659dba118c76b4e639eaa0dec0348d1b1cc63d948358edb08c23b5a7b2c289213a427a731c28304d2427c8cc8f6508f23b726f1ce071cca378c8d98e62a373178483841f58b9207d26bdc0ef01f635ea84fd09f1eea118c7be51b3a20e194c8d2c2d922cf206c3eb8252a2a343742ee91ba9edf3dbc7ba84591ee13dbe23684611edd45362ee91389f0317ac1ff90709ecb383c7be8f4d1f0201747b28650a203062c0c783f721bf17ac83850db9a363dec84f89589ecb191c02e87d510323d947ba84630889431610c89a69eab346c7aa907ea13f11e42308f76a13b19a422a507f81de0414704506b8cb611527aac2831a363d540778e0e9eab1d447aa4f7ba1ba17748d94f65a3321cec7c04f5581de38426f3c06522cd216631a90de90af42248d241698c8e05a2429c1db20fd21461e7906a909b192c7aa484b80ca3dea423c2252189211684f909c908710648e0483f8832454241ec065229920ee0328f64904b1cb48804821843e379a0c8c1b50321202e3ab90da8b1f163c25e41eb83aa07aa100c1d70401081e0eb82068467087c1194231843e08c211bc21f046d07b60ea81ec83df07540f741e783aa079a0f4c1d503d110a62088428885f1044217420983ae0822102c1d70409080e0eb8202849f088412744478826111a129c22104a5094611082508893104c224480988e646e23e0c80b0f811ed640587b48f5320fc3d4477b90121dea3c7c8090f1d1de641e8778903320f440c481f9096209240ec84b103d1e6e425879a8cab214432a480590a220723f8c8510fe1166e42b859a8eeb215c3ba480390ae2082088c85902211fde42c87f6800f214c00346e3909a1b8a32ac8470ca917ee42285fa8f3b210c2fd459b9076166a1d3c805074d1dd640183a682231e7408840078eea001a3bcc779000d1dee3bd800690ab076c42a516b80ca45aa1bcc41b06f10db6234836c846b189411a510780ca441a207c757081d37fe20c8dfea1a3088c8684df5883237d20a1c1db02850a8e11382a28edb1d643b6476f8eb21dba3b8c7590ee107ce0ed81f283eb076c0fa41fb83b607ea123c223048d10d620c84348877106421d46858eba1a123b3c7570ecd1d963ab87648ec71d5c3b1445588361152191c2290645149620f8524841f0774107421583ba08523b5c7570ed510de20c84368867106421951998cca466215fc227057d435e1fc90d6818f1d64063484f80f2213a866c4192199424e2e890929c0f017c0328e06a383133421b51bf8a3a15b28dec17100491e8608987a085ab12a42dc42cf859e0eb416a51bb8b4213fa7bcc4731ef146e601b8f78a36f19ec34e51b58b3a46ce2d084faa2ff18dc8bf508387ea420a8d8c32502a51f5e40487d6a35f167c2b651ad86a2153c0c751ab8946136a8d4c65f0cf618628a7c4a309f120a642b88289ef3104430f914e9a37346c7bc519d882646728d3c66706ca1f328d2c6e70b72046c29251338a7e44ca8d1c22105c2094a216c411085909561108254a31308843239188857f19fc15f516587ba0f1a7aac2211eaa0b848b2425d80ea08941b7825ca34319142224d1b8e96346a8cfc02b036202028cec553088d454e1109152a337191c8b44569a1f602022b1c5690ac513d627a85b8a333106c03b856b08a916a631786768a03128c2dc44fd89fa16a4280479390a61e4a8cbc4570ced46562ef85f4a32717a4844480190b220041d351798cb645e28c8c3f3081545a61109168a31f1b9438f4f7b8aa63dea8c6c62d22f545f63c788091036110e20984429ef7104c329917d1ecb0d4c8b54ed9807a023268dced91a363dec1428f64a2c31c941a8854d80ca45848b545498a92167c2a6518780ca461a8b0d1610fad10e620c8438a2fb456422348558b9e07d2407c80f10aa01948be518b87da0dc41d584049db33b647bd518986a609528bfc419008e45fa8c3c64f22b219428c2c05922c7458c0404651844219421b1c36106c645728c1c54f0e451836305860d00494536209835b229a45ac8acd15910313b6676c82811ec9460620d862d008e12148bfc4d5086d45e631891788ac7158c2dc4f558c96111276ccf5501fe3b6215fc2ed057e0264151436d80b2193a1b4c36906da0f1a8b6c5a90be9437e34e86a10ec2437a7b2d16d1ec945f640b9106902b088402b86518ca220528bdc67b0d4145e62428676a2ef1044017842ca2eb18b433b4e2b838638aa87bd0f70d3945ce3d687b8a2e30a841e350fba1f6203a8b7c02f0c4d45b63a78f78a2d708843298254a2d30b641295167882608843298255088e) (ReplayFast.packedGroup 6 0x44c1084f878c9a094a726c2811ff24674830826b1f36193402d8d7700ae09dc7c3802d231241fc12982e11c9a13a481d902122c5469676b8786a0ff016c6bb802d0faa1e340409021234a40ea810c05b1aee41fc22f80472041469602d8d7709d2437e86f8e4ca313016c6bb9047a312411a8cec05b1aee06d47a2519b8b8e42ca8c4c1011e89456e0798f44a203121421b50df81ce3d1283fc05b1aee115c232845f2311418e1f6906ca0a712ac222915b08553e1601882a921d53a5e01b832d046d2b362a78448901301841a982548f4316742b841a78a3a446a077c0390c56436c19688130efa08da02dd053233a3f2c077903b034e3e1c02d8027008200f401d90211d2e378422d816f8a560aa48e3405ba0a6016c077903b034e1e8482d919d1f9605bc22b846108b6411c81086311e8a210c07c8de082df414c02d80ef2076069c3d0905b1f0e46747e588090c3618ac314902120c6124c5668edd04e23a5c7cd803502de3b3c118416f9e8a0aa46f0884302dd20263d0905b1f0e3e1483f88092042044c01c8e9721b6204c3be8237065a46c27c2c7a120b63e1c1928f85038a1d3c7fc50db8a5610b27c2c069011a09c42498f9b204200e411b8ecf9dae1f0a404c0691f0a1f4440b907f204200e476788130efa08dc40482711f360194329916b235a111a404c1c1038a202283fd19d1f96124c3188f45020a03e48cd90469f0b01a441a90cb1d9e40842498acd011a08dc0e080351d2d3b3e01c842d0a4e14ac74b81c102a52b360348493011a0a140e088099ff20cb474b47a19f0e20243d08f84901346747e58027008200f401d90211d2e378429582a9021d1e860e284670c8a01a48ce8fcb011a09b47cd80650e8a418c3d0902109221b7c82347a19012149c29587a11d2d202601c8621021e10b440687cf060e094a0d3d1c920a5043e23991c681df03bc0878e4c82df0414823410fa33a3f2c2749047020a3d12077d19d1f9603b47a2405ba33a3f2c76791bb1bc200ec0d38e4d00b603bc81d806d021e416c246827120d602347cd854f032a0a1416c8ff906a6093c3e9834f235605ba087d053021e191c5668f9a821f03bc81d810f0a9e01b48ce8fcb20fe399c3639060821f03bc81d806d1d9e069c726805b2376378401d9053233a3f2c86d8f9b05b2094c3e887d3106a0d3c83f808d032a2024810810f038e3b747fd48099012440286dcacd20a503be76781a71c9a46ec6f0905301de436c2a9805b007646747e582d90ca6437c82d91a52399043e7a2810f1d2d47362a984472396116c8c4d047204218c442150df8ca6119c8b3844681df3b3c2a98e4d00b646747e5845701de416c322844710361f5c86f91691f35437e077905b159b09b47c240ef9c9a125482380ef1e89069e7679053159a069c86dcf9b04da09c48c441a78116069c81d848d21be416a0d3c249233a3f2c0d3828520b61b1c83086db09de411a566d0531d9e46ec6f08067007646747e5808d0e9e3fe4142839720b6436c81d857308ce154c56650db8d8e436a8e5c55308c2111a8e4c27904fa46228e3c62b21d642b421651bba33a3f2c07c8f44a3630a147fc51ab83fe3d1283fc48b20fd467613f8ff905061d3482d519b908637824a5d0cb046d069e0ac843d0ae6154c7cd8ff906ee069c1a9894aa3133e1482d5101a2023a5a8b0c5eb0421454609e83db09a24192880c751038e3fe286fc48b208e1b1486dc4f720c141fe82390530dbe3f2c13f8f858ea23fe27bdc039085a08dc29391b08ff31e243c390cb0f9e08dc875825304aa0f2c194829507ce1dd43fc835c9edf194c03282db238537ce17a866321852bde1fb8374898b2bdc2628d1b04d237ca7b2c0632339025633f80949ec70c6c1a24f4d8542186257bcaf709893d2e2a0843a9c2b181c34e4095812a0a8a0b5c3f121bd043e087816a9c270fe41e34e118b8e1d8a1afc35f031d383e03091889c1b0d042a14e0b87de1022262c4c508ae384424682830ce60a147058f4b0e9e3d32705cf631c16383c70687490e7a384c70a86e522c13d8e02e8f631eea46cc7ab4f639d5e47143a78f629d5f1d3c7a74e119a363d947578e1101e23d627b4c5c30a893d9613f8eaf1ed21d3c7be4ed7a1e2441a757c6db1a353ab62f690709d330d443924e6384aa45642234df3a0fe37ca703c163088d37a60208d8f8c6210da6bdc04100da023257bcd1b04d203bc0788ed293ff0f5483244c593fe2bdc7068d8f1bd2383c2a984c521b52bde6c784c513fe346c7bd80ef1af62bda6f1c3530a9935ee74c8ed693ff363c26289ff00da399c8a88eab00da399c83583791a363ab475789ee93ff3dbc70744c59a36398c68d84c513fe381c6f9828320fd27fe036906b237513f632c918e898b27fc31884c509f927fe2628d1b01de3d92262cd7b22fe00ec6c78d1b00da0de48358e6708aa3aac2fe8437098a13fc2ee91c71bc607fc8808f7d1f0a15544ff510188f21b447bf509fa2b6111a7b7c06d20d6427c7084e639ede01b48358e631ee211bc7be50db9ef62bda84fc3790e72385276dc5e1041d3a6676d85531d313db631b91aa9dbb150483b4eaf83fe3b72756ceaf0d8a3ab2768c06d20d513f687184fc982f17b410a4c15982a305c2dc4eab8bd6083a6f1ceab08f23ab26bdcd7b1a35363e68d8de30076))) (q (q (ReplayFast.packedGroup 6 0x89430284370922123c145487396da314c1d783c105a216dc0ef81db0b4a078411190cf004a137462084b3116e029c44146d9875e0f0416885b703be0edc2d281e110e6496436c82f724c6088c867802509ba106c9328b6916be2dcc5bb805d2366117422f8b8104fa2c7a932c2ad24ce22b2931c3b7075e0f0416888730db20bdc92c926324c9499e45a84b3184e0b645cc526596d22d7c5b382d9055622b2931c3b7075e0f0416888730db20bdc92c82ad061222b236cd259075e0f0416888730b6e169427784db09ee13bc0ef81e10db20ab445a925f096210648678c2f1922009468d865300ca181411a84370f861dde22b87768db313bc36c8b7a916b077c0f088b5116e009292fd25f096212b45b9525f96f612cc63d5259875e0f0416881df03c249640128b850446307415481db10e2497c930c0a91169497e5c285b70b4a136c277925d81c62e928e6c5b70b4a49748e68436a4bb121c242828aa4b7496c2738c9ca4b7194c032925aa4b30ebc1e082d110e630d45c285b70b4a106420d84dd190e3274019865300ca496460e82a90c5622dc87584af0f8632bc3e7925ba2d213bc5d25259a4b232fc13e9254a4b330d420d8c9d00ca194c20c8c8708ba496440c8444a4b3019432981e103ba1f547348253174a0b5c06e48738b6e077c2d281e1044a009420c84dd0dae2e144398c1d24af098c92ac0f5169d21ce0ed82a9116e02a443948ad83be078445688ab0049494e1558b66901717341ee880aa4a302b40f6524f84ae0e3c147524d844e089417b524ba152010c91741858302061401252498a3a1512923c34305fd491637d86ff0c31490e1fb85e7030e0842920c6090bfa1c224a7c5e702f2083a44bc5e702f2084215dc63b1dba10e405b81fa856f0aec1ce82b68fd70f3c05381ec86731fac44b83390436253a91fc5170afa14ca19cc7eb06722b3a917c5d5245d48f62f4876ea3eb17541f18766898717548fa42ff8c7a091a09ec5d502790bee17f83b505f50ce644b82190fd60ce44cb8ad3247217240ed85df15a20f8c854922f246e04fc8598767027618d4261523b8b9217d291cc5c9210104f609e922ea46f171c8ca522f87c64192903c3e32152134c20750c58dee2bca4d5c3f324511fae3f58897135643141ea8397244a2bfa84bc3ef212d26ae44b89ab2456481c84cc5c7242126ae19c87eb213226ac1ea813f0b9242bc832813d245e2c0291ac3d71a4948ce1ea8d24a45f48b49179222a463143c2f8522f89a617da916c3d7216548ae2e49210a4530f441c98408a44f466484e8372a44b0fcc204409f8952027a911c7672166474631a885fa3a21a823f5c7eb112e086c42f51578c12455a42fd21312b11fae44b87eb10be085c43fc87f10f626ac2c789a890c30f44204485f90be21844ae858f12b548862f490bc8fd7256410b89a68f7f1efc3f549ef8b86479244bc89713e11f861ea84088f071f843c181ee93bb18f431c876a91370c44205489793de277444b889b0b1e27ca90fc295060e0ae28fac3e32165130e26191f4a43b128c26b521b87c604fa3cec7790f390ce619c89f30672277444d889713de163c4f852198626103219cc339242f2b3c8fe8ad0a417171c1f085df07f242cc3b787710d22482a90ac63708711e163c2882ea42717241b140b18b9202c2908c5df0be502c60a19065008602c40988024a41f18ec21b520d8bbe4782905c65f02ad48263da882ea40b0e5c2064339a40a47f49028b010672481e10c89a886730f4c8c881db215e172419c9064a40b431457f8afd07e60f4c2059203a152175416390b2a40308e41a351e987a60c3c8f451ff8a3a15ba8fec5c706c717742f9433987a61d641f985df22ba1dbc20486ed022a0ce41b18322a3f70fb420551f98bc241e28fbc65f0e3d47d63738708a3e7048c0f551f187760b328f7c40523db0ed416651eb8b2a12ea0a5c14b20c947a61f7840aa3cf17244ff51e58bb617ca8f1c12903dd47862e185f2a3bf207c3d851dd8f5a1e8a8edc63723b30b2c8ebc29f0d39475631a87050c1e1a728b2c25705ed42be2e490ae9d6317240fc4d2587da0e342044cff8f361ef267eceb119fe01940318cfc99ff3ac4692806119fd3ac602a805700b23ac287cc05708d2194c04090f9088d437e3158f84a0e707048924ed1891a3b4280fc62f0c62407a0f8c04302aa076c0f885b8a08f01bc8394df38ca6094a6f0c7090e060c6c8b24d7780e237ca02dc05b1aee437c6f084ef208d474e2f382108a7b14f404050fb8fca0ba21d3c2e90fd20e9a2b4c5690c4d3de6015919f21f63de2731c54f06a2398a8e8c60f0e11473e40087d90571473627384daa39300ac23a90da84630cb411850df80b6437c6bb505b8c7e416a3e2c7c5046d3dee3158f7aa38f1ba419151bb808e10d28d8c681054546ae2f491aaa35b00bc04051ab87f21dba8cec1170a49418630785ff0e110cf6089833d02a5416e02684389f9706640404de1a0c23784361905a9e8b138c27685b89bc3016c6bb8de11f9603fc7a251898c56436a8adc62b085643ac25582a50e4d454e318848f10853b760258edc9087011c421507f8c523e1227ac631220113c627884f4a04319348a94e4d865e40826f0c05b1aee39348ad8de0a07718ac21550218c5208da1bac31b06e93fe629591c69f37) (ReplayFast.packedGroup 6 0x49a6934847708fa31ea934cb4508de2cf292bc7130edd22d61a692570d8e49a445a8b86a24f18dc8935269869a03d492b5267869a495c08180f516f5498e07f80f516c9497607480f516bd496619c8b2aa4af0d3492c8b1ea39b16dc2d684f8a24f132c8bd4e0d80b2111a6f3c4e71681322e1a1815498b7106420d849c98af077c0ed85a50b66053c706814c946f31046248a0f8c6e193a1a6cc4b069a1d2c62749038cf61dc2449c61f0c4231040268c0e90bf077c0f08615224d193e2658436869b2db42db81df0b4a0784327885f004a1064620834d1892136425785ad0b4a17bc481434d96da07840ef864f10be009420c8c410066106c62286110c2a1834087862d07820ebc625845b11260b2c60786a10c5612ac215880d10261f3c878878f069a2cd41b6897d18b630f41378de718450d360ee8495069925f602c88729127106c62284191882312c22d80330c2a19dc24a8b3500b209ec1328c3d184621cc8c3878718b61f3c8788de690e706ec040485f98962db41118c0f00620ebc1e082cb0c26193c306810f0c5a45d435084ab10be3124876849301ee2cd242fc4570446303c247848918823114315885f101a10aa42fc2251846019432981df03ba1f3c8788f65088e2f342a7819306a245aa306c1df03c21832327c8731882009c087862d07820ebc625885f0cf6193c59a803f007a0b2c6078bb30d4218ac29584ab085e204c3be82851d2e30f2327c85f0cae043c316800f002219ec30c8c4b10e631040138b6d08ea224c2738c45146e016423a87890f0e20d4878916f0c9e315c3728c5a912725f45b6485f90e631046258a0f166a11d4013810f0c5a2db41e083af112601241658c0f0c5628dc3c48835219645bc215842d046e315c2558527064a217a51bcc4b0a7a06dc5f1489390e6283c59a8b6d07820edc027826505f2224a507cc4b10e631045b683c1075e16942d9803f007a0b2c5d985450a5609c462a83c103b60edc61182f9116e2e541708a0f014e261a439c87316d925fe8b587d510321122449c1e103ba037c449487380962ecc0208b35004e312c0d8897f10e6197432d86591846311462d855121f125fe0208b35091e25f2439c041166a44f46258c4908f61b660ee834d86722f8a087c6d9021e314c5b6834d10e631024bec0f7189121ce0208b35189621cc234847b188a312427480df172921ce0208b3500962ecc62581b1009a303c013854b991608d21a6c10f16da314c36c80270c460d341588c0f007e012459a8bb3189611d40d891c910261e3c29e434d8b4a16dc21084dd021e2db462984b30db20ebc1e082d1069a2cd40798be2869b076c4bf803d176607945f1410f8db2009c1d783c105a216dc2d2834d170a21cc26e8c87146e2d3c01f803d239a30745e2854b12fa03f46578495197e32dc295810e92fb32740718ba512fa32bc2578459145d25f61e081db076e22dc27782f924ae25f40548a2ea4af11741388cbea4ab07745df454b869a2e142a584f724b9152e1a686d9146e2d3c4398c87170a332492a854b197e11bc92b525f89d22e922a5c34d0db228dc5a7803f075e0f041688873190e2e148e6803d178a152c92bccaf09d249722a5c5a50b6e1374257854aa4ab07743638cbf091a2efe19c8bfa946f0d3407a8b8490e72e140209254869b1b641d783c105a221cc92b925f011216cc2d28041007a15142db84dd069a0ab493384b3145e28dc9348bbf24c611b45dd84e7177949a60ed897f0a5607945fa52678082499407e8c7aa4cb13bc0718b98a4c716dc2d2842108b61374517525f8db221cc92b83af07820b441a6925981f22caa50dcbef08ba2fda49dc1db12fe079407e8bf28a97076c4bf803d007e0ebc1de8087050a24ec1a2812314310d362db83af0b4a0ef458f8041007e00f426e91cd0da62e041a6854b24be021c142893b16de0d141c18a188a97195c24a85a8869b2d845b38b73075e16941de85b317120d342a58a1aa4af03d443988b5916a040c2778b7aa4a712cc23b842a99171f2c3c6853c943714b41998a1a978f13a465848c180ae408245ac0e916bd21ce36c83af07820b4443986c1239a307c3128b87046a1f2c40888b5008203d45a948b5970e009c2db81db0b4a137464584b312fe10bc07a8b53007a021c5e38125127521ce36c83af07820b442db81df03b616940f090cf009213743608c8b170e2f1c25982ad12fe07945ff46d983be078436c88b50446433c43980251182494c15686c1170d494e2d285b709ba0f040ed83b7170a332492b82f9186a0b6c46280ad10ed23061d783c105a222d40f081df044600943018247076e41b445848b58db20ebc1e082d103be16b41db81e1116a473492982f9044a00943b888c0a4a7473445688b70b6e077c2d681e1186e0894012841b0a0547368e692531709473615482ad183930de8e682dd05b230da8e6c5b70b5a16942d98b9305b62ea245bc1e103ba037245ac6d9075e0f0416885b703be0edc2d281e103ba314c5b68c55181e22d415884dd0832009411282f9184622b4170889381ba2e5236cc3af07820b442db81df0b4a078436c8c5316da21cc60782b1116a136c26e8419004a08943028c23239a08d462287c30ca601943e7825303ba224c27780cf172922d660782b103be078445a84b1096631246208419004a)) (q (ReplayFast.packedGroup 6 0x77413b8281183a31b445a87cb10222314186911d174a239e0738bfa918b03946579153190e18ac0ed81e1017a010c5e291c9196d22d631581db03c243ac74b82a5178a010c05e48ad970a135c5a7889d81e62fea407c80f2075135e1e083af03b6078413e828301fa0b3401d80bc81cb16dc2d68505115a13ec0728b85113a14141e083af116a135c4738283197e11e465b44d789ae239c24392549163077c0f0822500f2009226bc5050b4a16dc26b88ad174a03945c29111007622c2456c8ad1189239692e90ea918b14144628c5311ca019c473cb4f02022fea472c5b70b5a07840ee80dd05e213e2456c0e5170a14144628c53115a07840ee8073061a0372462c89d01ca2e1428283c1075e0c0c45ac2cd115b16dc0ed85a503c2030c05e804709ad22760728b850a0a16dc0ef85a503c20114456889c916303ac5a748ad915a14142db85ad09f603945c2804503b607844588c53058202f2458c06702062d3a456c06d00e62d3c0758ba4913b433c26b911081cb039407b8b4e81cb03945d280a100ce227408782f119921b141418cbe913b07840ee806701b9220e2598a0c90c72d042338b46909711a4425434d834a154c87c416f82de03f41a68b6d01e6038459a806717290d3607f80f901da2c7c0338b5e82df03f45f18b6501c603d45c78067165503f61d781db076e07741a688b501fa218c24a808b02de09e4441416f916a03f4431808b092a0d341d781db076e07740b78883880a24a45b288ad01c613bc5c7416f81fa22d4431810f0c9e022c0448457069a076c0ee8c57110624a45b28bed17ea2f845d5803302dd220e1d783b70815218e08788b501fa193c1d783c111060b2c11d860d047a088c42f88630d26186420d827904fa0d341db84051139220e08788b501fa193c1a681df076e078444182230c7200fc13e8247004a106c836889d91ca227407c88e691070d3444180f9021e22d407e864f17da0d3445a80fd021e193c4318883118a0f041db80e3116123162558be117da230e01c862b17e6437a458cb8f116e13bc27482f904e2286a441cb65069a077419c88b1116e220a458c10f116a03f432783c1076e230c17e82f909d222c2461c10f116a03f432783c1076e13bc27382f7116309c444e4863869a22c443188b701f2220e0768b5e90c70774458833901fa043c1d783c1116a218c01f82cb110645ec327834d076e0bf417c84e904e203e444e48b1821e0ebc1e088b510c600fc165888322f60d341db8b6511620be413888ac916322dc0718b8e915b2fdc3638bfe913b2dcc5c0845d16ed220e0878635075e0f0445a8863007e0b2c2d287670d4521de441887708ba11cc64a488398ee320c2338c7e90ef227464c486383be078443186030c0a0092431c10f116a0f040ef83af03c224ec012861110c609f493f486392f207840ef893b004a106c08788b501fa193c1a683af076e218c8bd887704da098c20388b111062eec1548c1b08ba239243bc3c103b60edc17c88b7186e21dc45680ad1189218e4bc81e103be24ec012841b021e22d407e834d0b6e0f041d785ad076e0b2c131827916f6230c431864f24c92dee5bd84ef01c62e825bdc41b0b6e0f042d683b710c5230e20d83c1076e2dec17c88b7186e2e1c4614b7b883613bc5bd8b8788ba038c5cd4b7b875e0edc20288e492f307840ef893b004a184420d810f116a03f432783c1075e07745b98b770d420b2c13e8b8108ba499a49dc10f07820ebc111861324fd193e31b80410922193a473ca1b17d9227622d8cb290c70be445b850281fb22d4431822516d203f45bd810f170e19ec2db85a509b20d341e081df075e078413682630596239c44e80250c061a8244ecd1b18ca0ebc0ed83bd007a2ef41a2893b065a02a44bc40fd869a03f444e4bf3a15a10aa44ec8b510c60d34138889c970f0d345f990ed17021b1c5c350ed869a2fcc07e8cb10d8e32aa5f9c8b504e2218a473cb7b0552346a441c88316e5218e473886317e60d3494080fd16ed2eee2db85ad0b4a16cc5bb82a91829239e5f9834d01fa239a5b4c1df03c21064020802491cf2fcc1a680f116bd218e1d783c110c60b2c5f988b5069a043c07e843d0b6e16b45b488e721da1b7c5c0849324f613e2473c8e716e618dc020843709262e043a58b7c91cf11647b78b87231a227636f8b8091070aa46094863916a16dc0ef85ad03c2088c01f8025083613ec5f981e103be433c2db85a509b2088c45a803f004a218c1a680fd16e62da422c865300ca07840ee80dd05ae470a431c41b116a0ebc0ed83b703ba2ddc63b84af110622745f781e5042e2eec43188e7038e1012940c3c1076e07840ee80dd09ee0be25f9cb7b069a03e45f9527f85961a8293ec43d239949ee31690e2a4f349e463f8471194d49e623a847b18f549de19c8beca4cf0ce45b248b5916a499a93ac4e9174149c6014802f16e5498e2db85ad0a0522d645a92630699293631686a10c0e19da45ac34d116a49c2198c331149949c63658b52a4bb41d412948b5821e497493888b4a4e749cc234845f18fd49ce63b847519292d9e016802916cd49c6316917b0cae143433b48b5916a0d345c080f51695491e0249246a4df0f041db86b909de0bda92ed26f069a13bc92e526f916a0ebc1e082cb16962d1c13d926d8e9e2ce2935c1dd24b1) (ReplayFast.packedGroup 6 0x9c017802d0056135c282881309aa24ea409c1db03c203141648c13093e45fa26bc0e503b6078445580c50592304c5d786370876150426b8c188efb03940ed81e111ca040c05f82ef017a25e415282c910261df468d497989561fe4455493b893649da472c0e5001225e447284ab127620d43fc8103115525e60228009054a24ec865882101fe2f8249dc8e7102e03fc8d08bee91cf07840ee805900ae014c6158b9b05ea0372472c1db0185224e4498c44913b076c0f0889c9127016407281db03c2227407281db03c2224c05f82ef017a12ac26a8c49054a0b2462090e1181e204c3bec77d1041224e32281db008a303c47280471882224c3229052916b05bc07288b5188a315402c893b004e239a49dc5b70b5a0bbc27c48e78c8a03940ed8045181e1b1462484d311cb030c15288e4916b03940ed8103116a016432286c71962134c17780c3004e01141528c1f11cb20848798444916b1b1c65048b3854a0312455c4d309aa31ea44ec027005e00b46208c0f09aa21ee16480c490eb055c2d683b70edd1fe630f842a8c87313c23b8c408c430b1c26980c289af1d146104301976614ac62042ef89a644420f8c1db03ba221c10c889e83a70ebc2d286a30d4218d43b3410f8b6e16b487240e58602039465781f1169e122c64e8495197e191465b845703be0774087880d21e23d9439c8bdb199e1d440348c6d06ce07140c4410f8602039465781f1169e125465f8cb703a6321c0878c1d0c5600e422b81df03b610b486d8527178a00f40a781c709ad07c665b81f1193a01640e98c87021e307401c830108ae0bbc5ed81a501020c0403d81f103a6127464e8c87021e3074315803908ae0ebc2d287890f0e20d4878916f085a0db46658527199e18bc32142ef860201ec0f881d3093a239c5d2806f05de07c464e80590602115c1358c350ca62392177c10f0602039465783c1075e076c16680fd0a1a030a0f8c1d3190e043c60e80390602115c65b82ef03e202040db8bfa83e318845e2810f183a03946578301091232fc0e98c870c5600e422b83c50b6e077c2d685b30f1220d4865842d085608dc4108527064a07c40558b8485df03941778cae8c4303946578301091232fc65b81d3190e115c7bc82ef80a6497a087c30101ca32bc3fc8c9d091232fc310803f169e0024022810f170a074c64380df05de2e923fcc621001201140878301007e10f40e98277093918860e98c870602115c0728caf0c4232fc24a8489169e32dc64e802f00b209ec6368265037602048d28c348c871b9485987028c4318845a78cb704f2135a310c89d0602039465781db03c22e1428680be83a7039465781d3115a2e120e9c0e5195e0c042488b4f196e18845e281b103a630740f081df219e00a42418c9d00b2123c65f864508ae077404087870f9e43c47068f650a9e2f6c0378075174a30d4734916b18a60d4413981d1031918860e98c1d009a03946578301196e123c65f81df03b61d1466585411915074e0728caf060212445a7802903a62f1402580e5195e0c042488b4f0052123c65f8cb70c421d14665462183a62f140728caf0602123c65f8cb703be076c2a081550682135e3a88c6c83a70394657830109222d3c2478cbf0c42120c64e80590c8a32dc22b8b1d03a6467c3c387450ea21ce48788ccb18da333c7068f650a9e1fe48d38c3486030c0492a84d7174a01cc0338c9d169e11a465b44d789ae321c0728caf115a21d45c244d783ba2efc26b8b4f08ea32da26bc3010012019c0368ba5193a117465f827d07820ebc0ed81e110ea2e1405e828305990c0626b8cbf0c862e140878301190e0bbc5d2887581c22fea177c0e5195e07840ee84e901ba3274177864508ba30d403288e48603190c5c284d7197e039465783c103be0ebc0ed81e10832433c16988b5004a24ec65b830109ce3274233887b014e22ca180cba5044a30d41e081db076e332418082e110ea029c455493b8c86043c45a84d7197e07840ef8419004a089461a864701ca32bc2748c9d00ca23942338cb691cb07840ee88e4916b078426b8cbf00822d3c321810f170a077445a8c9d0c8a11ac02c80df174a239606e82d705de11148b38c34916b01045a78643170a039465784e901be2e92321c4d7197e039465781dd115a321c321803b169e11dc5df464389ae32fc0728caf116a32742738cc90c86106c4568c870c3e077c0ed81e1017a22c401284e9054a30d41118ba5183a0174170803911c9231683a90ea916b135c65f81dd116a2efa456c047115922d60728caf08d611745a78c87007622b6266911090230f041d781db03c202fc06180450599135e40884d7169d20460728caf115a454c643881118a622d45e288c5183a18ac49d8c3504de31b474b87c321e203a45d284e909de327466480590c9624a249dc3c1115a20441d788b5178a23141668c1d18a603946578057127620343e7902124b6332249dc0e5195e454c643802f03b624ec64e845f207612ac061493b81ca32bc27480e9174924a622f8444918b03946579153190e00bc0ef81e104460114132827b004a30d4636841b00ae06bc46248b5902203946579153190e00bc1e081df075e076c0f08043116a0b3411182650472009461a814d0836015c0ca88c5993a117c8b148b583b6078405e481181ca32bc8a98c87005e)))) (q (q (ReplayFast.packedGroup 6 0x5bc072800905dd009e0b780e5004e0024177818b021e009c0398b41168e01bc59480711662194c2d685b30ade014459a8b4508c23dbc8e5883d16a6206c5ad87d70cbe45ac1a887cd0e822d5a013c18b021e2d1c0b781dd223a0b5c0138b4505ea2cc49408b4108c21df217ac02705ea1312013c18b021e2d1c0b780e503b6134c17784e9115a030c0138043008a2d0459e82a5164a2cb422d8ff8898b043c0c58b53166a1b345a241f1872e0a1a087c89301ca077c0f081f101fa0bbc88884d5021e0894012841b04e22132087c89303c2076c0f880fd017a0a94072911109aa12ac43d810f08ae0774262911d25020b5c40786d9102513160f880fd1126039443d810f08ae444426a86c503c2076c05e82a509560bbc2a086d909ad07c6042810f82de224c07285ad0b660bbc43d917f021e1834036806b00ce01a42b784c503e221dc32b926283e307840ed80bd054a444425580e510f61b1436c8874821f039444981e103b602f4888869922fe21ec43282ef03be16b42d2889d021e217c046884d083622c40128289072a17c438281f118022fdc3a28bf4909b444407281e103b602f415284ab10f621dc362884d1836320c36cc62b0db1043e44980e505de043a44ec893222203940f081db017a1a6433b4893801200ec07e487598ee309c8e28b98909b076c0f080bf095602f4152884d0c3e1b6436f8d1a909b1b7c63d481398ee1df4613480f8b6e16b42d285b3182a30343bec06514351b6601c877c8d8b303c62080391025190e032884c8a8331ec0788b9889af346c0788b90889f2cb4118c0390c5643aa0c5c0e509ae062c22b927b04621b648e642318c86062e118818b0d8a05ba0c5c18b0a822c74118841b1162113c940889d0315113e26b80e50cb618b422786768a8308c426b81df03b6203c014802b10ea2d9c5b0827b16fa2dbc2a081550686224a2a0c4d710ea203c014802b16c249c45be8b6704f62dbc2a088938e922e2243ac0e509ae08c44078875005a062c44980e5046221ee0ed81e1059202f243ac02d005e076c0f086b724e2304c269887a901f08c4072816f05de49f40b7843d0316039426b862d0b5a19ec43a869d0d3e12ac26982c9112644e417a8103185e203c45542f583c2077417a807101b9227608188e49127040c68d4875846205bc072886583b6078405f869b01790c0600c9108831703940c58300902703940ed81e1017e02f425582a50592303c315877d885642b4875418b8db2062c03d849902de0394118893a8db3039411882ef02dd0c06118818b188a0c0436c46b7891e283a180c45708be119451b418b831601cc5ca823101ca037c5b680eb05de31220c5c41b046222c4611805709ae196c07281df03b6078407e8025113a46041118c41181e18ac35b86c51896062c5e681a501021e2441a90cb207643ac25588b28317088c03d8287189616b42d285b30316070c2a283010be224220c5cc4b03be16940ee818b18ae49245d983010362219235bc62d232d08c600480fd008e08c462086b708ea312a35bc00901fa010c1188bb3008a303c0238c4109ae1adc1378c3d01de312a35bc2310d6e311400484d701ca25e43be8c488d6f002407e804304622ecc0228c0f008e310401380e509ae016427d8c3d04de308c35b865701720b5c50d46b79846315443a884d172913ee59581af22961f2a118c1db001203f40238043102608c407284fb0b6e16b427c84d301860a94022802701fe2fd45d58be11ff22fb227dc00901fa011c93942319026002407e804724e6039426b86b70cba16b42db800901fa02e417a88130c5a13ec269917b11ce0a9413780450086011c0138b4f0f12432c4498bb7182608c462f489381ca135c35b865d0b5a16dc00480fd01720bd4409862d09f6134c8bd82a5008a010c01380e9116a224a35bc8b701ca135c5af86b714192d7e004887501d22e4a45bc813001203f402384d701ca092402b9273116e1adc43a8c37169e1e1c3e7902104a6194c6504b4f801203f40218027010203a444981b1173d1ade00480fd0cf6195c93786b7017122de00480fd008e204c93980e509ae18b403d88b70932438a58ec1031921286e32991c2916f0924004887501d22e6c7b78ba690eb0f041db82f9116d204e00480fd09ae039440989790086011c50d887502062ef243ac04724f2015c022802710ea1e2441a81031a3646246534875a33e040c65340b9801e004431683af0b4a19ec35c88750d3a02e434f4a1b820631ea409c4d70cb6039431688131436190c26b800901fa01140218047020609bc58e4b2b8c563a5a58ecc7b177a346c63280ef194d286e26b80e512f228360818c2e92f3196c3168813891219da321c4d708ae196c8ba80e489af01ec072816f09ae115c8bf864312f211ac23b9269102631da4bcc4d702de039422b917f0c86320c22f8a0d1931135e26b8979189d283608180e924ea32aa4bcc0ff17ed24ee26a9110902703a42748b988d8b0bbc07244d78d8a135c4098c4909d22e540738be2902724ec0748812927713dc2738c4911cb03a45ce48b597223fe45cf4893976603a45c648139126204c3638b94912710f406488130d8e4302409c5b70b5a16942d98bc717511b1626b810301d62e5427b86c518a91df607592811729135e0b7807b01ca077445a88930efa) (q (ReplayFast.packedGroup 6 0x44740049112989348bc1a091f4988b25444ce83410e023954620c12515b505d60ba8eaa987b04940f54c378eae217c06385ed0cbe1aa261ac391243130be092923e98571ac49224c2787661022611c0a903d1308628b8204983f0c6c1b84b6d80d22db260ec5eb183708440379070983316742d08502982f128c28147738cb21dca60ac44b0bc613e2609c0cf13c9303601d808c980319643904bff801603725fdcf351e6e1aec7994baba2ae2eaa18ec31d078d2ea62f58211175241c25fbc6a70ee12fd6034818e97df197c8ab872097c30e044a846d995ce0e445f04245848a1b625f6c3f108092f8e189906c97c34864573429985220a2414bc06b222d056e0ac815b042a032414c82e90bf60a5c3bd4bdb84b60dca5e6c57d21092f1e5df818e978b17b41ff8846977f0c740898344977b031c75686a701920ba25ddc71b0ee52ede2ba87eb14712ece5c99070975f0f742d24bab8cbe1ca25a7c3d9169e0d125d4c1711725240e1a583490c720ecc48186a08be314242de85f0974f112c24c43598f6e033c1ac8597040d2e1615c86870d1a103c5854681878e14043408b848d5342240ab429985321aa417442d3876a0b4a14ec29d101e2e960a083448a0f064c0e6412f8a0e108c25c412d825e00040964ba184560d2a5cfd0b915d12e761d98344853f1d7414f83c686b3075c3db87e306b220025cdc17523792e664b980cf13112e561ff80c91d591e063c087bc972703648954b9184720a225c7c2490a02032417340d787d6081a069c0d701a52e36121814106952d7e06783eb16bd2e263ef87b0970f03242804b8581aa0a8a5c0c5e90ee1051e3818348826f04dc0a38024908f211c0388eac81a7034c0124b7b8422422c0c74685917222ec30c44a7894e1a121acc2e306b208025b0c71916c107e68328b7b03f12df684a8f4d078d2dee02180c096070c7c1e349b3936615d45814b778c0217f4392443b808e10ea5b9c6eb0c312dbe2f4876c96db019c2804b6781320a8a5b2c5ed07fe1dca5b0c7150c3122d62e788b496bf17641034b5b819e057c1004b5787ee0f1a5a9c4312439052e1ed814a969f0eec1694af786362bda4d1c239052125f62e889a289af117426b487380ae21ca2a5c46912f900c6018854a82d301840b442bb8c760aea449c4a311250cc64588330831718a40c5492980b224a25a5c3e124052d1e1e691f28a7b00a429e4b4587b248021afc11906bd2d06023915483b301748b4411183b20442371c7530dc51ace18686b2967b0f3c49d48ab8bba22aa59ac5dd0b6d198e2e28662966300e481d4b2d80ca37ca594c62d203d2c961eb9224964711d48b74b1f80d241ca0a5c5cf02952c761f891b8946f3fec396873b0e723fb219dc3d5027d036e2f580da859318e416441158676045224dc63b093522c620d88b094370f5c8cd4a0f892637a203cc079213928361f990bd23521dba4d1c757099612fc87e90b292f30fc444b46b387fa1acc12c90a49277170492848e78bc217ca472d0cd22fe0b2a45bc1f92496030245ad06503f2024c09c48b387ba05143808348915b095c89448ab8946143c27f42bb8866174c15d489d8b7e1faa2bac5c10ae9036e1fd80db0429224e7b684d881630f7c05842059dce0812409c33907fe204a43dc20719fe042a43ac5d902c20812432c30b10a1218e1fa916490bf17b41ff876e909b05dc1fb8370902741c419c480f87760eac11c82cc8db30f648f883468d8b15446f746638946143c26d460d8a1204222f8c1090f2a1e5c3db880323d6081a2dbc5c5246115062a084fe8b5b012c89992148b4b1a6c2074575815207b22a0d11d00e613e2280c3ff182d0b2602282c9048d135e017861f0c8a135c04087890f0e20d4878842d0af6383226bc645005e187c2c38583213e10b208ac115238d131641a90cb1ef5126e0258f4a889f3b442f1848d0c6215d46f485cb0a3a14021b2c0390c5610b2198c631090a440403c843920d60bd62e584a3034d0bbe03481130382063a0e9c63521ed062e19982368173062c5a980b90d862d2a0c5c2ef09ce2d0417a845706622cc488380b91696039433d88172196074c0c580b91696009c0729127115a0a941618b1f165a00c441041d38172009c0728b3d093614340e982a50586113a198c0b91696009c3a6826716710bd617780b9169649ac273886285df02e45a5818b8db62d12087c9a3014e28ba05ccb47004e0a0493640278316043c05c8b45166a009c0788b228173009c0c5810f07820edc05c82fd1bce062c08782ef1696009c1db80b9249a0bd45a3816f03ba10f42338331008e127492c433183be07840ee802518b64962177c02707820edc05c82f70316043c5a3826f24d902e6013818b021e05bc07284c506ca1974132833101720bba198c26f02de2c8c59a85b70b5a2d4c16e85031672454c59e865d168e0ebc2d283bd0b66106c4588489008616a45928545068a2d5c295833086cb062c0878b3516960d943638b5286cb062c0878b4b098a0bd40b780e509a62d1c2d683b70cf6198c35c90c30e8a2d5c31a917b05920a441b2876e898b062c087802716462d1c59a80e5166201742628b4109ae2d2c23391b289af062c08780e5168e009c5918b3100ba13145a08b3502de454c59e845b2365131659a84e716a61b1c4bc8b4a85eb) (ReplayFast.packedGroup 6 0x2a451c4099813246c23afc70115d11c3e1ca80068e030e44003468987220242337c5d503b6130c61b867b018d17c62e8840f0d1e30da2ccc0a7224115f65b6808c89771b948508702889b148c2dc44278bd642245d944258f6e1f8c10082e302b209241b842b78f760a8e3d281bc812b02ac3064007800e0f6c0ed82a30eb20adc2ea84c3012a0ffc06390950cf630da04ac095056e001c8fa84c310160a8c854807d012223d44788adb0bd230ac53189e507d6033c34380a10be22b5425184d30a810d261a2863d06910ade04a8ae685470254574429d86362d5a048c09114c5025600383db03b60a743ab85d523ea02541f990950eae464c2264095800e0f6c88f8a0700fa29f4184829d000e47d437d84c30c6a1754840880b0eae0f6c88f81db14920adc84a84250636378404a867f054607ec009801f0c32096c60f83730e3a4492212c291052a259c067816515921ef43dd815f07021e6c3f487a505d22c442c381bd023e07ec05086c902110ade4b380cf07da2b240af8381215237e474e806f22390a7600383db0cdd08ae2ec857d184105965ad8ac8822302541e340d199fe041a003c007133a0a745928007137902461828a28800f001c048829d07ba109c40587650ece1a1c2e8851b0ebd024603e800706120a741ee842710161d943b386870b3a16ec2e8851b147214240548a49217a240c33d918d023e1a8461182410f620d1c3cd831b02120434067807b138a2f14146400780fa284418580a7079e232c463829d07ba109c192880b0eca1d9c53986870b76174444e8a6f0f561ec4284879b0fbe207c43284bb021a12e415c82b70b320244029802d084a0e94115834b068e047c18d8a59046e1f0c3c9800701a20594088451b879e029c18282950a360c5e5c482b8853b1a244ce8ae70e020754213807d07a229ec1848a47019625941e78295053a1c3c18b831b0ef62b1a125c24d04961e72423c06f03111dee1f3838117d22002387c3cf0f561f640f3870f05650a761e78347069208ac08f829c8ee71974861429d853a079a387c11f17411c063808ae68d0b17a43b886ad0d621a12380c9ab1635109e213899d084e1c3c3af80a7079e1c041ee8a6315b622743d887df243e1a1c346840f15a91d7e03e8a288e1f109c57346ffa23a002489844278d122c94213469b8d1a374a213c6890d36109a36cc4ad16611ace17487e3053d1aae33287208d370fc4430468987a219be9128b1a8cab0f9c564455d8bd641e228cc3eb0f6e1f8c10382e90bae2fda213c4270a321c041488a07137a033c14a8305079e029c58885bf113a21443d587b10fc61f7c17486bf057114d61ac8ac88a370f3c44e89b28a3323244668a7d089b30ac91044278dfe1bec38083d100fa260445d88b9138a284451f80cf07d616fc1848a4907e6109c10387b90f7a1eb43f485e907e61dc450686a7081e0ba41ce8bb688871c4428b857b02ce1572213c5d718561dc214fc3cf0f2a1eac3ec8109113a1fac2ba921f0a0a142c58785bb16121a1c5a98afc853b2e24159429187d6281a065ca47014e26ea03ec6d900fa47d436c807d053a1b6403e81db186a23d4478829115d20c6c1ec80cb07f20a7a148cc350522254436c870115b6161c55883811e110c7e32b8772853b0d0491742918db204f403ecc35133a1b6414e868700fa424c61a82910eae254456a85c10152142418f8a63061a009c8418ab1084e1eac3d887b7103e12ec2ca89310ed2279218fcc350db201f48498ad501521704148831f084f308c4058c40863f1b6461a830900fa424c56a85090f621e6c08480c9019e27942f5884720e10a7636c844d00fb30d44ce86d900fa1a6c34387010de20a4461a895115b6310456a85870b7e308c05485090f621ebc40f882b09761664299407d8db208e41ec8c550b4a01f2065c3f906361bfc9228b6117b501f636c87010de230d41488951133a2b6c6208ad514c6161c2df8c2301521ec43d7879b103e20ac91f85330a6a166428c851b084a109c2118ae111e623bc284830909760434084868900fa033c06589e50ef6490c40d85fb1562110c33786ab0e1e093432a4291847230d436c839511ea23c44ce829d21262d141a58ad5063e047c0a285090b8202a46118adb0f62207c35986870d2e1a4425c861908462b3c0458673051a0a4433382c71b42364c39d8d988d671b6414e844d87b21d9214ecc35133a23c447a86d9053a1a44922844d0d662ba2226cc350db21a6c56a80a90a1223c447a8691248a1d7c343870115b616fc5318309169e047c24d8c230f621e6c40f810d097201ec2118acf0ce611325a7cc350db2298c184869b15aa142434888f1072a08e41ec8345077a0c6c55883e718ae279461b8ae8853b0a745d786d8894f1c44102c5170bb2081214ec29d061a30d44ce8ad501521b64284870115b616fc47888f514c60c24253811f0282308c3d8879b0212033c4f28ba9108f0ffc57444a7986a0e5436c8a630612267456a80a90a1223c447a823907b20d145a783b307760c6c55883e718ae279457485ed108e41c48898c2b010e129c1464c57819e04243ca87b7040205640e5429d872a08e41ec829c98ab0a6c18682cc98571ab461544a796ca19642539244889b113424e4c4192a231044ce4c5383ee0432627d1dd037d30f62df8c3c9897))) (q (q (ReplayFast.packedGroup 6 0x5dc44d899c8b4b17c40f541779136001c543889b02ee0f342d28a6313ca2b5406786b285cb007400b80dc82ef226c4ce889b05ca05da2d2c0910b4a228244fc3ff0eb2077484a889f21650b9644d88a1074a024453183cd0b4a2b5405485750f621e6c17248a191362b9a44fc691186d226e1d28887012122262ff870485ff0fcc17f488787a60c4c8c8484da1562d1a3fbc04302990e961d28ae88fe72a1c1bf8ab086430c841b947df861a095c1fa90a48f3b122c04646f58c2a008c19146f38036003405f4685803602fa1d2c3a523d202421d2ca7d074a281c06789bd000e2a941e6868516161ace05485750f621e6c306c3090c191a1658d80910cab0f842d245fb989636421d2c3a515d117c60948a0c8baf0f4c18991fa8a3700ec05f43a581220ca618983f105ff0f4c205409585120bfc1474091812202545cf4291818e0bc47c0420786fe2b22066c6e50e41025604880cd07ae02520adc5cd0ecd02561f7889a812303340488a1102b627140678309040e260452480951451081e0038a1d13020f342cc8a390aea1424834409587e60f5c0038a1d0ba2103c3b38695012a1ee43d681eb147e1be4342409587d6033c5af82071486175c92b868481230254531815b012a0c54048899c84930fe45dd40918122029c6c886ff182637da04ac0cd07ae056c1858249111225cc443898917320a544de83f30a3217a43ca87710ede025435886ad135a17440ab4249814e0f3c06683d702b6001c12489d3149e033c14a8aa507e6146419487d9243d0926066824905220dec5928a7c8523092406683d70a360fcc46688c9014e0f3c2f487710ede1ac435681570b7617442e687eb14de29cc3d887af0d1a04a43ef87f105720e94148451b849229f2173c6f30dea17ea14fc12905231bdc19b424d8cb61862124c15b019a09241eb83f30bd21dc43b786a70d621ab4148824d07d6227c45081570b761744432850913e90a46067889f1142055c2e885cd13ea1a3428d4249852a029c0ad829104921e5c3dc8a07019e2d7c04a824d02122c5c58586a70a0a142c2518c1515fd056e14f815b1451093614a824921f5056e14f899d053e056c0bbc007150d056e14f8a63014e195414f8315012205dc7c080c9049a0f9c558838f12a23644091815a849b0a54053809104921e5c3f281090d920ba2124c0a70f5a09342c887ea82ef195414f83150122033414a80a7079e077406386a70d660f9c4788ab10f3a15d40f38ad5024617c44a883ab02ee2134280824901920b9c3f287db05660cb4777479d8d660f9c55888f1018e1a9c14a80a7079e07743d587b10fc61f7c15c868d15aa17c41d58eef070625440bb8b8f10991ace06386a7052a029c35987eb0b2209343f28b9505d11ace14a83ff0f561f8c5de4655853e2ba2172c3090a122e54084429f819a0f5c14f81dd0eae0fc484a85f105ca0f5c1f8840b018616641408d990e96365a1d0d21f171224ea172c3f105ca033214fc29f14910cd637292410e410a7e4de80cd066a29f40538007060a0e841cb829f15490e861eb8bec86b3195453e433586060d6419a839714fa029c14fc3d7052a0a7a1acc00715490cd61eb911e853f0f3c14f896686531a1c346840f15310b961eb8408853f048c0f387b10fbe2e12126c3cf03aa1eb43ed877503ce0ca415940cd819a09345cf8a47061628140658a7b062a033c6c886ff1bed0936523830b000e2a8c0668a051376032c14f8a7b0622093456382e5072e25946c8812302be395474d80430e150b965638aa306fe2b6a126c0cb1376291c502829f049a29ea14fc30b079e0a5406783eb053e1edc3f1835916be081c1748ac7162a2c6c2eb86a707da2eea151c0c31b5109361c583a0845b0a8c3d740cd819a2b9a04cc2f3013103364a68ac71376032c066415b8fe63952066ca47000e2a8c1e683190d660e5c4b2812306fe079c3d787f1066a08b419b86f30dea1eac3fb87e307e203343ce8a7a819b0c2c48c8915052a0f9c58d85ed018e217c353870d05d20b941ae80cd049a056a56dc3111ddd25361c58007154626ec06583f10bd641e44b2812307062532359c6b3074229ea359ca4706160a541f38b1b018e3e0435380c90d650bfe01f82fe929b41c46c98e570fe7010c89847a98f521fca1d0c31108190bae1c1837f12990b9e17583a105cd2b3e31982ce884b0fac21241eb879a16fc09481ea94b317f43824a0da1560cda3bdca7b019e2812003c007173e0e443bd49b39a5e1b6c69949039b6e1d2c6dc48f38012053a477c03d050d232e00980090181231e00f8011017922ee11f8ba491732f84558479da1722c6a3c9c3d1070e10223bdc00707a2382a286c4ff182e14348cc475f861628a2387c60f0c0e1c92380c6390d3d1ad63ae91708d5f1abc35a86188307060c0bf80248d13030c04f407d8eb62c0a003c07d0ef61d7c85480070d121c0418a8d910b3217441ee87670e0201f418a80070d121c3c3bd875f215231123afc0070ef63124003870100fa1dec18a868901861d7c68285d109560f74192840f0ece1354269833f1de23bd4769802f0c5611c45f982368ebf01f406180070e021c3c3af877b062a1a24142803b1df244c405e8f810026007400f8097011a17a4286854118563bfc3a28ef68ef71c0457345658b9615922ccc5991302) (ReplayFast.packedGroup 6 0x18242fe8702828f36b41588f56827f16bc281413d8692051a09dc5d902ce082208ac6150c061c22056c0ad0d1a0e82052c3eb10e9028e37b85a48133160c0b082b710e902460ed8114800f001c1818091014642e445083d52321001e1728099014a024417e82eb000e04f4052809905ca0bf404882eb23ea130c31a81db014617a42ea90b9027e1db435686b102760d7470f87351c3904ee27986e7027504fe003863507c61b9409f870886bb304c5314007a17622e4003908e85fb028c2f4809103b61d641fc876f0ee21c6435682eb07c6175484a86a885d72b9c172c09901220f548c880a2822b175435441118c5a429a04cc111012202640518b4b21720c52088c091013247d426183e301461d641f9840906220c4c1f181db071648bc854811502210b8e1f982b481332b9c04c80a305670fcc91e4099813242e405141f38c7a1c1204cc09903e60e5c57341f38122028c0f98ae6852300bc27d409995ce0264052829105020bac3bd8e030e963802148c0a3012207ce1ea922481332b9c05180a50bd20bcc04881db0eb20f541f98313217a02641e386ed08120e2c1c8832282770b9415986188233019c5ff808c81970bcc42340a58122032c05280a315ce0ffc0ed875907c6425433740b5816a04ec0f940cb8196028c1ff809103b61d6408c83df212a19bc573411981960a4405140fb86d60462065c0a301220f5488f839110be0f5488f83ff0bda08441b38f81018e076c3ac8119078e0c4c04c409185c602441ae88f111ea0bf475080a307fe17b4108817120f2031c7c08d77112e217c32f80cb0e4a2e4c300823b010e0a2c33b84ef09ee126402390e706c21b8407d8cd686c3439c66d80f91a5d0b8e048835d11e223d417e8ea101460ffc2f6821102e2225c83c885f018e197c7c081dd01961d6483387251726180437686e509de13dc279823b010e0b8c8ae836103860a0424f804f15ce19542e6843286c32e343f9836101f6040466c43619b6a03cc6a0435d8196221c05143019b22341406f8df685e7006c00a80dc85c742245b985b885670c0400f80dc824317a427390bc8197028c090809105fa0a447c080c71d4217b483c8d7707fe08440b8889710be197c04c81dd0ebe032c3ac87250c02185430b86ed078e0f743f982b3038a2e4c171804504f613bc87389b285c7048404882fd01463e0442f80c71d420ffc2f6821102e2197c83c88970e4a185430b8b9301961d7c6bb82910c021d640ee80990dda0f1c1ee87f305660714375828b0cee13cc27784f70b7212642e880470b32439c66b42b385264344043804520f90a4e1448287011619da148c2910629048606580a3024202444968397164907be7ab874b1eb1048605183f301960f5c3ac81dd10be031c2f68b251f0208440908099078e0ad408cc11903dd048614981208197032c57341ef8dda0c8a065c2e301460fcc9148aa301460fcc17180911376291c065830b0432281442f80c70bda3e0438686a720f208440648ac702b2075453d82912409075618c83cd03aa0a541f382e9074e1f943f385910f5a1f6c3fd81ef05660cb41ae42e39dca0242149c75906c20d9c1e382f30a0104863ac836106ce1a02051cae90b9e2c6c051812105260d644b3429384362ba41498a0682432ba45248b1b0b9e028c18586b512ce04f455283cb21520284917811f09861a1c8fa86f107c6349444d8ac9140e0c640eb8121212e29f414a921f019e473c3ec87dd0b2e1edc3f187f104120b8c1a983368d6b086c574889b140d173e58d80a3137a086410e8a0712ce2ba41f883d70a6b0e5c20444c7879a16fc8f14359872e486217ec99d04322792175c9650436281215ac39110c10a860548c530ae90a4e5a580a484b30fc48b0424b819e21ea117c5cf034d081e4658c0c82eb2e4c0ba802482cb199487a412187d22b22052c3d52231028e58d88c915d2024426191f507c617543ab800701460c4c32a869123f6048490280a482430c4c31a81db07de0a6c84a86f5078e1ba430c82590d5e4292052c00706b22b24552831905d629f450389671616033c0af81650f7a1eec3cd87a50ff618341ae80a103f6047c39a81bc814747d437884c307c61754003891501460fbc188840706f60e5c0528a49154a281c564896707960c640af81211622161c09381bd0f520cda090c9210d1e1d5c0ed83e3212a18d437885d50df21bf412c812105261abc17c4121800e2a945648319140e0fa40eb83cb12ce076c09081fb023e0cdc3f687b71002165c3b441219592281c4b3815f000e2a9418c83e903ae0f2c18586870142131c8e78bcf034e0632052c63503b61a8433d82a10d6a0bf408a91c703f6003439340a3922a130c34391f50de2001c1ac8ac901460e5c854840d01420c0c5248aa514fa281c10383cb052a0c640eb8be9239d028e5648359000e2924552891d123e29f45038967040e0c2c1e582950632075c0678b5b0a6a1ee43de87d90fda1dd43f4921f056a0cdc3a9875505c60294051822f0242092a48ac3e3074923361be83369193024458d8ae91137130c8fa83e30eae076c1f8911f215248bc205838b022a0c441898110874b0fb41c584088123024485c83a48deb246c37a817787c20f1a048c89b012205dc1f08ae691430c2453146b38d863be22f8c4ef1f0116961e685a482ef)) (q (ReplayFast.packedGroup 6 0xd6c2ab82f68917088c1df83b906e200cc147863300c21d743ad823d09161862256cc2517a6318c41e8c748917106c1df83b906e212b459d8c2517a631a4631848b18c112b62d585b1083615dc2568bcb185a30c461d855106ae2372256c41b04c612b45ef8bd7230e2f52256c75906a6238a245c02f0699098e1318b49192e117c640426384c62cfc2348c7884c7116c23a8b4280c31d6c3ac8c0080671d6c1dc8759077e098c13c803306e2018435583bf07720dc4228c5ab0eb216c42b78722885330946388451204110163a38cd285ef0b6c52b406184f201843a682d18e6631d2127c4e718f900ce13c803308ae093c8cc806105ee093c019845704f2466448f8060849f09d413182790066018412783bf07720dcc22b83c307620b6431f842918c6311c6168ca5192e0d5423c8c930c9e210c2028c9f05a22de41568a228853119c17bc91d18d1093e16c823d049e311c2338c4c85b30b6422e846719010b6664b847318f1093e2fe865f049e0f0c1dc82f908ae0ec422e846708c630c46548cbb19020b6c3278843123210141688b7f055a282a127c48b18c50186019827904ea098c13e875918d630cc628806119360194329824f06a20d5466382d90cbe330c81087d510322b34391424f87620ee43ab824f1866326c1e183b9077e0dcc16c871d0cbe0be46618c5105b60ec41dc840514c215fc65a42d9847a321422d8cb4849f1014559406184ea09f46288263186609e41278061186631ac5ec8353077e0ee41b883c3085230cc6358bd906a60efc1dc837107860b62127c27d04c630cc13c8c6b0066115c13a83c307720efc8cc8cc706e60d5412784ad05b30bdc1d883b905b112b6127827d04c630cc13c8c6b0066115c8cc8cc706aa0efc1dc837304ea0f0c214c3b109ee0be416cc40514a5093e13a827d18a2098c619806185b6189a019c27d085200cc0308c9a806710a413e803304c63b5c6194061885209f401987cf04f231ac1318c3304ea31440308bd90eb61d6431c8ba305b201740ec824f0ca219041a884ad198d18e613e826304ea09e42148c51083600cc3e78c6b18661d742da83c50b56168c11184f71986193416d82510c720d540b28cc68c73330c62886390d823302030c06110760d4c8108c9b049e189e49d8cc28a531c8461d44ad8ad61ca2245c751192d10a6131827904ea246c214445198c60194612403384f209d413e803318a210a661f8751189900ce406827904ea098c13e891b18d630cc0198c9b0852461c65a442984fa098c13a8279123620340198c9b08521df4619442984fa331c0198c9b04c630cc3ad875905b6330c2a68351213508f63ae875b0446106431f8618806709f41318c3304f209d43ae83c30b6a0f142d583b90b4616c4111841b124232142288cc702ca186c31c863d047a32d42a18cc1198a14a43138429006612ac2568b83195a452424582f717460b64535445184fa098c13a8279083631ac3ae875b07720efc111870d06e6114430c863d0e62331249dc2d909ee2e8a228cc3306aa0f0c1dc866105f2330c16d8a5508a2022c52b893f196a15540d98bd905de2f0a490c41b186631ac3ae83c30b6a1d6c1e285ab0772168c1df82230c7e121c0b28619198e0dcc330835505f2330c16d8a549237246c3ae83c307721d6449086c718e21b7c33086b9218e319a490c41b0eba16d43ad83c50b56168c111892102ca186433086c70e763342490c6390c7a2482496c7471871248636987471999246e48d874d18c6309436f8c6709de47145cb491f8ea21ce463a491d8e7632f248dc6c70e9a31c248cccb90c9e32a248acc9b190a117c5a648f38ca6076483a823091e30f5c3b348cb855643aa464c8c908ba119c6e048c99b7e11cc6e448b98556369245bc63b0f7922860318557089108b6092822d18790ef62f083f104210ede1de83b706e1226e033808c90c3194c8824847a1e211223fdc3a90756466403c83708fe746640e747e987a20d1c20347e7802a23ca3f2c3d323dd1f761e8834708111f6e1eb87648f7b170c83747bb8a224372221c5d908851ea62e08c2289af016426b454b805a152a09dc3e902750f062e188e6831700d40c543af8782009c34383af05a11e6e2e392228ef700e48ad477580ee489a122c62f04890b966a6846f1acd0b7616e8e191c820b6c70e42dd85ba0b947c4414f8036053a3afc3cf03d91d561e78a2a8a0f0034004850680eb01d489240d7819e035a2d3c5e30add04fe2d3813e8cd301dc22a44d58026002405e436b8cd21862180c30106d6338c07a8d78874313541d046a98d0235343548d668ea717f422a434787660ea41a346fd8036003406046f5822e053a370c2230dc11bb62ea876a89f316ac2da84f88dd311dc804429d83ba0a7209bc13720c91a06340901108be40aa370c22705991ad63408d4d0d5311746ab468188d611dc7ff466f8e8a3be21a5d0cd086637fc31d834a8ba317548548093116d173e31884388b4b26840548ad88b3304940de425d84ba15b22cbc0a912d5164602084368017002c00480dc89f717a45b283ff23320842279d025207a11ac6af443b8c6e10ca1d0c63708750dae07480e319a90d9e05580a712e10d863ac831b1c250d765bb87f4869318ec38142fd815225ea175c39517210b7616e82d91f290b961708fc2856f) (ReplayFast.packedGroup 6 0x19dc6ac436b8c22180c1b185c70d390d6e2778d6a86af378c78843558bba16e219fc419067d0d3e22b860b0c0619da19fcc8118fe4222096c1e5035604b219ecfc70aae3ad216dc5fd0c0e1a82128c35505b6094217bc05505ed0be63e790f11c0e095217bc02d03460202177c2ef05ee343c0748e0085ef03fc0768ce685df387469880e71ded0b4625788c285930b2474f85551e550b262a985511d4d0b062a2920f0a8d098e31288ca84c3171c478425f86a2153c177424f80b200ac0d7808083e71cbc02d4137901a01868788928806704dc0f9806104be311c1318032826f00cc030826104be0994111824f0c7a04dc16080ff18061d1c5f542c1987e1d1c62c426381fe2fc2127c75d0eb6106c1b541f383e600ce019806104ca2d34130874d167507ce0f9806104be099409b423da2fa02020f9c06103e608f4333824f0ea22472127c06103e608f4333826105a107ce030826104be07cc36e8c3e83e71cfc030825f04c607cc36e8c5883e701643ad87570c7a07cc1a182c1080a1e2441a87030a4e093a160c4d7035e2f020f9c75b0eae07ca131c26303763202131c73f191a018412f8c4308d6191402c844510361e3c040853d0da600ac5ba8c8917720d0c16442418cce1c7a0b6c049067905963ad87590d550186019816d02ca018439f8b5880c30904030424f8c3e11dc8bb416d80c21d6c3ab816d00c209cc0b2824f04c603fc60142638e7e0592127c2410e7e3162120c75b0eae05b619f81f282cb018413d8033169a09cc09bcc5101fe2fe2030c24102da0594030875d0eb61d641118137049e106c30c863d198a098c2b5871e84c71cc4663424f848205b409b823d186600cc64d8915049e098a09bc2f702da09046198033051e018430585fd04c6199432f8137170603cc5fc41379986326c01980450582091c09b8ba30c86115c2328915108632b209bc2c1008a0ec42d1822300de024c09b913084c705b412081650e6e331a120c2f702ca09dc12086590ce6195c13183b10772101c3ab8ad084c70efc1dc8373044618cc12682630ade3292131c4690e6e32f2120c2230c66093413b82f702ca0184019875d0eb608f430c824118f200bc131875b0eb20be438f872102fa0d5c64b42f9985a329440a87d50f1a21cc64b424185f2117c1a7873718ba30ec1208f6f19a10d3e17c845f0eb61d6438f87210a9e05f41a8834f18620d5e0dd886e869f3d5443042f98eb61d6461486530e6e323c38f87210a9e0d44131916b22b2383217bc16d02ca00cc1118b4d04ee18cc17c823d05ed0be65998b3707860ee43ac83bf0cb2195c1b98b5d05f20d6c5aa42f7849a2d0c599873716ba098c127c65300ca1d6c3ac871f1cc61c82126c75d0eb6106c126416d8e9a0596019816518c208f40b68c630cb61984147824f18d505b60b28c61047a00cc59d843d02da31ac13b86590cae30fc63a84290faa20641b68c6882db00cc336816d051d05960198165051e31ac0b6c16d0d9e31ba0b2c03316760594631845f184a09dc61f834f0cae0bda1a7cc3f184a090417bcf6f18e109063ae87590d720b5c3be41658eba1d6c111841b02ca31ac319824c82cb0184019816518ea106c336828f04821984127cc710d7605b463742418eba1d6c111861904820bda0b2c75b0eb215ac332871e80c30ee41df837100c209dc0b28c6b049e31d43ad875902da426c1a78c6e849f00cc0b28b3b184a015c5e9806104ee31ac42487d50f1a093c1ab872d18e6491c5da802b1f95093e030827702ca31ac161824f0da231ba17bc75b0eae1cb40f98c72849f018413b816518d630945e988490fa220d40198b3b05860b046378b7105ee093c1abc47f18d1093e38684ad049e0d3e35d8c7085ef00a430e925282cb1cdc0b2416d8eba1d5c0b6424f8cc208f4127416d85861c020b2c06104ee0efc1dc837100661d6c3ac816d02ca1aac5ae416588361d742da83c50b56168c11182f718662f2c61d8055034619940b2823d0c7a30a461c840518620d3c3c442f780ae0bdc3328cc717be383c0d187d50f1a0d5c23f8cbc880b11dc8d642f780ae106c3ae875b0eb2088c11e86190c7a0bdc20287290eb616ac3ac85b10e4215c217bc2f717b2321466281a3005e02043c48cb5069f20d459142f785ee321423a8cb485ef11fc23b8c8082db018413b83bf07720dc401982f7047a098c67e875b0eb205b43908b5c82db0d3c0b68450869f1d6c3ac872117bd05b61a981a302da20ec7078c9a82db1d6c3ac87d30faa0d3c3c6816d0102153c0178729191d11463ad87590a510bde0198cfd00c209dc1df83b906e21d6432082f718662ccc5e58c2d187611ac228878721e2460c2234451834611ac29e808116d600ac1608bb1248e24b217bc03319fa018413b82f70cbe331c5ae8bdf194a11ac70781a30faa1e341abc53d01021d1c5c5802b19a60b049238bc885ef018413b83bf07720dc4228866a80c30efc1dc837100660f0c2d587570b620a3c030848b0c82195c32d82f90aee0bdc63a8c3b18ba2f7c668835305b6296a17bccfd07720efc1b882f706ae15be1e183b905f21d646238c2d19460d6e1aa82db14b90d5e1e183b905f21d641ad8bcb06ae155c562435b8eb219441aa87d5103222845ee8a5d05b62f4217bc3c307720be41df8371187e30945e98c6318e2))))) (q (q (q (ReplayFast.packedGroup 6 0x314378826107521bc446986f702b6242207ec0c507e6248a062c445001e089c00b8229003a06741eb8815078e009c07e8687081e03120cec1a10fea103445e819d07a20f54902886f1092219a438c4910a91212611188d51116048c10e8848833b089c114819d078d21be0078021038e053242dc68d12091fd60d0840b081a0f541e88605001e008430b81f10716442c382822310b621bc3fa88711dfe0aac76f4871844621dc4388d1e90ef0aac69c88718352219a437ce5f1ce203fc67c485b802e008411188bd10ce235444586f70246242c4248217122e228c4f7818f0779212672a82ab1ca5211e72f873f1cb507c6112822303e10686013909507aa1814007801d017a184c34f81a11b5e22f4053888a83430c2c45e419d801e005c00e81db017a03f20c8c191035a06dc0dc8cf2832306446a181ab19e906460c881a91ced065e0d08197033a06a47284197834233d40cb8d00834306b40db81a119dd210e4458219114520f63788336904721c405588809043144c2fb4819862a364240ac1db0eae0f8c84a480f966a001a404c27f19a91fd6457885b024621c21b8c3a906e11f4e12b90d28e6302ac05489848e5f1cc47f5872f1fed1cc6398873d20a11d1e2028d48817f004c00480be88a30fc42f08c1b077a2c740ee875707ae286c85b8409057e1142253c57b094d1cee1fd91b88e5b18bc3fa472987de0c44836470187aa1724758870120c91c7e37b85328e030ef43558b1c8db3112c2d3450d89461432369c5df07e61dba35dc5c70be51ad61ee87668d43177c2e3876f0d421dc21a7c5bf02520d3a115c16104551ac635886ad0c311abe0168057118a0952355c09300860002350c65f216619ec0ab46818cf6198430c46739e6238140758d1483ef041c0fb81ec8c93176c8df42518c9209421b0c72506c21c7a000c001208d060e000818282eb00040ba466b80022e6a333c0010d5d190e0008b9281a70004069464180022df231fc001116902c600080b0830b00040c24135800204d231ec001248904e600081388c7300049054627800244322c7c0010b1d055e00081568c33000430c402580020092311c4710db10db61e8836c858f0b1c393461f80c21e1a30ec0410869185601680550101131608981c1007a1312308ca9b0d1a287a305c2d71c91180e329806512fd173642387c28b6300f403481c1011915de2fe871e8adf43145494117822e422c1d490648a8714742a143bb824a07a21d6c3bb075a0d122a3c00d228914a62ab8f208a2b20ac41144eb8bbe1db2268c3f90ee10dd61f68374899f0e1c86944af9dda3d1c1708e04895b0f3c61e4375870e0dd2228c35f078d11161d8840a883f0c4c4d1441d8bba001a20dc5c7000d02b61e780ac800300040034419987a049462741bd824606f2125c3eb04950f0e3db80d686db2e74203436b8b7e1bdc843434f83d64824299433f872210320fdc3e303f50cf61ff889685b317342a241ff901e2d120b4c68d1b35045608a80f301fe36ba08acd3501f2337a011c4ef0bed00062fb851100020d8c2e388fe80330b247514011867a3ed2000c0190022115c1b6808d02d20db40008283022a1032000c00102d20e5c3a7802282d323d400083630b8616144754115850a0db2060c5e100bf17242f940238832008c22d84671fa5008e20d84191fba11cc7e6400188321144000834f088900061a78000803f0aac118400186d611441b684570c06106c00c80110832007c046802308ba38bc00082a500be3dc413a82471f56038c46480c122a2231a02fc001054a0cfc20c84510046117480982d9083621dc008841d083e007c15888c9018213442dc84eb07850006228841906d6008c22e8e2f00be0cfc80986450022115c00c836d011a12b47b8800110421f0c878844908a2106422e836d0a9e045480c85571d7a071439d8fd0800310647178001006a39fc0e081c71d7a3c5c7e881ff02d23e3c36982691f5512b6228845d06da106413a86d31f55045620c81151f1e09b425641158f861f3c30586151d3245aa011c36b05b2106420d8877067e11441b6860b0046006430a90111c7e412402f8623095e3efc13f827504d23fa47be8f930072194c08a90eb0f861f3c878880922d619442248ec906a2413c2a781931f021ca208ac419202200e43118011083a107c00f82a50562375c06084ab09a216e4275904b05c22cb43e88835219610bc11b8e4d0a4e0c9408a904c895f0dac71f80ed1e650dae1b584af09de412a257c36b067e122e35e904887871aec80a436b88a2117420c836b09de40521b5c33f0832114422e86bb20250cfe22b833f09a60daa19fc41d095e133c20f868709160db419f83c30b7213b41a78dd71c7e038479944d78aae36221e1c6110c061d5c1d883c3006632d434f828305950cfe25784cf08a2106c20c845d11920cfc2768e2f01c23c5a257c45706d512b63a68fd085b3106c20c82d91969122e1b6841b083221dc141802686d70dac28a4451883619c41a7902a85530aa46ec4445888a402422e903c888b118c22c901086db106420d836d069e10a6340846908fe11d4800440588b6119c6a7436d8c06182c22b836d0832106c35a86771acd0db6301860b08ae106c202845b06d9101620c841b08ae182c3018d491a9a119c33b8d4e878b11cc6ac436d88e6) (q (ReplayFast.packedGroup 6 0x26c014853d21f21e1c2a787cf22d60d440c9820d2266416c247881484cf00c4770816d1e8608f60748276846705b47a18f3b00623b8413d8f1104663cac42582651dd908ce01a816d1e8600c4770827b1e763c442428edd0e923d22018c03502da3d0c79d86310096301c605826700623cac24284390a7e14e411e8ea7034a13c4119423d8cb60bd4334423382da3d0c11982d11e6108ce01a804b02da3d0c60580311e560cc477680ef1e02015c2428edd1e9200b479d847b01021e248658e4d0fd900c679d846900b210f401680311d4e0b240d2823c806300c4776803502da3d0c79d807b04de3c441198f491dba123c7988673044a09ac3558ce11e0100c601a816d1e863cec2348267005a18c40258c0718160d343298ea704e63cc48a9848f0d6e12fc6d0843900b644cc3128235056200c43e186af032a1f3c1a880df165a381416b820d0195099e01a816d1e8618c40258437091e3cc41338eed04e703ac3688e0484cf00d40b68f431e76012c27a8f2b09363d2441182338c5200b42a5832f0f8905b601a874504663cc40b68eed04ce1b32119c84908ae00d426684cb1e76368402d82ab1dc200c40ca81a509923a9a0b6c84908ae00d432380f104661e243c390cb21e221ac2188273090613342658f3b1e56368402d8f65046a3a9c0b68ee084e703c479887f51dc209cc366c1031e0108ce02b884908ae01ec01a82ab1dc200b404081950d9a3cec0d28ea704661326089804b08621334264885321b10aae07882731e0203d46d0886b099a0aaa435c0350e8b126c3a2486790e63cea3a8cea70d563812133cf3b0ea2099c7884233893608ca424c0351dba1d167a487451e751b3679886cd0ce5205607b8f308feb3cc436688008f37191c1338eec806b3cec01a874b1e851b1e8838eec84671d147a440e38dbe3cc43638232806b1e6c78080351c0a1fd4798915301c636823fac79b1e0200d43fa480181d638123cdc79b050634523cdc03500f619cc168ce0522a6037c6d04035806a019c0388d151dda1e6c770827702060b4479840359e76302c60380351dc201344008f2a84ef09dc780404d809a121483584f505ea416a400c0351dc209f468a82651dda39840d8802b00ae11a48b140359cc200d4776826b1e0220047989153102a3682411c26f1e21205613880f51a29200673080351dda09ac780810304e2345201ac0351e5613a43688f30806b03bc78082831a2a00d4400918508d23cea400c1af0fdb0a04788479b81de3c041418d15005a01bc0398ea71e560d3479d46d181de3c043668f4305063454368847b1e751b463668f4301de3c041408f110506345401680570da202043c391791dae3caa368c1bb1e751b360778f010d9a36840498b410da2016a366c35701ee34521abc0ef1e0209fc078c79b1e2103be3668f1d06ae34540778f2b01e2381427b87ed1e8d03c640080f11e6120061ab8d15181603bc7958c070d9a3c742278f430ef7139c3638f468d9b1dec70280ef1e561b3427b8f468d9b20043668f3090031dec70280ef09d23caa3bdc0ef1e5601740788f3109ce3d1c81087d121960c2c11845a99e6213a4262c0e91c090d5e0778f2b01d2381427482ab82063cc2077c25f01de0aac68a846508be3cc478e82d1a2a60b42155c0ef08ae097c329806505563c7401c862b08b23cc41428f1106ae1f448658f8504c608c47268da100b60a947a484d305b616a21abd02103b23d1c2778e04855703bc1558f3108c23cea155c25f00ca193c8a9805b1b4208d407187c31c0a1f3c810823389de3d1a077c25f0ca601941558d1504663cc40778f1d0c9e454c02d8da1046a1f0c3e7830904a503be12f82ab1a2a10f41ab80ef050a3c42155c1031e620aac168c0f51b410aae016825f22a63c743158ed70f862034074826321d62cc4702805b054a12ac3e9425f8dba3d0a119c2330dbe3d0a119d1c51c0a097c6d0803b1dae1f0c406877b1e3a124c8bf805b050a189413182ab1e2200d41198e61065e3b747a4425f9ede3d1c1688f1d09263b3c32b907f0b523d22077c25f1cc203bc79d425f8ca6019426287d1102e095412f886086af3cac14283571d4d1fd60788e0485f713a417d47ed980e302c22786c71e851f4e39386a32496030a3cdc7511e751bb613f87511e2115a62df81290a65150e1f186ec899f18bc3168762894f0e343914497805e11d42b4400d801a00240c7415b87d2056a1ddc5bf07750dae094836a880b11a420244458b861eea213c3ed099d070e2e1854282db070c0b6440f8c5e44ba1e5c033165d0e260198c1086fb306c5bd40918eae02421a9c1dd084d0d3e1eb879a848b18b4122433f87c2227a114c3951175089e11382290eb20fcc1e341778eae05da183d1fd000d07c60f88822845b177c3b841fb9b2e36542398d98838b07142b841f1814e49820d0c517069d06761c487d282b7059c25340fd8b0e08b206ec0a703cd031624c8285092d00862ea81fa802f0cfc06283f307e2229c06283ef07da0fcc1f88225002e088c00e88d9124622fc46f88d1004207c41cb80dd019e0c147048e171c360d4c6f5832d03823792010c0c507e60fbc46888bf052a23641e580fd060e0fcc1f688df10d60df40af8021002e0fc40c4831903ae0f945e788010fda3a6c19b8217023e48bc44740fd81fa) (ReplayFast.packedGroup 6 0x75c161816702c221b20b3c227067a0d5c0eb85d90586059c470923512490b0e1d185bf044e104420b84130ab620cc4148925058614ba0ebc5d9074616fc11385270822105c20980770da61c342ac88331052075c4348531135604a446b43578af60e8a19ec22705ee0cf44808899004712f40118b1c867b0e8c113857908620b1c11383a307e20d5c2288b352452241c46d80a9067a477c2634357844e2c741d18413077a05642f085bf05ee104420b84bd0da60d5c386855f106620a429884ef058e0e8c29382f70822104c2fa8f1f1ffa17140f291bb1b8d114602f822708a22492218c8a900ee2292113c22711f50e8e1d188fb0bbe478447443a3874648348fe892487732cd448343a3921e01dc486436587da1e4a1a6c5bd096e1454298433d8822105405485c1096d0b1e59a82f70a16142447e405f80be23ec02f8227a13223e202fc05f0bb61aec492405f8da61c4c25e805f0bee10442098121044e3c4c31886371e461b3c792405f8bb6017c19e834d11220b1c10c897911510d362ed82f7097a01dc1f989ef0bee04842778f8110260e8c1a6867106c90e8e10c88a4867b21e447d821d0432217419e8894858f0b1c44843658822104c8158fff0c620c7e18f867686af3e0427b84fa86a7481c91b434d8b0a2212198c61d1a1d0cbe21a843300121d4a0bac13102e9050e2e483df0286003c832432b8b3e169a193d20918790bde28885f685eb20c441342c7843a21b20a4c5c502910a4638d857283af176416388370f8220a40eb8411082e0a441d1890d11f221d42988217023e479c44642df9222244c03b88ec85a30fe411242c7882e104c0b0855a85871bc413042ab87a2440a153c0a901ae033c18487808523105420b859a84f7143c8a642778d1e00c2139c38106fe250a133c5c70ed50996186886284c717840c18210822f194c30f8614800317ac25185d3030a045c1dc83b104220004832411783b6045c2dc425f87c61742127c5dd0a1e453a126c24d049e24ac0948956849f048c09389a4849b26344a28125151d08f601d8067222602c460642338c6a19f4018400f801e1aaa116c00f0d01089e00786b0844b003c3504223801e1c02000c00f00010886007824c8123003c0484183801e060a0bac00f02e90836007866a83e3003c33341bb801e0d4a0c2c00f0c85034e00780d282db003c31f4157801e2da209cc00f030904d600781348207003c31e40f1801e04e2077c00f0c7102c600780b081c7003c41f4077801e163a02bc00f02ad00c60078618804b003c01240178bc248ea007c031001e005c1e986e10d0e009c1138307124500c618388f6803b0f74384400f860e23dc1838917060e015c00781dd0061003e1838313117a1814309869f001e185c00e892305c6089c382840307aa2cd405e81f110b636ec3a18dde80af0c1c02b81db07aa089c4914057860e222c1888313119e22f40568b35120901361fe822c806b0e2c715403183b6210a014c0311e8600a478e803508e63cea01ac0311e8600a478e80351a2a00bc02b88350ff212ac865804d1e021cfc36786c31e92016c7a3863522f600a478e82a5058608c47704057809a3c0440b80291e3a00d468a80311e861d3478880570db61b0c7988f4709ce24a4795405780621e6c7a1404d8062097a01ac0351dda00c47a1826d01e100d601a8ee104ea3c040268f2b00ae4714702405780623d0c01a8ee104ea038c780404d806a3b8413a8f0100623d0c36f877b1e6100d601883571e8500c60268d15006200d4776404d809a3c4402b827b1dc1015e0188eed009a3c4407782811e0101360188eed00523c740178057009a1f543c6886680af01dc77080291e3a117c2388f2b1e6213a40b6404d80623bb402b810300f6013479581bb09ce19ca081c04d1e5601dc77080311dda13dc7a388c104ed013603b8ee1044600c4776805700523c74017883b165a45ac75382d706a2040c40d878f009a020473081950092044c10686430195083603b8ee102db08f4702410380621b1a03bc0311dda015c0148f1d005e18ac03b82911cc2040c3c48787106a432c8788231046e3934193832b02da3cc410684e9220e3caa106cf490c5e0a940148f1d166212ac1b290f10f9e00c4776862b044210446028c091c0a06ec8bd805b054e1a2c2738f2b0ca62cb4430884105be145c40386e283773bb47a384af1f0d05b60148f1d166212ac0188eed01de3c0407b86231b42016c02182c71001040e0188eed00523c7403b802f10cd01de0148f1d08ea3cea018c0291e3a09c41358d151e0200c422f84710b523caa018c0771cc2099477082711a2a09bc788826b1e02089407a8da102da1e248658103006105b607482f70ea1040e0148f1d04ca3b841358f0104e2345407a8da1005e098c118805b054a134c3e984c480ef00a478e82711a2a09bc788826b1e0209947708b2b0f961e340748e05009a3cac2748030809b117c12740319e623454081826b1e0100a60148d1500623d0c02682711dd901360188f430052345401ac28304fa3c040778ee0806300a468a884909223cc479d86df0dda3c02014cc07181605b47a180311dc208cc75380291e5601dc0264029806a05b47a180311dc209ec7888c07009608cc75382651dda044c79d81bb0446302c23482671c0a01bc35580011b42))) (q (q (ReplayFast.packedGroup 6 0x13ae90d91f5098618d42ea81db0bbe48dc92090610e12024437384e109d518a6251911a845f08bc100455ba12200a226ac65d06ed0bf617e8a26840713546064109821233fc10140b1a0d202c2278c71115690c8e106820e834b065c0d242a78a120a9a156c5bf185d047608e8322822f117c08b42a784320a9a154c72f00b5051e1548147055a22e2154cf7f05523f02214c17d20f510161f58a6682830c641bf814086cf13c41b389c28093012456c4317879e0c5c3af43c58d52156c214840507890eb6232902a847f08fc47783ac8c4f40642ab8ebc8c470c14428461f8482307a30cc60914b10c8e37783228c2f1dcc14346158152029c50c46138506103215ac3f105691816391802914ba1c4453c42e588a20b922facd451e1a06a473c44518bea11442b445f588da11e423d8d4e8bcb3cd468981b11cb9069672c8e4f034a33c22e8cd6109e6119c6aa42e585ca357a2cdc04b086d044e08990fe8953197c018414d801205321b8c3ab06e1110e33681ee86d71cd47af414186d61e140a0429f8f7e44d209cc4a9027100861f185d513ba008209dc4430efe04ea0a0c3cd053d04ce09981410049121e24380070ba2166a2d4c5110b51178e2ed86ba8ba317448fe895e8ba347f42f185e50ba225a458e85c3097a13bc8ca45e5a45625a22f1d1fd2426174458e896112d224bc28484bd09de178c09482e3128d178e17189610d4a05444a386f71d15174649b8219125d16a62259115227d14968ab85248b37001c4a9909912a908961ee82248b2f45cc06b4487800e47f4243458f8b1e1b2c359458f9dfa1b7479f457b8a222e9a2bac4df0ac515a6805903d08ea35822adc6a908521d1a1abc5c106ad121e4b2895312d2257c915892f0152221c06186a3090e366a2acc123024a2a5a2a5c3eb217229920b1c16302c227622a2c3871ec501f632f807c8a871c444ed452d82c605844ed404980922682278c0ab0b2d105e70084171e6d121e346893c86c31a344e341bd870606f2144c04b09e1091e37b8360847b08f48a4406380c6091a0d9d157051106460c881b2845f076c1174483879a120a155c3ed05550fd631690a285f317243dd428f890e35ea132c29b04c906761fa819c848f194c17c409187c60242081c3dd02061d9a024cb3d14590116184830b141500861238049008a0082144d123045900fe144828f007e02321d7c0270a5a0eba12ec84f04ba169a29fc65b0ad914f651b904c84bb213c12e42cda19a23941664539a25a4922224c65308910b2e2fc82ca8a5f01bc3d9416f804e05bc296c6871021146637b89fa826b04d40e8429182fa0a4216cc51d05b113ee3168ace8493179412444f58c024282269c239075a4232266c51d09a6133404644f1a3823b743b544d3808200f42a244cd80d201b48ff44c981d237ea0c4d147017e06220c0c5e3042206040c241898d0a0622218c4311f89131e6d880df1c4106ce89d8cf11a0e06cc68744c58bfa385225bd1d9059d12be05f8c0c89070c6409188cc88a311fc2398d4a889b2ab45558423155110ee32d8572886339bc2968faa884f01048e041df83be113220fce0101be365a20bc2e11dd109ce139894907062a0220ad1371511104e2cf87a0882314742d343db8d321a4c01841778c4e05da1dcc521228505ce0bd8172874701b43ce4359876a306c313417382e60092173c2cb059e18b48eb4201860e00d20a9c0150012054a0ddc5eb1f3606ea0eac035000e4264572411b8dd6046c29240b58d2e1a44018403595c602d401a817586064812051c31906fe028a05acb1915c602d4522841113722c5401a83a3014e05d40ea8a0104320b9c59a8b0683ab26ac55086d30e1a12f435383bd23f205640ea8ac282eb03240678f81140102d601a835915c502c61e681ec8027172405a83df01624194009817483d30ea45c040b587be02d201ac80f006a2b8a00bc0170bc20ffc2f88770806b2c1c4b1800707b60ee401a8a01082226e405485c103d229dc85c8b1883d30c0c1f580cf060a29141e991fb1586057c10087b90f5a07a45a3811f15420e4411c836c8823001c9158b18806b001c4b183db07720c0c58385e104460fc41de8c1b1372103420580a907a20f4c55080c3024600d46be43b9960e001c2088a01082629dc1f78b1924560ee44dc441396320b9e1f9922b05ce26e2208c931163229dc5838007044626e444380ad14890f6e10e821b1372088c500416981861a8c0b443b985ce0e8e85c8a7685cf02a4067860d019e1e543cb85190f5a0e742ba405f80be0b9a1d0c05f0ef10d5e054821906ad0dd6331921521910d862c385688017198c864800b24290d5e06781090f2a1e5c3db880323d6035a1a6c3db04c50cf61c8841e80fb01f41b042df86261f9203ac37500ea109a163c08b249d0b0e1fd873b042205c406942638b923ac4832804307ee098c04991b88577178435d4227886610ec31d8764842b18ec21941d78aaa401a09cc5e7027208520b3c3e303ae0aec0b38020816f02cc05b80248003035400041d780963b7490a854282cf0e842a140f181e2215202fc00700be059c16382270746075c44885c9215e27fc050811f0772104420b84150699075e113807702ce48ac446405f82ce0e8c17b805f0af22404915887c82cf059c02fc05f05bd059e19e85d906ae) (ReplayFast.packedGroup 6 0xd4a105c75705a507ee32691a283f3001c0278c1906c506062c38af4809f013c1058139885a001a027c04f0302013c2f381390a05050e05582fd014e2662027c0070576001c1a285a909e210e4127804f06c2121c11183d107a6054412680c30286043e055810e8287050c6be404fa486002449881f92186001c1a291b9018e16a42788439049e121c1b0822307a20f4c0a8804f219a37d4020819108060a2a027c0c30d46054424386a503f619dc31984f5009e0a0c14282a886c3031c57541f9800e0d142f391b9018e13c421c84f3099607e2154c3610b120aa40a3861102460dd21b0c0c3085616241548e6f1cd63a141b08e6c899716a412785fd0866121c2cf85c90b8e15b432c8aeb07a20f4c0a881fb049a050c42341fb8186054424384cb03f602ac2ac89ae89e7001c2f380c7248613c40fc859f0b8e12ec2b644f1868a0ec400381dd079646e4271914089db1b3c3618d728997132c73e8e8708e63a12265c4cb1d1a116c74044cb88ce13b21a2c0c701ab0354265418787220d1206ac00701aa474c8dc8931030e179c2fc84f083f707ec21581ad1bae370422e8dc889e32d9c30786070e4213aa1e5c5c3034d050e10e89a881f70c2452f40d5800e093c2f380fb0b6a13e428180070a2203543ab87590872121c2f3821115d627bc0a1840b081209fc18980c30d46292c1c884f100fe0f2c59082b116a113c60a8824d164e2eb40798b6281f7001c2f3821109e207741e3840909d60e4407d41f9800e179c2f941438b92050c0fc44f1818e132a276c45d1cfd132e2658aea89d746bc2f944cb8bce114635d8006815702a405583748873001c2fb8007129e05e4274842d8b4e167c8f2442b9afe361422d846d1b0213a46c142778d2a09da202cdff086a01040e643eb87ce118c6b343e783620eb423c84611ab10eb623e847b07590b4e3ac8aea83631744279847f08d2409a0d2c5510aa63b320cdc3a905a506660b08ae4832f065c0d2819b033206c4751419b9a1e066c67d42678c76099a104c40504110f7e2d0916c8783104c86e42f585ea2f321dfc5c70d690e9e2788ae486eb26044bd898500ee260a18ec3eb04550ae61e7878305710a860ee82ed063a034a117c509054105a600380978622025c0b482bb00ee27320b4c097074e0c4c18889cb166a088c4c5837514e21a8c06181690a121a346e9821d128225e401a8dd9078229d42bc851114d9025e1d38313062247f459a8a710d46142434683bf02d20f5485785c903f23cbc04b851114da2ff479a857f0b0a08bc53a43bf843200844c5416986ea05a453841b38946143c2ee81b2874f0c4c1888a1300ee28520d9c27b036613fa1bac98b014e284a14fc3eb019e0a7c5af4361846a1f0c3e7830916590d4e39880a713610cee525868d16190c8e1b089f685cb0efc01983448447088c00341b58bea06d468981ab19ed06d60d781b51cb902c605485c10a1202c2125c30904950b26249804108710b0e10e8e5e81bb0f3c06e42af84321faa05dc55b01750a364cf80a915ad0136573804d15d5097e80882311ef9085e85c8aea830b024c28d416d843200844cf41379bfe012c1ba41178bb60522078c0d901aa06140b680f107be1bf207bc2170775020631691b680c31d6c3ae8030805b01b422a400f9a0e3b547718287051a003c781802d00c237e2016ced51a0e2f9c5f5802d1e0e123c12f84e309da132c2d6806383220744243402d81920c0c0168be917ca1194883877d0a9a205c07b83e72196364c0498b411e1a18948758237052a0abc18c86bf074d018607580df1e0e454c6c9400f8ca6117c00781371661003e0318df90ca6018422f862b00b200b43c387c3101a02041188237085a02ac15281271b26003c72b406388be18ac02c802d00c610b421584ab022e1e1c3e1808101be08c411b81951b260a9409386fd1cae010c7bd411788be3b5a031c653026d003e021845f0e4e003c2558e9d1662045c031880c84bf3b5478691531b26341c12f84691e11097e7678234841b0b24294802882cf14644ea413b8cde3bda098c1310a7a28dc7f9873d20b904c63788825146e413c3a48ff481773ce405d8f40825f3be405dc739005102de1728451016e15a42389010816f11f437440b3a3ca0802039d239000d01c62f082c28043484c00340178e7e413a009c007002e48ac00992332472088c19d89d7153e04ec5424017802e001c00992391515005e003923909d62a24009c12f000e47e4111801709e2153c39185e1064a0654575922f243642a49258013026202cc05d8149016e08341918021062a01140b38eb700e201cc0338f5f1f623e2c7dc81171a75004e09791f90a9e1c8c11184f1005248bc0098315008a097c76d8e1f0382039c69d4017825e005c00342f988ae0202097c12f05f214541a98b3516350d4e85885d313fe04c419d854f03b61d5c1a980068a2b0f541f9853485f304bc17c8b3515cd0be609785d30a9e076c3ab83e305f22ba490d8eb1245e04c457483538946177428785b90a4a150217cc353000d04be09783d50676349417c8515141229fc589813b1595145619d922b140a29ec5878ac70277033c09d42f9800e17541b1412f825e2b9c9158aea825f001c2618687064a486c854922f0142047c2758adf15b20be428b85bd15a615e409785150e3d)) (q (ReplayFast.packedGroup 6 0x117e3138ffe88bb3fb47eb839f1fc1115e22b858a888f115c22340238902008a22dc4750045116623b802288ab11cc01144538b0a008a220c589004510fe2858022885b11c4011442b88de008a211c47b004510262c0802287df15fc01143eb8af2008a1f3c46b00450f562348022879b119c01143c588ca008a1e0c46300450efe2308022877b117c01143b188ba008a1cfc45b00450e6e22c802286c311040114337887e008a182c47f00450a7e23e8022849b11e401141fb8ce2008a0d2c1a50499072639881c881e30c1414f4001800203c206bc39101ad061e1e8818680bb01740fd401385ae004a081c41b0205046e2b3811a85cb0ec417242c98c620b2218cc3bf000d0896112800685db012c4078436829b18c42cd4015802a053216ec46d00450076859801d0ec50b660ea922d006908364ef82191331004600885530aa23ada0d2c1a51d92155c8274019841a0062150c511236a1eea145ceb3002215547dc426785360f4c1f783c6849b3b0c8158555206d091e24e80a30a26126a03fc07f004507ae35183670646366a0f3c935227d07261458a3c837b185416e41b183920bb205bc0b70942008a0ccc19913d106068e08267086d050603684df07961152087cb470246313a07bc00d21d1028e24f81b1004502661e28022812f108c011404f8ac2164c2af4023a42e013c01180210542050410e8958809f00841508023043a0f52013c4e909de013a011c007004e17842db8007004e0aec1f8802302820084150848715de170459e8b4714662f8c5494027800e043c1308077143603dc0a08021012e1be40138655016a02642ed84530c9247fc38e91470e160f9c16c402780420a8401180a3000e043c50d8687004e060403b8a3483030f3c05387eb243e16341e187d8812f001c08780f70046050401082a1049a1ea406e8181073d009e003810f01ee008c0a080210542009c12680dd012e060632a8a3103d6285a013c007021e01dc21680f700420a84013809702462a5204bc02300420a843d480dd14d247a45174027821e001c03b8099000e286c34387570bb645042608565012e009a087c42d00460084150810f168e17044078aee821f2a4c07bc1810046001c0a08021054203dc03b810f15ea049425687a9146a1954578410f80420a8424389570caa227449c40f78302028c011800702820084150895b15e630f409284ad01ee0e6c3d48a3301422bbc58086d3097a1c3432f822b15f21c4c087418186ca0b8c25283608147028c4f8410f87b6198a051c1411266008c01082a10146274440589ed024a12b44e086550f5227aa051c1411266008c01082a1079a2d1c09185c103ce27ac32a80a71381008e003802300ee028c15d89f28147001c01182610de201dc3d7882b0f561edc0a080210542028c405895d15ea060409285bf0a66164c3b481bc8147001c011807701462a5206ac3090749008e011842d0f561edc06a810f000e27c485c8a6d014a0f020dec36507d5043e06a842b000d0356011842d01461ebc3d28b0107e62a4c57983d106ca161c20483eb06f6008415089f115e6057c2cc4023800e17dc00380230132001c2f08b1d01aa13a427540d5800e490c2f085f30b8616dc1de83f1233212ec08783d323d22fbc06a410f8042043c0618d970e82367a06bc31304721fa2051c0a30f5e1e9400380d700ee026206bc00702820084150895b15f2160c0de815902c20ef44f840a3800e176c01082a1079a1ebc3f8814101ae0fac18c837f0146132c1238483066e255c08f91410a3a42fc4be895a848f001c01082a10146091a265c3eb0282008415084870906091e378826113de2bca06bd0d7248627cc25290d7000e05043d7882b0f561edc01082a115ea25741238b010b260f5c06b809723f512964f78006885b001c1eac14108050ce637987f68283001c0a085e3067226ac5804339828225e419c80070bc627bc352856f1e721d3c1cb8f0e82830264003814123f20ce41c6840d246a34941a8842d064a483436986a50ade1fec7878f290e9a3d04135854d1dd50506216800707d60f54906807700420a8401a814115e50f56003836107aa0ce2216c4a5067210b426592351525132e54884a513a20ce400383eb06c2056c9068a8e894b001c1f882bb24522a4a216c36513560d82215c9ef0131100e59a8486802f100c3a0872b002d100e201905d0e6a4132201c7330e9641521e0c9ef15f10e962848356873f2a340f58aec849b047c8f3824c81332b4c1d282a115f60f044ae858308562bfc2168a9502460f341c1840313e6058404c81bd073e1e8c58087ef107a0982216c42b06ca0d82215c3c112ba0e9410e82a087832b4c20183390781100e57f83d585762c021e0c361246a2c021d2c3c1074a0d821e0c33904462b4a1d2cad307aa0e9216ec0ab131d051e7d582dd028e220c7e042ed832e121a150c99710fe269a148c2a105da0a7400642498e3609240be829109ce0f021f5cab715522ae403b8aba87cf10dc45b843486c31c8c1b08028875b17dc003436195f61c4455d4359a0ee18ec0718537094a10da109c3d10a8907d62e481f520ca3034033821286ab2134241417f87ee0a74108817f06b106c60d883e7075a0fac6ab43538dee26d21a2d1e102a10bf6300857685a7018432042a98b8a128c1aa428b854a) (ReplayFast.packedGroup 6 0x7e1d6801f09d200bc142862d03b203fc67484e70d8233aa0ecc3ad003e13a41428ce30cea076422d83ad003e13a4140828505dd076601782850c6218b413783ad003e13a4017863101fe132200fc01f005e0a14318862d03b209be36b8d5083b318b4318802f003e019407f8f1a80cb1b5c01740599c6613bc811401f8cea007c1de802f0c5a016403286c101fe3c92032c0ff1e4d01661d68675003e0ef401784ef01d203fc6fe401f850a007c017862d0dae356a00fc675073e007c032802f050a09bc3168058803f00bc14286330c5a1f0c16c802f050a18b400f8d6880cb19d4142802f075a0e7c32980650f9e40840ec835b19cd0b6636b8d1c80b31b5c693405580ca1122029c49f201900be1408285092618c433a802f00b23eea017c6750c6218cc1428281005e13a402982d91f6900be3198281005609bc14286310c5a18bc33a861b0786014c7e28f891f8234c47d5802f077a3ed470e805509ce3f0a0a3c1471b5912866b2845b207d127e81483bd1ac5126e68683bd1e3d125e68483c51e25124e33a843e891f123c1cd83c51aa1123e801842d1ab5057e4f1815f155d123614f84611bea4122242cd0908563442241cf0b04fe3442240c42d1e3111fe1bc848088fb410c2168d7088d710ac22c8d6286a70d4c4c8430588d60c141e683e71ad10c166ad8305205911ae6b8904907aa40d2231c4631ab635a41cf8d5088c7118c80983d52005118e22d83bd2059118621684232025115e0318dff016d113e1b7901a803b18242fe82db0039111e1ba868d135d01f603e876e8207040c6864443824a049c4b64123936a048c207ca9d024a2642201c41b15d50fd674781ab1fd50f7675e819f1fa10f0e02c8fab1f7610b4698438980fe10fc085437d8bd60df21b7c455073e40d21b5c5c511cd0da62018006868313dc8cc8500855f0abc10c859685f3100c4b342d99a620ef47d542c988c611841d884551f690ade2e185390f790a4e14982b70aaa155c71b42b78d8a37b2149ce3d1c86154c6f84287812e3422123c45b060a370a11ac2351c5e38dc1d88e3e846b08d471684551c7108d61cf83cd1c6107be0f78dd71b960e7c6e141ef83de37041d88dc883df0f3422a8dbe828b0adc09841039e5a116478a410196ee428a06fc46b1335031606283cd073e4072062d04f0762406202fc6090c1e040c575405980b2108c16e8d2a80b334bc22d8fa880a7014c142826f018a017c02c40c5818a0fbc01583f501be34846968d3500ca194c1cf8d2b22a6335c2e6823481bf19641ea845b227a3e9a062c0c51a5e0f547d940c5877e108c696405f87aa1cd47dc40598e6a34ea029c65b00560a1413780531a4245e469582dd007218ac69784e919ca19dc316862f1a6a34e402a84e71a6d015610f864d00ba19e43e887d700be252a029c45b0e821cd48bc8faf1f6218bc851402b9eae031468b802b060a108c1ea845b1eb2346c7a98f5122a613a46d180df1c1100ae02980c51a2e3d5c149802a80a7031468b805300b238247a984e9075900ae7ab836b018a345c2218f590056123c080402b818a345c02a8f530056121c24c80cd8a26001a02ac4431eb2196402a80c51a2e3d5c1c48c0f090a12247a8802f092e0be47ae878b0c5e1b9441c803108ae149c295872d000e1c2473292370b8e0f741a084fd019a158c143868306d103160a280c5092607ba062c145018a12340f740c5828a091c7ab80c51d5d091e0a2849503dd05160038f57028a3d4c1e68f59073e3d4450782c90b960efc68d84bf0c9e18c41c48c0f048e0b642a890a31ebd091e2ed8564828b3d5c1c48c0f028a346c003850f048e3d4422a8f590cb619dc7ab8c0f0712051468d80070a1e091c7a884551eb218bc7ae828506dd091e020824686df1d247a74247886e18742fe8140828b3d5c1c48c0f05ba09347a8844f1eb101560f780071eae0fbc2a783c306de091c75485531ea612342448d17088e01547a787491eba13f491b872d028a103a123c2471a2e12542fb43c39eae160c2014293836e3b4a02ac02b1ea60f0c1238ea900aa00ac7a9865b0525111e1238ea900aa00ac7a984851ea2196c03d81cd052706547ab838f092e1f347ae424780563d4c123919880573d5c01583d4848f00ac7a98489020100ae1498f5100b210f403d81950202123c7ac80070c8a111c1238e65005611f417c444782020a4c7a8848f08fe3d621b7cf5f0e6a3d5a149cf5706d610f403d8421093a1964003802f00b206547ab8675092e0be47ae87870f161b94878883900620a4c22384570c96149c7ad872d0cf6171c00e42939eae153c2a987251d520e3c1b782928203040468d448180f20dda23fc73f1eb911f63bb87868203040476943c3a2f23d42005c6ff0015046e2f6811a8167087410d89708027172400980b283ef0f3c083c0cf020e07dc3ca858d078511ee4f089fb13f201dc4fe44798c1e2d9a23bc6e50951046e8af80c710be3e0408d910e88eb133c851441388264792239c96f0152277a09dc13b1dfd01f603e877083d7030c0f544718b8e2baa237c46f1e463ccc1cf8f1888df11bc1e684551e2511be79083b11e2d11b679985551d4911ae10c89e088d315546c342c18b860b02233cf7d1eee0e7c7b944659f923f1c1e68fb888c73eb47db839f1f7d11867d583cd1f4d)))) (q (q (ReplayFast.packedGroup 6 0x3a041e68e7c89433f441e68fcc893f127c3a78902893f375c3a68db682db05b44f3449d873e409a24dc42b079a11547fe41e78c62079a249c2f1038602fc29f448f8a3a113a21dc1c3017e10ea238c56b0261117622980de828b19940a2442b885640247ff83c1202110ae2159025076240f2215c39b085640aa00ac4110a3a07041604007802a001a22dd0b5000d004e009800685830b04003444f9ed2001a005c00b000d1126908800686d70dac00342b7856e001a08bc117000d06060c0800685430a840034345868a001a1e5c3cb000d0aa6154800683eb07d400342bb8576001a223c5e3000d0d361a6800683cf079c00343df87be001a222d1e1000d06ce0d98006885347940034137826e001a209c57b000d0bde17b8006880b48ac003426384c6001a168c2d1000d093e127800684f709ec00341498292001a1eed13f000d0f0e2228006877b239c00343b78c92001a1b8c821000d0dbe3dd800686c7479c003426184c2001a1adc8ab000d0d3e91b8006868f286c00340ef81de001a19cd099000d0cce1a78006863f1c1c003407780ee001a17dd0c9000d0bc62ed800685bf170c00342d98bbe001a162c5e1000d0af628880068563143c00342a38be6001a145c5ef000d09be2e2800684d712fc29b4249800e143c2ee913905e2093a0d6c663000d06a62f281ad035235a2122c0070b4616ac2f9423d843a111a0ffc0070b92076c2ba41d389ce0bea0e6d0dd000d026624e80988387000433b40718bd201c20cdd06b0012363a086c07f087e0432068c0cf043603445af417d86c6001a0a0c07f043621ea07fc00713de05f41c7842901fe3494206826906e103fe00385f70282001c2148087071e03fc0be80c10416070c238819a8387001c010817d166a0e3c202843908de06d606f81fb08a603a4808419b89be158c45883b68283001c0be841281ff092400340e9812e0832060c38f000202fc26a8676817f0004851407d8bb22f32038c001063d01961ff8224802701a4009405987620f7202ac53b2339014e1e8839117c608e41a381d308910046008828a8057123c029401f8182001a00ac08700e1004e2e1808d099a0032007c00f06de113c1e69002801f404c82483b1205900063168633003e000416f862d001e00ac1ad862f0c66007c00080070a1e18c433a840d0fba0a0c0b48013090e06d49098151002a1d0c0e18d451faa41ac1de8fde8027001c00980c30e863c346a280f31b75003e007835b0c5e007c00080070a1e18b43ed8055081900ae00f8001081a00ac007835b0c5e0004003850f0c5a1f6c02ac313067500ae007862f003e0d6c000862d0cea17fc2fe840d050609ac0b4831104de3e6435c84e920be0b84725400f803e0d6c00086750242003c015861304dd00ae007800106b64884277862f003e001c58e86a70242143c31687db0c6219d42068283062605a402a80cf0645003e1ad8001244213bc090862f0c5a1f6c00f8633000e143c915874300562c740078e23081a3c1414180e71a7d003e206828304d60c4c007802f888e0864191402b8002007c318862d0cea184c22d400186b6007c316862f0cea00040038e1115d600bc141802b0e860162015c5dd0c6618bc01540598c5e18c403240559c7601641de8cec805f00bc00086d70c5e1d0c3a78fc4805f18bc31680010e861d3c828402b89ce2e04268834701d209ca000c67504160d6c00f86330c6218b431785fd000e38442878aeb217200040728ff71faa3dac22d828304e23e947c68045054a07fc27d8415047a050471488f31fbd000633a801f0c6618c436b800100563d8414183c2800318b431780071c220d6c2878aeb2172177400f86330c6219d405f8487005e0a0c1358315054a01fc59c8d3d1a4608c43e190f115ae12cc66c82c5057a00041a38b8100fa139c2a780551a7d00062438aeb1a8e2a241998cf300860ce4683821b082a279c0008f80805f0d6c003850f017e121c36b8675003e18c47ce807f1a5203fc27d803b074600ba07fc2b1040e36a205fc6d706b6001c287862d0c5e384400f8631004202fc07f8f9d1512091415140ff800e0d6c316862f1c222bac33a801f0c620a0c07f80e98bba139c3f9876c817f001c1ad80210dae18b43178e1115d642e428785dd0cea007c3198631064a0b641418315033602fc07484e70eda46640e640e988ba0ccc074445d99e639d41de8e72817f001c01086f3017e18bc318804302aa070c83580ff88ba1d0407f419b800e3844575850f03362e0427384ef092503a60748fe08927124c2638d3c89270a3466c83bd1b650b663188f9d05b20a8e15882a285b318cc318862d05b22e04273802e86b7007c249862d06b6126c36b8fe6893718bc316849306b61b5c3a1904486b718c4249801f0cea126c7d0828306b5059e0678166893718bc249849b050618c43178493093e1d0c807449f892618bc33a87430941126e3a18fbc88b73fac7ea845b1a89112618991ee856312cc1588a2687873d9c22d8d1886b73f3c7f2845b1a810bbe24d8f1485b30ea48f6426f8c5a18bc81c8b29077a35d2074cd47077a3f5a032c0e900c907662208d0e81ff350c7e883bd1fb503a60748d53073e3572074c3d508b64012032d01720620ef46b6402f9f3a3e7c1cf8fa2803f18b4142802f003e019407480ed1a25) (q (ReplayFast.packedGroup 6 0xf4c061808b0c3a11bc0f784ef02f102de1f7802f9bb200bc6cb40538c1e222200bc2f7083a005c151800f083a1144407801505be0cbc05b84e72442014c0e781450cd1014e00a841d08a2003c1c984a700a5005e007880f002a02640be82df03ae0854219813703a20e345bb801681470bf40984015802a48141d682bd013f05540e14073857a02fa00ac2dd09120eb2007c00f002a124c2cf8428802b0e5c007813b03a2112c15e80a2801f00841cb8147081a0054003843d101e003c407861d09220eb200ac3970029014e3528016802b203c0e881cf02f60054099814700e6111c17b834b08ae026491484e9076a027c02980c2802b073c0e88447101e005435282f71bfe11c404c4015839e05ec12282f105be147400a8134835b086c50441a983ea00f42d8889b1d55069e0d380ab014e26ba0d3c0ab1475066e0cd81a709ae37220d3c55108d1066e6c68ddb0aa6373a0c5c5d904110316062825d200e115481b417981c208d20a6c3eb1ffd048e039845d01d240443a683951fa1040e24784110b620262051c0a30932012c0f34047808e0bba07ac41b07b9018e0818063090901b603680f3981a0bea01fc06d1da201e401f40e7881e0c94093812281cb0c6c03c8775183d018e081829f0901011e24b839b085a342a015c11f0351002603180e5001200ac0738df50b9e011c0d640e785be018c0e640e580c600240728d5b1ac60f046b840e581ca0a7c1e2903481cb410c1f3902880c70024182800908c618c4031805d05620bb424381a90bca06dc74740638012017403181c302aa03cc07a8efa80c7454c6e683d51bb10176004846300ba0c148a98281022a344a02ec009060a118c158814d00c5002600482dd00ba03946b884e709d9039622c8f3d01ce13a4722405d85ba0024235847c8013203c0fd8009198232243188220801307ec072800909be062c105805d079637d482481b103e6416202ec0e50416433427484e700f20cbc0cd817900b9062e0fd82dd203500260c5800908c240320c5c00903f603941ef818b079637d482184230919062e0cd90430846412202ecf831c8a415c7cb90591d26017483a818a801307ec0728d511ae22d44318880f086610dc16f800920d6069c26f81cc8417085420e84df0a6d06c615884df23320f2c6ff81b082f3107426f9132807709440bc824d032a00a410583b1041a3f8c13f8fb901da38f444d803b01f2373a106c19f03560832105c19504da3f640cf81ab041509b613f8fb101da38d444d803b01f2371212ec0c5206509460bc8441032a0104046889b00d2390c765825104fe1194076802884a311047f7819f005105e62208178849b1104827420d9d8a16c4744420b9d7e16c474141ff89ce074c27782a083c306ac0cf8e85163e3b020efc51d0de9075e16f826f2375015e20d805683a7195c0e141c790162baa0e2c021074e157408e41799ade413c1f39032825f151c874401b825e006a0bbc45f02ee15442a98ebe82ef075c75d417585e20b7c2664173849a10aa0b2c2df039905560b28657083a0a8c20d865902a90596189828302ca19641598657083a093c22884c50676118a0b2c6570bfa0a0414181d1049e166a0a3c41d088904ee24a83ac82730f34746412f825e3fa41cf8fd2825f10f41d884a0800f001c0458087101e129421a411d93d208644d0401b877e3f7200ac1e105a9001e12883ad01160bc40038269002a139c252801b08a225e41898169244213a4407802103f6030c05d845308f604bc08e81c91b4d04be0678e46823b1a8c170833b1c8902ee7c9904b05c238fa00dc80f04fe0084252808b087206d40fd8f330e9e3c2a00ac00704a2022c0438021101e00540ba800f811611bc178845112f20c4c351802f001d001e12883ad011603fc00384e7094a006c9028021017615ac0b284390396203c26f839504da074c097811d008a0ebc2b1841b0272163a097c33506721a9208ec11d01be04ea05dc80f01750476229843081770bc400d920500421294045808309ce03fc0438173072a09b413c81c5023a16cc291843909d2074c0bc8339080205dc0618045017647440a3849d025d02ee05d80df08ba10c20bcc6a5027202ea0b9c4e7010e072c0b981e10416139420d815596de2baa00dc2f10036167c151401b8382071c252808b010603fc04382f1087215c40b2880f09be07fc00d80250266077c20d840d0d4a211409cc20d01be025c20a401b811603fc0e082f10ae205940ff84df101e13a40e384a509ce021c00d81e10ac6103420d8aeb009a1dc412e83b502aa1a22003c0070a3a113c0e08410800f001c13c813902f2126a0aac02105d60552003c007072e05d621c843a800f094404582c9000e15cc0bc81750875001e128808b01fe0a64003849b881a10ee128808b08de12740fd902a84a30a14000808b0cee02fc32d8251200e3f3439e8ffe84a3022c00086770cb602fc1db8657087605e40e08271050a09f4141825109361274256873d02ea3e7a256c1751f711276010845c893700a439e8f0484a33ed47c88fdb1eea3a148179033165641d412840e981d2037a07dc0fb012e2b5a20ac6a508ba105480b43bf9f9a11547ed42dd8cb6070a126c2dd049a126a16ec49d077e0b74800449d893a402a254ce851cfe0ec474643cd879a0e7c22a8e86879b) (ReplayFast.packedGroup 6 0x604213850680a3106c1b78474806300c416c8759209e32cc826870f16ee0d74372847705be1c94825828b0cca0144066826b0005014634e848a80630b640038149010600c43b6923d20aa02041d983a900b6022c6b782bd00420a2c82082df096203ac3528ddb1c8608a4889403182921c3c5bb865900621a743729051057a1b5481f404f85b21d3c3a1874d23561344028804f2172015402c828b05be09bc352904d207e020436a905080b301cc826912f0c761a941e184e7000501568d5841b01de0c5402280671f7d013e02891ab0e2a0fe41a8874f0e861d34112831b009e06540a390b900aa0a94192837b070a1ffc8658239168a1cb41a4825e80ab0c540228fbf0e5a3f12027c05500a20fe411282d90e6e0da422289e715c62b742a5804e80ab01448d587150eb21d3c3a1874d06f6157402c806506360d3403481d506d207744cf8add043a0ab402f882f07921d543da813d168a0eec02a82a9051901a62ae806506d20d340ee91ab07f2267c10e80690786039403f800323561c6416c8759209a0764020835880d30b7c033c36f017d0166028855d0672016202fc327055901661b4838315110146007836900ee0e0c1b28100809f05b411589e6808f00e42238aea80730e0455a838315160c6c1bd8ae5008e20dc3e0804f115a299c57583190df600e44f48199019e062a027c047106e1f04419882907022ad41c18a8b0e9e1d0c39b805f009e27a45728aeb08b60c643b0880b0c6a2b7c15689a103b6145c0ac831b04363bcc05282050192299c1f2841d04ca06740f882d30a1a0b6a027cae5069a268415681c715bd011e5728381156a0e0c545831b0e9e1cdc1bd8aeb0eae106c22d83190ec21bec4058adf008e077416283f7053a00e442b867f013a05641198183009e096c21e823f10b2092415f81b2808f27a40cc807c80730fdc30f8af680370bd41564005843608744bb400388de00040b98021013203b407c823503de0ac40c240018592026402c81d504fe006c00180011db2019c13a8005081204a2002c09904fe006c2d8874d0132000476c8067046a01ac0288467205640447648f93043e18ac01c883b0fa21f5441a90cb046208dc152832502a6149c21784ab090e081c0ae81ef011e0e82001c13100b2075404c82c90e9a04e4002902b20220d8419b804708ce0cb459587c30f8e1f243e787910f3e09a47c980af0ca220ec12a82d704ba3b241a8806901ee0084043846f0006375c04981710de60bcc13d409385ae00940c980931f022eac05d40afa0562cb47c9404784ea026201bc51f089d001602c8046800700dc0f2812d0256025c001800504a6182c057413181320b2413f81310035016604c82c9001e0da413f801b00b204c623781b9035612a202cc2c90132003c13f801b06d216c412c846f0372067c764805903c104a613d8486824f050c2d2833f051903ce02080f2823f049c094892680df0f4412c816b00de2f1a088c16302bd040607d82df08922a9a07dc101001e251c0a880e713221a940888e5f001e05444a380e71322044407d83091caa1d0c39f8e570502396a088c00f043a251a080c405154d03ee52890b9154d03a607d80e7001e054418186dd0dae03a491082ff1cb6044472e40fb880a03a637b8b1281c308741a940df9b561b743658dd103a63752062c4ef0759009e013816a8183476c16740b787a60b9a051c7e71db1020e1d6807981462b5c0078487010626bc10e8b0d05fe01e2051cad7001e121c04189af043a0c4c03cc0790107101458640798d46030c0d38d9b0d9e1af46cc81ff1b3900060e0800080c714240548c530f51011e1f781d48033003c08e4001883a000485c800f0023100c1514007817e074c5b7400182fa001c00c808b001e075401082df04de187400883790002018c2ae804680c7037c074814c802316741d680070032003c010801109ce13a43b6820f02390046045826f05be18740038019001e0754010817701d2457c0318011050607140624063801e09bc16f841b01f50006137808b05be187420d859d000e006400781d50042018c0bb83b101d206941088eab00020a0c13e83a9030a004425b804480c709bc04582df0c3a001c00c802100c60e3c0234063801e001c0ea808b04de0b7c2dd83ad0a0a0064010807b0396047c031855d01be03a41f585170a6220b440e81fb0045018e045826f05be187400380190042011e00787230202457c0da4007800e10a421e832a8033022c00c838f08fe006404580c1071e072c2378edd108900661d6800f03aa022c02382d905460b7c137861d003204041bc846e80330eb45b784e70031011e00781d50106022c30287230052006403c84e721aa13a42368739082d00b602382dd00c5005e2a18a02801f0eb418382bd001d00561d58c26801f0054407800f0042481409883130391003e00b802d09c613a4033800f00424814099841d026209141cb81ef008218740ab84370a6e028a016c137002e003c0109205026600d4098839702d6038409a8379005a131418980b702d60c4c0b48367019e389a070c017001e010430e84370bfa0bf4016813f058207040cd801901c20a4a09bc01709de139c010920502660a0c0be82df0c3a04d611a846f01c207ba099c313018504c6902801700420e5c9108449244a139c14182df04de))) (q (q (ReplayFast.packedGroup 6 0x20c2e080a9021e011430881fb1bb901161e883f3244a20248364009843200240f180c30286011485c8818808b42e402240098432078c0a1843f01862b6451680490d1a022c3d8807b103e002425c8a4d08420242023c5090d3500b617b880f060e00b4026844107de121c01a80ff042e011c05485c104322acc53283e9019e0354184860d0f2a1e5c35e87e30f5a0ba41ce81ec809b203c0168307043207ec02e80951e66074c026405d83f60174243806305ba027a031c2191e650176016830700ba0c0c186807f0432078c532828d00c60344018803480bb0c1c016805d012b08640f181fd14ca0a3406783090bf637da02ec02d060e085a016c31304320c1c0168095001e121c03f805d03f6344202ec095001e121c03f8d050386131436b805c812b003c24383d303c612bc1898099012a027411c823b074601a402a8100813b003c0f184af06260f4c1654095a19a0302016c00f090e0f4c183821903c600b48668095095e0c4c060409580fe10fc686402d860e0864016800f0626025204cc31304fa02da04ac1e3095e10fc04180a901bd024e20f8d0e8123091c22c8dd6811f292c045c3cf061608ba043c07f081203dc66e406d810e0a3c036408784f60364079889a80c72b7456b812500c5004e20e8012810b10741a24081883a05fa03ec41d012101d620e86e680e710742dc40698206000a033c4210045018620e831e803b106c00e405f801e01d2023c00f008d016e13784dc80b30fec1484055864a003c0a886a501ce015402c83530b0e3a4202cc055064a039c352800f02a21bdc1614055864a039c352800f02a22c144da83830b82087402a83551cf60e2c55f4055864a039c58289b5043a003c0a88055016243bc064816902d6059a02ac32501d101461bc8002809f0fb40dd404795ae0ce456c4043818e17c41d6403b86b609ec33084a3056209bc26d84d911261a1c116828f00c202e42908628805300a400d852d040100a6391800f031a00ec1d6802100360ac40148047016500ee007818d0e463adc021800f031a1c8c15e8eb70036103401d828500fe340a01dc029007613a40768df0808f008418980c301563632021cec7020a00a2012c089010a0092018c51d032a01fc22081fb02ea124c6b3401b801e0da200cc043029e02f2008c0410af9002e00c84a500160ce4407874d0e861d3c008800f0e6e0064005801b0e260bdc003904d06921a9421c81231e65006e178876d209e4154003862f00360ee4381401b83fe0d3a008c3690032002c86b874f0e861d341c08383003601dc00882d7075a0acc38b922121ae153c15e800702421ab4826902b01c6180c04c82971f2500460088a8280370e0400c800b21ae09cc559841b044a019422d83e507fa27643438a53019e0c241ee836f0a0a086c03f8141021616542c687970562200c555844d096900463948a5a8017002c00c82f10022003c17c838107062b2c54282bb068e0084405872913b61a1c4ca8ac114ba04942df83090036289432a83a51579006e14a80a70571002e00c837b0062003c17c924307da0e0c3f08005001628244bb89d7068e175c831880b0d0e2724181816900a211ea005c0190062490c00782f906f60fb43f080050706002c4c989bf20c60c6c2eb841b060605a41ba80cf052a10943ca836f0711002e00c80312486003c17c837b07da1f84002838300162a9c2eb90630636006c525400ba4860dec1f687e107ae101c0238117001e0be41a3816905ae033c32a800500fe10fc125858d0c462884405800b0365011e1f6837b07ae101c1819243001e0be43f08005007201fc02385d702d207240fb8a3c808f10fc18183470d0e0d5c0b4403988360dba018c019008e2bac17c841b06de03fa00dc30302d20a5405383cf019e041c21281af0f56037200cc01b0062013c01c8aeb08362b9455a82f906fe00841de8a8b13d20064405815b15bd013e00d8031008d00e600d803115ca00e417c855d13d21764010811d13422bac3a787430e6e1d341bd804f064a068456f805500b2299c153880f15b10166010855d023a268402c904d0df2016c8fb830d209628b436486bd014e40f48248621093d016e12b8095058e0f8414d87df0caa099416684f70005016627e8f3880ab0be4010855d023a00a2027c03100362b9401c82f90aba27a42ec802113420d44575874f0e9a0dec5458385063622cc18c87fd15be1bec3e785bf009e067453382a7055e2b6432a8a2c809f463c27e82410cca3e4c8b5902a803700c43a1873706f6003c1b483810706013c1f687e100360aec1b28aa68037003c1b480050402006c4c98977137e418c4058169063a26da00dc5d700aa292c51089c9101617640b0801b148101561e7805f00b2282455380a7061617640b0906302d20154078405987ae47ec181816900b6202c02c89d680b711ec02cc0a701e217640b08055819e1b2408440518b7e0a540538316809f003c1b48ac5150a2b2c01087290576202c52e89db000a0c745604031809e00c4007836900ee0e041c182e3150500c6027803104e6014411283e51016019439b836907022abc4ec8aad043608aa028c36907022aca018c04f0e9e1d0c39b874d06f60b64018834f00a21db40ff904e80a3106c1de870f16ee014482686e508ee1c940f486652166093c1b780030512) (ReplayFast.packedGroup 6 0xc1b1880f00aa00e2005c011000e490c12c816b05760774001819507a20e1c109831b05ca418c1558059006611e409e400780160044003838b001211ec00780030026087472b40138012000c008836312ea01dc4bb400f8012004400183630885001e1b28010800b1a8c000823d0229000e001819500420212001c021000e00141e18015068600441e8911f000606543f39125002e006400f801300ee0074007918f00bd007e1b88004802f00443948001067a175c1898616802b00441e8911f000600140ca826101ae0f0c3f38019224a0dc4009c00900020d9c19186a31b16337c0d18dba8007000c002400787220042002c07f08820004008800b00b9000e1e18001032a000c089841280070004001804b0825000e0ca81df0db1000617b801300220654001831304fe09a400383ed002e00048698377064204bc0ba80050d4a49041a38277066500160048015002100060048017000e0654001827500220084009800102ea1c740518213000a00561308a08800b1a9483083d700ad000600b801100260654001831102320a0c18182fd06f20014000400780220654001831100260a0c08c8007002e00840ba80a30626080c13a827f00f600ec00480110626005450481870665005e0048013032a004400180210626080c141807703f6203c351832306ce3772003c00f05662ddc0288379000b09ec2c84003832a004c008800502ea000c00782b3000e2ddc02883790082164444d827a80070654009800502ea04bc008838b007e462c0ca806b04e202340208002801f00a40048016800b0084004801308f6065400880a3001e01dc002801f001216fc220801300f600440058419021e275c1e7839106da08e44e4401f801225da002c0130009003e00480130022007c007821d12da0b8c002400f80160024009801f032a028c4ba8009002611ec220807b0022049420c800f079e1e8c07d89c70f5a0e441dd80a109a5007e00481950146004c23d83250706047c37b86a51cf60a140fd8e948027065400f80250706004412c82bb044601ec0fd803100aa004c2eb838b0d46008c1418483047a3fc2011c195003e004412c8013071605ac44d80410b62123c1f891fb007e0eac03480bf04e20dca00fc371002209641118025064a0654044870b005a05ac15d8055075a007c248849510e200d4011803723aa18642c180d317ea1ae45fd85d7071608f41fa4025901e0092018c371032a01b2012c01107e209640b581dd032a011c16f803107a241b41c88275177e00f403780130a3a0094122809b00e500f616f8213007a0914027403180620042023c01102d6088c0c2804706520112023c2b50021011600882bb0d4a088c3518611037a366c0708dde8073004415d80fa80630aec080402d80224884062816a80471c2c0298548802300c4008401f891e0adc14783b68023008c01683ff003e0654220807f00e200e400881fb1acd00461ff807100222db40348e6706f22d9201cc4a5003d00b6016803100fe1104011801f032a06a4575814b07c6098c13983991a85008e01180318786007a011c00913d2002401c802312de007c0a589cf070607ec01883e3032a0b4400383990222063475c40398012279a00fc0090072279c01c8023003e267a019c3d90066090c0404039804200e4011800912de01944d040398012008c01c896f03b6203c20d804523ea130c920906123a202d403e807516de13840e64045801227a401cc02103ba1d5c20d811b005b2684011c02d0072008a016c02d03aa160c011821d03f601fc0228d110016001c4078ad90b82022c0878a2d15160f84405822700922b7a022c195043a008c40780090836078c2578045000e0a0c14289e903c601140e9800b024e36f43658da8808b00240fd8d99024e11ca016c045005a01fc0fd821d009a011c688404d808a00b40fd880f0046106c10e81e3032a12bc02681271b3101360168045008f0b740e981f8808b0024016803100fe203c10e81e3032a11ec0928045001207ec688800713d1011600484af014611cc6be402d857a03d4011c2f70012279c10e819503f601fc57583ff00e2031c42f80230682000c0088d108047002410e802d13ce110403f8aeb10be031c32f800b03f610fc018871315ba049400787a30f4e1eb440e87a90776008c04180a108420f6c251805a805b0024016821d13ce2bac51580c710be0ffc053830b008a018421f81fb088201fc086807106821e64034880500cd011651580a7043a078c06186a30106022c02382bd00fd00b60048755043a28ac016800b13ce2b7404180fd015a056406d8a64805b09bc0168505039900b60048755043a002c4f38add15d603f451585bf02b22e1c432400f888200b2004c0210012203c0228487001e0c1c4cf404585ee051c220880f087e0084022800b009a07347f2841b00aa0e4407d404d860e01fc2208021008a0654407800b00f2015407d804d00bb0e446a1404d8c3a002c00481fd0e520e4408c8e251fa2033c04b8986808b086c40783ad02fa0af420d82df088201fc03c83310089012603f8286808b2b7404b8aeb000e11040fd9010805b01fc0df4009805a0bdc40782190012011410c800f090e01fc0f181fb039201241a3808f1619012622080c3149a375a022c00f090e01fc22081e3018601dc35180070016)) (q (ReplayFast.packedGroup 3 0x624183830f0196024c10e8974800b00440018363000e06540058001032e203c0c4830702de091400282ff035a0c04065852f04cd0016004801100060d8c0038195001600040cb880f03120c1c00281ea80170dac008830700060d8c007805500160f441e980c30089002e1d6800b0b46003c00883f1183a05ac0ee83070002000c0cb8191000e0d8c0ca8027057a063c006820106be110403f840b0de610d41e38cf500f2021c6a682bf096600aa005c01107e205ac0038195039a0914013800a801f00440b581dd05be05941228f4505be00441f88007032a16bc28e837c8017138c1be4007828e002c00880070576) (ReplayFast.packedGroup 2 0x180430006000420183bc8007002400089e7067200244f4800180360024003801100060d8c0008195032e0c1c005880f031205f416f847b0b0e00141b386a3005d0016004800b000a05f416f847b0b0e00040018007032e06540088363101e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26505 : (runProg 6 (evenMask 217) (s26505,get4 s26505 0) p26505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h56 h60 h64 h80 h84 h103 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u56 Z3269 56) 60) 64)
  have u62 := (R u64 (R u60 (R u56 Z3275 56) 60) 64)
  have u48 := (R u64 (R u60 (R u56 Z3281 56) 60) 64)
  have u32 := (R u64 (R u60 (R u56 Z3282 56) 60) 64)
  have good : Claims4 f s26505 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,Z7735,(R u1 Z5 1)⟩,⟨Z745,(R Z5301 u62 62),Z745,Z745⟩,⟨Z1604,(R Z6338 u80 80),Z1604,Z1604⟩,⟨(R u113 Z2508 113),(R (R Z7075 u80 80) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z165 u20 20),Z4154,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1033 84),(R Z5587 u32 32),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1844,(R Z6544 u108 108),Z1844,Z1844⟩,⟨(R u113 Z2720 113),Z7251,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z371 8),(R Z4587 u63 63),(R u8 Z371 8),(R u8 Z371 8)⟩,⟨Z1200,(R (R Z5788 u62 62) u63 63),Z1200,Z1200⟩,⟨(R u103 Z2028 103),(R Z6772 u108 108),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2991,(R Z7432 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z551,(R Z5097 u48 48),Z551,Z551⟩,⟨(R u60 Z1423 60),Z6078,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2251,Z6908,Z2251,Z2251⟩,⟨Z3335,(R Z7550 u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3672,Z7761,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5442 u63 63),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,Z6390,Z1712,Z1712⟩,⟨(R u49 Z2526 49),Z7118,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,(R Z4236 u48 48),Z247,Z247⟩,⟨(R u93 Z1083 93),(R Z5641 u62 62),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1870 u108 108),Z6586,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2783 u120 120),(R Z7299 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z462,(R (R Z4708 u48 48) u63 63),Z462,Z462⟩,⟨(R u93 Z1293 93),Z5956,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),Z6806,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3047 u124 124),(R (R Z7454 u80 80) u108 108),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z572,(R (R Z5147 u32 32) u63 63),Z572,Z572⟩,⟨(R u29 Z1474 29),Z6146,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),(R Z6944 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3427,Z7635,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,(R Z7801 u108 108),(R u65 Z65 65)⟩,⟨(R u84 Z924 84),(R Z5493 u63 63),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1774,Z6454,Z1774,Z1774⟩,⟨Z2575,(R Z7154 u108 108),Z2575,Z2575⟩⟩,⟨⟨(R Z296 u72 72),(R Z4368 u63 63),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1133,(R Z5692 u63 63),Z1133,Z1133⟩,⟨Z1953,Z6656,Z1953,Z1953⟩,⟨(R u56 Z2844 56),(R Z7363 u108 108),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z499,(R Z4977 u62 62),Z499,Z499⟩,⟨Z1349,Z5994,Z1349,Z1349⟩,⟨Z2182,Z6831,Z2182,Z2182⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7476 u80 80),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z593,Z5212,Z593,Z593⟩,⟨(R u93 Z1496 93),(R Z6208 u108 108),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2338 45),(R Z6994 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3467,(R Z7668 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4084,Z7844,(R u1 Z102 1)⟩,⟨(R u84 Z1017 84),(R Z5536 u32 32),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1823,Z6496,Z1823,Z1823⟩,⟨(R u113 Z2613 113),(R Z7200 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z355 8),(R Z4511 u63 63),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1167,(R (R Z5738 u32 32) u48 48),Z1167,Z1167⟩,⟨(R u103 Z2006 103),Z6729,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z7409 u80 80),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z519,(R Z5040 u62 62),Z519,Z519⟩,⟨Z1390,Z6034,Z1390,Z1390⟩,⟨Z2214,Z6857,Z2214,Z2214⟩,⟨Z3202,Z7512,Z3202,Z3202⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5261 u32 32),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),(R Z6294 u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2412 109),Z7029,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3533,Z7702,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R Z7741 u108 108),(R u65 Z19 65)⟩,⟨Z750,(R (R Z5312 u62 62) u63 63),Z750,Z750⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6343 u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2512 113),Z7083,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4172 u48 48),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1037 84),(R (R Z5606 u32 32) u62 62),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1850,Z6552,Z1850,Z1850⟩,⟨(R u56 Z2737 56),Z7263,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u8 Z377 8),(R Z4654 u48 48),(R u8 Z377 8),(R u8 Z377 8)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R (R Z5809 u48 48) u62 62),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u56 (R u8 Z2046 8) 56),(R Z6783 u80 80),(R u56 (R u8 Z2046 8) 56),(R u56 (R u8 Z2046 8) 56)⟩,⟨(R Z2996 u124 124),(R (R Z7437 u80 80) u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z559,(R Z5110 u48 48),Z559,Z559⟩,⟨(R u84 Z1441 84),Z6090,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u60 Z2262 60),(R Z6925 u108 108),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3352,(R Z7571 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,Z7771,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5459 u32 32) u48 48),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1733,Z6412,Z1733,Z1733⟩,⟨(R u49 Z2531 49),Z7123,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4251 u63 63),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1107,(R Z5653 u32 32),Z1107,Z1107⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6604 u108 108),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u56 Z2791 56),Z7308,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z478,(R Z4910 u32 32),Z478,Z478⟩,⟨Z1315,Z5966,Z1315,Z1315⟩,⟨Z2150,Z6818,Z2150,Z2150⟩,⟨Z3051,(R Z7458 u80 80),Z3051,Z3051⟩⟩,⟨⟨Z576,(R Z5155 u62 62),Z576,Z576⟩,⟨(R u93 Z1484 93),Z6156,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z6971,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3437,Z7644,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R Z7818 u108 108),(R u65 Z69 65)⟩,⟨Z936,(R (R Z5502 u48 48) u63 63),Z936,Z936⟩,⟨(R Z1791 u39 39),Z6462,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2586 49),Z7161,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z300,(R Z4402 u48 48),Z300,Z300⟩,⟨Z1140,(R (R Z5701 u48 48) u63 63),Z1140,Z1140⟩,⟨Z1961,Z6674,Z1961,Z1961⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z7377 u108 108),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z503,(R Z4991 u32 32),Z503,Z503⟩,⟨Z1356,(R Z6004 u108 108),Z1356,Z1356⟩,⟨(R Z2186 u108 108),Z6839,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u60 Z3068 60),(R Z7486 u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5221 u63 63),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1500,Z6228,Z1500,Z1500⟩,⟨(R u109 Z2359 109),(R Z7002 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3493,Z7676,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4115 u62 62),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1021 84),Z5542,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1827,(R Z6508 u108 108),Z1827,Z1827⟩,⟨(R u113 Z2617 113),Z7206,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4527 u32 32),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1172,(R (R (R Z5746 u32 32) u48 48) u63 63),Z1172,Z1172⟩,⟨(R u103 Z2010 103),Z6743,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2928 113),(R (R Z7416 u80 80) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z533,(R (R Z5056 u62 62) u63 63),Z533,Z533⟩,⟨Z1401,Z6050,Z1401,Z1401⟩,⟨Z2232,(R Z6864 u108 108),Z2232,Z2232⟩,⟨(R Z3208 u128 128),Z7516,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z693,(R (R Z5267 u32 32) u63 63),Z693,Z693⟩,⟨(R u29 Z1565 29),(R Z6307 u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7054,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3540,(R Z7712 u108 108),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R Z7748 u108 108),(R u65 Z23 65)⟩,⟨(R Z773 u80 80),(R Z5426 u48 48),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6356,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z7089,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4187 u63 63),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u84 Z1041 84),Z5611,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1857,Z6570,Z1857,Z1857⟩,⟨Z2769,(R Z7275 u108 108),Z2769,Z2769⟩⟩,⟨⟨Z429,(R Z4687 u62 62),Z429,Z429⟩,⟨(R u84 Z1232 84),(R (R Z5846 u48 48) u63 63),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2061 103),(R Z6787 u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u60 Z3009 60),(R Z7442 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z563,(R Z5125 u62 62),Z563,Z563⟩,⟨(R u84 Z1450 84),Z6114,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2300 45),(R Z6934 u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3375,(R Z7598 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R Z7779 u108 108),(R u1 Z41 1)⟩,⟨(R Z904 u20 20),Z5466,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1749,(R Z6424 u108 108),Z1749,Z1749⟩,⟨(R u113 Z2551 113),Z7131,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z281,(R Z4328 u32 32),Z281,Z281⟩,⟨Z1114,(R (R Z5658 u32 32) u48 48),Z1114,Z1114⟩,⟨Z1940,Z6614,Z1940,Z1940⟩,⟨(R u103 Z2830 103),Z7323,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z486,(R Z4926 u32 32),Z486,Z486⟩,⟨Z1323,Z5978,Z1323,Z1323⟩,⟨Z2158,(R Z6822 u108 108),Z2158,Z2158⟩,⟨(R u60 Z3056 60),(R Z7466 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z580,(R Z5164 u63 63),Z580,Z580⟩,⟨(R u93 Z1488 93),Z6184,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),Z6982,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3455,Z7650,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z88,Z3861,(R Z7824 u108 108),Z88⟩,⟨(R Z958 u20 20),(R Z5519 u62 62),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1799,Z6472,Z1799,Z1799⟩,⟨(R u49 Z2590 49),(R Z7181 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z326 u39 39),(R Z4418 u63 63),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1145,(R (R Z5715 u32 32) u62 62),Z1145,Z1145⟩,⟨Z1965,Z6696,Z1965,Z1965⟩,⟨(R u56 Z2852 56),(R Z7398 u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z508,(R (R Z5007 u32 32) u48 48),Z508,Z508⟩,⟨Z1360,Z6012,Z1360,Z1360⟩,⟨Z2197,Z6843,Z2197,Z2197⟩,⟨(R u60 Z3072 60),Z7502,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5237,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1527 93),Z6248,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2363 109),Z7010,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3500,(R Z7690 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4130,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1025 84),(R Z5557 u62 62),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1831,Z6520,Z1831,Z1831⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7235,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4534 u32 32) u48 48),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1184,(R Z5760 u63 63),Z1184,Z1184⟩,⟨(R u103 Z2016 103),(R Z6749 u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2946,(R Z7424 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z539,Z5064,Z539,Z539⟩,⟨Z1407,Z6060,Z1407,Z1407⟩,⟨(R Z2238 u108 108),Z6869,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3261 u128 128),(R Z7524 u108 108),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z715,(R Z5275 u62 62),Z715,Z715⟩,⟨(R u93 Z1582 93),(R Z6316 u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7066,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3566,Z7718,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,(R Z7752 u108 108),(R u65 Z27 65)⟩,⟨(R u8 Z779 8),Z5434,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6374 u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),(R Z7100 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4215,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1057 29),(R Z5620 u48 48),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1866 u108 108),Z6578,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2779,(R Z7293 u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4703 u48 48) u62 62),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1255 29),(R (R Z5862 u62 62) u63 63),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2089 45),Z6795,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z3043,(R Z7447 u80 80),Z3043,Z3043⟩⟩,⟨⟨Z567,(R Z5139 u32 32),Z567,Z567⟩,⟨(R Z1462 u124 124),Z6130,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2306 45),(R Z6940 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3394,Z7624,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,Z7788,(R u1 Z45 1)⟩,⟨(R u84 Z920 84),(R Z5476 u48 48),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1762,Z6440,Z1762,Z1762⟩,⟨(R u113 Z2555 113),Z7139,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z292,(R Z4350 u48 48),Z292,Z292⟩,⟨Z1119,(R Z5670 u62 62),Z1119,Z1119⟩,⟨Z1947,(R Z6636 u108 108),Z1947,Z1947⟩,⟨(R Z2835 u120 120),Z7347,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z492,Z4956,Z492,Z492⟩,⟨Z1336,Z5986,Z1336,Z1336⟩,⟨Z2171,Z6826,Z2171,Z2171⟩,⟨(R u60 Z3060 60),(R (R Z7471 u80 80) u108 108),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z584,(R Z5181 u62 62),Z584,Z584⟩,⟨(R u93 Z1492 93),Z6196,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),Z6986,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3462,Z7658,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,Z7834,(R u1 Z92 1)⟩,⟨(R u84 Z969 84),(R Z5527 u48 48),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1819,Z6484,Z1819,Z1819⟩,⟨(R u113 Z2603 113),(R (R Z7195 u80 80) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4466 u63 63),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1154,(R (R Z5724 u32 32) u63 63),Z1154,Z1154⟩,⟨Z1972,Z6720,Z1972,Z1972⟩,⟨(R u56 Z2856 56),(R Z7403 u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z512,(R Z5016 u48 48),Z512,Z512⟩,⟨Z1374,Z6020,Z1374,Z1374⟩,⟨Z2210,Z6850,Z2210,Z2210⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7506,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5247 u32 32),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1531 93),Z6272,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2395 45),(R Z7017 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3527,Z7695,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4147 u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1029 84),(R Z5576 u63 63),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1835,Z6536,Z1835,Z1835⟩,⟨(R u49 Z2682 49),Z7243,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z367 8),(R (R Z4547 u32 32) u62 62),(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1196,(R Z5777 u62 62),Z1196,Z1196⟩,⟨(R u103 Z2024 103),Z6761,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2978,(R Z7428 u80 80),Z2978,Z2978⟩⟩,⟨⟨Z545,Z5089,Z545,Z545⟩,⟨Z1411,Z6068,Z1411,Z1411⟩,⟨Z2244,(R Z6886 u80 80),Z2244,Z2244⟩,⟨Z3325,(R Z7539 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R Z721 u80 80),(R Z5293 u48 48),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1592 93),(R Z6328 u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R Z7071 u80 80),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3574,Z7725,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,Z7736,(R u1 Z9 1)⟩,⟨Z746,(R Z5302 u63 63),Z746,Z746⟩,⟨Z1643,(R Z6340 u80 80),Z1643,Z1643⟩,⟨(R u113 Z2509 113),(R Z7076 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 Z175 84),Z4156,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1034 84),(R Z5596 u62 62),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1845,Z6546,Z1845,Z1845⟩,⟨(R u113 Z2726 113),Z7255,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4604 u48 48),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1201,(R Z5797 u48 48),Z1201,Z1201⟩,⟨(R u103 Z2029 103),Z6777,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2993 u124 124),(R Z7434 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z555,(R Z5100 u62 62),Z555,Z555⟩,⟨(R u60 Z1429 60),Z6080,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2252 60),Z6909,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3337,Z7552,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3674,Z7763,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5443 u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,Z6402,Z1723,Z1723⟩,⟨(R u49 Z2528 49),Z7119,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z250 8),(R Z4246 u62 62),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1091,(R (R Z5645 u48 48) u62 62),Z1091,Z1091⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6588,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2784 u120 120),(R (R Z7300 u80 80) u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z471,(R (R Z4730 u62 62) u63 63),Z471,Z471⟩,⟨Z1304,Z5958,Z1304,Z1304⟩,⟨(R u109 Z2122 109),Z6807,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3048 u124 124),(R Z7455 u80 80),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z573,Z5148,Z573,Z573⟩,⟨(R u29 Z1476 29),Z6148,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2316 109),Z6947,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3433,(R Z7636 u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,Z7803,(R u65 Z66 65)⟩,⟨Z926,(R Z5494 u48 48),Z926,Z926⟩,⟨(R Z1787 u39 39),Z6456,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2576 49),(R Z7156 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z297 u72 72),Z4384,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1134,(R Z5696 u62 62),Z1134,Z1134⟩,⟨Z1954,Z6660,Z1954,Z1954⟩,⟨(R u64 (R u56 Z2845 56) 64),Z7364,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z500,(R Z4980 u32 32),Z500,Z500⟩,⟨Z1353,Z5996,Z1353,Z1353⟩,⟨(R Z2183 u108 108),(R Z6832 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z7477 u80 80),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z594,Z5213,Z594,Z594⟩,⟨(R u93 Z1497 93),Z6212,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),Z6995,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3488,(R Z7669 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4088,Z7846,(R u1 Z103 1)⟩,⟨(R u84 Z1018 84),(R (R Z5537 u32 32) u48 48),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1824,Z6500,Z1824,Z1824⟩,⟨(R u113 Z2614 113),Z7202,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4512 u63 63),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1169,(R (R Z5741 u32 32) u62 62),Z1169,Z1169⟩,⟨(R u103 Z2007 103),(R Z6733 u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2916,(R Z7412 u80 80),Z2916,Z2916⟩⟩,⟨⟨Z522,(R Z5045 u62 62),Z522,Z522⟩,⟨Z1393,Z6036,Z1393,Z1393⟩,⟨Z2229,Z6858,Z2229,Z2229⟩,⟨(R Z3205 u128 128),Z7513,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z671,(R Z5262 u32 32),Z671,Z671⟩,⟨(R u93 Z1536 93),(R Z6302 u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7039,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3536,Z7703,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z7742,(R u65 Z20 65)⟩,⟨Z767,(R Z5420 u32 32),Z767,Z767⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6344 u80 80),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2513 113),Z7084,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4182 u62 62),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1038 84),(R (R Z5607 u32 32) u63 63),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1851,Z6554,Z1851,Z1851⟩,⟨Z2744,Z7269,Z2744,Z2744⟩⟩,⟨⟨(R u8 Z378 8),(R Z4666 u62 62),(R u8 Z378 8),(R u8 Z378 8)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R (R Z5810 u48 48) u63 63),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u56 (R u8 Z2049 8) 56),(R Z6784 u80 80),(R u56 (R u8 Z2049 8) 56),(R u56 (R u8 Z2049 8) 56)⟩,⟨(R Z2998 u124 124),(R Z7438 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z560,(R Z5113 u62 62),Z560,Z560⟩,⟨(R u84 Z1444 84),Z6096,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2264 u48 48),Z6927,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3355,Z7576,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,(R Z7776 u108 108),(R u1 Z37 1)⟩,⟨Z883,(R (R Z5462 u32 32) u62 62),Z883,Z883⟩,⟨Z1735,Z6414,Z1735,Z1735⟩,⟨(R u49 Z2532 49),Z7126,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z263 8),Z4314,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1108,(R Z5654 u32 32),Z1108,Z1108⟩,⟨Z1924,Z6606,Z1924,Z1924⟩,⟨(R u56 Z2794 56),(R Z7313 u108 108),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z480,Z4911,Z480,Z480⟩,⟨Z1318,(R Z5970 u80 80),Z1318,Z1318⟩,⟨Z2151,Z6819,Z2151,Z2151⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7459 u80 80),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z577,(R Z5156 u63 63),Z577,Z577⟩,⟨(R u93 Z1485 93),(R Z6174 u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),Z6974,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3451,(R Z7645 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R Z7819 u108 108),(R u65 Z70 65)⟩,⟨Z953,(R (R Z5508 u62 62) u63 63),Z953,Z953⟩,⟨(R u103 Z1796 103),(R Z6466 u108 108),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2587 49),Z7164,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z303 8),(R Z4403 u48 48),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1142,(R (R Z5707 u62 62) u63 63),Z1142,Z1142⟩,⟨Z1962,Z6678,Z1962,Z1962⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z7381 u108 108),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z504,Z4996,Z504,Z504⟩,⟨Z1357,Z6006,Z1357,Z1357⟩,⟨Z2187,Z6840,Z2187,Z2187⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7490,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z5233 u62 62),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1505 29),Z6244,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2360 109),Z7003,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3495,Z7680,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4118 u63 63),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1022 84),Z5544,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1828,Z6512,Z1828,Z1828⟩,⟨Z2626,(R Z7208 u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z360 8),(R Z4528 u32 32),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1173,(R (R (R Z5752 u32 32) u62 62) u63 63),Z1173,Z1173⟩,⟨(R u103 Z2011 103),Z6744,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u113 Z2933 113),(R Z7420 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z534,Z5058,Z534,Z534⟩,⟨Z1402,Z6052,Z1402,Z1402⟩,⟨Z2235,(R Z6865 u108 108),Z2235,Z2235⟩,⟨Z3209,Z7517,Z3209,Z3209⟩⟩,⟨⟨Z694,Z5268,Z694,Z694⟩,⟨(R u29 Z1567 29),(R Z6308 u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7056,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3542,(R Z7713 u108 108),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R Z7749 u108 108),(R u65 Z24 65)⟩,⟨(R Z774 u80 80),(R Z5429 u62 62),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6362,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z7092,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4194,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1042,(R Z5615 u62 62),Z1042,Z1042⟩,⟨Z1860,Z6572,Z1860,Z1860⟩,⟨Z2770,Z7278,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z434 65),(R Z4691 u63 63),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1238 84),(R (R Z5852 u62 62) u63 63),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2067,(R Z6788 u80 80),Z2067,Z2067⟩,⟨Z3037,(R Z7444 u80 80),Z3037,Z3037⟩⟩,⟨⟨Z564,(R Z5126 u63 63),Z564,Z564⟩,⟨Z1451,Z6118,Z1451,Z1451⟩,⟨(R u45 Z2302 45),(R Z6935 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3382,(R Z7612 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3718,(R Z7780 u108 108),(R u1 Z42 1)⟩,⟨(R Z905 u20 20),(R Z5471 u62 62),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1759,Z6428,Z1759,Z1759⟩,⟨(R u113 Z2552 113),Z7134,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z282,Z4330,Z282,Z282⟩,⟨Z1116,(R (R Z5661 u32 32) u62 62),Z1116,Z1116⟩,⟨Z1943,(R Z6630 u108 108),Z1943,Z1943⟩,⟨Z2831,Z7334,Z2831,Z2831⟩⟩,⟨⟨Z488,Z4927,Z488,Z488⟩,⟨Z1327,Z5980,Z1327,Z1327⟩,⟨Z2159,Z6823,Z2159,Z2159⟩,⟨(R u64 (R u60 Z3057 60) 64),(R (R Z7468 u80 80) u108 108),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z581,(R Z5173 u48 48),Z581,Z581⟩,⟨(R u93 Z1489 93),Z6186,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),Z6983,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3456,Z7652,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R Z7825 u108 108),(R u1 Z89 1)⟩,⟨(R Z959 u20 20),(R Z5521 u32 32),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z1808 103),Z6474,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2591 49),(R Z7188 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z340,(R Z4450 u48 48),Z340,Z340⟩,⟨Z1146,(R (R Z5716 u32 32) u63 63),Z1146,Z1146⟩,⟨Z1966,Z6704,Z1966,Z1966⟩,⟨(R u56 Z2853 56),(R Z7399 u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z509,(R (R Z5010 u32 32) u62 62),Z509,Z509⟩,⟨Z1368,Z6014,Z1368,Z1368⟩,⟨Z2198,Z6845,Z2198,Z2198⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7503,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z618,(R Z5242 u48 48),Z618,Z618⟩,⟨(R u93 Z1528 93),Z6252,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2364 109),Z7011,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3503,Z7691,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4132,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1026 84),(R Z5567 u48 48),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1832,Z6524,Z1832,Z1832⟩,⟨(R u84 Z2664 84),Z7238,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u8 Z364 8),(R (R Z4535 u32 32) u48 48),(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1190,(R Z5772 u62 62),Z1190,Z1190⟩,⟨(R u103 Z2019 103),Z6753,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u60 Z2950 60),(R Z7425 u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z542,(R Z5068 u48 48),Z542,Z542⟩,⟨Z1408,Z6062,Z1408,Z1408⟩,⟨(R Z2239 u108 108),Z6874,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3263,Z7525,Z3263,Z3263⟩⟩,⟨⟨(R Z718 u80 80),(R Z5276 u63 63),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1583 93),(R Z6318 u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R Z7068 u80 80),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3569,Z7720,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,Z7754,(R u65 Z28 65)⟩,⟨(R u8 Z782 8),Z5436,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6378,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,Z7107,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z4216,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1070 93),(R Z5623 u62 62),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1867,Z6580,Z1867,Z1867⟩,⟨Z2780,(R Z7295 u80 80),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4704 u48 48) u62 62),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z5868 u48 48) u62 62) u63 63),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2090 45),Z6798,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z3044,(R Z7448 u80 80),Z3044,Z3044⟩⟩,⟨⟨Z569,(R Z5141 u32 32),Z569,Z569⟩,⟨(R u29 Z1468 29),Z6134,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2312 45),(R Z6941 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3395,Z7625,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,Z7789,(R u65 Z62 65)⟩,⟨(R u84 Z921 84),(R Z5479 u62 62),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1763,Z6444,Z1763,Z1763⟩,⟨(R u113 Z2556 113),Z7142,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z293,(R Z4352 u48 48),Z293,Z293⟩,⟨Z1121,(R Z5671 u63 63),Z1121,Z1121⟩,⟨Z1948,(R Z6640 u108 108),Z1948,Z1948⟩,⟨(R u56 Z2841 56),Z7353,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z496,Z4957,Z496,Z496⟩,⟨Z1343,Z5988,Z1343,Z1343⟩,⟨Z2172,Z6827,Z2172,Z2172⟩,⟨(R u60 Z3061 60),(R (R Z7472 u80 80) u108 108),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z585,(R (R Z5185 u48 48) u62 62),Z585,Z585⟩,⟨(R u93 Z1493 93),Z6198,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z6987,Z2329,Z2329⟩,⟨Z3463,(R Z7660 u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4062,Z7835,(R u1 Z99 1)⟩,⟨(R u84 Z971 84),(R Z5530 u62 62),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1820,Z6486,Z1820,Z1820⟩,⟨(R u113 Z2604 113),(R Z7196 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4467 u63 63),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1155,(R (R Z5733 u32 32) u48 48),Z1155,Z1155⟩,⟨Z1974,Z6723,Z1974,Z1974⟩,⟨(R u64 (R u56 Z2857 56) 64),(R (R Z7404 u80 80) u108 108),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z515,(R Z5019 u62 62),Z515,Z515⟩,⟨Z1380,Z6022,Z1380,Z1380⟩,⟨Z2211,Z6851,Z2211,Z2211⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7508,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5257 u63 63),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),Z6274,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2409 109),(R Z7020 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3528,(R Z7698 u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z141,Z4150,Z141,Z141⟩,⟨(R u84 Z1030 84),(R (R Z5579 u48 48) u62 62),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1836,Z6538,Z1836,Z1836⟩,⟨(R u113 Z2708 113),Z7245,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z368 8),(R (R Z4551 u32 32) u63 63),(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1197,(R Z5778 u63 63),Z1197,Z1197⟩,⟨(R u103 Z2025 103),(R Z6764 u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2979,(R Z7429 u80 80),Z2979,Z2979⟩⟩,⟨⟨Z547,(R Z5091 u32 32),Z547,Z547⟩,⟨Z1413,Z6070,Z1413,Z1413⟩,⟨(R u60 Z2245 60),Z6887,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3327,Z7540,Z3327,Z3327⟩⟩,⟨⟨Z722,(R Z5296 u62 62),Z722,Z722⟩,⟨(R u93 Z1593 93),(R Z6330 u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),(R Z7072 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3575,Z7730,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3594,Z7738,(R u1 Z12 1)⟩,⟨Z747,(R (R Z5305 u48 48) u62 62),Z747,Z747⟩,⟨(R Z1653 u80 80),(R Z6341 u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2510 113),(R Z7080 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u84 Z177 84),Z4163,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1035 84),(R Z5597 u63 63),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1847,Z6548,Z1847,Z1847⟩,⟨Z2731,(R Z7258 u108 108),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z373 8),(R Z4614 u62 62),(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u8 Z1204 8),(R Z5800 u62 62),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2030,(R Z6781 u80 80),Z2030,Z2030⟩,⟨(R Z2994 u124 124),(R Z7435 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z556,(R Z5101 u63 63),Z556,Z556⟩,⟨(R (R Z1434 u20 20) u32 32),Z6082,(R (R Z1434 u20 20) u32 32),(R (R Z1434 u20 20) u32 32)⟩,⟨(R u60 Z2256 60),(R Z6910 u108 108),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3339,Z7555,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R Z7769 u108 108),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5453 u63 63),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1729,Z6408,Z1729,Z1729⟩,⟨(R u49 Z2529 49),(R Z7121 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z259 8),(R Z4247 u62 62),(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1095,(R (R Z5646 u48 48) u63 63),Z1095,Z1095⟩,⟨(R u109 Z1905 109),Z6596,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2786 u120 120),(R Z7301 u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z472,(R (R Z4731 u62 62) u63 63),Z472,Z472⟩,⟨Z1307,Z5962,Z1307,Z1307⟩,⟨Z2133,Z6809,Z2133,Z2133⟩,⟨(R Z3049 u124 124),(R Z7456 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z574,Z5150,Z574,Z574⟩,⟨(R u29 Z1477 29),Z6150,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),(R Z6952 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3434,Z7638,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,Z7809,(R u65 Z67 65)⟩,⟨Z927,(R Z5497 u62 62),Z927,Z927⟩,⟨(R Z1788 u39 39),Z6458,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2578 49),Z7158,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z298,Z4388,Z298,Z298⟩,⟨Z1135,(R Z5697 u63 63),Z1135,Z1135⟩,⟨Z1957,Z6664,Z1957,Z1957⟩,⟨(R u56 Z2846 56),Z7368,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z501,Z4981,Z501,Z501⟩,⟨Z1354,Z5998,Z1354,Z1354⟩,⟨(R Z2184 u108 108),Z6834,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u60 Z3066 60),(R Z7481 u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z599,(R Z5217 u48 48),Z599,Z599⟩,⟨(R u93 Z1498 93),Z6214,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),Z6999,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3489,(R Z7670 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4094,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1019 84),(R (R Z5540 u32 32) u62 62),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1825,Z6502,Z1825,Z1825⟩,⟨(R u113 Z2615 113),Z7203,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4516 u32 32),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1170,(R (R Z5742 u32 32) u63 63),Z1170,Z1170⟩,⟨(R u103 Z2008 103),Z6736,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2921 113),(R Z7414 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z524,(R (R Z5049 u48 48) u62 62),Z524,Z524⟩,⟨Z1395,(R Z6042 u80 80),Z1395,Z1395⟩,⟨Z2230,Z6860,Z2230,Z2230⟩,⟨(R Z3206 u128 128),Z7514,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z682,(R (R Z5263 u32 32) u48 48),Z682,Z682⟩,⟨Z1553,(R Z6305 u80 80),Z1553,Z1553⟩,⟨(R u109 Z2420 109),Z7041,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3538,(R Z7705 u108 108),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,Z7743,(R u65 Z21 65)⟩,⟨Z768,Z5422,Z768,Z768⟩,⟨(R (R Z1657 u80 80) u128 128),Z6350,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2514 113),Z7086,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z189 u72 72),(R Z4183 u62 62),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u84 Z1039 84),Z5608,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1854,Z6560,Z1854,Z1854⟩,⟨(R u56 Z2750 56),(R Z7272 u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u8 Z379 8),(R Z4667 u62 62),(R u8 Z379 8),(R u8 Z379 8)⟩,⟨(R u84 Z1228 84),(R (R Z5816 u62 62) u63 63),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2057 103),(R Z6785 u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2999,(R Z7439 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z561,Z5117,Z561,Z561⟩,⟨Z1445,Z6102,Z1445,Z1445⟩,⟨(R u45 Z2297 45),Z6930,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3357,Z7583,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3712,(R Z7777 u108 108),(R u1 Z38 1)⟩,⟨Z900,(R (R Z5463 u32 32) u63 63),Z900,Z900⟩,⟨Z1736,Z6416,Z1736,Z1736⟩,⟨(R u113 Z2549 113),Z7128,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z267,Z4316,Z267,Z267⟩,⟨Z1111,(R Z5656 u32 32),Z1111,Z1111⟩,⟨Z1936,Z6608,Z1936,Z1936⟩,⟨(R u103 Z2827 103),Z7314,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z482,(R Z4916 u48 48),Z482,Z482⟩,⟨Z1321,Z5974,Z1321,Z1321⟩,⟨Z2156,Z6820,Z2156,Z2156⟩,⟨(R u60 Z3054 60),(R Z7462 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z578,(R Z5160 u48 48),Z578,Z578⟩,⟨(R u93 Z1486 93),(R Z6176 u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),(R Z6975 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3452,Z7646,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3841,(R Z7820 u108 108),(R u65 Z71 65)⟩,⟨Z954,Z5514,Z954,Z954⟩,⟨(R u103 Z1797 103),(R Z6468 u108 108),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2588 49),Z7165,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z306 8),(R Z4404 u48 48),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1143,(R Z5711 u32 32),Z1143,Z1143⟩,⟨Z1963,Z6680,Z1963,Z1963⟩,⟨(R u56 Z2850 56),Z7386,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z506,(R Z4997 u48 48),Z506,Z506⟩,⟨Z1358,Z6008,Z1358,Z1358⟩,⟨(R Z2188 u108 108),(R Z6841 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z7494 u108 108),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R Z615 u108 108),(R Z5234 u63 63),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1506 29),Z6246,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2361 109),Z7004,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3496,Z7688,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4119 u63 63),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1023 84),(R Z5549 u62 62),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1829,Z6514,Z1829,Z1829⟩,⟨Z2628,(R Z7220 u108 108),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z361 8),(R Z4531 u32 32),(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1177,Z5754,Z1177,Z1177⟩,⟨(R u103 Z2012 103),Z6745,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u113 Z2934 113),(R Z7421 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z536,Z5060,Z536,Z536⟩,⟨Z1404,Z6054,Z1404,Z1404⟩,⟨(R Z2236 u108 108),(R Z6866 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3258 u128 128),Z7520,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z695,Z5270,Z695,Z695⟩,⟨(R u93 Z1580 93),(R Z6310 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2424 109),Z7059,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3563,(R Z7715 u108 108),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R Z7750 u108 108),(R u65 Z25 65)⟩,⟨Z776,(R Z5430 u63 63),Z776,Z776⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6366,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z7093,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4211 u32 32),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1044 29),(R Z5616 u63 63),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1863,(R Z6574 u108 108),Z1863,Z1863⟩,⟨Z2777,Z7280,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4701 u48 48) u62 62),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5855 u48 48) u62 62),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6791 u80 80),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z3038,(R Z7445 u80 80),Z3038,Z3038⟩⟩,⟨⟨Z565,(R Z5137 u63 63),Z565,Z565⟩,⟨(R u84 Z1453 84),Z6122,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2303 45),(R Z6936 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3392,(R Z7614 u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,Z7782,(R u1 Z43 1)⟩,⟨(R Z906 u20 20),(R Z5472 u63 63),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1760,Z6430,Z1760,Z1760⟩,⟨(R u113 Z2553 113),Z7135,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z290,Z4334,Z290,Z290⟩,⟨Z1117,(R (R Z5662 u32 32) u63 63),Z1117,Z1117⟩,⟨Z1945,(R Z6632 u108 108),Z1945,Z1945⟩,⟨(R u103 Z2832 103),(R Z7336 u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z489,(R Z4932 u48 48),Z489,Z489⟩,⟨Z1328,Z5982,Z1328,Z1328⟩,⟨Z2162,Z6824,Z2162,Z2162⟩,⟨(R u64 (R u60 Z3058 60) 64),(R (R Z7469 u80 80) u108 108),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z582,(R Z5176 u62 62),Z582,Z582⟩,⟨(R u93 Z1490 93),Z6192,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),Z6984,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3458,(R Z7653 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R Z7830 u108 108),(R u1 Z90 1)⟩,⟨(R Z960 u20 20),Z5522,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1815,Z6478,Z1815,Z1815⟩,⟨Z2600,(R Z7190 u80 80),Z2600,Z2600⟩⟩,⟨⟨(R u103 Z341 103),(R Z4462 u62 62),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1147,(R (R Z5720 u32 32) u48 48),Z1147,Z1147⟩,⟨Z1969,(R Z6716 u80 80),Z1969,Z1969⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z7400 u80 80),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z510,(R (R Z5011 u32 32) u63 63),Z510,Z510⟩,⟨Z1369,Z6016,Z1369,Z1369⟩,⟨Z2199,Z6848,Z2199,Z2199⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7504,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5245 u62 62),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1529 93),Z6260,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2365 109),Z7012,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3505,Z7692,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4134,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1027 84),(R Z5570 u62 62),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1833,Z6528,Z1833,Z1833⟩,⟨(R u84 Z2670 84),Z7239,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4536 u32 32) u48 48),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1193,(R Z5773 u63 63),Z1193,Z1193⟩,⟨(R u103 Z2021 103),(R Z6757 u108 108),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u60 Z2961 60),(R Z7426 u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z543,(R Z5071 u62 62),Z543,Z543⟩,⟨Z1409,Z6064,Z1409,Z1409⟩,⟨(R Z2240 u108 108),Z6875,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3317,(R Z7532 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z719 u80 80),(R Z5280 u48 48),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z6322 u80 80) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z7069 u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3570,Z7721,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3654,Z7757,(R u65 Z29 65)⟩,⟨(R u8 Z788 8),(R Z5438 u48 48),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6382,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),(R Z7111 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4220,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1076 93),(R Z5636 u62 62),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1868 u108 108),Z6582,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2781 u120 120),(R Z7296 u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4705 u48 48) u63 63),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1286 93),Z5935,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),Z6801,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3045,(R Z7451 u80 80),Z3045,Z3045⟩⟩,⟨⟨Z570,(R (R Z5143 u32 32) u48 48),Z570,Z570⟩,⟨(R u29 Z1470 29),Z6138,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),(R Z6942 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3401,Z7633,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R Z7797 u108 108),(R u65 Z63 65)⟩,⟨(R u84 Z922 84),(R Z5480 u63 63),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1765,Z6450,Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z7143,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4362 u62 62),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1124,(R Z5679 u63 63),Z1124,Z1124⟩,⟨Z1950,(R Z6648 u108 108),Z1950,Z1950⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z7355 u108 108),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z497,(R Z4964 u62 62),Z497,Z497⟩,⟨Z1347,Z5990,Z1347,Z1347⟩,⟨Z2179,Z6829,Z2179,Z2179⟩,⟨(R u60 Z3062 60),(R Z7474 u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z588,(R (R Z5186 u48 48) u63 63),Z588,Z588⟩,⟨(R u93 Z1494 93),Z6202,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z6988,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3464,Z7664,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4079 u32 32),Z7840,(R u1 Z100 1)⟩,⟨Z988,(R Z5531 u63 63),Z988,Z988⟩,⟨Z1821,Z6488,Z1821,Z1821⟩,⟨(R u113 Z2605 113),(R Z7197 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4492,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1158,(R (R Z5736 u32 32) u62 62),Z1158,Z1158⟩,⟨Z1975,(R Z6724 u108 108),Z1975,Z1975⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z7405 u80 80),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z516,(R Z5020 u63 63),Z516,Z516⟩,⟨Z1383,Z6024,Z1383,Z1383⟩,⟨Z2212,Z6853,Z2212,Z2212⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7509,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5258 u32 32),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1533 93),Z6280,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7022,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3530,Z7699,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4151,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u84 Z1031 84),(R (R Z5580 u48 48) u63 63),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1837,Z6540,Z1837,Z1837⟩,⟨(R u113 Z2713 113),Z7248,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z369 8),Z4555,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1198,(R (R Z5781 u48 48) u62 62),Z1198,Z1198⟩,⟨(R u103 Z2026 103),Z6766,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2989,(R Z7430 u80 80),Z2989,Z2989⟩⟩,⟨⟨Z548,Z5092,Z548,Z548⟩,⟨Z1416,(R Z6074 u108 108),Z1416,Z1416⟩,⟨Z2246,(R Z6902 u80 80),Z2246,Z2246⟩,⟨Z3328,(R Z7546 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z724,(R Z5297 u63 63),Z724,Z724⟩,⟨(R u93 Z1594 93),(R Z6332 u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),(R Z7073 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3581,Z7733,Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3596,Z7739,(R u1 Z18 1)⟩,⟨Z748,(R (R Z5306 u48 48) u63 63),Z748,Z748⟩,⟨(R Z1654 u128 128),(R Z6342 u80 80),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2511 113),Z7082,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4170 u48 48),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1036 84),(R (R Z5603 u32 32) u48 48),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1848,Z6550,Z1848,Z1848⟩,⟨Z2734,Z7259,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z374 8),(R Z4619 u63 63),(R u8 Z374 8),(R u8 Z374 8)⟩,⟨(R u56 Z1205 56),(R Z5805 u62 62),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u8 Z2043 8),(R Z6782 u80 80),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2995 u124 124),(R Z7436 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z557,Z5108,Z557,Z557⟩,⟨Z1440,Z6086,Z1440,Z1440⟩,⟨(R u60 Z2258 60),Z6923,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3351,Z7559,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3707,Z7770,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5455 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1730,Z6410,Z1730,Z1730⟩,⟨(R u49 Z2530 49),Z7122,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4250 u63 63),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1102,(R (R Z5652 u62 62) u63 63),Z1102,Z1102⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6602 u108 108),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2787,(R Z7305 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z475,Z4904,Z475,Z475⟩,⟨Z1309,Z5964,Z1309,Z1309⟩,⟨Z2136,Z6813,Z2136,Z2136⟩,⟨(R Z3050 u124 124),(R Z7457 u80 80),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z575,(R Z5152 u48 48),Z575,Z575⟩,⟨(R u29 Z1483 29),Z6154,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),Z6965,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3436,Z7643,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3787,Z7810,(R u65 Z68 65)⟩,⟨Z934,(R (R Z5501 u48 48) u62 62),Z934,Z934⟩,⟨Z1789,Z6460,Z1789,Z1789⟩,⟨(R u49 Z2579 49),Z7159,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4401 u48 48),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1137,(R (R Z5700 u48 48) u62 62),Z1137,Z1137⟩,⟨Z1960,Z6668,Z1960,Z1960⟩,⟨(R u56 Z2847 56),Z7375,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z502,(R Z4989 u62 62),Z502,Z502⟩,⟨Z1355,(R Z6002 u108 108),Z1355,Z1355⟩,⟨(R Z2185 u108 108),Z6836,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u60 Z3067 60),(R Z7484 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z605,(R Z5220 u62 62),Z605,Z605⟩,⟨(R u93 Z1499 93),Z6218,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2358 109),Z7001,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3491,(R Z7671 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4114 u62 62),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1020 84),(R (R Z5541 u32 32) u63 63),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1826,Z6504,Z1826,Z1826⟩,⟨(R u113 Z2616 113),Z7204,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z358 8),(R Z4520 u32 32),(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1171,(R (R (R Z5745 u32 32) u48 48) u62 62),Z1171,Z1171⟩,⟨(R u103 Z2009 103),(R Z6741 u108 108),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2927 113),(R Z7415 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z531,(R (R Z5050 u48 48) u63 63),Z531,Z531⟩,⟨Z1396,Z6046,Z1396,Z1396⟩,⟨Z2231,(R Z6863 u108 108),Z2231,Z2231⟩,⟨(R Z3207 u128 128),(R Z7515 u108 108),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z692,(R (R Z5266 u32 32) u62 62),Z692,Z692⟩,⟨(R u29 Z1564 29),(R Z6306 u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),(R Z7053 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3539,Z7707,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,Z7745,(R u65 Z22 65)⟩,⟨(R Z772 u80 80),Z5424,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6354,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2515 113),(R Z7088 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4186 u63 63),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1040 84),Z5610,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1856,Z6564,Z1856,Z1856⟩,⟨Z2768,(R Z7273 u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z408 1),(R Z4671 u63 63),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1229,(R (R Z5845 u48 48) u62 62),Z1229,Z1229⟩,⟨(R u103 Z2058 103),(R (R Z6786 u80 80) u108 108),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u60 Z3008 60),(R Z7441 u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z562,Z5118,Z562,Z562⟩,⟨(R u84 Z1447 84),(R Z6110 u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2299 45),(R Z6932 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3359,(R Z7590 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R Z7778 u108 108),(R u1 Z39 1)⟩,⟨Z901,Z5464,Z901,Z901⟩,⟨Z1737,Z6418,Z1737,Z1737⟩,⟨(R u113 Z2550 113),(R Z7130 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z272,Z4318,Z272,Z272⟩,⟨Z1113,(R Z5657 u32 32),Z1113,Z1113⟩,⟨Z1937,Z6610,Z1937,Z1937⟩,⟨(R u103 Z2829 103),Z7316,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z485,(R Z4919 u62 62),Z485,Z485⟩,⟨Z1322,Z5976,Z1322,Z1322⟩,⟨Z2157,Z6821,Z2157,Z2157⟩,⟨(R u60 Z3055 60),(R Z7463 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z579,(R Z5163 u62 62),Z579,Z579⟩,⟨(R u93 Z1487 93),Z6178,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z6977,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3454,Z7649,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z87,Z3854,(R Z7821 u108 108),Z87⟩,⟨(R Z957 u20 20),(R Z5516 u48 48),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z1798 103),Z6470,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2589 49),(R Z7173 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4414 u62 62),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1144,(R (R Z5712 u32 32) u48 48),Z1144,Z1144⟩,⟨Z1964,Z6682,Z1964,Z1964⟩,⟨(R u64 (R u56 Z2851 56) 64),Z7390,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z507,(R Z5002 u32 32),Z507,Z507⟩,⟨Z1359,Z6010,Z1359,Z1359⟩,⟨Z2189,Z6842,Z2189,Z2189⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7501,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5236 u32 32),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1508 29),Z6247,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),Z7007,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3498,Z7689,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4120 u63 63),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1024 84),(R Z5554 u48 48),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1830,Z6516,Z1830,Z1830⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7231 u108 108),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u8 Z362 8),(R (R Z4533 u32 32) u48 48),(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1180,(R Z5759 u62 62),Z1180,Z1180⟩,⟨(R u103 Z2013 103),Z6748,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2939 113),(R Z7423 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z537,(R Z5062 u32 32),Z537,Z537⟩,⟨Z1406,Z6058,Z1406,Z1406⟩,⟨(R Z2237 u108 108),(R Z6867 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3260 u128 128),Z7522,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z696,(R Z5272 u48 48),Z696,Z696⟩,⟨(R u93 Z1581 93),(R Z6314 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z7061 u108 108),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3564,(R Z7716 u108 108),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R Z7751 u108 108),(R u65 Z26 65)⟩,⟨Z778,Z5433,Z778,Z778⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6368,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),Z7095,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4214,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1056 29),Z5618,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1865 u108 108),(R Z6576 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2778,Z7285,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4702 u48 48) u62 62),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1254,(R (R Z5856 u48 48) u63 63),Z1254,Z1254⟩,⟨(R u45 Z2084 45),Z6794,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3042,(R (R Z7446 u80 80) u108 108),Z3042,Z3042⟩⟩,⟨⟨Z566,(R Z5138 u32 32),Z566,Z566⟩,⟨(R u84 Z1456 84),Z6128,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2304 45),(R (R Z6939 u80 80) u108 108),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3393,Z7618,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,Z7785,(R u1 Z44 1)⟩,⟨(R Z907 u20 20),Z5474,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1761,Z6434,Z1761,Z1761⟩,⟨(R u113 Z2554 113),(R Z7138 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z291,Z4336,Z291,Z291⟩,⟨Z1118,(R Z5667 u48 48),Z1118,Z1118⟩,⟨Z1946,(R Z6634 u108 108),Z1946,Z1946⟩,⟨(R u103 Z2833 103),Z7341,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z491,(R Z4935 u62 62),Z491,Z491⟩,⟨Z1330,Z5984,Z1330,Z1330⟩,⟨Z2170,Z6825,Z2170,Z2170⟩,⟨(R u64 (R u60 Z3059 60) 64),(R (R Z7470 u80 80) u108 108),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z583,(R Z5177 u63 63),Z583,Z583⟩,⟨(R u93 Z1491 93),Z6194,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),(R Z6985 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3460,Z7654,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,Z7833,(R u1 Z91 1)⟩,⟨(R u84 Z967 84),Z5526,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1818,Z6482,Z1818,Z1818⟩,⟨(R u113 Z2602 113),(R Z7191 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z343,(R Z4463 u62 62),Z343,Z343⟩,⟨Z1148,(R (R Z5723 u32 32) u62 62),Z1148,Z1148⟩,⟨Z1971,Z6719,Z1971,Z1971⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z7402 u80 80),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z511,Z5014,Z511,Z511⟩,⟨Z1370,Z6018,Z1370,Z1370⟩,⟨Z2209,(R Z6849 u108 108),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7505 u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5246 u63 63),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1530 93),(R Z6268 u108 108),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2382,(R Z7016 u108 108),Z2382,Z2382⟩,⟨Z3506,Z7694,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4136,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1028 84),(R Z5575 u62 62),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1834,Z6534,Z1834,Z1834⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7241 u108 108),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4546 u32 32) u62 62),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1195,(R Z5774 u48 48),Z1195,Z1195⟩,⟨(R u103 Z2022 103),Z6759,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u60 Z2962 60),(R (R Z7427 u80 80) u108 108),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z544,(R Z5072 u63 63),Z544,Z544⟩,⟨Z1410,Z6066,Z1410,Z1410⟩,⟨Z2241,Z6876,Z2241,Z2241⟩,⟨Z3318,Z7533,Z3318,Z3318⟩⟩,⟨⟨(R Z720 u80 80),(R Z5283 u62 62),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1591 93),(R Z6326 u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R Z7070 u80 80),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3572,Z7724,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3656,Z7760,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5441 u62 62),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6386,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),Z7116,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,(R Z4234 u48 48),Z244,Z244⟩,⟨(R u93 Z1077 93),(R Z5637 u63 63),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1869 u108 108),Z6584,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2782 u120 120),(R Z7298 u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z459,(R (R Z4707 u48 48) u63 63),Z459,Z459⟩,⟨(R u93 Z1287 93),Z5954,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),Z6803,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3046 u124 124),(R Z7453 u80 80),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z571,(R (R Z5146 u32 32) u62 62),Z571,Z571⟩,⟨(R u29 Z1473 29),(R Z6142 u108 108),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),(R Z6943 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3417,Z7634,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R Z7800 u108 108),(R u65 Z64 65)⟩,⟨(R u84 Z923 84),(R Z5489 u48 48),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1773,Z6452,Z1773,Z1773⟩,⟨(R u113 Z2558 113),(R Z7152 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4366 u63 63),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1125,(R Z5691 u62 62),Z1125,Z1125⟩,⟨Z1951,Z6654,Z1951,Z1951⟩,⟨(R u56 Z2843 56),Z7360,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z498,Z4967,Z498,Z498⟩,⟨Z1348,Z5992,Z1348,Z1348⟩,⟨Z2180,Z6830,Z2180,Z2180⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z7475 u80 80),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z591,(R (R Z5192 u62 62) u63 63),Z591,Z591⟩,⟨(R u93 Z1495 93),(R Z6206 u108 108),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2336 45),Z6992,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3465,(R Z7667 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4082,Z7843,(R u1 Z101 1)⟩,⟨(R u84 Z1016 84),(R Z5535 u32 32),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1822,Z6494,Z1822,Z1822⟩,⟨(R u113 Z2612 113),(R Z7199 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4510 u63 63),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1165,(R (R Z5737 u32 32) u63 63),Z1165,Z1165⟩,⟨(R u103 Z2004 103),Z6726,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u56 Z2859 56),(R Z7408 u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z518,(R Z5027 u62 62),Z518,Z518⟩,⟨Z1389,Z6030,Z1389,Z1389⟩,⟨Z2213,(R Z6856 u108 108),Z2213,Z2213⟩,⟨Z3201,Z7510,Z3201,Z3201⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5259 u32 32),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),Z6288,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2411 109),Z7028,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3531,Z7700,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4152,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u84 Z1032 84),(R (R Z5586 u62 62) u63 63),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1838,(R Z6542 u108 108),Z1838,Z1838⟩,⟨(R u113 Z2714 113),(R Z7250 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z370 8),(R Z4584 u62 62),(R u8 Z370 8),(R u8 Z370 8)⟩,⟨Z1199,(R (R Z5782 u48 48) u63 63),Z1199,Z1199⟩,⟨(R u103 Z2027 103),Z6770,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2990,(R Z7431 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z550,Z5093,Z550,Z550⟩,⟨(R u60 Z1417 60),(R Z6076 u108 108),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2250 60),Z6907,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3333,(R Z7547 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z729,(R Z5298 u48 48),Z729,Z729⟩,⟨(R u93 Z1595 93),(R Z6334 u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2507 113),(R Z7074 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3582,(R Z7734 u108 108),Z3582,Z3582⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26505 ok26505)
