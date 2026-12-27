import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s41691 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375405) (lf 140750642249760) (lf 57349)) (node (lf 303139) (lf 963875879145463872) (lf 303139) (lf 303139)) (node (lf 499757) (lf 8265105214304626065460) (lf 499757) (lf 499757)) (node (lf 1843423) (lf 792723703497785352) (lf 1843423) (lf 1843423))) (node (node (lf 13356032135) (lf 3359067) (lf 1153022670817132582) (lf 13356032135)) (node (lf 1400875) (lf 7527046284777389129752) (lf 1400875) (lf 1400875)) (node (lf 8412670172895966150788) (lf 1130494775062216712) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 828739301008474124) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013707411) (lf 878296495538143256) (lf 8707755023276515573828) (lf 12013707411)) (node (lf 1466419) (lf 8264925057125391384604) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 107756703186971) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877742) (lf 9076861011850404134926) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 31337759301653) (lf 1008900885470511148) (lf 31337759301653) (lf 31337759301653)) (node (lf 135801968320663) (lf 8265042159511796252716) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917328870719638) (lf 1130537660042870852) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 208914457788476) (lf 8781478923887937257494) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 1204363) (lf 3506487) (lf 1108013059601661984) (lf 1204363)) (node (lf 15369281669) (lf 109962102554696) (lf 15369281669) (lf 15369281669)) (node (lf 12953575607) (lf 8265060179407863906358) (lf 12953575607) (lf 12953575607)) (node (lf 827427) (lf 1062946278210371592) (lf 827427) (lf 827427))) (node (node (lf 1006739467) (lf 3260771) (lf 1071957878195994680) (lf 1006739467)) (node (lf 11068316684945203691532) (lf 7527082313574408159256) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 4899528773) (lf 138000521592844) (lf 4899528773) (lf 4899528773)) (node (lf 1908967) (lf 1062946278478807052) (lf 1908967) (lf 1908967))) (node (node (lf 83418980840616371656237060) (lf 954870333587488792) (lf 1071971073811923014) (lf 83418980840616371656237060)) (node (lf 33538930286629) (lf 7527136358968959959068) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085556937) (lf 138000521789476) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007157) (lf 140747420729364) (lf 2007157) (lf 2007157))) (node (node (lf 3825475609) (lf 878301994975412276) (lf 3825475609) (lf 3825475609)) (node (lf 12416639157) (lf 8264952088618760306734) (lf 12416639157) (lf 12416639157)) (node (lf 1549291054145634328) (lf 1130533264412213352) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3350935) (lf 747687700647411744) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 114361021792292) (lf 4630814725)) (node (lf 12282290311) (lf 1008922875703066708) (lf 12282290311) (lf 12282290311)) (node (lf 869299194305118384) (lf 918839885556187200) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990819) (lf 936857583271591944) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049483) (lf 3178869) (lf 127557308907624) (lf 95118293049483)) (node (lf 8707655931444491223180) (lf 864774699795087384) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035269) (lf 1130531059349127182) (lf 128107132035269) (lf 128107132035269)) (node (lf 893029) (lf 1153049057351761932) (lf 893029) (lf 893029))) (node (node (lf 117110136283269) (lf 878301993364799516) (lf 140753327751276) (lf 117110136283269)) (node (lf 101716973625493) (lf 8265105201110486532124) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241820741) (lf 1130531060959739942) (lf 6241820741) (lf 6241820741)) (node (lf 69826975162423) (lf 8560181044298291658772) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1286173) (lf 1008913530995081268) (lf 1286173) (lf 1286173)) (node (lf 1581241) (lf 7822338317239982850094) (lf 1581241) (lf 1581241)) (node (lf 1827027) (lf 140754334695542) (lf 1827027) (lf 1827027)) (node (lf 3375377) (lf 114360349671456) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 1153030367264423972) (lf 4764803079)) (node (lf 12416589989) (lf 6346382606463792283672) (lf 12416589989) (lf 12416589989)) (node (lf 97926090784102505085681668) (lf 954875279644983372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241445) (lf 9003074032256896827400) (lf 15638241445) (lf 15638241445))) (node (node (lf 11745222795) (lf 3473789) (lf 1153029269094957112) (lf 11745222795)) (node (lf 131403519221927) (lf 6641602571436743295004) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551661581) (lf 1130538756333289492) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 1071934784021987342) (lf 1957999) (lf 1957999))) (node (node (lf 118207768879251) (lf 89620667678748) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424767508519) (lf 8264952087519248678956) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 138005219508342) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577798329) (lf 891795194289324054) (lf 16577798329) (lf 16577798329))) (node (node (lf 14966513807) (lf 100064014393398) (lf 14966513807) (lf 14966513807)) (node (lf 1564851) (lf 7527136372163099492404) (lf 1564851) (lf 1564851)) (node (lf 6241755165) (lf 8707538817509052563464) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 882806686598234144) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286727) (lf 3522861) (lf 1071965570347876384) (lf 286727)) (node (lf 1368227) (lf 1008913531800387648) (lf 1368227) (lf 1368227)) (node (lf 12953559197) (lf 7527136373262611120182) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457348640) (lf 936838891573641224) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 4899020805) (lf 3490139) (lf 936857585284857894) (lf 4899020805)) (node (lf 7181033515) (lf 774702707247513624) (lf 7181033515) (lf 7181033515)) (node (lf 5839052807) (lf 1130512367248523272) (lf 5839052807) (lf 5839052807)) (node (lf 15638257831) (lf 1044912086343483404) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161436819) (lf 810737553325326360) (lf 1153030369411907652) (lf 14161436819)) (node (lf 12148170899) (lf 7527082315773431414812) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 13958905883) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 24696963176) (lf 792716007721582612) (lf 24696963176) (lf 24696963176))) (node (node (lf 2214797335) (lf 94566456254508) (lf 2214797335) (lf 2214797335)) (node (lf 9076626847213796245654) (lf 8265060173910305767468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 1130531063107223622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720444884563509310) (lf 8707745990788493377558) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1597587) (lf 3359035) (lf 1108015258624950304) (lf 1597587)) (node (lf 8412526040113556504708) (lf 954875276826345539) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564855) (lf 954863185017077814) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 7305739390291907379208) (lf 1925349) (lf 1925349))) (node (node (lf 11476787339) (lf 3211625) (lf 114362364067908) (lf 11476787339)) (node (lf 11068532865973856010252) (lf 810731504266543128) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 4899528713) (lf 1130531059214909452) (lf 4899528713) (lf 4899528713)) (node (lf 7449976939) (lf 8707691942095406694412) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626131) (lf 1008889885857701912) (lf 8781695123058330501190) (lf 99516339626131)) (node (lf 64325524299813) (lf 864776898818342940) (lf 64325524299813) (lf 64325524299813)) (node (lf 123159329734856) (lf 138002669273124) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852564533) (lf 882802293920530452) (lf 7852564533) (lf 7852564533))) (node (node (lf 101715094462613) (lf 900818886352863267) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 7822239238048180518958) (lf 106115288719513) (lf 106115288719513)) (node (lf 778333) (lf 140754334580840) (lf 778333) (lf 778333)) (node (lf 3514795) (lf 891802890870751264) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 1098975077108449316) (lf 13221568645)) (node (lf 127005875364007) (lf 116556688949315) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620096901296) (lf 8265105220901695832128) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852597349) (lf 9002902895471056437256) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479093893) (lf 3162487) (lf 17181573296) (lf 112710479093893)) (node (lf 1433647) (lf 900803496814116888) (lf 1433647) (lf 1433647)) (node (lf 1044949476249747652) (lf 137998641659924) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315497005) (lf 9076897039547911536652) (lf 7315497005) (lf 7315497005))) (node (node (lf 7822230218758660702340) (lf 900805692213452828) (lf 9076861061328427384936) (lf 7822230218758660702340)) (node (lf 134702859460757) (lf 6715398563727063498796) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 1130538757541249062) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086115580952630) (lf 1098992668220751892) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 85835946946058649289785356) (lf 864791188510081078) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 499763) (lf 7896161322331974303790) (lf 499763) (lf 499763)) (node (lf 2056403) (lf 1152998479547695112) (lf 2056403) (lf 2056403)) (node (lf 3522833) (lf 1107976775717404704) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617434119) (lf 3539279) (lf 1098992669294493732) (lf 2617434119)) (node (lf 15637880997) (lf 7084252369413516525592) (lf 15637880997) (lf 15637880997)) (node (lf 117111747322053) (lf 8265105231896812109908) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 1153052355618258952) (lf 16443547845) (lf 16443547845))) (node (node (lf 2214715405) (lf 3383707) (lf 1153030368606601272) (lf 2214715405)) (node (lf 131403384938639) (lf 7527046286976412385308) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285601153036) (lf 1130504671606538262) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1040495) (lf 882802293517877262) (lf 1040495) (lf 1040495))) (node (node (lf 100615582834823) (lf 810742501865848876) (lf 100615582834823) (lf 100615582834823)) (node (lf 93694038668630720082395158) (lf 7822239236948668891180) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839052823) (lf 138002669436984) (lf 5839052823) (lf 5839052823)) (node (lf 17248886969) (lf 792723704437309462) (lf 17248886969) (lf 17248886969))) (node (node (lf 14899724430) (lf 900825483422752832) (lf 14899724430) (lf 14899724430)) (node (lf 2056371) (lf 864790092957876276) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 747672307484590088) (lf 15101304989) (lf 15101304989)) (node (lf 3227941) (lf 1062950674377408544) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3506479) (lf 127557308317728) (lf 1138821)) (node (lf 10773348927599370608674) (lf 918844288233209928) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 864795044384964764) (lf 864791192469504054) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123709958095056) (lf 7231871349203642138632) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 110511187370119) (lf 3408225) (lf 8707908129171172032550) (lf 110511187370119)) (node (lf 15772000427) (lf 7527055291976643887128) (lf 15772000427) (lf 15772000427)) (node (lf 118210990497927) (lf 1130534357481406472) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 140746883858444) (lf 16577781959) (lf 16577781959))) (node (node (lf 29139004497941) (lf 878307490654584856) (lf 8707908145663846449220) (lf 29139004497941)) (node (lf 8929043885775664726162) (lf 810733703289798684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449862215) (lf 138004547862560) (lf 7449862215) (lf 7449862215)) (node (lf 7986896979) (lf 828743699054985236) (lf 7986896979) (lf 7986896979))) (node (node (lf 18143619751945) (lf 864786796906020910) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737953558581) (lf 954857687458938924) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510272585) (lf 1130538759688732742) (lf 6510272585) (lf 6510272585)) (node (lf 17248813248) (lf 140751448227862) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 140753461166112) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 1008918477656555596) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1441187619047702584) (lf 7527172407557188288576) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 7305793433487435923464) (lf 1925351) (lf 1925351))) (node (node (lf 1946263563) (lf 3285391) (lf 140750643134532) (lf 1946263563)) (node (lf 97318390243469) (lf 7822239225953552613400) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259970569) (lf 1130538755796418572) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 9076680866765797359628) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339658901) (lf 83571339976728) (lf 1153051260267364422) (lf 99516339658901)) (node (lf 93091568025198314593337364) (lf 900805695837372444) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 1130537657895387172) (lf 14430150867) (lf 14430150867)) (node (lf 16443662517) (lf 1098975076034707476) (lf 16443662517) (lf 16443662517))) (node (node (lf 84122707067016) (lf 918833290969448500) (lf 84122707067016) (lf 84122707067016)) (node (lf 12416639129) (lf 7527136368864564609070) (lf 12416639129) (lf 12416639129)) (node (lf 778267) (lf 1108015258624950299) (lf 778267) (lf 778267)) (node (lf 3211529) (lf 1071946878649925664) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3260743) (lf 1153022670682914852) (lf 11074183301)) (node (lf 11208532105) (lf 1008923977362178134) (lf 11208532105) (lf 11208532105)) (node (lf 614467) (lf 7896161336625625464904) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 1062963870396416008) (lf 7315693637) (lf 7315693637))) (node (node (lf 918820095354028164) (lf 3342711) (lf 1108015262517346412) (lf 918820095354028164)) (node (lf 61026049777679) (lf 918817895323631640) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249731208) (lf 1130504671472320532) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130307900154029) (lf 738668406630514702) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47832447000599) (lf 918841536836894748) (lf 1153052362329145452) (lf 47832447000599)) (node (lf 9002857885867424759956) (lf 7895990184446622285868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319253) (lf 138001864065092) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781943) (lf 9076861015148939018260) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386137229) (lf 918834390481076278) (lf 103914386137229) (lf 103914386137229)) (node (lf 516139) (lf 963865986225324078) (lf 516139) (lf 516139)) (node (lf 6510321749) (lf 5534689829625983565832) (lf 6510321749) (lf 6510321749)) (node (lf 3162391) (lf 108863462883360) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 9076861023945032040484) (lf 10134560903)) (node (lf 15637815433) (lf 7895909108658213191704) (lf 15637815433) (lf 15637815433)) (node (lf 117111478853765) (lf 137997836312584) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 8781289767206029213708) (lf 1892455) (lf 1892455))) (node (node (lf 149534520999944) (lf 3506559) (lf 140751448506424) (lf 149534520999944)) (node (lf 8781505959783715651726) (lf 774704906270769180) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323595) (lf 140754333909014) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960495) (lf 936849887092736014) (lf 7449960495) (lf 7449960495))) (node (node (lf 14429642899) (lf 900814494413422636) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123407757334) (lf 7379562415175108132908) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038389123694614) (lf 1130537659237564472) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135256306679992) (lf 1153012774138593302) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 53328528777241) (lf 918839882200670272) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362575925) (lf 900818889976905780) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 891787497707929608) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 140749836845088) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3522869) (lf 135253889826848) (lf 1138823)) (node (lf 11611185285) (lf 963880277192015939) (lf 11611185285) (lf 11611185285)) (node (lf 8523358271) (lf 8265042165009354391606) (lf 8523358271) (lf 8523358271)) (node (lf 140752589652176) (lf 882802293115224072) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 13490004101) (lf 3539297) (lf 882806693846089784) (lf 13490004101)) (node (lf 1417261) (lf 783709906502271000) (lf 1417261) (lf 1417261)) (node (lf 1035937878814244998) (lf 140754333794312) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 1153011673955860492) (lf 1908841) (lf 1908841))) (node (node (lf 46732801187861) (lf 918817891968114712) (lf 1153051260133146692) (lf 46732801187861)) (node (lf 64325255864371) (lf 7896026204447548293148) (lf 64325255864371) (lf 64325255864371)) (node (lf 1504262753647902734) (lf 138005219033120) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 16443662515) (lf 1062930883167911956) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677893641) (lf 1008913530592428078) (lf 1677893641) (lf 1677893641)) (node (lf 1405154423445291032) (lf 6715425586424339398702) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6510256153) (lf 138005085552756) (lf 6510256153) (lf 6510256153)) (node (lf 3285391) (lf 1153051257046138902) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 936839992964333604) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 112163273293900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187618913452064) (lf 900825487046672448) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1990891) (lf 8781532959386884407304) (lf 1990891) (lf 1990891))) (node (node (lf 3020136461) (lf 3482023) (lf 1071965574777389126) (lf 3020136461)) (node (lf 130304007577741) (lf 7527136356769936703512) (lf 130304007577741) (lf 130304007577741)) (node (lf 110514274869385) (lf 1130493675953225742) (lf 110514274869385) (lf 110514274869385)) (node (lf 893035) (lf 1153030365653811212) (lf 893035) (lf 893035))) (node (node (lf 117110136316053) (lf 878297595318222876) (lf 140753059315816) (lf 117110136316053)) (node (lf 99517816152213) (lf 918820094346887196) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 1130504672680280102) (lf 14430134419) (lf 14430134419)) (node (lf 1103514964915290292) (lf 8707691946493453205524) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 101165338624136) (lf 963869287243235380) (lf 101165338624136) (lf 101165338624136)) (node (lf 12416622745) (lf 864786794422992942) (lf 12416622745) (lf 12416622745)) (node (lf 1827037) (lf 1130538762373087342) (lf 1827037) (lf 1827037)) (node (lf 3195149) (lf 96768163627040) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3391821) (lf 1153029267752779812) (lf 1105927)) (node (lf 15637815463) (lf 123153758814243) (lf 15637815463) (lf 15637815463)) (node (lf 1663171) (lf 963880279876485192) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 8707908112678497615880) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 3375485) (lf 140753998577782) (lf 1171471)) (node (lf 11142328850567594819598) (lf 8265105198911463276568) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15772262603) (lf 1130531059751780372) (lf 15772262603) (lf 15772262603)) (node (lf 1067481769849749676) (lf 891790796242812942) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 84023517546404981246148614) (lf 963856087936163868) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 7379508371979579588652) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 138004548419692) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577896681) (lf 1153055654958497812) (lf 16577896681) (lf 16577896681))) (node (node (lf 120958896808084) (lf 1008906383028650038) (lf 120958896808084) (lf 120958896808084)) (node (lf 1564861) (lf 7896026217641687826484) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 8707529810309797806088) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 130853695766560) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3211609) (lf 891809494383247398) (lf 11208351879)) (node (lf 1044931881714614408) (lf 6641602569237720039448) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8412670172896167502018) (lf 1130485978969063432) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274535) (lf 1153003977374351372) (lf 7047274535) (lf 7047274535))) (node (node (lf 1204243) (lf 702645109250031640) (lf 1153052358839484472) (lf 1204243)) (node (lf 106114751783085) (lf 7379481341585722294300) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306155323589) (lf 11811422235) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877742) (lf 8560181040999756775438) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7896026202252887867526) (lf 954870334929666092) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091751) (lf 8265006130714777223212) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 1130512371275055172) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056427) (lf 1062946279149895702) (lf 2056427) (lf 2056427))) (node (node (lf 4362346521) (lf 954868679756505152) (lf 4362346521) (lf 4362346521)) (node (lf 4094074925) (lf 918833288486420532) (lf 4094074925) (lf 4094074925)) (node (lf 778327) (lf 1071931485487104008) (lf 778327) (lf 778327)) (node (lf 3326247) (lf 1062957271447273504) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3391789) (lf 114362497417248) (lf 155653)) (node (lf 319523) (lf 963877535526600768) (lf 319523) (lf 319523)) (node (lf 499741) (lf 963869284760207412) (lf 499741) (lf 499741)) (node (lf 1827031) (lf 6789140484234552836104) (lf 1827031) (lf 1827031))) (node (node (lf 1122313) (lf 3391835) (lf 7305793449980110340134) (lf 1122313)) (node (lf 3154485291) (lf 7822194189957278826520) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 138000521560072) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 882782497342226444) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161191059) (lf 783715955561054232) (lf 8781541999571487998020) (lf 14161191059)) (node (lf 3691421747) (lf 783712105525526556) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 138001863180320) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976937) (lf 1153051256509267982) (lf 7449976937) (lf 7449976937))) (node (node (lf 1677910037) (lf 1008900880973979692) (lf 1677910037) (lf 1677910037)) (node (lf 7010591510958326464662) (lf 900814491930394668) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 1130538759554515012) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1711431637323710524) (lf 1153022669743390742) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1335435) (lf 3178809) (lf 140753058463776) (lf 1335435)) (node (lf 99517413499013) (lf 109959619084355) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575599) (lf 918834387998048310) (lf 12953575599) (lf 12953575599)) (node (lf 942183) (lf 1071953477465128968) (lf 942183) (lf 942183))) (node (node (lf 9597722763) (lf 3309923) (lf 1107986675215024184) (lf 9597722763)) (node (lf 11068532865973856059428) (lf 7822230218754297856024) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259987013) (lf 1130504670935449612) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 1071953477733564428) (lf 15638241481) (lf 15638241481))) (node (node (lf 86321931657363) (lf 963853888912908312) (lf 1107999870830952518) (lf 86321931657363)) (node (lf 31339638464533) (lf 7822284264148849655836) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027423944) (lf 1130504672546062372) (lf 14027423944) (lf 14027423944)) (node (lf 7852679253) (lf 792723704303091732) (lf 7852679253) (lf 7852679253))) (node (node (lf 3825410057) (lf 864790095440904244) (lf 3825410057) (lf 3825410057)) (node (lf 101717107974297) (lf 810743598894448686) (lf 101717107974297) (lf 101717107974297)) (node (lf 1549285556453179416) (lf 1130534363923857512) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3416479) (lf 96768029392928) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 1044931881579905060) (lf 9463472261)) (node (lf 15503646887) (lf 1008922871206674499) (lf 15503646887) (lf 15503646887)) (node (lf 1153027620231151800) (lf 7896161332227578953792) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 8560181037701221892104) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112710479093899) (lf 3195253) (lf 129756332163180) (lf 112710479093899)) (node (lf 8707709976289488486540) (lf 7822320290746845429784) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455598217) (lf 1130538755930636302) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693613) (lf 9076861010750892507148) (lf 7315693613) (lf 7315693613))) (node (node (lf 6641530511650192507012) (lf 864780749122306076) (lf 140753461969006) (lf 6641530511650192507012)) (node (lf 134702591025317) (lf 963856090620674076) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852433477) (lf 1130533259983028262) (lf 7852433477) (lf 7852433477)) (node (lf 69826975031351) (lf 8707754996888236507156) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 18143888187405) (lf 98966986276916) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526425) (lf 7896125293534955274286) (lf 12953526425) (lf 12953526425)) (node (lf 1827019) (lf 630578716770140168) (lf 1827019) (lf 1827019)) (node (lf 3408145) (lf 1044926379994693664) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1543626759) (lf 3408207) (lf 1044949473765949476) (lf 1543626759)) (node (lf 11879620745) (lf 6420169582758764707864) (lf 11879620745) (lf 11879620745)) (node (lf 97926681079912863791333380) (lf 8265105227498765598796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 9076861008551869251592) (lf 16443613413) (lf 16443613413))) (node (node (lf 11745222791) (lf 3506557) (lf 936857586492817464) (lf 11745222791)) (node (lf 105015240155279) (lf 6715389547731715719196) (lf 105015240155279) (lf 105015240155279)) (node (lf 12249124504285601153092) (lf 140754333892628) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 909419) (lf 1107963581577822222) (lf 909419) (lf 909419))) (node (node (lf 10268893319) (lf 85770363232284) (lf 10268893319) (lf 10268893319)) (node (lf 65424767508503) (lf 810742499382820908) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653250196) (lf 17181925552) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17248985321) (lf 1071939182068498454) (lf 17248985321) (lf 17248985321))) (node (node (lf 12751913102) (lf 107214598553654) (lf 12751913102) (lf 12751913102)) (node (lf 1564843) (lf 7822284277342989189172) (lf 1564843) (lf 1564843)) (node (lf 761885) (lf 8781325793804024987656) (lf 761885) (lf 761885)) (node (lf 3522845) (lf 891813885987192864) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548871) (lf 3359023) (lf 1098987168514752544) (lf 548871)) (node (lf 1400995) (lf 105564056043584) (lf 1400995) (lf 1400995)) (node (lf 12685058221) (lf 7822284278442500816950) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490641) (lf 8707601867903835865096) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 4899151881) (lf 3539291) (lf 8560181054193896308774) (lf 4899151881)) (node (lf 90068884478223274941366282) (lf 6641611576436974796824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6912794631) (lf 138002669043720) (lf 6912794631) (lf 6912794631)) (node (lf 16577847527) (lf 1062926485121400844) (lf 16577847527) (lf 16577847527))) (node (node (lf 945853788350218387) (lf 819744752580083736) (lf 1044949475913433156) (lf 945853788350218387)) (node (lf 16308936883) (lf 7822230220953321111580) (lf 16308936883) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 16846028832) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 24696946792) (lf 1153003977911222292) (lf 24696946792) (lf 24696946792))) (node (node (lf 31337759301641) (lf 107213927465004) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 918828890439909420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510272597) (lf 1130533262130511942) (lf 6510272597) (lf 6510272597)) (node (lf 1720444884026638398) (lf 1153029266813255702) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 140753326932000) (lf 7158066364012550996100)) (node (lf 1368103) (lf 954875284275494988) (lf 1368103) (lf 1368103)) (node (lf 1564847) (lf 8265105215404137693238) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 936849886690082824) (lf 1990885) (lf 1990885))) (node (node (lf 13624270987) (lf 3260777) (lf 1044942877501489220) (lf 13624270987)) (node (lf 97318390292645) (lf 7084369463003828371480) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259986953) (lf 1130533258238197772) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742763) (lf 1153022669072302092) (lf 7315742763) (lf 7315742763))) (node (node (lf 117108525670547) (lf 1008913529116033048) (lf 1153049061244076102) (lf 117108525670547)) (node (lf 64324987297813) (lf 7822320292945868685340) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 1130531060825522212) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 891809493175287828) (lf 7852433461) (lf 7852433461))) (node (node (lf 101715094462601) (lf 900818892459933748) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526455) (lf 8264961095818015064110) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 1071986461069115419) (lf 761931) (lf 761931)) (node (lf 3547567) (lf 114360215437344) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 1107982276363206692) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 116561319805012) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1597507) (lf 963875881829974080) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 9076689871766028861448) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835717) (lf 3252619) (lf 140753059053672) (lf 112711552835717)) (node (lf 25841409253391) (lf 7822338305145354944536) (lf 25841409253391) (lf 25841409253391)) (node (lf 936859236700815496) (lf 1130493676355878932) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315693645) (lf 1153055654421626892) (lf 7315693645) (lf 7315693645))) (node (node (lf 7822230220957683957892) (lf 900827138327379996) (lf 1153055660595642472) (lf 7822230220957683957892)) (node (lf 134702322458773) (lf 7084333445201925619756) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726246480931749908) (lf 140754334040102) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880279) (lf 140751448211476) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663781805736280084) (lf 900819991971561526) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 499755) (lf 8265096203806836424750) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 8707502788712033533960) (lf 2056395) (lf 2056395)) (node (lf 3522835) (lf 140748628738080) (lf 3522835) (lf 3522835)))) (node (node (node (lf 4764917767) (lf 3424597) (lf 1107999868549251108) (lf 4764917767)) (node (lf 15637717129) (lf 7379400274593406222360) (lf 15637717129) (lf 15637717129)) (node (lf 125907840344261) (lf 963886876946251860) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 1153055654153191432) (lf 16443547813) (lf 16443547813))) (node (node (lf 2214715401) (lf 3408255) (lf 1062963873617641528) (lf 2214715401)) (node (lf 7010555477762724118670) (lf 7822194192156302082076) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939107644646129676) (lf 1130531059885998102) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735087) (lf 1044931880103510030) (lf 8523735087) (lf 8523735087))) (node (node (lf 118207768879239) (lf 819749701120606252) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730989123407855654) (lf 7896026213243641315372) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7986667543) (lf 1130531062167699512) (lf 7986667543) (lf 7986667543)) (node (lf 140753999134952) (lf 936838892513165334) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 122058542596238) (lf 900827140743299136) (lf 122058542596238) (lf 122058542596238)) (node (lf 2056363) (lf 7822320306140008218676) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 96766150311944) (lf 14832804045) (lf 14832804045)) (node (lf 3260709) (lf 1071957873766367264) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3522863) (lf 129756331606048) (lf 1204357)) (node (lf 10773348923200854310916) (lf 954873077803057219) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1564735) (lf 7527172402059630149686) (lf 1564735) (lf 1564735)) (node (lf 140752589668572) (lf 7305658325498614562824) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 13490004103) (lf 3473761) (lf 1153049059096592422) (lf 13490004103)) (node (lf 11745452171) (lf 7822203197156533583896) (lf 11745452171) (lf 11745452171)) (node (lf 127007083520135) (lf 1130537656016338952) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577781927) (lf 792723703766220812) (lf 16577781927) (lf 16577781927))) (node (node (lf 46731190542357) (lf 900803493190197272) (lf 1153049061109858372) (lf 46731190542357)) (node (lf 1482805) (lf 7084369465202851627036) (lf 1482805) (lf 1482805)) (node (lf 7449665551) (lf 138004682096672) (lf 7449665551) (lf 7449665551)) (node (lf 13651122103080490516530) (lf 882786895388737556) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 31338296188949) (lf 900827139535339566) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339772813337) (lf 8265105209906579554348) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510272537) (lf 140754334302278) (lf 6510272537) (lf 6510272537)) (node (lf 3162371) (lf 8707908120375079010326) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 1108019656671526944) (lf 2483101701)) (node (lf 10847144912193109418018) (lf 1008918473160097859) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 11806208975238779568160) (lf 7822320312737077985344) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990887) (lf 936856483759947784) (lf 1990887) (lf 1990887))) (node (node (lf 1946263557) (lf 3375473) (lf 114362498285638) (lf 1946263557)) (node (lf 130304007577765) (lf 8264961083723387158552) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047028745) (lf 140746883817484) (lf 7047028745) (lf 7047028745)) (node (lf 16040943819) (lf 8560181039900245147660) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108525703317) (lf 107212585287704) (lf 1153055658313941062) (lf 117108525703317)) (node (lf 93091568025196665124454420) (lf 7822338307344378200092) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16309199059) (lf 1130538757407031332) (lf 16309199059) (lf 16309199059)) (node (lf 16443547861) (lf 1107982275289464852) (lf 16443547861) (lf 16443547861))) (node (node (lf 101165338640532) (lf 954862087988478004) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953526453) (lf 7822284274044454305838) (lf 12953526453) (lf 12953526453)) (node (lf 680011) (lf 1130538762238869612) (lf 680011) (lf 680011)) (node (lf 3260681) (lf 1098968476816801824) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 7305793448880598712356) (lf 13221666949)) (node (lf 15637733541) (lf 117658683949142) (lf 15637733541) (lf 15637733541)) (node (lf 680003) (lf 8265096218100487585864) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 1071971069651173384) (lf 7315693605) (lf 7315693605))) (node (node (lf 918828891447050372) (lf 3449251) (lf 140753327489132) (lf 918828891447050372)) (node (lf 11142328850567594852390) (lf 7896161310237346398232) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1663051) (lf 1130511268542185492) (lf 1663051) (lf 1663051)) (node (lf 130307497500845) (lf 747675606019473422) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47832446984211) (lf 954852741669879836) (lf 9076897092324469669996) (lf 47832446984211)) (node (lf 9002839869819446395028) (lf 8264925065921484406828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206597) (lf 138001998282822) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577650871) (lf 1153051256911921172) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572181645) (lf 954863187500105782) (lf 121506572181645) (lf 121506572181645)) (node (lf 516123) (lf 1008901982499110958) (lf 516123) (lf 516123)) (node (lf 6510321741) (lf 666607513789169672) (lf 6510321741) (lf 6510321741)) (node (lf 3277079) (lf 13960085536) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208302727) (lf 3473751) (lf 1153051257985663012) (lf 11208302727)) (node (lf 15637880969) (lf 8264843990133075312664) (lf 15637880969) (lf 15637880969)) (node (lf 125908377247941) (lf 1130480481410842632) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 666609712812425228) (lf 7449944167) (lf 7449944167))) (node (node (lf 149535728975884) (lf 3539327) (lf 1153049060304551992) (lf 149535728975884)) (node (lf 8781505959783715618958) (lf 6641611578635998052380) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082829) (lf 90162369658907) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 1153022669206519822) (lf 8523735143) (lf 8523735143))) (node (node (lf 12282159239) (lf 900827139401121836) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730988573316399126) (lf 7527136367765052981292) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164807) (lf 1130538758749208632) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753999036600) (lf 828759098526203926) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 4362346525) (lf 918841539252813888) (lf 4362346525) (lf 4362346525)) (node (lf 4362575917) (lf 7822338320538517733428) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 114358336356360) (lf 6510338135) (lf 6510338135)) (node (lf 3211559) (lf 891820483057057824) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 17181573152) (lf 1204359)) (node (lf 15369347237) (lf 963880284506996808) (lf 15369347237) (lf 15369347237)) (node (lf 4228309039) (lf 900819989488533558) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 891809492369981448) (lf 843877) (lf 843877))) (node (node (lf 13490135177) (lf 3162467) (lf 891813893100847160) (lf 13490135177)) (node (lf 24741897609229) (lf 6715425574329711493144) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466154191170060422) (lf 1130484879725854732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274569) (lf 1153012773467504652) (lf 7047274569) (lf 7047274569))) (node (node (lf 83418980732527781374738436) (lf 918841536568459288) (lf 1153055658179723332) (lf 83418980732527781374738436)) (node (lf 29140480991253) (lf 8264961085922410414108) (lf 29140480991253) (lf 29140480991253)) (node (lf 1504262754990112782) (lf 17180131355) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 16577880275) (lf 1071938082556870676) (lf 16577880275) (lf 16577880275))) (node (node (lf 3825410069) (lf 95668451393582) (lf 3825410069) (lf 3825410069)) (node (lf 1405158271937331224) (lf 7084360467899201519662) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 5704851481) (lf 138005219770486) (lf 5704851481) (lf 5704851481)) (node (lf 3293443) (lf 1153052356557783062) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 828759099465728036) (lf 4630618117)) (node (lf 12282355879) (lf 963886879429279828) (lf 12282355879) (lf 12282355879)) (node (lf 141300197728441) (lf 7822338327135587500096) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925315) (lf 9002893888271801679880) (lf 1925315) (lf 1925315))) (node (node (lf 5167620109) (lf 3539313) (lf 1098987172541661254) (lf 5167620109)) (node (lf 103915460010125) (lf 7822284261949826400280) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035271) (lf 1130494775464869902) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742765) (lf 1062963870664851468) (lf 7315742765) (lf 7315742765))) (node (node (lf 99516339626117) (lf 810737553593761820) (lf 1071986467645800556) (lf 99516339626117)) (node (lf 134702322573461) (lf 7896161312436369653788) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929188018558074372242) (lf 1130511269750145062) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 1153022669609173012) (lf 2023543) (lf 2023543))) (node (node (lf 237595) (lf 963869282075697204) (lf 237595) (lf 237595)) (node (lf 1515701) (lf 7896107279136445759534) (lf 1515701) (lf 1515701)) (node (lf 1810643) (lf 140754334629998) (lf 1810643) (lf 1810643)) (node (lf 3244301) (lf 828753594659684384) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3457357) (lf 936857585150640164) (lf 1006706695)) (node (lf 12416508041) (lf 123156242088032) (lf 12416508041) (lf 12416508041)) (node (lf 1728707) (lf 1008916276150272072) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 8781695088973470040072) (lf 15906709733) (lf 15906709733))) (node (node (lf 122887) (lf 3391869) (lf 7305793459875714990136) (lf 122887)) (node (lf 97318524510351) (lf 963853891597418520) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980235) (lf 1130533258775068692) (lf 13758980235) (lf 13758980235)) (node (lf 130307833036972) (lf 114358739009550) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 10256777044238889312262) (lf 1008895937198424092) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 31339772796967) (lf 7527082324569524437036) (lf 31339772796967) (lf 31339772796967)) (node (lf 990909030104334484) (lf 130853695766555) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577896633) (lf 747680004065984534) (lf 16577896633) (lf 16577896633))) (node (node (lf 120958896808076) (lf 1008906378532118582) (lf 120958896808076) (lf 120958896808076)) (node (lf 1548467) (lf 8264961099116549947444) (lf 1548467) (lf 1548467)) (node (lf 761941) (lf 1153002877594271752) (lf 761941) (lf 761941)) (node (lf 3391773) (lf 134152230699040) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3277145) (lf 1062946280223637542) (lf 13355835527)) (node (lf 1044936279761125512) (lf 6715389545532692463640) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7822338331541218279556) (lf 74768938393608) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927719) (lf 738667307118886924) (lf 7449927719) (lf 7449927719))) (node (node (lf 1543675923) (lf 878287699444989976) (lf 1153055657374416952) (lf 1543675923)) (node (lf 12953460911) (lf 7527055294175667142684) (lf 12953460911) (lf 12953460911)) (node (lf 114912724033677) (lf 16845766688) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877742) (lf 8781541969884674048014) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1253401) (lf 963864889196724268) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 864785694911365164) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 1130531062973005892) (lf 122609976533143) (lf 122609976533143)) (node (lf 208914994790492) (lf 1071953478404653078) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 6509830169) (lf 954870336271843392) (lf 6509830169) (lf 6509830169)) (node (lf 4094074909) (lf 7896161325630509187124) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 1098953083653980168) (lf 8523604055) (lf 8523604055)) (node (lf 3244331) (lf 1071964470836232224) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 548869) (lf 3457325) (lf 1044943972181000224) (lf 548869)) (node (lf 352291) (lf 1008911880586788928) (lf 352291) (lf 352291)) (node (lf 12953559221) (lf 1008905281033994292) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 7231862342004387381256) (lf 1843297) (lf 1843297))) (node (node (lf 1677795335) (lf 3440987) (lf 8707745999584586399782) (lf 1677795335)) (node (lf 7181017131) (lf 7895981166252251250712) (lf 7181017131) (lf 7181017131)) (node (lf 5839069255) (lf 1130504670667014152) (lf 5839069255) (lf 5839069255)) (node (lf 16577798375) (lf 891789696731185164) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013723795) (lf 783709902542848024) (lf 9002902928456405270596) (lf 12013723795)) (node (lf 7717969971) (lf 7084360458003596869660) (lf 7717969971) (lf 7717969971)) (node (lf 8117504253868195217548) (lf 108856349032475) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 202317522370664) (lf 1153052356020912142) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 18143619768329) (lf 1008913530458210348) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651925158) (lf 7822338316140471222316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108003719927611542) (lf 140754334285892) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1720444884563640414) (lf 7305793441184017317910) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1597579) (lf 3211577) (lf 1071986461069115424) (lf 1597579)) (node (lf 125906229502117) (lf 109964250038344) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581247) (lf 7896161326730020814902) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 140749300629512) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476770955) (lf 3342691) (lf 140749837828152) (lf 11476770955)) (node (lf 11068532857727317475340) (lf 7896017195049270280216) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 40136939708425) (lf 1130511268005314572) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908965) (lf 1107982274752593932) (lf 1908965) (lf 1908965))) (node (node (lf 99516071190675) (lf 1008889885857439768) (lf 140751448621126) (lf 99516071190675)) (node (lf 64325255864357) (lf 7896071240443822080028) (lf 64325255864357) (lf 64325255864357)) (node (lf 15034097868) (lf 1130511269615927332) (lf 15034097868) (lf 15034097868)) (node (lf 7852679221) (lf 936838892378947604) (lf 7852679221) (lf 7852679221))) (node (node (lf 84626873552489231146975240) (lf 864790088998453300) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416639157) (lf 7084369475098456277038) (lf 12416639157) (lf 12416639157)) (node (lf 1549291054145536024) (lf 1130537662458789992) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3449251) (lf 828752495148040224) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 1062946280089419812) (lf 10000343173)) (node (lf 15503515783) (lf 1008922877850550356) (lf 15503515783) (lf 15503515783)) (node (lf 1153027620231151792) (lf 8265096213702441074752) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876069) (lf 8707754990291166740488) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835723) (lf 3277173) (lf 130855843790958) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 7896107267041817853976) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 140754333843470) (lf 128106595131529) (lf 128106595131529)) (node (lf 893005) (lf 1153051256375050252) (lf 893005) (lf 893005))) (node (node (lf 7822122132367603810436) (lf 864776894858919964) (lf 140753864622196) (lf 7822122132367603810436)) (node (lf 134702591025301) (lf 1008892086894460956) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704818709) (lf 1130534359494672422) (lf 5704818709) (lf 5704818709)) (node (lf 13798732086116386258998) (lf 1153030366190682132) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 33537319477261) (lf 98964502765620) (lf 33537319477261) (lf 33537319477261)) (node (lf 1515673) (lf 8265060175009817395246) (lf 1515673) (lf 1515673)) (node (lf 2056415) (lf 8707493781512778776584) (lf 2056415) (lf 2056415)) (node (lf 3457297) (lf 1062940778772611104) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 1062963872275464228) (lf 2617368583)) (node (lf 15637815461) (lf 6641530511643681980440) (lf 15637815461) (lf 15637815461)) (node (lf 97926681115941660810297348) (lf 963882478899740748) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 1153051256106614792) (lf 15906676933) (lf 15906676933))) (node (node (lf 95667109314694) (lf 3539325) (lf 8560181064089500958776) (lf 95667109314694)) (node (lf 131403519221903) (lf 7084324429206577840156) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249052438445024641036) (lf 1130493676490096662) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8523735143) (lf 792723703900438542) (lf 8523735143) (lf 8523735143))) (node (node (lf 12282175639) (lf 107212853723164) (lf 12282175639) (lf 12282175639)) (node (lf 65424633258023) (lf 7084369473998944649260) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 1130511270958104632) (lf 1761367) (lf 1761367)) (node (lf 17248985273) (lf 1107967979624333334) (lf 17248985273) (lf 17248985273))) (node (node (lf 14899396750) (lf 900825483422728227) (lf 14899396750) (lf 14899396750)) (node (lf 2056383) (lf 7896071253637961613364) (lf 2056383) (lf 2056383)) (node (lf 15101305045) (lf 1153003977105915912) (lf 15101305045) (lf 15101305045)) (node (lf 3178789) (lf 114361557778464) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408175) (lf 1107994367903711264) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 105561572532288) (lf 1466531) (lf 1466531)) (node (lf 12685058205) (lf 7896071254737473241142) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474257) (lf 9002749773083725561864) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9740205143286557491204) (lf 3318163) (lf 8707755006783841157158) (lf 9740205143286557491204)) (node (lf 11745468587) (lf 6715398552731947221016) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821732469624815622) (lf 1130531058946473992) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 1098955282677235724) (lf 16040911047) (lf 16040911047))) (node (node (lf 1220629) (lf 864780748853870616) (lf 1062963874422947908) (lf 1220629)) (node (lf 12282388627) (lf 7896017197248293535772) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 127550328406043) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986913395) (lf 747678904554356756) (lf 7986913395) (lf 7986913395))) (node (node (lf 1677910025) (lf 810743601377476654) (lf 1677910025) (lf 1677910025)) (node (lf 9076653868811560468630) (lf 7896161321232462676012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839167561) (lf 1130534361642156102) (lf 5839167561) (lf 5839167561)) (node (lf 14093884494345342271550) (lf 8560181045397803286550) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1089541) (lf 3473723) (lf 1099009158747635744) (lf 1089541)) (node (lf 30239724199943) (lf 963882476215304259) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581121) (lf 963870384271835190) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 8707691939896383438856) (lf 1876163) (lf 1876163))) (node (node (lf 909820592747806859) (lf 3309929) (lf 1098986073030033476) (lf 909820592747806859)) (node (lf 97318390292621) (lf 7379517368183718068248) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047028805) (lf 1130534357749841932) (lf 7047028805) (lf 7047028805)) (node (lf 16040960235) (lf 7305793435686459179020) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136283283) (lf 83571339714584) (lf 9003074066341757288518) (lf 117110136283283)) (node (lf 93089501971846011145191444) (lf 7896107269240841109532) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 1130533259848810532) (lf 5839167571) (lf 5839167571)) (node (lf 13724904574675183108148) (lf 114361021661204) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 101715094446217) (lf 900818886352986164) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639129) (lf 819750798149206062) (lf 12416639129) (lf 12416639129)) (node (lf 761883) (lf 1130534364192292972) (lf 761883) (lf 761883)) (node (lf 3383707) (lf 1044925280483049504) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 140749300858916) (lf 11074117765)) (node (lf 11879637157) (lf 1008923970718318627) (lf 11879637157) (lf 11879637157)) (node (lf 565315) (lf 1008911878103760960) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 1153030365385375752) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552966797) (lf 3277175) (lf 1071986465498316908) (lf 112711552966797)) (node (lf 61026049810471) (lf 7896125281440327368728) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044945627757707400) (lf 1130494775867523092) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315693613) (lf 675618011578810382) (lf 7315693613) (lf 7315693613))) (node (node (lf 7822230220957885309060) (lf 918823944650850332) (lf 1153056760107286632) (lf 7822230220957885309060)) (node (lf 6936804533563976614036) (lf 7527055302971760164908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470319301) (lf 101166881374235) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880247) (lf 8707908119275567382548) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663781805736280076) (lf 900819985864613942) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499739) (lf 954858786970566702) (lf 499739) (lf 499739)) (node (lf 1126021967398977738) (lf 8781289765007005958152) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3195157) (lf 101166881374240) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4765048839) (lf 3539285) (lf 140751448342564) (lf 4765048839)) (node (lf 12416589961) (lf 7526974227183351070744) (lf 12416589961) (lf 12416589961)) (node (lf 112713432342661) (lf 1008922873220038740) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 1153056753664835592) (lf 15369543845) (lf 15369543845))) (node (node (lf 2214699017) (lf 3441023) (lf 1071971072872398904) (lf 2214699017)) (node (lf 8781505959783715651750) (lf 7895981168451274506268) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249124504285601103884) (lf 1130533258909286422) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 909359) (lf 1071953477867782158) (lf 909359) (lf 909359))) (node (node (lf 118209782161559) (lf 864785697394393132) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855638) (lf 8264961094718503436332) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003847) (lf 1130533261190987832) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153056760913526968) (lf 1153011674626949142) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 2214830105) (lf 918839882200645667) (lf 2214830105) (lf 2214830105)) (node (lf 1126004373065187498) (lf 7896107282434980642868) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 14832803997) (lf 828737101985218568) (lf 14832803997) (lf 14832803997)) (node (lf 3309861) (lf 1098979471933243424) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 130855843250208) (lf 1335429)) (node (lf 10773348927598900822020) (lf 954873085252239432) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592311) (lf 7822320307239519846454) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942032) (lf 8707610875103090622472) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 10268778629) (lf 3490145) (lf 9076861025044543668262) (lf 10268778629)) (node (lf 15772016811) (lf 7895990173451506008088) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575462789314) (lf 1130538755527983112) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15503777959) (lf 936838891842076684) (lf 15503777959) (lf 15503777959))) (node (node (lf 46732801155093) (lf 900827138058944536) (lf 9003074065242245660740) (lf 46732801155093)) (node (lf 31339638579237) (lf 7379517370382741323804) (lf 31339638579237) (lf 31339638579237)) (node (lf 1504262754990112838) (lf 138005084799008) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 16577896691) (lf 114359141662740) (lf 16577896691) (lf 16577896691))) (node (node (lf 2214797333) (lf 954858784151855150) (lf 2214797333) (lf 2214797333)) (node (lf 35737953558553) (lf 963864886713696300) (lf 35737953558553) (lf 35737953558553)) (node (lf 5839069209) (lf 138004280246376) (lf 5839069209) (lf 5839069209)) (node (lf 3187075) (lf 1153049058022850582) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 140753998102560) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 1008918479804039244) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1441187619047702560) (lf 7896107289032050409536) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1892547) (lf 8560172030501967134728) (lf 1892547) (lf 1892547))) (node (node (lf 3020005381) (lf 3408241) (lf 1044943977013116998) (lf 3020005381)) (node (lf 103915728511117) (lf 819738703521300504) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614661) (lf 140754333827084) (lf 114912455614661) (lf 114912455614661)) (node (lf 9224444023324234301610) (lf 8781541968785162420236) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516071190661) (lf 774708756574732316) (lf 1153056757825585222) (lf 99516071190661)) (node (lf 101716973740197) (lf 7896125283639350624284) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916691) (lf 140754334023716) (lf 14295916691) (lf 14295916691)) (node (lf 16443547829) (lf 140749300727828) (lf 16443547829) (lf 16443547829))) (node (node (lf 828746454143238280) (lf 954862082686738484) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703129) (lf 7896071250339426730030) (lf 106115288703129) (lf 106115288703129)) (node (lf 614427) (lf 140754334613612) (lf 614427) (lf 614427)) (node (lf 3293449) (lf 1107975676205760544) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3342663) (lf 936856485638996004) (lf 13221798021)) (node (lf 12416589991) (lf 117656200593475) (lf 12416589991) (lf 12416589991)) (node (lf 1614019) (lf 954873080621727816) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1098992667415445512) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828892453707914) (lf 3187075) (lf 140753461706862) (lf 918828892453707914)) (node (lf 11142328842320922066958) (lf 8265096191712208519192) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 630859) (lf 1130512368053829652) (lf 630859) (lf 630859)) (node (lf 130307833233612) (lf 96766552965134) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10256632912558071889926) (lf 954848888547205148) (lf 1153056760375722092) (lf 10256632912558071889926)) (node (lf 9002857884217955877012) (lf 783720901618548780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 16846028976) (lf 121510330671253) (lf 121510330671253)) (node (lf 1112522164304265398) (lf 9003083046053221351444) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 103364630315148) (lf 954863182198366262) (lf 103364630315148) (lf 103364630315148)) (node (lf 417835) (lf 7084369478396991160372) (lf 417835) (lf 417835)) (node (lf 794717) (lf 792714907404632072) (lf 794717) (lf 794717)) (node (lf 3326231) (lf 127555160834080) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13355786375) (lf 3490135) (lf 828759099599945766) (lf 13355786375)) (node (lf 828759099600830600) (lf 702645113209454616) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 117111747289221) (lf 1130481580922486792) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986815079) (lf 8707529812508821061644) (lf 7986815079) (lf 7986815079))) (node (node (lf 149535728975880) (lf 116561319460899) (lf 9076861034940148318264) (lf 149535728975880)) (node (lf 8781505959233624260750) (lf 6715398554930970476572) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871749) (lf 137999715434528) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523735087) (lf 7305793436785970806798) (lf 8523735087) (lf 8523735087))) (node (node (lf 14429642887) (lf 918841537910636588) (lf 14429642887) (lf 14429642887)) (node (lf 101717107957927) (lf 7822284272944942678060) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 140754334187576) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753864818872) (lf 891809493309505558) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 6509830173) (lf 954868679756480547) (lf 6509830173) (lf 6509830173)) (node (lf 4362575901) (lf 7896125296833490157620) (lf 4362575901) (lf 4362575901)) (node (lf 794719) (lf 1044909887320227848) (lf 794719) (lf 794719)) (node (lf 3260711) (lf 114362363183136) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 1062977062656868384) (lf 1335431)) (node (lf 12148056197) (lf 1008916274136809539) (lf 12148056197) (lf 12148056197)) (node (lf 8523341879) (lf 7822338321638029361206) (lf 8523341879) (lf 8523341879)) (node (lf 942181) (lf 114361021562888) (lf 942181) (lf 942181))) (node (node (lf 900803497552822404) (lf 3195235) (lf 114361558761528) (lf 900803497552822404)) (node (lf 59926403964965) (lf 7084360455804573614104) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035945575395639430) (lf 137998104789004) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1621353597059760200) (lf 891809492638416908) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 83418980840616371656237074) (lf 954852741401444376) (lf 1044949476047650886) (lf 83418980840616371656237074)) (node (lf 64324987412517) (lf 819740902544556060) (lf 64324987412517) (lf 64324987412517)) (node (lf 1504262754990080014) (lf 17181925408) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 16309182643) (lf 1098959680723746836) (lf 16309182643) (lf 16309182643))) (node (node (lf 31338296188937) (lf 95665967882286) (lf 31338296188937) (lf 31338296188937)) (node (lf 1405158271937314840) (lf 7527082325669036064814) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 6510157849) (lf 17181573147) (lf 6510157849) (lf 6510157849)) (node (lf 3318163) (lf 1153055655092715542) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 882802294994272292) (lf 2483200005)) (node (lf 11745419399) (lf 963886874261880899) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728433) (lf 7896125303430559924288) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925283) (lf 9076680864566774104072) (lf 1925283) (lf 1925283))) (node (node (lf 5167751181) (lf 3424627) (lf 1107994371796418630) (lf 5167751181)) (node (lf 6936768500368374268044) (lf 7896071238244798824472) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614601) (lf 138000521609230) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742765) (lf 1071971069919608844) (lf 7315742765) (lf 7315742765))) (node (node (lf 117108525670533) (lf 819744752848519196) (lf 1099008065410072684) (lf 117108525670533)) (node (lf 103916265447573) (lf 8265096193911231774748) (lf 103916265447573) (lf 103916265447573)) (node (lf 1744981) (lf 1130512369261789222) (lf 1744981) (lf 1744981)) (node (lf 69826975260727) (lf 7305793440084505690132) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 221203) (lf 1008905283517022260) (lf 221203) (lf 221203)) (node (lf 12416622745) (lf 8265042160611307880494) (lf 12416622745) (lf 12416622745)) (node (lf 1810635) (lf 1130538762775740532) (lf 1810635) (lf 1810635)) (node (lf 3260685) (lf 882796790993436704) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1543577607) (lf 3490125) (lf 8560181053094384680996) (lf 1543577607)) (node (lf 15637880999) (lf 123153758814275) (lf 15637880999) (lf 15637880999)) (node (lf 1613893) (lf 7896161338824648720460) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1153049057083326472) (lf 16443580645) (lf 16443580645))) (node (node (lf 385039) (lf 3416479) (lf 936856486981173304) (lf 385039)) (node (lf 131403519221931) (lf 1008889887871205400) (lf 131403519221931) (lf 131403519221931)) (node (lf 1053954476615417994) (lf 1130534358286712852) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1067481769849749676) (lf 1044913185855111182) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268893331) (lf 1008892084880957468) (lf 10268893331) (lf 10268893331)) (node (lf 34638441930791) (lf 7822230229749414133804) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098999269653364884) (lf 138004682637422) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249001705) (lf 96767089836054) (lf 17249001705) (lf 17249001705))) (node (node (lf 990895282651824268) (lf 1008913531129298998) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1548459) (lf 819754096684089396) (lf 1548459) (lf 1548459)) (node (lf 6241820701) (lf 675614713043927048) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 135251742343200) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3293529) (lf 1107982276497424422) (lf 11208417415)) (node (lf 1044936280432230536) (lf 7084324427007554584600) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 8412634141899923931268) (lf 137997836353544) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798663) (lf 747674506507845644) (lf 7986798663) (lf 7986798663))) (node (node (lf 82814444134824463330082835) (lf 774708756306296856) (lf 936857587298123844) (lf 82814444134824463330082835)) (node (lf 12953460909) (lf 7822203199355556839452) (lf 12953460909) (lf 12953460909)) (node (lf 130306155323533) (lf 101158828113947) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040935598) (lf 1062963870799069198) (lf 16040935598) (lf 16040935598))) (node (node (lf 18143619768341) (lf 963877534184423468) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802102669479) (lf 7527172396562072010796) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 1130533261996294212) (lf 135804116066455) (lf 135804116066455)) (node (lf 208914994790460) (lf 1107982275423682582) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 53330676293657) (lf 963875879145439267) (lf 53330676293657) (lf 53330676293657)) (node (lf 499765) (lf 8265096207105371308084) (lf 499765) (lf 499765)) (node (lf 1040479) (lf 1107960283042938888) (lf 1040479) (lf 1040479)) (node (lf 3309867) (lf 1098986069003108384) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155655) (lf 3506477) (lf 1062958370958917664) (lf 155655)) (node (lf 1351843) (lf 1008911876090257472) (lf 1351843) (lf 1351843)) (node (lf 12953559213) (lf 7379562420672666271798) (lf 12953559213) (lf 12953559213)) (node (lf 6510338081) (lf 7305649318299359805448) (lf 6510338081) (lf 6510338081))) (node (node (lf 4899020807) (lf 3473755) (lf 1153029267886997542) (lf 4899020807)) (node (lf 3154468875) (lf 8264916047727113371672) (lf 3154468875) (lf 3154468875)) (node (lf 6912811079) (lf 1130511267736879112) (lf 6912811079) (lf 6912811079)) (node (lf 15638257863) (lf 114358604791820) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161207443) (lf 878297595049787416) (lf 9076689904751377694788) (lf 14161207443)) (node (lf 12282405043) (lf 7379508363183486566428) (lf 12282405043) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 138001997414432) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 24696963180) (lf 675621310113693716) (lf 24696963180) (lf 24696963180))) (node (node (lf 31338296188951) (lf 94568939765804) (lf 31338296188951) (lf 31338296188951)) (node (lf 9076653869361651925142) (lf 7896125292435443646508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553853078) (lf 138002669551686) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1720444884563640382) (lf 8560172038198548529174) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1335443) (lf 3277113) (lf 1099008059235991584) (lf 1335443)) (node (lf 125905692565637) (lf 954875282128011340) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819292335) (lf 8265096208204882935862) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 7231952413996934955016) (lf 1892581) (lf 1892581))) (node (node (lf 13624254603) (lf 3178857) (lf 891820490170613828) (lf 13624254603)) (node (lf 11068532865973856059404) (lf 8264952076524132401176) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7047028807) (lf 1130512367516958732) (lf 7047028807) (lf 7047028807)) (node (lf 1908937) (lf 140749300662284) (lf 1908937) (lf 1908937))) (node (node (lf 117108257235091) (lf 1008895936929988632) (lf 8707908146763358076998) (lf 117108257235091)) (node (lf 64325255864341) (lf 8265006121918684200988) (lf 64325255864341) (lf 64325255864341)) (node (lf 15034097864) (lf 1130512369127571492) (lf 15034097864) (lf 15034097864)) (node (lf 7852564565) (lf 1153011674492731412) (lf 7852564565) (lf 7852564565))) (node (node (lf 84122774184073) (lf 878307492533633076) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526455) (lf 7527091332868290822190) (lf 12953526455) (lf 12953526455)) (node (lf 1549291054011318296) (lf 1130538761970434152) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3482023) (lf 882795691481792544) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 3260741) (lf 1071953479344177188) (lf 11074084997)) (node (lf 100617059360903) (lf 116559172321364) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231119024) (lf 954868682575216704) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315726437) (lf 8781541966586139164680) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049477) (lf 3309941) (lf 135253890302070) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 8265042148516679974936) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035209) (lf 81366008160276) (lf 128107132035209) (lf 128107132035209)) (node (lf 892973) (lf 1153052355886694412) (lf 892973) (lf 892973))) (node (node (lf 7822230220957885309074) (lf 878307490923020316) (lf 9003074085033454960744) (lf 7822230220957885309074)) (node (lf 103915996881045) (lf 6641611587432091074604) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852433429) (lf 1130537658029604902) (lf 7852433429) (lf 7852433429)) (node (lf 13798700558169410289718) (lf 1062963871201722388) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 51129505521677) (lf 864791194952532022) (lf 51129505521677) (lf 51129505521677)) (node (lf 516157) (lf 918829989951537198) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 8781280757807751200776) (lf 1728715) (lf 1728715)) (node (lf 3490065) (lf 1071947978161569824) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764852231) (lf 3490127) (lf 1071971071530221604) (lf 4764852231)) (node (lf 12416491657) (lf 6715317487938654404632) (lf 12416491657) (lf 12416491657)) (node (lf 97926681115943859833552900) (lf 1008918475173527628) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 9076870015751124008968) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739465) (lf 3359103) (lf 8707755016679445807160) (lf 1006739465)) (node (lf 96218744414351) (lf 7379472334386467536924) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124496039062568972) (lf 138000521674774) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909415) (lf 936838891976294414) (lf 909415) (lf 909415))) (node (node (lf 14429659287) (lf 783720904101576748) (lf 14429659287) (lf 14429659287)) (node (lf 65424633159703) (lf 7527091331768779194412) (lf 65424633159703) (lf 65424633159703)) (node (lf 7986667591) (lf 1130512370469748792) (lf 7986667591) (lf 7986667591)) (node (lf 16443580601) (lf 140747554947094) (lf 16443580601) (lf 16443580601))) (node (node (lf 14899724438) (lf 900825489529700416) (lf 14899724438) (lf 14899724438)) (node (lf 1466539) (lf 8265006135112823734324) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 738665108095631368) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 1044936275599491104) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3457327) (lf 140750776483872) (lf 1106053)) (node (lf 1351717) (lf 107215269642304) (lf 1351717) (lf 1351717)) (node (lf 12684992669) (lf 8265006136212335362102) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942032) (lf 1153011673687425032) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 10268778631) (lf 3375457) (lf 140751448358950) (lf 10268778631)) (node (lf 11611234443) (lf 7084333434206809341976) (lf 11611234443) (lf 11611234443)) (node (lf 127008023060679) (lf 1130533257969762312) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 1107962482066194444) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004465171) (lf 864774695835664408) (lf 140751448604740) (lf 29139004465171)) (node (lf 16308953267) (lf 8264952078723155656732) (lf 16308953267) (lf 16308953267)) (node (lf 7449698375) (lf 138004279394336) (lf 7449698375) (lf 7449698375)) (node (lf 7852679219) (lf 96766955618324) (lf 7852679219) (lf 7852679219))) (node (node (lf 3825410071) (lf 819750800632234030) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 8265096202707324796972) (lf 1515577) (lf 1515577)) (node (lf 5839167513) (lf 1130537660177088582) (lf 5839167513) (lf 5839167513)) (node (lf 17248821441) (lf 1153030366324899862) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 872488965) (lf 3506491) (lf 1108016358136594464) (lf 872488965)) (node (lf 56628540203047) (lf 963882483530252364) (lf 56628540203047) (lf 56628540203047)) (node (lf 11806208975238779568160) (lf 1008906380545622070) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876131) (lf 1153022668803866632) (lf 1876131) (lf 1876131))) (node (node (lf 1155085) (lf 3342697) (lf 1107993272284790852) (lf 1155085)) (node (lf 103915728511141) (lf 7527091320773662916632) (lf 103915728511141) (lf 103915728511141)) (node (lf 4899512329) (lf 1130537656284774412) (lf 4899512329) (lf 4899512329)) (node (lf 15906726091) (lf 8560172032700990390284) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321931657349) (lf 89620399243288) (lf 9076861042636729712710) (lf 86321931657349)) (node (lf 93091568025198314593337380) (lf 8265042150715703230492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7718232147) (lf 1130534359360454692) (lf 7718232147) (lf 7718232147)) (node (lf 16443662549) (lf 1044931880506163220) (lf 16443662549) (lf 16443662549))) (node (node (lf 828746454143238280) (lf 900827139937992756) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515703) (lf 7379562416274619760686) (lf 1515703) (lf 1515703)) (node (lf 778315) (lf 1130537662727225452) (lf 778315) (lf 778315)) (node (lf 3178761) (lf 1062939679260966944) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 936849888569131044) (lf 13221601413)) (node (lf 12416508069) (lf 1008923970718318659) (lf 12416508069) (lf 12416508069)) (node (lf 581699) (lf 918844283602698312) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 1044949471886901256) (lf 7852630117) (lf 7852630117))) (node (node (lf 774704907278172292) (lf 3309943) (lf 1099008063262589036) (lf 774704907278172292)) (node (lf 34637770711055) (lf 8265060162915189489688) (lf 34637770711055) (lf 34637770711055)) (node (lf 1044949476249747592) (lf 138000521658388) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7315497005) (lf 1153003977508569102) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237015) (lf 918820090991370268) (lf 9076870070726705397868) (lf 1237015)) (node (lf 9002857885867424759972) (lf 7822203208151649861676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 138001058758712) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 9003074038853966594068) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663780156267462668) (lf 900827140072210486) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516147) (lf 8265105211006091182126) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 1152999579059339272) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 107763951239200) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597689991) (lf 3408215) (lf 1153049058962374692) (lf 9597689991)) (node (lf 15637881009) (lf 7822122132363240767512) (lf 15637881009) (lf 15637881009)) (node (lf 125908377215173) (lf 1008923972731666518) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041038983332) (lf 8707502790911056789516) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1224996691770441736) (lf 3473791) (lf 1107999869891428408) (lf 1224996691770441736)) (node (lf 8781442908838841073806) (lf 8264916049926136627228) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724082885) (lf 1130537656955863062) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735147) (lf 140749300678670) (lf 8523735147) (lf 8523735147))) (node (node (lf 12282159251) (lf 864785690951942188) (lf 12282159251) (lf 12282159251)) (node (lf 93696104703966975552176150) (lf 819749698637578284) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426780905495) (lf 1130534360702631992) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753999134904) (lf 792724803948953622) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 35736342732825) (lf 918839888039215168) (lf 35736342732825) (lf 35736342732825)) (node (lf 1548349) (lf 8265042163909842763828) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 882780298318970888) (lf 14832738461) (lf 14832738461)) (node (lf 3326245) (lf 1107986671322202144) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 134154378182688) (lf 1597573)) (node (lf 12148121765) (lf 963880282359513160) (lf 12148121765) (lf 12148121765)) (node (lf 4362592303) (lf 7896107283534492270646) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668560) (lf 1153012773199069192) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 110511187370117) (lf 3514795) (lf 1153051258119880742) (lf 110511187370117)) (node (lf 8633859947400709554314) (lf 8264925054926368129048) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 963880284776317062) (lf 140746615382024) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076870068535266164902) (lf 8707601870102859120652) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29139004465157) (lf 918823944382414872) (lf 9076861041537218084932) (lf 29139004465157)) (node (lf 31339638579221) (lf 7822239228152575868956) (lf 31339638579221) (lf 31339638579221)) (node (lf 1504253957554880526) (lf 135247849324571) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 16443662547) (lf 1044916484389994516) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759285257) (lf 1008901980485607470) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 1008900882987483180) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510256201) (lf 138004548681836) (lf 6510256201) (lf 6510256201)) (node (lf 3219847) (lf 9076861016248450646038) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 792724804888477732) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 112158642372675) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1441187619047669792) (lf 8265042170506912530496) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1892515) (lf 8707745983091911983112) (lf 1892515) (lf 1892515))) (node (node (lf 5167489029) (lf 3457393) (lf 1062958375522631750) (lf 5167489029)) (node (lf 130304812916909) (lf 7379562404179991855128) (lf 130304812916909) (lf 130304812916909)) (node (lf 128106595147973) (lf 1130484879860072462) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 9002902897670079692812) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235077) (lf 878296495806578716) (lf 1062977069367787624) (lf 117108257235077)) (node (lf 101716973740181) (lf 8265060165114212745244) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309215443) (lf 138000521805862) (lf 16309215443) (lf 16309215443)) (node (lf 16443416757) (lf 936849887495389204) (lf 16443416757) (lf 16443416757))) (node (node (lf 101165338640520) (lf 954870335466537012) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526453) (lf 8265006131814288850990) (lf 12953526453) (lf 12953526453)) (node (lf 12765570287955020955674) (lf 1130537662861443182) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3326217) (lf 140748494503968) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7231862348606289805445) (lf 3375437) (lf 8560172045895129923620) (lf 7231862348606289805445)) (node (lf 11879637129) (lf 117660831432790) (lf 11879637129) (lf 11879637129)) (node (lf 1630403) (lf 8265105225299742343240) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 140751448113160) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828892453707908) (lf 3219847) (lf 140753864360052) (lf 918828892453707908)) (node (lf 11142328850567594852366) (lf 954846692342661144) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 614411) (lf 138002669142036) (lf 614411) (lf 614411)) (node (lf 130307833233580) (lf 882783596853854222) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10256777027746147745798) (lf 963859940924637212) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002857885867424645268) (lf 7084360466799689891884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 138004279984232) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249001717) (lf 1153052356423565332) (lf 17249001717) (lf 17249001717))) (node (node (lf 120956816359564) (lf 954870335600754742) (lf 120956816359564) (lf 120956816359564)) (node (lf 11584834534455200006170) (lf 7379517383576880857140) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510321693) (lf 6789068426640514777096) (lf 6510321693) (lf 6510321693)) (node (lf 3408153) (lf 129754184122400) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134610055) (lf 3178841) (lf 882802295128490022) (lf 10134610055)) (node (lf 1044936280432230564) (lf 6420241640352802766872) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 125907840311429) (lf 1130484879457419272) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274567) (lf 8781325796003048243212) (lf 7047274567) (lf 7047274567))) (node (node (lf 149535728959496) (lf 734172511369134104) (lf 1153051259327840312) (lf 149535728959496)) (node (lf 11879702701) (lf 7084333436405832597532) (lf 11879702701) (lf 11879702701)) (node (lf 121510062301381) (lf 137999849668640) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040935654) (lf 8560172033800502018062) (lf 16040935654) (lf 16040935654))) (node (node (lf 14429905047) (lf 954857689941966892) (lf 14429905047) (lf 14429905047)) (node (lf 101717107957911) (lf 7896071249239915102252) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164759) (lf 891820483057057819) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056435) (lf 114361021677590) (lf 2056435) (lf 2056435))) (node (node (lf 53330676293661) (lf 954868685058244672) (lf 53330676293661) (lf 53330676293661)) (node (lf 532541) (lf 8265060178308352278580) (lf 532541) (lf 532541)) (node (lf 8523620447) (lf 1062924286098145288) (lf 8523620447) (lf 8523620447)) (node (lf 3309863) (lf 1044942872669356064) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 1071984262045827104) (lf 1597575)) (node (lf 15369412773) (lf 1008916280780783688) (lf 15369412773) (lf 15369412773)) (node (lf 8523341871) (lf 7896125297933001785398) (lf 8523341871) (lf 8523341871)) (node (lf 827459) (lf 1044931879700856840) (lf 827459) (lf 827459))) (node (node (lf 1138699) (lf 3228003) (lf 1062950678941237304) (lf 1138699)) (node (lf 59926403915789) (lf 7379508360984463310872) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 1130494775330652172) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 114361021595660) (lf 15638257865) (lf 15638257865))) (node (node (lf 83418980840614172431630340) (lf 954846689523949592) (lf 1062963874557165638) (lf 83418980840614172431630340)) (node (lf 64324987412501) (lf 7379562406379015110684) (lf 64324987412501) (lf 64324987412501)) (node (lf 12322920488879004368910) (lf 1130494776941264932) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 9224480056519836713138) (lf 1107966880112705556) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2214797321) (lf 819754099167117364) (lf 2214797321) (lf 2214797321)) (node (lf 106115288719541) (lf 7896017207143898185774) (lf 106115288719541) (lf 106115288719541)) (node (lf 1549291054145634376) (lf 17181925584) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3326211) (lf 1153056754604359702) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 891809494249029668) (lf 4630683653)) (node (lf 15503581351) (lf 963886881576763476) (lf 15503581351) (lf 15503581351)) (node (lf 141300197695665) (lf 8265060184905422045248) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990851) (lf 1153029265873731592) (lf 1990851) (lf 1990851))) (node (node (lf 81000834017453136196747268) (lf 3539315) (lf 140750777352262) (lf 81000834017453136196747268)) (node (lf 8707709976289488486564) (lf 8265006119719660945432) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147913) (lf 1130511268139532302) (lf 128106595147913) (lf 128106595147913)) (node (lf 59930564993069) (lf 1098992667683880972) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 117110136348821) (lf 819740898585133084) (lf 1108015264664830060) (lf 117110136348821)) (node (lf 134702859493557) (lf 954848891365916700) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327135158341) (lf 138002669289510) (lf 64327135158341) (lf 64327135158341)) (node (lf 65428660084791) (lf 8560172037099036901396) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 221195) (lf 1008905279020490804) (lf 221195) (lf 221195)) (node (lf 12953526425) (lf 900815591442022446) (lf 12953526425) (lf 12953526425)) (node (lf 2056413) (lf 140754334679156) (lf 2056413) (lf 2056413)) (node (lf 3293453) (lf 891803990382395424) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617319431) (lf 3539277) (lf 8707755005684329529380) (lf 2617319431)) (node (lf 15637733513) (lf 123158389571680) (lf 15637733513) (lf 15637733513)) (node (lf 46734412161093) (lf 8265096220299510841420) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 8781713103371979554824) (lf 15638241477) (lf 15638241477))) (node (node (lf 3154239495) (lf 3441021) (lf 8560172056890246201400) (lf 3154239495)) (node (lf 97318524477583) (lf 6420241642551826022428) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 1130537656821645332) (lf 1679437) (lf 1679437)) (node (lf 130307430383788) (lf 1062927584633028622) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 100615582834835) (lf 1008913529384468508) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772698647) (lf 7896017206044386557996) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 138005085290612) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249001657) (lf 828744798566613014) (lf 17249001657) (lf 17249001657))) (node (node (lf 12819030159) (lf 100066497904694) (lf 12819030159) (lf 12819030159)) (node (lf 2056381) (lf 7379562419573154644020) (lf 2056381) (lf 2056381)) (node (lf 761933) (lf 936831194992132104) (lf 761933) (lf 761933)) (node (lf 3473693) (lf 17181311008) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355901063) (lf 3342681) (lf 140749300875302) (lf 13355901063)) (node (lf 1044936280432214152) (lf 7379472332187444281368) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8412670170696942895236) (lf 1130493675550572552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798631) (lf 96766418747404) (lf 7986798631) (lf 7986798631))) (node (node (lf 10134659219) (lf 774702703288090648) (lf 8560181070686570725444) (lf 10134659219)) (node (lf 105564995961004) (lf 7895990175650529263644) (lf 105564995961004) (lf 105564995961004)) (node (lf 130306960629957) (lf 138001057775648) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040902830) (lf 1098992667818098702) (lf 16040902830) (lf 16040902830))) (node (node (lf 13745439023113) (lf 1008900880973791267) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669463) (lf 7896107278036934131756) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951430) (lf 1130534361507938372) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 208914994659388) (lf 140749300744214) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 6510092321) (lf 963875884313002048) (lf 6510092321) (lf 6510092321)) (node (lf 4094009373) (lf 954862085505450036) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 140746615422984) (lf 15101321431) (lf 15101321431)) (node (lf 3326251) (lf 1107993268392067104) (lf 3326251) (lf 3326251)))))))
set_option maxRecDepth 524288 in
private def p41691 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x125c0bb8167155949f602c9247a4561a5491ac4571daf05dc24e47efa43603b4042808700be016c92382df0d2a016492884b51dae1fbc1268ed0a437115c0768085010e017c03080591f721a5492f849d24a23f542b284b50ce63f3c3f7925b24363e8c29e85431e1e3f6c07f80510696052493e816d2469154e2a685530b994a5e29e847e8f2b208c41387950f32232445592958e8e187434e525b8016000492d52938bd61422948c7370ee14a3e1838384a51b014c0a4528b87ee10d2944c0530aae0522943d26510494a1646a88a68f9b1e6443d85a2800f001c00087cd07314a0e14c82fea4ff03fc0bc527587e645ca930c8b1104d490e076805d00be016c02c8359248649847668f5b1eba0b7c915524386b203b4043805f00c2016c02c80090002400c76c8fd11f7e0b7c104824b0c4e18c4338868f0d12093480490051f5219343f7869d248622a43cb87e704260a6414f9275200d49860768085010e017c02d805908ae49fc7e08ed31f7233dc94180e503c2004405592491f7a12d492884970c4e15d423e84f70b99492602c925f1f86115c9248fc70d1a12742be92610cea3f22941d27f00be03b402c8fc100b63b4c92f8fc31f72021404382e51f8e491e9249247096a49bc3818fc4a493016492f8fc30ce6115c930849d0c4e18c43488fc92492137c27087ef1f8a3e8415986d8a4c3016492f8fc30c9615942be92611f9149fe1ac80ed00b60164915927f1fa60b7c76d527f80b20d64915869501da017c02d927f248e4a0625a9250a4ff0d6402c922b01da021c02d927d05c20b7c12c824d1dc23b743f78ed0a4fb1a5422b80ed010a021c02d80591daa0ba492f849d1fb23f542b2857d0c9619cc7ee9261a492137c930869ca4f716943028524a4f311541038055005549de29885cca4eb13e436c47cd823e1f3441252738a7a168a938c4b724b913fe33284ff090149be27c8522918f49ac34e47cd91ae1f323cec79d118d49b62ba85cca4d7499445452698cda015423e5267911a212290dc545000e000490d526591ae1f9a931c5650b45498645587990a4a21ec30285a4a4bf12ec92ec68724a148a608083ec8fdf19cc3258009000248a434e80bd115e084c3d0c7a10fdd496e325869d241e119290dc5a3243621e446b80bb0f9a046a92cc5a32432119292bc8b110f549562e683df03b9494e22b8496a4a3115c24c524f8d1a1a54176524588ae4912926c2190055466617383ec90cb4664432524b8d5a1bda924c6752425491e76b8fcf05be3ef2922c6950931490e7f9922b1f794906104824aa1731c0c85c523f8a42184291ec5e922d548ee2078438a47304f4095802aa46f049c09b802aa46b3f449158fb8887317b421c52338bd6156a918c457093948be4388608a45b115c34a849ca457082434a824a8f77232c3dd52298ce6484a430c8e910c11f3e45887ce9033179c28247ab8f562062913c8d7108948963ed88908f4f1e9c432487591ba200a438d18711211e963d28870904321d444b8820a44717bc910c40903b5487e424888d0fd9487620391e0a437002c00084610b46486642288d710f145b62f7916ca42f205c46987dca42b0f140dc521380160004325846324231a74907c84511ae22a2906c419083e2eba905c6ad0dad482617d91e891cf239c3835207902e234c46f52058d161bda901c28d05d9480614686d304360afa319c6330c721bda8ffc6270c521bda8fed16711c547ee05786b723c147e637491ed23ef1c24473c8e711d222ca8fac6e923e505060a084750ac547ce8df86c723e3238438388b78f4e22da8dfc3ff237d47be8c088d8a3db17f43748784a3d7101c22051e9877e11028f3c3b522ed479606481daa3c7082c10683eca3bb477421951e1851a0b0a8efc0d903d147768b7878aa2e71ba48b951db89b617328ecc8db0865475e41b87db91ba1f6a8eac8db08611f1e41e80f30f531ea43e351d388160a3417b821723a213f415f51d1842e102c15e51cf81c607a28e6c10703cd205646e8814a397116422d85cca39310042f19164a38f032c11182c4a313462438551c5821a1c842ae51c380fe12628e0c6c7054d46fe2f186c70f0146f618391bb851a102c1f6517b8376178c0e548dba30e20da3d6c52b0b991e8e20086c70e0e22cc45a87ad0f46218446d87810b5245ea8dcc40d236f04c40ec51b5881646ce10b82c4a36307e40f98a6aa35f076c0eb840d029146b62f1877ea35704e40dc51a982ca079a8d3c66908fd46963f291a391aa1fc237fd16f086d1bf637e86310dfd4686479919f886220fe3d5883e90271eac409519d8bfa1e2a44dc795113618928cdd1930f15466645c88eea32f05a40db519585ae464e477880f9172203a8c8c2d71166202e474880aa31f03fc015518d8a6215728c5c7070f02462645a918791ba236a8c2c28d01960bdc10c82c0a3071f048c0c8e911cd45fe22083db070945f647388ef0f5a1e9c46c88650f0245ee2d5851aa2f30ecc8bbc405088145d620582bea2e710642fe878b22e310d48b7c8e711d220d28b6c0cd22d7103c0ed516987ea06ec21a80b9107a07348b3c7a90fc145960dd80b9039a458e07991618fb623743e1515f8bea182221cc13303b110de21c83c7086d45760dd85d707ea07dc0e5515b813606e28acc6ed0e11455e1ca8415086d) (q (ReplayFast.packedGroup 6 0x150c2a3905525623c929dfc29507d94ef682a84b709314b0696088448e9307440a547458e92188c3a253bb806a4e329dcc2030cfe0d9c11b53b7a0ce144c77353b584061a0411b53b3833a3eaa9d8d3ad20d54ebe227867d0ace12329d6c75d20d94c3e7d5930f275a382403a84a720b54eb607584ab1dce01ec82d530f80b24eb4704807500e601bc81c930f1dce4c5446a88a70d394eb67d5906501d63b9c820870320ce0b9437e53ab86ce1d7c835531584064c529d4c8ad0d390ad693e936c855b0ad415683eca74f0d140a441558406061c1af815526c208da9d2c88d0fed4e8e15c80d309be140482a803508c54e8600780190c8e419432582b920aa1404069539f8c8e1a729cec07727373b9c0758faaa7331a2c3aa86390e014e5e95388a6a72b067c7d5539380623c9407f803520aa11549be802d1a5203ac8208ee7014600ac106820b2722077c1f65391856a0744996538f840619e4312538d889a195495bc54308c9161e22b84b9256d16162c285c10b0d4e2e02981aea713020492253878a62160a9c2c7150cd2190a9c1c54508c9469e22a91a6a70301740ac800301194dfe1b3936ca6fb00cc0178e94a6f7113c246815726be2142562c18d0ad22b129bcc67d0ade12329bbd34500c24dd64569373811a4dc644687b487171a4403a849a87130e241f0838aa6df010c983529984024a629b6c20326cd4dae16486fca6d3080c11a92c301194d9e33c8069046d4d9622b8494a6c7080c07d818106be08dc0ac93618fea4d7e45887d286af01ec24c435386ae0f6c1a9535d8bca4d6e2ff8610a6b3059c3018582a6af04cc2f6855ca6ab14849a75353834606647884dfb9ba637ec1958de69ebf3d7c788818f1e0d3d7e0cd81831ebd4d4607f8142a69f179430846df8042030c8d746db8dbe18a436d534d8bbe02f490d86cf054e4d2e4708805917220129a4c1d701fe46ba404c84110114d1e07082fea68b19dc34e5343a0da1d5c83453418eae41b299fc7570ab94cf614182d6a67719b4114533987020dfc13b5337853e2d7299ac54f0b994cce2ea931ea6631ba43d1532f8dda47ca996c0a3019d4cae1ec93298c0207a2993c5e725b14c9605e8ebaa64710a4215824aa64317a496c531f8d8e462a98ec4010bb61b1c374918aa637109c1c153198c4e18a437c53178cca140436f53158fe2037411a531390b22374431519ba3360b5a97ec833115d200e97e8802a6231994905530f8cee19e48444213840200e414f8212a61b10948bc81e7261703fc0a4530981460392983c0a301a54c1637490d4a60707a407f80a300554c062e283eca5ff0bf4203842525b94bf646e88eaa39b47342e652e182564b8297dc20925f31a4c12552f78f1e185a97ac6ed1f814bce3758fc0a5e3039414780a305894bbe1fe8fc0a5d7115497552ed884a1102975c5e50bce120230cc1f9124d185e30c85b90c2d4ba6479883187ae210441852e78c0615fa972c36d25c723b440fc8d3103d4b862f681d8a5bf115433692790256120296ec3c108813d6e7ad92db83fe07ec0fa8a68a5b3180430852d78146034296ac5330e3d230e46b88c2866f0cdc0a152d384160a3c01552d186c208da967c2c90df54b3600e8642a597113c036848ca5931fac462c8b111894b1e18383eca58b08243478642a587468c3d747e78fce4b0646b87b0a57f468c45352bd909a23543d752bb851a0baa66fcd710646337a95cc8df10d7234c43552b7809211fa95ac71d07d94ace32187770e361732958c05308fd4abe201918aa55b105c21852ab87ee1df2954c44d08c54a9e46a884ca54b080410952a380e20272950c27704fe08f404e529f81da3a7a94ec3fd0ef94a6e3bb87170b994a66191864d007a0852945c64b095a1a7293ec3990fe22354411525981fe0512924c1e708561bf206bc1670c0607aa06ac0d50022035a8d4c4292351491e2f584690a09490e20b928aa43710043678780a3d707fc7e1c609086a13b644a88971079139e27385ab09d93f062ef86c523153efe2dc81e89eb73d6c53981f3157d3d6e0f681f9164d11260dd8547039505363749142828f051c009814c888f11241ec84469dbb014c23d4ed98a7200a400d85830b021a4424c4ed7814e13cc069408780fe021a769c6090f163b368c0888e8fdf0be48f547978016000492c408788ae15f4348849c810b197c23c400980ba017c030805b010e021407692430fde3b647b08fd11f7e0b7c3cb867100111e6632682128013096480280090002093412a8fa90f323f8a3cbc05904b240141048009000209541258fe3049a0e047d4900d0c9a19d43cb47ef81da017402f805b00b2115c3f78ecd1eb63d7416f8695093a48ac301842903cd1fbe22b80ed00be016c02c87ef1dba3f4c7e08ed30d2a3b5c9154edd8fde03b4042808700be016c02c8edd1da649f47e3868d2492494425a8fbc9da73f0c76982e51f8d3f0e17082df1dc13b7676a8fb91fb23b6e17492468fdf490c0768085010e017c02d8059001200043f78fd31db63f0416f8259245640441bd824d0ce63f947d587998c9a1e5e34e88a911561e5c3cc87e7104e084c1cd8299085a0bfa3f7c0ed00be016c02c921b0fde3f0c76e92469f87497c7e14edd85be096476e47efa436115c92180ed010a021c02f80590fde49f49248fbd096a) (ReplayFast.packedGroup 6 0x1a7497e800f20aa19149fd9068a8134a5c8208e0904aa40e402f8e09273a41ac79284950cea4a5ca0387b7106650229cecac5252e38241bf94151e4a4e7493f5415a52e410470484950eb6095483490390c9219e4987c05f0d3a418ca034ac59c1212547b5805d282a40e4562906b0ad60d9ca064ac59ed638240c6929700ba505481c9417011a4df40168005092a19e49a188a911ae211498784951ed62b143489415207219e4704805d031a4dd482a8455093950668eb842e958b4a5c70484950d32416c26783c51589505e24a86790f6e1ed4419888d115e1fdc34e937f0c9241ac3ad9068a82b4a5ca09c25520814fd622793f4a6eb00d49ba928a800f34a429e8007064e154c8345317a5361734083853a85730ae498b5297892a1a6494b827aa81715aca0553b7a6fa41047048fab01d63b9c9d1c2df26114a5e94b93a1810248b299ac1030b9915562aa9334a68712549a1869ca52f382482781a3092a1a6482d84cf00c24edc7b5929720d64e8481c93a3272702347d5939301d601dc773529780c2125433b81a3275e159c429884d1436223446a88ad0f5e21dc34e928b011a168c3229055005a4a5a9d0d05b274241029dbce0920b6068c2b493b6a8170d8c0c592951066502a94ac6752529504610182d1046911962268464a81f080c11b461f840619e430f53b7892a19dc2278e0900c2123442688d50f5e0234001937aa747080c24a86770f6e1ed4419888d115e1fdc11a82c9273e419437690670d164f1a9d0d3a125f301f4104838125f14e8616f82e1276d4c3e8208e09092a00649d093a3261d503633c8203046e1fe44199295915e234494a540b8f6e1f549c05409915e1a743249402a5134a2c34e90550c9241a41a29288a80f00c4a02c1990119500e834876520d94fd62b4848ca68719249a153f1814e173297ec64926891abe35785cca3871ab436a5063a5fa1eda2b1d2c1011912569f88563093e418c343845723861254831876720d21d84835870d27ea19fc10180690ad60d9c3a388cd11621fd411b415981f6060c0ac53d58af24f52a00c49f24a1470e8e18f6aa7ff115c03f857d09354fd683193f10d0e115c2b1849f27ea40e29b1c06926c54ff62f5855ca7f31a1c9fbc45727ed12569f890630d0e158c24f8457092a4fde03a8498892b4fdc81c904f27e2115c2b1849f20c6382402f93f9001e01fc7b5835f092a41ac33f856b095e4f3c9b1905520d23c9432f93fb8aae11fa24ad3f9003a003c704906327e21a1c22b8563093e34a425790550cbe11fc23e85eb092a15cc2bc874b0b9a13643214495a7e2115c8318563093e12529e7c05f0cfe4f3a9fcd3f10ac6127c92e9062a7ef418c9f8868708ae158c24f93f5810212629f9c197064e4e6a9f8d05b0ac6418c2548e0904e241029e0c6550a921cb29cdc36124fa4b42414c8e910520f5a2b1c563278201d4704807b273512563438494a7bf1a9432153c1a0c6158c9e093dea7df06642a385a2a7bf416c2278059209e4fbc03880731ed640e41af8681031e4f7a9f7d04f20b6016470493ef20724fac9ce8f6aa7d715a49f553ef9c1201e49cd53eb889e4faa9f6c42503c54fae34093b327d30d7c9da53e7808a027230dc6a70139158e30d8e0920c6158c9f2c4570d0e12fc24c53cfa5a21c3495bc747256e1fe29d8c7530711158e30d8e0920c64f049d8455f8abe16ec2b153b1a762416a98ac06d26294ec6827825f20724ec4340806d0ace0d849d78853111a233c3a3870d279d4f7e2b4848d10a222c43e9815aa7bb1d4c2c253d99e4a06547d553d783123eaa9e1c45508fd4ef60d08faaa7674e9424653798bda075a931c40903a91886210838307b6110230ec8d50fa1186e83192630c3a115c343861b2766413c3b390690caa4ef230dd3c1209e18749ef868708ae498c310861b20824f6412c9039011a1ed444687f725a208dc83593c50eb2126c83484b70caa415274ac6210c36187e1af82368c3b4e549e0905b0c3a4df474a461da09e416c03092630c3a3dac7d593931d291876322861f0c3615a430e848d20d621343ac88d520d221dc32786550b46419482a853d08aa013c28084809d2b3a5482052b188aa013c9eb461d8c3e187430d856f26f20d8c42992b10e8d4eb616d83ec9d2b498c30d8e9527594c569d793a525a13a56030808d0f5e235498a8ee727ba028c74a5263a4c64f0a9ecc05f275b096481c52d184064b42931d0410d4a1a9c35082592072080c02f93ad20b6115c9d9849b278a4f7c04687b10f6e1ed446b8833111a211443f87f7046e19fc835875924c641a29e2c36106be4f1483553ada0824e6c74a825920721a0402f80a327ba4eb483593d91f563dac9c9819d01194f8e422854511ae21e42d353e181f6056274ace9501da3eaa9efc68708ae00d49de53dd84061ed444687f7046a4f6e16480e4a7b3113c1b39379276a4e969d28852a7af140423e53d58ae6173227ac4f50b994f4e03093aea7a3159424e52b79066234244ec8d7113a1892958c88d119d1e763ce884891832304464c8d51191498e3439263096e41542268035256d498e22b849b2562498a9e7d0690ec641b2958c53d25614f36101805f25a319fc96853cb8d5a1b629e4c44d006a11929e3c6ad0df549fe0d4927ea78b15f47b553c3a09e4f063b4906ca563))) (q (ReplayFast.packedGroup 6 0x92a003c15b058e092c0388495207219e436f87b520720b1c22b824b02b601c424b93c5092a12740ad824b034e3c94163845700e2125c0b084990c4e18dc2bd80490b0e11f401584db000d1ed681c82c708ae092c0ad8071092e4f1424a84990c4e1594043906b25a250343fc87f1095a20cc46a905510fe208c2c3839b0a7a10b42d0906d0f2b18143c846df813a012402290551e4a168e2568e08893b415425686de858f092c0ad82c72072096c82787b5034e03fc02286950b46125425c90550c96127c22b8071010e127483585650cea1a743ca88ab073222c4189887b24e605223dac24b058e40e434a84950972415424f845702b601c479285452706211446b887927250b1e24a86790b46092c25c90550c96127c0ad86df010e41ac163804501fe1ed43e985650f2e14f42a1814920d20c4c1a2904f0f2a0e623e9c15b01fe092c02285a3092a12e482a864b093e01c40bc869d24b622ac29e88b10292209c18983a10732413a3dac4950e7f192c11b42c7892a19e412584b920aa127c16342378cf2080c3e882368b47125412584b920aa127c22b815b00e20d642d1903904121a549158099010e1274835857b0cea382479280ff00564c8c07081e886770cec1f646e381fe4e9a2d1c49f049612e482a849502b6021c83586df06c2413c33c83590c9601c43718f25008a03fc93f85650d3a22ac458887b0b4614f42a18ee68dc7056c043906b093e092c25c9055092a192c226845700e215149c18849108a223446b88a310f2168c2b2873f093a4e3c34686e320cd1d1613690408dbf125433c815b0496069c163ce091e49056e12586df02b50b0616083dd058d08e625c925082b73dac9eb92951ed640e403484950cf2080c3da906b0ad6056c3e987d5116220cc3fa88d104723b4c3a252959ed640e41b3906b0f6b4a543da5361a71a48642d34ee7a74e41a2417c5b707ae20bc444415980d2080c0ac936126cd22be2568ee68f6b3dac81c80690572125482787b506be127c9b687f511621f4c0c7815b08ae4e5412547b59ed60ae422b824b092a413c0c787b52072080c33c835f26ce1fe4419887f115e4a2c34e90550c8a12e42c3853d0b464e562b2856b071641aa9c9d3d10b454e0e01f8ee6a50b0084067506580ea13fe346925085730ae49ec824b27063dac24a82b902f6011407f92850c8a1924323864b20d2419482a855708aa051424084ff0a0246ba942d3831ed603fc1258071092a416c25392b1057205ec426c677109a4a149a25383a7ae0ae28dec42723791f863f083d7105f225c417537d862605229bac8330ff13b4e16486f50dfa419a15cced3092a416c33b844f0496129c15c81ad034e413c7b58569091a214c44687f70f6a187c81c42b9a562125482d84a70cee113c9ba82b91ed615a4246885111621f4c0ad93ab20d94dd6958849520b6129c33b844f209e0ae47b585692766187a15cd05b092a129c958824b1da6011433b807101fe410442688d5114e4a2c97e939f20aa41a483284550572155c27f9343a35e4962426c203089e1fc44268237091a0d649a0c56502f14ac63da9038a51317bc8d7437586ea0fb2231c03b017a118a769d05b1da63c94944906b252b1d7c8365289892a129c2b393af109a235443b85a30a8e500a769d05b0f6a3b4c81c4fab885a0e72769cfab092a413c253931520d63c949a0906925fa0c9c2a388ab1162209c43d839d03fe169a704c03f2516483c7734d298bee3b4a562d2d10fa34afc34e47b584961b7e12b904089eb17bc36f424b9c1212542598e09251240e402f8495251240e433c8d2908ae2b1470492b11e4a092c7b585750af61f4482a84f5115a22343da939527251f4624a939526e9092e704824b251240e424a8679208206349ba90550fa21a749cf864920ca41a415c937d252a02323e8ce09158a06342b288a7115a235444687d10f6a02340018156a5633824562824b0aca501c3db883310fe4fbca0152958f6a22343fb937f0eb641aa944d41304953b9e226864b270534a656285651c12125434c905b099e113c33b8061091a214c426888d11aa22b43d792fd280e41a479293452516191482a845500a64fea125cac52082382482792891a52016402f805d00b640e47b58ee704121a5416f8177049534a6827928908ae38240d18495158a4a5495885750afa15ec835867526ea415427a88ad111a1ed49c944f580a61254694869d273e1914324906520d2155c24084ff09e94ac68279289092a1a64958808104f54ac624a904f1c123daca05906b20824ac49a186730cf2419c81c82e10df94ac624a8e091ed6068c45388ad11aa22343f887b50c3e02349db9038a52f082413d5295a09e4a2470481a3092a2b142b290411e4a501c3db87b51066223443f87f70b4a181494b857d00fe41ac968929520720d64104869504960bec3c8906ca52f2b142b28e09209e068c79294070f5e23543e88f6b01f6055a944ce090346125456285650d32416c267844f0cee0184246937510a6213482a888d11aa22b43d7869d273e0234322906525624df2562d0411c12125494b8ac5273a41ac33a9409035203fca0a807f04aa49fc81c83590406017c11b87f9106622bc9445415a81212549ce906b0cea2b1494b8e090d32416c2678061275e159c4298a1b111a0ebc456927f2516) (q (ReplayFast.packedGroup 6 0x127c138825704c6452484a90710c9a21320aac07102a9187e932821482ab003404e849f097212fc12b9149274a4252031d029029e003489f80632292131c81c852680c7018c8978569029e161489f800d1e020624253867700d622fc42788510006489c92b81550986445c32592a909be49ea0aac1e3085603745dd4063a27e00347808063008a12f4138825704da098c8a4909521ea41c430f835f02aa19343f98003046e49942568215222e0c947b59152908f01d49f242e388520fb2006c2712292211c88b84ad24da211c88b826320e209c48a482e31d8600e4326826d21ea0034022913f1ea24a643f6926725524ece26f8522a4db211c88b849f01320032423c26320e209c48a4864d108e09b487a8257212a01bc936849f013612e489793b500da08dc453835f272a3e5c010884ca4db0124131907104e245241718ec30072193413690f504ae4254037809d24da3d447b581a722a63e5c1928069042a469430f526d84da43d4138914900de095c84a8049013a05ec1319071108e36cc19192990fd6499493088a907324ed41af84a71f2e44fc89785230a4e494c27b84ef0bfe49b2939c7cf0fd5003600682712291211e33c811b84ae4252006c00d05c63b0c01d927302f603e49d98f511082151442387cf0236070c81453b3a4e606b487a8257279e4252939c06f013a09c412b9149212a003433c8021276a229c9ca93b3225d003689f82e31d86095c136826320e200e4326909521ea01bc9e884bd013644bc0369273001a21347cb53d18c9a19e404e93cf1ea2231c94c53cf834e3e5c034835f0e7d0b8e171913ea78b04c420693bd8bde0762939c64b24e50b8e051806f04ae425433c82e3093e4ecc261912f222e4e5445392b085c701bc0519155008619e404e85270a46039430584fb05c6445c0f381a70b463d429dbc2e501c94ed613190710c9a1a729d9c4bd227d4eae86893a785ca4c229d2c099222e3c0486880650c9619e413690f50e7e168c34e835f1ea222a47cb81a7244e499407f826320e24df60208465042a14f49be539d8cf208d218dc7b10f5e49948d18215254a08d4a0783f906360a0c20d92458fe220741b6450d80be501a283c5070b7a14320a9d1a3272a1f540109244801b1a040368203089e468c95393950faa123404f815300194d3601f934ca72b1a0403691a327b608d29c9c2e9271f1a3c920406b80d64fd29c2c3a908810f5e40283d6a7071fe4448471f861e1c7a9bdc56b0e8d4dde2ab8480a6db18c436a5369884a11129b3c7370ab14d362a28460a677495c4285165a75e159c8b246338c661d521bbc37702f14c8e034861ea62f4f8c42052df8d1a48c296ac5e50ab54ac6325869ca52b0d6411b5273914e4d12934d22711524a2a922c35902f148ae324869ca403195423251e58ad6412a8e7c0492383197c23e51ad881207628b2c85124ae1692836c309021541ae186810aa0d317bc0eb50678bd6416e2ad85c70a0941562e18610a09f0ec41c4504188fa11ec334855ca07318040f24f6b8aae469a792c07524a53b9e03a88cc9dbb136c0564ed39a4e173274ad3a50fa93826332847c958b109c1c248e991d6461c8df48dd88524ca246bc78f088d23562f481d691a717042ae48d18d2a126a466c68709350b1e03682c68893175c22448cba3964c5a45fc06b26f5055633c8154917b017c9b448b989564dda458c3ff22c9118e2268462914b19e456248a380be4e6a450c06d27d5227e200934c912f015496f48958802470215cc4550571223625392fc91170d849e7488980be4fca443c0691d29221622a93848f3301b49f4433782020cda100c2010f3105062f58140839706ec0e548838bde4792108c201042108561008214839b06ec0e641cf8376073a0e4c1bb03911186226846088cf11342334231840608c2246c44f091908d610182348467080c11948818856473a43fc2f724012106256938281fb210407e47e390821f8a3e4c8410f911fee44b87fa90cf225c44a485d912e219a419c89710b91e4e41987928f3f20cc3cf47b790661eda3cdc88d0f3521f6446887c90a7223442947bf911a1efa42dc8b910b51f1645c87c49093234c424481791a6205a3fcc8dd0ff11fc646e87f090b3237442c47fd91d21ff240dc8e9103521ee45888cc8f97232c3e547b991ae1ee2006c8d500191c4e45f8712909322f43894625914a1892422c8a30c4920b645086249057227c31245b7911616da413c8850b6d1ffe44385b68ffb22042db47fb911216da3fcc8830b6d0f5e41683d68fe320ac1eb428b8ffa0a2a3e5c7fb05151e4e3ff828a81fb1f2c07e400d8f2600323cdc79b00191e7e3cf800c8fdf18e436b47d580da4ed21c5c45707151f4e25493d286af115c1ab47b584124c8a3a2c20726751c7e3bb92d48427194c10946df88aa3b7235ac4230fdd021622a80848af71ddc38f429784160a5a26ec45909b908a6103822888f7115423d448188aa120229dc7790d69126e22b849a86230834188449d88b614ea24cc403235911f622a847c88f3115423c44978d224ffa24ac081245511fe22a9268858f115425393b5046e1fe4322883308fe21fc29e85a6857313ec23e4007800e416c15c806d2561092e298857e82b705740154007800e4ef424a4007858e092c0ad8071248a001c24ad04f0e8a) (ReplayFast.packedGroup 6 0x1847cb90951db644ba42ac2e9246a1252127c24f225e055c3468f0100f650040068e6326ea3b0c017885526e240a242ad14910aa445c325824f225e055c3468f0100f650049fa9071115a1a7433c927290ab093c42a912ea6eb055c780807b275544fe080831090ab055c780944f096a44fa127d3f520e245240068e630906505c0168035006200bc88b8f511d8619b4127943727864fcc27d84ce849f452433b800d1cc612aca0b802f1d86093c1648f01014622b4072807728963e5a127cf01001a398ca0b802f1d86028c01a911708aa00c47a8802d229212ac33b93f520e2081c0ab942b091a214442a935f26ea1edc9ce909500f2093c9c9802b21ea0d6407f8f9703164e02a15cf01001a398ca0b802f1d86055c9d58f0100ee15a47cb539380f24e4aa0bd3f520e2505c939d2732129505e8a4800d1cc612ac9fa9071282e1ebca1591a30f325152a15d3f520e23e5ca1a942b28ab43d413090d0a8573c0403b800d1cc6055c1c7827d274e50aaa1ad3f524e641c2a0bc00d1cc60234a1a90d0a817040c0a153f5a2923c0406c81570dc200347318db10066505c89780610956502c03c909528aa4fd404654558c9a00cc3d887af24ca468c1008215273a0fe41419454a7eb3c0403b93f51f2d502ea2c940b1d85516678093ab02ad505e1078f0102ae0034346807b2462502c76193a704fe09e49c9945906f2180c0f350299e0201ec0ab868d2462003473190291f2e505c02f909528b305dc9c95417801a505c7315029801a398c02e9028a8af0024046540b801a502c73154558cf2017c9ce940f0606106ca28545387f20c0c20d828328a31fc440682d6a89f01ec27f52c1806a068c2b1c563271922be0189407258222ba8a7c17f229d48062a49200a89b1e9c3ff514fa29e0232a25c85300d551269b888ad288f19e434e5445a6d608d2a21c679251551064148801054d50fe9678234a74b00c425793a4a87b20a446c877ca84b20a4a12543b89624ac2a12c835086948b6336922ca6fb19649be541b8c0607a238cc7190621505602584550aae00ac24080c30295500e3d89265284e50923a4c04b0e914fee027847aa7e719b402a8480a7df0a5c1f64f01a7f63c029d6c03501194ea6081849ca72312ac9a25273849a43420abc00d1cc6055ca15522d80aa4f0a8a7c7af254e01aa814d3f3011936ce27785cc82af50548a4800d1cc612cc0ab4897a4e608520abd0d1001a398c0ab805b1e02017c84a80592745055ea0d94152292055c838864d27de453c339800d1cc6023430ed3712751055e0068e631b663d440ab8f0100b6501c0ab8f01287643420abcdb31ea2013410393ef112e44bc22b94152292003473180a300f600ac07c9403245a02343d791a30c3a40a42b2817102ae3e5a916c00d1cc6017402f8f97212a05c49164db3912e44bc9fd8db31e0140a603d80e524620b2434a90289b67013422b820700f6028c01581011b66039421590d127224eb29fdc00d27f6398aa1dc00d1cc6016ca0a9149229e1ebc8d1824d212a50e6168939ca7df225c897800d1cc600d488b803320e219b489f9155896a0ae244bc897005a013c026804b222e41c47a8800d1cc601848aa937128094556a0a914922aa434432587f70fda4fac10090f5053210fc17f8255059240a69ce9094912f453c9f7914f282a4524339800d1cc6028c814913f287250ec0198035006241c488b8f5109f64b5c44b807700d63e5aa1dd0292872028c0068e6300c2453ca0a91490ce6067c035808d1f2e1ebc03b80e5272a425416f90d0a87344fc0068e6300c2215442987b7115a50e40cf808ca87350548a4800d1cc600cc01a803120e2445c7a8866d09f61204a1bc557111a454aa1ac261282643d2a0ad41521a150ce32f84c105713dae0298f6a8573013c15c543190b61ffaa17c00d1cc600cc1349070a4e302049385427864a509aa16c07f24b950560068e63282a50aea058ec2a853196495454098d0e5022a13c6570429505ea0b808ca84b45543b191528a77136429d5423860e0e1aa10c215250f4a1c1cc541f8ece157a939d273023d507633d8234a83700347319417833e40a2a0ac26f21ea504c8a78259212a19ec0068e6300be0994838826f21ea505c11a93e905920b447cb94151e01505e0068e6300661fdc9b8808d093e49b4a0b912ea4db0034731926d094a013c88b5417801a398c343835727f63c02a0ac0772611504e0068e63033a40a2a06c6570ece454aa05c0ed2051502625d8356a80700340cc8e62a7ff00342548e62a7f703ac814526d801a398c24f84a524d94fd60068e6327e7061481453ef8a263c029f5c03f064608529f4c06906be503a9f2c04109464f3c10a53e38c3e22a29edc5b90b054f663139250a7af102c8f053d382c2042a9e8c42322f14f3e93288a926894ed60208659274a0c8c42587a10429003600690d0a74b1514232527b86464a64943839ca4db44fc88b865f057149ae02382c08f9b0f8c161411ba5d21e1a006c00d0235018e3e68850801b00340318f5104e209b4131914921ea41c433c929924d64ed245fc67902ab4a6432688c6801b127c0068f0100ca018c7a882712292129c33c912f00ea09b413190f520e24a643f291a3046a0b4427f914e80c701140068f0100c63e5c03881a701fe05548978067013a)))) (q (q (ReplayFast.packedGroup 6 0x5e2ab5c68d0ded55a61958214aacf003c928556586be08daab1c4f90da950fe340806d234650faab0c0410cb24a92966c01f259954f6260953ca6e74fac0cb93730fd9557e36a80cb0dad4fae32c93eaaabb192c954555b896a4f02aacd22f0f014f0627c847e8f3b1e749e055438aae550a44bc6570656225aaabd1a5254955562f184030f014f1e34693c6aaa706342b48854aa73199402484c32a715546316863b0db1553e3a98386aa9b12e4a27554b832e0c8c54f554989da457aa8ec0512a394ac69b888ad2561551e0299350aa8b018424655438696052aaa0c6ad258954fe22a8457099954f63329538aa7719d434e553989f211f2a9bc0612a6b068c0465533864a0d844cf55318c621b72a97c7a10c4954b62b38854a7c34f84109552b89c212c495453e18fda4dc4a2b417f80ba05fc9f05529897212dc13c40638ace018c9d755278cca198c2ac55258c061d4c0bb8582907310541b48433103e20e2359c7790d661732a91c5ed0156028c2e683df03b554862eb93f4aa3f05c40ba802aaa3b0d2c179551b88aa1164281551985060374a8555178852180c0bb81e6aa2b17cc2fb8c4aaa27175c0fa94fcaa2310a40b281e2aa1f180c0b381e490e71e9c439550d8c06059c0f3550b883e1bd48cd5509885205cc0f155078bea54162eb81f529fa540e9128608aa031f2444c54ff81920772154c5c70b86160a152c2a907960a92a7ec3ff01720732a7dc1f5128553e62938506848309041c454f78c721ce2179c66b04510bbe17983e305dd53d60999378a9a71034a6954f384760e22a78d48b0f0153be099855aa9db05ac0db54eb8bd246e2a74d16f0f11539e05784e8a32b1bd48ca878ca9cb0a0c44f54e38e560cc2a70c30107d948262119208a9bf179c29154dd8f1e445aa6dc3c30f1e110aa6cc2fb0881535e3c78612a9ab10141da8442a2fb1ba48be54d382620752a68c6c511cd1f5e16b87d70a355176086945ca99f177c3c0544185065102a66c10329971c6c24e54c9880a110aa63c82910020a8aa62c3b70885530e8fe81cea983179488b54bf870a52f639d91eca97708ec17654b9a37e23648c094b7883a51aaa5ac80b05ad52ce20e8788a9630a0c15354af8d9e177c3c154ad8d8e529290dc5df243552ae3af8584a9530f3c19854a789aa13a2a52c41929471ba42fe88e6a943526c46c549f8862527641a949ba30251aaa4cc247263521163cd8844a92f1c8424c549588321e22a35c5fd28d54e16210938491af0f0c46b549381ba3c12a48c3fd0e561dfaa15c8e70e0e16bca1588b4a91f11742ac548d8cca4f0aa45c7fb11c552268ea877e90db1eac4365487860651e2a42c8db0f012086410836ca9071ba447354818f0251fe41984e2a8fb0db4971d2e30f1151ee26a84e2a8f31cac903547782721572a39c5e928e551d636284e2a8e748f40ec804b0182048c01554718606481e1fe92070efd51be2f481d8a8db14d4085546b8dd21e2aa34c3bf011e06daa33c4070786110aa32c13106a1518e10b834ea8c322dc384518f880e0be48c7545f8a621602a2ec72106a1516e26a851aa8b304341a9545582720d42a25c079005550de37588e69e0318ac78054358786111aa17c5230c2d45f68be878a91cf239c3c5542b90b213a2319c68b0c65505e21083ab0881504e30091a8a43f1d0c181921ea81b10841d58442a8171a449b254058bfa500e26a93aaa8031bd43c553ffa3021e229fac1110395481e9038330a7571e2c432851aa7270f9c15f53818a6215629bac0af039d4af6432851ca4e704fc0ec526d8ff623c290fd2e90f19463e2118444a2ef108c17851538bd246b28a7c7430f1144be3c78812a22f17fc30950d1a1a2139287ac119039d204e2f286128faf204c43441a58fae0692868c85b0fbd425634893f6906720cc471507191c2216c27447d78fb61f5a7cbc0531c113d46028940a9e0318e436a4ee788420e7c8bb4edb84760baa761c5e903b5398e03f92529b6310841d4844290ab017c2548681011a4af42464799897e3b9a341d427064a4a1a18dc041284e487c9c6424f8b76154446541578096052c0e985cc801b055c780824f1db6513c897800d0d02425412c90d0801b00347cb90d102ae3c0476d944f225e093c12c826f0636425487a87af23461e62006c00d20e2463c0ab8f011db6513c8978683049e03643708db100ee21543d887af24ca468c952821507f2434412c826f274e425487a8ec30faa08d418a829b06ba5142006c00d1ea241c476d86590cae445c7b5915290ab434418dd26d231e093c137885521e90036838918f02ae3c0476d944f225e1a0c127800d1cc636c4936927321ea097484a8681229e4dd418d9404a6eb49cc87a9071281a093a8a7c1571e023b6ca27912f049e49cc87a825d212a1a04936918f0d0600348a78e62a4e749b4838918f0d06093c0068e63032e500c046526d82ae3c0476d944f27fe44ba838c24f20e20994868523583c215528c7c1571e023b6ca27912f049e0034731802d006600d4018802f285e41c488b8f511d8643d4103825308aa028c936909511423e5c8a4c077231d40a634082349db71a9c12748558d060034731941301191a0e0ab824f0d063c040068e6300b2017402f80611f2e425442a912e849f3c040ab800d1cc6093c02c805d00be) (q (ReplayFast.packedGroup 6 0x59e610e83528393043409c81cb0392177405c8b8eacef02bc16256758176458ab39c3e3058959c609a834cacdf0fd4abc4fbf877a3efaa00c5fd2801598e68e91e2acaf013c2ad55e180de01dc0d8544b8e761dba7dfd44b2cc657840988fbf012a06e2a25d44b060e578411d9580a8970fdc8b9966307ee512c8db8415086a20dc3ed9656a897598c5cb51b7ab622c6a7dfc40d08564f14a6991b7260e3efa090c16b0922161208ec3e107ce512a001c12100060472b36c5bb0b8e142ab35c1390612593ab34c2a1041e0d4ab33c20d2c25598eb2e9662accb102c21594d3236e030406385b90b7e2204b22802aacc7102caf083132b461e44b3181312c1614a417b90c8acc71e441fb8b452cc630bc20a8435106e0bdc9eb56639a3a46f2b30c0af0f02596e8fe9490a7af461c3ed85e329221e0405786b727ad57863c8965b2bc1597e8c387db22f6126408687212c29596eb2d965d87ee45cab2dc40b07ee2f4c9218837230e533c63391b30262582a8d9cbd3248620dc8c387db08160fdc5a285e328ba52443c083e7015e1adc8d942918ef20a42112c40b044a1cd41a75659ab0e0b4ab2bcb972b6a2d123d4c7a901e9056e0b1815aacab2d4cad88b00aca71b1c14182a2ac170334b05565196a656d4580563dac7a2db2b27c15d28d9593624285169df7121477d53578a624d5a949c0af2525592e2f18780859b0f54166836aac93461c3c056478d321c22b22c3092375590e2f184032c82072ab11c0e32c45575e111813506a520ce90d88332bad53fe09d94fea39303748e45641a3fa1262b1fc8050fbd58f6ada8b1aac772c04abc8bc4ac73031c015563783d2028caf65635825204ec015560d81765832b19d1d70869575e2ef86cf2bad58c6a8f81e6ac5f136caf6562da2da589ab15c07d03d558a6057949085230a441f6562787ee57641ca8c20ac4b0f9c1ee834eac4703840155621899e13e4266561f81c608f417a561d83ce47340bc457b861615ea3cec79d007d586e183823b070958665b68395150d585e3638b88ac2b085c1a95613861200aab08d4611075583e20591bb23c60c2c32155bb8bd611a4add8558ac1b216ca53560b8bde0772b04c72106a9581e09c95b2a4e717bc20692731106076444084f52c0b04a401547a98f5220f2b01c04f09a157fe0ec95ff03b557e620b95f8ac0301ec26655ff8096034aafec1db03b2012c98355fba3ae10daafcc415175557de05191d0abeb0c2c1f655f3ab560d52af8c3ed23c60a44321433588160cd2af7c28f01c957b60f381e900ee0392af5c06f25e157a60108178a34b469410a55e78d8a40aaaf2c6c52025578e29290c8abc30bfc7ef55df8a4a406a19ac2bf066a0fb2aeec6c71fad576e1fb94ceabb3533c567558f8bda563aaebc0bd294d575635384ccaba71c843b855a58d9e5692ae8c2910a75573e20a91d8ab9b20fc21955cb89320434390855eab93103c06682c2ab8f0bdc7ef55a3ab463012ae2d5b11689227e1fb921b113e23941e895c3907e10d2ae0c38f086d56fe2069272ab7b1b148c494ceab77171c28155b9881604fc06681dca99f1b14a6755b78272157aadac5e329f911ae235866eab6711a42af55a38f220eecad155b1a37e178c8fe94fc94b70fdc52f8a5b0e6e1cd4398875118da238c4729167107e490c21a8bd30826105461783072b5e1de435891bd07da2e5c2069589168956be321874d04920e12ad6c6c7205556ae1f382c4ab530ce416255a3ab46569e3538774ab4731341fb87370ea231b4472883f248610d45e98415185e568c0bb816518de163c56e55a3860e4c6a3a8c7210e6e568c3bf474d8e9a1d4432155a5817a0a9aad1c5db18d9568620681d8ab3f107ca1b424f8b8e093aa0ac66928290dc62518370aa6b017ca9a5537895254da9f0c03927c122be25688aea7cb19649f25317895a4c5a39fc4ad0e7d13d600884f4aafb107ca005575810255d2ab4c6492a75548632b9568a8cb07c4a9054638bfa5462a2bc40d28c94fd61fd93f4a87300bca2b450d8816518a1bbc4b30a190a2e02f9438837b04141bb40fd837a03f2102c20505151e4e10287928f9708143e5514f883a453aa48c4032af94e8e03c93a2a8530104a14502980da40a29ddc5db2921480625793ba807f00fc90054af880252ba939c5ed24e556762129328ab37475494e5599881210e29bbc66926ed473e26291ce91a30204468474580aa1d12acbc4252a1956560ee8f6b29f1564e2e98608ab23180430954838bee520aac7c1d903b6028c91c545d8806178c3ed91870396517424c558d8bb6044c20181caa63708ec98d514f8bf6453aac5c8a92a7556262ee94fcaaf31784abc5473881e51caa25c3092895561e8c0878b0f0e16c41b288289d9b3b343c44edb884e3b6aac2c419286d560e26a85d90b6d51de2dc85c10e6e51daac0c16508520e0aabfc3e707b6085c15f544b85da0bc4051944aa727102c1dd82172726518aabec5e3039955ee58f80bb186152360298555291955e605d81ccaaef1bd45dd4371806a192c45c86770c964d1401a88a9114e489c95384650b1e55121b7c371079e0dbaabac6952462180cab9c7b503cd1ffe1e687feaae300cc32688b8a73b017c9ce537da44e49949be537780a64dda9fcc4c527f155be020865908c955b603880ff034e) (ReplayFast.packedGroup 6 0x1cecb515669823a59520e4c11d039258fe5db91c916f1072620281bb047a0474b2a963f023a595421284050882565c11e8b971726100cb4688eb0fb607241a98263037158fe1ff82832c7e0c0418396db105202e41ff811d0fb220040e49668ac7f02e41ff811d069e0d44107963f03915ba646d8434adcf0bfcb72c7911fbd5b8e46d8498ad3f2bbcb28c0dd0dda1e8a8f8c42503d108f6390811d2ca22bbc5a2823d08021b1c8f8877caca359448e48721023a2e5c20f969eadc316a43c556df880252bc9a595a4adbb180c0bb81eaad3f1264b4f88d8aca31c8408e9650adb7106c20f8c2eadb3459c47856d791b24604b4656d58fbe201444a5641ac8256d2b1fd63f05415b4e21291e6ada346dc5b6565196025904b2856cf968a02e45cb56cd83761f82b65c5c90b7e156ab64c73b0ee15b1e3e296c581ba03cab61c28d05ee0afaa15c41f0dd650aa8b0d16101ed5af62ee96bca75717f49d556bf8bba0fd4b5ec11303955aae037807305d5568e2928fd282d305a4a4c55958c6a18ec37b555f884a110a9ebc68f0df105d6301817503d508f63758b00823b08f4215811c8ef7176c3bd4f7b8b860304056457b880655e208ec11d0af65aac6264715880645ea2bdc42504790cd629b874b0e6215ea11ec23d074a08f4b61955f0e2a0a347bd868f066a1bda7bdd6bd023a3134b5e811d0e2a5b0c14682f1181e10749eb423dad7a04745028a090e2a56bcb618715051a5af408e8c4d181e10749eb82f12abe1a3c5028a09051a102c10b8f7b047a0afc59386ad2b2a0894ad153d7ad865af438a811d0dd24f5aaafc715051a5b0c90196bf023a5af419a8a09140a480c14682eb0dc2313437b93d70d16557c20e9623181e0c240b7838cad7f0474b5e8a09140a1c54b619203051a0bac3708c4d23fe4f5c20e8c0f060e0e1434596bea7af17f406c8a051412102ca3593ab11d613549eb8c3f164e582c09d81292c455b0e17b8714ad831ba481843358ef21ab419a56bfa37a1ddc3bc8642ab47568c962555f8c62189c205955ead7b0edcb5e53d788064f5ab5ec6b50e295abe18383828e2b0eec38a559587ce0c24aca56a9815e5abab50c1831bb55a5606e8ee2acc3079c03b81e8ac1f102c09d80c703a957de46c9181229d57be08591b58b82079a8d9d30903c53dee10b840b08063dec286834d0e42043424c91fd22f53dee2f1840307ce55fc8e886b72cc1046e1ad811a8ea30d7c7bd4715823a5aa438a840b023a11045028a090ea11c5610b8715236609fc344924100f2583a8d9c40b08821c545028a0900e646cc8da81e3261257bc8e851b5abee085c20596952cbe180c8da81e8abef085c205804500865a828dad51f25a657da8d9c715081611048d991b5181e2edca868c4d18921d0c37a902ea72701e4a844715881611045028a09042e09dc9c98c0f060e0e1428686850e2a19741488642ac4b010c04e5393842e09dc3538fcd1f723f4c1b085291fba1d649c9962509fa4742b5dc06f26115ae68b080eead6f1ba47f541a5880606948bd56b58dd65a4636288e71f821c1c2f883cb116607a44059690ad670ce41f6411b88360d84165811aad5b107c37a96acad635a748c99400ad5f459ca4856ad8f0e23bc407969cad530bf4b54811d2d572edcb44c6eb0f225a22b54c11d05fa3132b49c6a704f5597e0388178ac73100cb2f562d903e0dbaaafc223057e557c15e5627802605e2b07c07d03c556e617e9178ab471ddcb075595a3a20304b1c53cf85fa10948bc538f893e1a723a8c3070a1a102c11287310ea14a8613f8277236b01cc97d51b380e64e3a52dc04506a51d4614886430e9a090c1c2411d885a59741dd8fbf0626568c3a8828d2366102c10b82f7057e474406680c72542196c36a863b0c7a1ab408e8a5b0a191d461dd83f70ea2106421a8837230e20d48c091b30816085c8da83070a1a0d34390813f0efe16a42ed878b0dd62f2a8dacfbf23660fdc3a88419086a20dc8c38791042e56e441a9181279e0e54a678bab2c4e55f406685a923694f3e10b83f7083210d441d87c5106e461c41a918103820a641899051279e56540459401177956568528e2f04e243cc32682110fd21eeca6780f701ea00e405080bea79f414424f86a72b2a09ec87984950c9a43a49e78210ab2b127c852827104ae43cc840864d0cf2231c1084751a366102c18995a3042e1d4418383a10a1a0d3409f83f72b2a239441f924317a55656390877f0efa173c2ef85db0d6e317c06695948ea33efc1fb91b32bf21d4421a8837230e533cb1647518ea20eec7e64751877657e41fb842f106e461c7df83132d261e443a88e2f2bb309c43ba55b9abb203342f795b915aa176c8dac7810efe1adc3909625236946ee21591baad4f031c15e569d8dea5a72b52c7532d4705dc1c356a1a3a20f9c1a6569fa3025002b4ec0dd05b156be1838225237a1ddcad751b3acba46cab4dc3f522e558260869608ad334b2439651b3a366571e3c895c6a3670eec8d95697906e490ab4ac30901fe0d32b49cadd2b46022c62d569181b20b5ab47c3f70efd53f6abc94fd17115a362fd957cad171bacb44c6fd20610b361668786ad0f0f84b1b55af860e46f421387792b5d5a1629290f0ad07059c0d956818e6e04e41a9567f8a4a1b24809567d817239fab3dc21d0699))) (q (ReplayFast.packedGroup 6 0x47a2a7ec15125c952fe1868386a937105420c8c2e8f8f1f1c21b547989521a0445e5285893e149a90fcc4d072e2b728e4d17317cd46de343864287af0f147e6431787b60e1a150c323062e0f5c150474980964a143a4423d87f208f28bfc417083e31327bcc6eb2afa0b5c2f891de9e235b6c5d5841d17a525fe353827c8fbb1c848c64741875e3fc239ecb6d07222de21b5c4032e9d08b6116836b2ea20ff45939173168914ce29a853306210dae20195c52e5e0b3441b87db2b6a5c5211ec7d90fbe20a44028740845b08b411e83c1023a1cf43ee966916021b1c17d823b0f3e0dac3ab875d0ea629cc13b827d16821d14023858f04522cf4333855f213e4d440c78f788fbb56c411e479f84760bec212917e8e7b0f04b68873d2d991d061ea831505411cf6116823d2b6a1f7c40280b92caa18861418894847b0f0408e8b6115de2e5c11e82fb04760dacba387d92302109422083db297d0dae0b28620847b2e5c08e8b6116a6107ca4d86eb235217c437e957d29fa3faa116c3c1023a46dc8e48aef16da2d844bf898316a606ec1fd830308362e5c1168b930c06565c54397470f3e04443ec87dd047a51e4b9e8f111052205c39d87410e7a2e3c3948289065a226c29887e50b064a940169350845b1bac20d830307f606ecb4685fb0e8623ac4769181243e1f6c8c3881f2ea60a1c144949122f612641b580b3021e08b2b1ec08301e953f68c09752a39346dc8e491b729fa58f4b66d669160158f618196cd2ca953f65d58b1b2c7a0a0c05c96d4a36f0f0408e82fb236e2bbc5b68b61172e1074a35918129f9526ea4d9746aeab08ac1b451b7a36e5c94ae257198d8e528a972c41d0e864b948a756d185f6111a3cfd71907265b4208bc10f022e1e7ab06d60d11c153f646c93bb0fb20ff408e85e32b625d4c8bd949129fa12643c08b8f021a02bc390832b0d6e07243a2903aaea7100c08e87d911b256d48bd8499064e2d8216cc6eb21f10b5616c83d105a95d4608e8b0f2b622d82ba7c7db230e45ec1938498845b1c94394822c8cdf11cc33754e38232538aba3c5e32e8d5d361958498ae970fec2ee8119039551e62f1811928f15d2641b971ca3f7100c2f187db230e47eaba3d3f52b6a2a1aba2c04502855d0e2bd91fd299d47eea4891fb0f015d063428754ae7f1f7440b832cae7b178c5438111240d5b3614184012b6a106cb6651c9823a2c3c5d091c916c15cee03780e4ae6f1ccc321572d80460054068572b88b611542ac5729981e5c8c6265671883251aab13c3f30545526698e962701a50a9e1f982a6a7ff003c0a2531d8032003c0694fbf804a005c0674561843a59c208ec3bb02390b7604580f4839317ac28585c70ac1047608e973703923efc18394992a2e10ac3c896e51a3a08ec98d838502de1cecb8a931d27fe1034b3d91e307da0a4c16e802b20625c9e3748a5ea7ff5714b94972d083217ec9ff531d823a5c5441995b1263a2c9ab8ad715172d58662938fe49f7f5cdc3c88ff11f7e5864b958c2eac330474b0c840122e65c9c6074fbf823a0724215950d1f7e31245bc8c0f189a17ec20e86e90d8e239a98eca09140a4c7461f5739880a5cd2b9bc40503925cd621594d8ae6716e40f49731a6de06e2b97d5b116f15cb620087d9106a56d41668b26ae5731341ca8adcae532d04ad88b92ae4f04745bc97258d8e5c8e20e94a2ae43123c267571f8526030c76e571d882a10bab8dc29d0ef951663909458ae332a1cad88a72ae2f13f436d55c5ab8a2e5ab8ad65d16f15c4e298971188d248caa4cc17329315c3e3c890a4ae1b198c36b570b84160824176570988021b1c44a9707a6961df2b82c6670dad5c0e3a1878ca77f1de49df57018a625bfe2f584690ab15bf631886d6adf705cc0b7802aabeb1ddcafa56f1809601341a941c98776072293bc5eb24ed5b1e00780e4a9ff17bc20694feacf7103409d967aac3358645bc560587e610d298ed5bf081a17bc9e2888309ea58120e4d6f103921e4498e96512d8d5816b0295a0ad8f109408e8b97083e5ad45c49223015e51acb6388eea63b0724adf811d16a62f4c98e8bcaad4b10a4b524a31946228d401556f9a39617bc51a56ef8e6e17b4b7756f588520e1298cc6eb2dea4c6486a56f7883e037437a85fd09aa1f5ab7ac6c70dd6434c90590d4ade71004153934b0f050b8e18382e2ade30474b7381c9081a557ab77c13f231946562fe9194addb02f436782a4adc30a0cb6f56dd808a0512b4fc5e1017650aab34caef0d8e10041418b45083e1bac212966905ae2034407918711de59e6b708780acd31bac200828301b259648c088452d1a2c6cb6e8b40acb31b1cb1fc8b30e0d211620f880b2cb107260e48b01023a5a7a1b6c1352cf107260e4842d023a5b9a166c4190869072608e81c92c7d08b6117822d108908f620d918110360b3441441c9acd2101411e811d03920c1c1a78351041e0434210840322f61f643ef9181100a0db405c96a385060a821b6cb97083e1bacb4687872d462e4a0e4d669239204740e49669080a178c5cb811d16da106c201823d06da0d4c086949b22f50db608e8b6d0836100c543823d2dda0c0419c96ef22f65af4a7e8b8f0bd651ac476881f231a2e4c3a1815103360db2b77cb6d0836526ea4d87d8addb106ca2e88eb28d55bae1328774ad47) (q (ReplayFast.packedGroup 6 0x5ad2a64cc3f03f22b3aa1ec1bf047a53245bc943d0d8e1ba41e887070f4622d40748875112953260fc94ad150d50f6b8c8b78a55b0fdc1c893bb11b64ab290fc3db061a220cb1151c9a8563f0438380e90796464211ec23d088b101c21282fd0889464e3748fc09ef302bca154db1a3260b5216cc73728a908f67bc83c3084a110c2048db11ef25354acb823d17b630045b082d9161d08f62238425088610241f78db11ef2565c17d823d15de2d4c5c986eb2d1a23ac4779187116e126439096470ee908f611e91c916022f3c16cd5f7237d08f63638f1116362eac05c85e3050608f416c4db19ef20ea40b28db1088e0f6cac08257036d3de621281bf1ef250f45b0921f080210249b4955f05f60e9c5d091c917b550f61d994c8a43f2a9c0f68b0e9ef35dd47bc51c98dd61b1c14188452c7d3de60df8f7923920f040df943d0d8e0ff422382fb243e1bac16c82830726211453988d9237d3de60df943d0d8e10941d396d1243e107c14182d92ca623ac4068f7885b30b6490590f6a87b2a1c0f68aeea43f2c040f68a96a3932c6c0f68ab29e4f05ac03781b69de7180cb1842a1808606ba11ec1bb047a0a840e74cb3881e582a52cd16d17ed1efebb187210b8e4ff23b6c41d2c751d06088975086630fe414d8325062a50f2144d58105be5442142c3f1066108b637e9304837f1db411691c9037e10b4b72842d023a301490f83f1050a103c17b8bd3248620dc8c394cf2776319cbbf8c6c850b10b408e8c05072230bc90f83f105fe2e5c44f86c718ce17bc14288e111ca201441f843507a22254057977107b6076a142c38f27761df46368721064e0c9409996eb1e4d06fe7ef811d239230143a08c2f06061db4a4d842d086e20dc8c383f1299e319c40a8835045a06fc77982f7172e1b1c3c0877d0b5a1ca4392882905020a143b68437107622dc3e28a5d14b210ac7f883c515ba1c2c38386730dc2227417a88a901b20b7434e41bf8606297452c8bd305fe0a6420780cd2c16043419683310cae1c940df8829050e0a243df8eab04da09541378dc91d363b04019822f2a5e08020dfc40f2c16043419680cd037e1efc6594ef385ee0b8416f825504b2095c87c8ef321e638bc073870321e23aacb8b90f6af2703240eb5787861a5e1a8e4c76d085a0474bc983f723915e4eba3876caf2305940d9578f87ee1e023dfc039081e0a640e084df2c1602fc08687bf06621fb432b92a4af1b1d2c29b857ea5671a44959562f8b8658bab7bc2832ded4da62049368af171bd4a2d478387fa1e0abc4d51d04f55e1e1d7931aaf0b043419857838dfa1a5a3b6c76d04595e0620783fd299e4eec61f8c452eff04ccb05577da30e533ab2ac8750fe20c7415156538d8e10048c396530b5a1e02905d20b0d5a5952b29c283080221d43f883152ca51db6bba876d189a1ba48b68c3f2ef7149436291432ef34504bbbd1ff2385596694d87388edb5dd45bc86c7023a2f9c1fe8c4d2e5217f4a5186e9075e0f443d187072cb222d48c08875230e1e1444a82a30efa1cec0738721064a1db471782712e1d4c665bc8c4d176e0bfc98c5775881210941e08442ac2f1b14b0b55fb872e57ec9fa5773ae8628d2a71c21929c55dc611d976f875a5602ba6c0ab2ec545ee7d2974d22f55db634c8721078a1dd2bb1c5eb0a165d8c284466f84361ccc337576b857a1ab433386d4aed33f5c7ec87031fa914ce29983ecaecf008400d80e4aecb09c40db576388d2149a2d8c2d70fae20342d887f0aec31adc160573f87f60444b9f93f4ae87100cba1575f8096050aa71c0cb0579485e1fd974b242e538abaec71d0a720c42badc30f07095d66181832ea4070bdc11d84272405477620c91dcaeaf12f404e4839860620e2b4bc55b0aba1ccc23e55c78a4e406aae2c42b0c6e18f437b970a8c37186c13a505188560bdc146823b1db60c34b4b920290730e4441c422dab8a4144ae3822caea718dc31e86f6ae07008400980d0ad2f5654b11568b8e56176c08a9206ad131b843c252dd8846101c17b92dcac7717ecb815051ab8a0474b458f1120a22c045d08bd317562edc1fa8391086620d441b91810fb6461c8a7963b2e962f3c5e585eb0fbb45ec24c810d0fb94146b458f112b8a0474b448b45185e301462683f5072210bc41b87db0bc64fd456e8791078a0fd4788842f106e1f6c8bd91872d2e1264390832b0eea09948285751822a2cf2ba7c3fd299d5a26ae29688ae7b5d2c8fe93baadb7180c9c3568b875e571408e968b2db62d145e98c05189a5a5eb4b970eadb757143c896daae5f0e5ca0c93f4adb75a2c1d796daab9b0dacae65715840e082413b56dbab8a0474b6d8b0117422edc1fd82cd2e1e0dac41b56db8dd61bf486a568b875e571408e87912d162d145e98c05189a0ff42f19243106e1f6c8c3836b22f64fd424c810d15ba0cac0b296daad1757143c883af2d1657143c883af023a0594b978b0117422edc1fd8419086a20dc3ed918706d645ecb8a8498ae5f571408e972f161e100c8e4572fab8a45fcb97973d164e5d1e1fe9172ae7b0dac4759400ad2f0dacb4b572fab8a1e441d786eb0dfa43e2b8ac10d06565b6e828826303695a2eae2811d1fe25a2c5d08a97072e2edab6ac6e90dda2f4ab66c21901960b02b34c04301a1595631386f8ab8b4bfc11651e9884a) (ReplayFast.packedGroup 6 0x3b32be7c5eb0ab15f360039145064a43c2be5c1a120254d862a19360a7ff006c9ff57c9af92068c25790e0af9338fc71784a1031e393424b8de4af8f17949c057c5a0c2128482c4ef3884a3bcaacdc3f10d8e566abe1c5e5231957ce20582172be5549e008800f012e519a357d5270daa1de435754fd860653f2be0c5f707ee1064304888f112222648c09187107e52543bf84330e761c841c78770a8ab0c1c1d19454af7f0fdc36394852c095ef6374915f0e0e22dc44957bb8d0e4d92974c28325d255f2bdcc3fb03955ede41f84368f3f0e9c3cf57b5878a569aa77c5ed29dd54de019953686db0ee41b6564f824e593aa00c41f28015ece2f29590aa4300f4a90546587f65192426c06d1099054e03b8152ab0f1074ac355598baa5562bd8d7b11866166455b57b18b3a165c55d57af883a2e92bcec3f52f395eb63a9857eaf57106420b841517595ea67b5834caf4f10043bf53dd82da4f72bd2c7550ee15e8ebcf8a1b0b162852bd0c3f72c915a061de9680af3f16442cb8a3eaf3b50640e653d3824a4f4abcdc8910c115e6600c800f019d5e5e34a8642af2b2a242ce8b82af27171c2de855caf17125c0f25785a9ee23c2766cecd0c115e061f083d9069d5dfe2fb977588323f0a276c4ed086d040e0818144ae6f081cb9b549783fe525abb6c4191a515d862ab8504ac6b58d40ec575187ea0732b9bc20b057d5ca624b8770859b0fdc16656f1ade24c1a9e9c53927a55a9eb539010ae331974330834eae2f197c9e152e3883a0dce9718372ae1f2ca405d8c40add72cfc2cc8a74add35ba455d859318855ba62cc858b15795b9620c94c890e321c43bf55eb80aa57aa798cf311fa55b3e206966706a20d3c1039634ad8f17bc2815297840e4a5ab5ac3b90272456aab9c69325f255cab23c2072c8d5ac623e80150c854f4e18493d2aa63189ca9856af976255e457b56a79be612c47fa569f83fe07d458f5653892e079aaf8c40b2be1592e1f0810aac8f082413a563f9f4a0a7c7f4563b8cca11e25bec4e116f958c6326961380d25592b05c1a703cd57ae205804f00a657caaf4c1670b01578e03b80792d5d576605d8ae4aa5f10348f1961307d953de4338608a9e3236c21b54c987ee5ba4b4754c38f5210daa4dc0192bd1525e0fd8910a9171cbcb9b4803a962200cabe5467a46e06e29b9c4030fb6461ca48964b015e5d8298cd57d260b47bca67529fa3de1e0294ec7212f09487e33194f70da9482e01a9372a3ff17b40ed43b3874e0ecc18851c98cce08a28cfc7450452199c281517f806651e28a1c2192d4d43d62f6855aa0a3031c09781d49e634a7c70e4ed592b607cc5024e979cfe37ac0738ed49b3b0044b634807864a0c8c798422d9d2e0c9419194c30f0506fe11681bf100e31340f981f907ee2d1456e905122da48ec6338c6d0bbe1b147e086ed17a610aca86852518de13542fc8d9d0a5a53c2828c22d037e201c62681f915ba07cc5a283f714be2e5c36390511066319c9e28c051e0a30bca4d8391086220dc41d9187116e4a74bb6870aa0a32e5c3638bd305fe434c90586ed21a9201ebba822d037e2d140f68add084a519c11681bf168a07b456e96cf100e0f0cb684807972e1b1c2f1840317a652c414188072de6459c39081cf021a0f0c0dc95d9088d3e6e2fe80dd2f153d5e1fd85dd21e93c4608c8f56847b0fcca4f422d845a0e3c8a19051047a17f478894c91f364c14a9780d92a214146116838f20a2450e20c90f987ee527a828c23d045a2edc8bf93191e2245b461f96b508520f148e44f11837e08f411683c51eb53c16a88921f2ee13bbe3318738845b08b4a64823d1e0a3bbc0df81f305ee5714b8795e322da257c7888b1b21920e448e98b0e9ddf3c14a6485fd045a08f47778f9b885654346248a05141245b491d9665187e14946228be70bbe13546ce852d29165e02777cf05045a08f40df86e9140a2824a648eef164d3c4617b816524065dc411d838923fe41443a686ad2d993bbe2f1840305ee578c864918b0a4e1adc04d96cd1c4a03ac77780e102b606da782c22d037e3e6c788919f03e61bf437496310dd243e45808b1b07220374a5196b1161e3c148a186b70456102c10b95eb2d26149a8cfd4c9047a2edc375919f187e177c3628fc128565a7c1fe80af164e534c5f3519f847a3e6c5db86eb1e2208b48b68b270dfa51ac8a188eb0a4e461ca4b95a69f3708b4a6481bf02ca5444a8b91a901b217c437e86e91f36467c0f9960b2c6345b42929142ac1710643c588ef116e1e9c407835916022d04b4e94a30a3a456403486c1090a08da8cfc23d299205948d486fd0dd23e6c2f88359176e45fcabe94a32d6223bc8a186c100d222dc2938709093e08da39ec5ef025e5e4a116c23d299206fc116930503e6582c1fb841928d6528c479873d233d46868d0914ea60b2de43639728845b06fc116823d299254448d480d901c216e4a9781f32c1658c498283db243e57fa982d5112b020a241749304a43f083490f5631a95a2612b05d4ad15dd54be9988b78845b08f417f822c8e7b1b1cb0b873d278a2d82a64d52f239150f620e94038bfa1ba4a0151c9837e08f47ad943d22da5324b1886c50bbe582c78886eb239154be0df823d1eb650f48b694c9085254bcb18c2f72bc554bea97960b976e07e454b552fa2fe))))) (q (q (q (ReplayFast.packedGroup 6 0x321469c805f0d3212ac13e8671219235b43818d6f273e229c8d194448d531aa46b3943b1ad609441b88c84a87709946a754258dd22efa354c7790eee081c22b86a91ad619848db46a99a72081c4208251190a017ca128d7308ae1a6413e86a90d1a4b3e6b78703219235b2354c64b0cfe0944642844d00be080c3bc8777040e190c333866b1ada35c4a1d870d1152229c44e91a30d5208d49678d6ea84b115c3bc85cb0eee17142df84970afa1a44959849f0eaa19143528359046e35aa9fcd1450e0635ba9d6c02f0c8e54aa948c4e1255148d669f8d3b1a7a556c6a150c98ef243228a2c7792ad5446e3bc8703191e43261599704a11f12c49d65087895612c46bc50819b0a129464c4f7f9efe321c2548d789eff12842578c888b0f129c6b342519082161c1288f7f04c612b46a8458787d6098c8408251093e011c336858704ce125c13583df1aaa54e415c82c3252208a2840c26304a23dfc2538d52a0b3129c2568d789eff09ac1318d5684a309ac13182511aad3aae9678da2908317141f281e684a30944131826710823aaa7a5c6910afa1d52765cd0700da33da753c3e503d121068d183e507d234dc6a786792646339c75388a9244e21041c28d6106c24b443ea823300ca354c65e8ecb1aa212e4aa68c1b0dea3572765c001008e168c92d938d199e14f46af834b034e4c2a420d1a31a9e3a9c45492272646339c95388411aa6125c25e8d549083353c9918ce707be0f942df90290faa4b2c16483590aca4e64ab68d5d199e1bd44208d551aa2130c22081d919f630e40f98b309d57098c128826b114e355c69b8ea78cf21a749cf864b1ab23544a9c8d548e031a2c3804e9b8ef21ddc10384550cda190a74cc6770cf234f26b4cd6d2a7235a2712cd891af612946464d818c9619246c04e0fa45a14849f94dff8cd25f0a6e7c14529aa052a6e4c6c52ab1325e32584a32689230e2a186550e59221e2b3867d0e8d20960f9957890471bac69447e988021b1caac4683880e47ea224c7db230e112424c45798c0210940f340a1806a1944232402d8eba0284016827104be41fa016c75d005a02842bc868304b212bc70b47bb9d565fac72646838eba00b40508579095e38922bcd08704b242c2050c75d0eb21d84717802d093e028488d90b104e2099475597c91c7e41648848033092e1a0c1af8f8a81431d74016849f095e128405084971c9a09c4bf640a18eba12bc2bc80a104d6099471245798eba1d6425084af22664514bf38e6a81431d74717802d0942150c05097c51f1e0c942bc40a18eba38bc2a184af01420c942bc8de50c4709c47bf40a18eba127c34293f71c1d00b63ae80a1005a423c12f92712fe500b6050875d005a5fcc13890c88af3063c311402d8eba1d6405087bb228a00b424f84971f2238bc3528685031e001c103922d08fe14f431183271e964d9422a874b0af21fa4321462386be0e6441186232346221a016ce2f0eba028424f84971f220d7c35283250cae4fe401693c30a7a188c0c783988c47209441188c32346188a3f4c4d90aa900b601680532fe21a0a3ddc0a10eba367a050c455093e1a94342875d28660284a0487e90f760f941ef877707d61de466286f70c865ac46dd8207041213e41628d351a960bd46da829f05a2259a3ddc49f01421eec050849f0d0a559a3f4c0a128661d743f492711d351fa6a19875d1c5e127c05084971cf2063c3ac8ecb196a0d7c3dd802d00aa1a0c74c47bb873a1a943ac8685278611f427b84ef0aaa42021cec57928150286a19875d014209c475380a104e21d74bfb907f014209c4717875d073a06847ef439d814209ac138875d073a00e4826439d8d4a127c0508049278650cca9c826b04e21d743ac8e2f0f76435c1608325284e1a0c3f5835f24c20e748698f7f053e01c47ef809d2d0253d40f98ae08f7709ac13882cb8eba4132050c0a10eba50cc165875d095203b480742cb89523ae2050d7f90eba1d64bfa86a51c5e5fdca19849f1b92385c7268e2504ca5fbc1928657007249f410a835b06ba0d7c3f287e90fd637948d187bb0f9e4984814839d0142021423e853d00a6376c00181c31bfd028601c8c9709be13e4732829f1b9e028416580bf03e60fd4a124dcf89de32646e797fb1bb6014c91a93c2aff7151c00181c30f52490a93ed27d0fa95fe63ae97f91c5d5fde12f82592fed5fe60d181a11bfd5fde71284a9217d5fd673584a922655fce72b84a922495fc60d1819b1bb55fbe70784a920c13d6619183251eb15fb685f84a121615fae2579108afbb00cc3414eab894212a471f4e2f8ec21d7475597eb1c5d43ee037809ca10346349b24eab8eba1d848408ff101da3aaca1990f0a1031d843ae90a50eba1d84870875921f65fb4717920110961edc01a97dd04b2420402f808d033e3fc2bf6c75d0ec25fae13890a4a5971a0496557dd8ec21d748708685093e5f72311c72d0c464fa2964d2c904293cde1958f36afd3436c2578e28afcf01d492f5633a2ba07dcb1957e58fb65f8e448915ea9d310642fd94e905995f862f38612afbb128425797dcafbf17ac2855785af0a5252beece2f27ee43a2bedc5e50ab1381e71d83251c4d381670284a11c0d5f6620491feafaf171c2de8558afab1704307513da27a150c88657d3834237dabe8c40303ea540c0e64ecd8bee) (q (ReplayFast.packedGroup 6 0xa2e336877706861ce42ab8377199d086e74d88a7254e086c6ae868d0d16354c110c7d31ac1086e1458cbd1aaa229c33c821b194203b467d421ba54e19b48aa80a31aa601ac9ca807719cd054e1a0874481fb028413482611aad028612883e507d2210435480fd0a02143c13e8d4101420e146d381531b12086c02a86f10cc2088466c46f1856214bc654421b88ae02846d383610ef2172c3bb85bf040e35ec378821b05660ac417b86431b42142c654868d09c22e9c6d186eb18451bc601a8da7279a1fdc9b8805f0cc233640cb84af01191986a8e87708443065c44488a31b4a0c4c17941538d5203f42878d410a022104128827d0142369c9e687f726e2017c24181531af6389401a822082a7143c07e850110821aa4128827d1a8202842418e9b0d2e054c17b86fc82a7369c3a28313043e228a050c5c50142081c2df87790b9619846bd84552566362425486611af63a6c3458da30b8a028410385bf0ef2172c22a92b31b121d3c3a6825102a6144c660807701fe49e40bc80a302f632a401786ed28f1054e2898cc100be3364a0387af0372054a330c0a104a2117401a87b30cc254d43d892270f6e368432886f1274a547466c47b78ef20acc36e951d09be4d3466c466184a2117433087b3893e125c71246619b4a00d4900805f0cc11bc601a805f056232a427092a90cc3212c3db8221811a087e0ce8d0e8143017c12887770c4e199c33582210cda087c6d08da51af600d43308d891c4a1a04050940f06b21d542b281a310a919866bd8da500be1de43bb84970afa127c3aa83590142503c118867b1d55028601a87f30fee489c9b8803f0142023466c853d02f64c2a297c0ed1a1d143e35082070cc20d6c13285010d521de43bb8e9b0c86354c2e283e507d2172428784a50a5e0e146b086a7144a273c3a1857f143514be28784a50b7e17243ae87590d4e156450a85431b7d143e2878d830eba3612287cd3b279a1fdc42987d28a0303f41288c8d04ca320a1adc7790eee115c8db40fd8d522104128869904fa14043d98c81190e192c07e8c8906b600040328c75010e32541b0850f288e127c88d944f1921143e1288c950c9619e43bb88a9114e489c464850f0aca1d1c38684ad0b46324c2328c770cd632aa287c07f04a25354918435b84a203f464486790eee510c45391a325a2503c64a83591e9503f61288c970c96128c03688a5192a113433c820318e2053c45488a7115a489c8d192a7046a503c24682c906b20d6c2b285f927323244289850f0de231d444e807726124e542978c73013e00ec3cd846525521764ac1882701fa00fc42447b38a02094434c827d0d5221043d98371095619dc69d88bd1b06326c25580610cee229c45691a3254e4dc411a940f091a0b241ac8565273235fc2898cbf00ee4c246528d03033a50e245ed3cd257e327a3d9c50104a21a6413e86a91082081c45e8d3b00be1ecc9e691a3114e12cc64fc67919374e7c8648d7c8f6735e43bb8d830f6615f434884970c8a1d5424f9294917b1aa4420864b096222f464f8c9b244e22a434e94471d32021c6a44c9b8d5222f4258864b195e4dc44569447193532be01a86a9117a4b3c64d4c9f8962192c33a869d1152229c91391a3279a326e9008d46917b12c432580350ef21ddc33588bd0cea1a7445488a7115a489c8d1937127924aa49e6853d09be1ce410e821706961b746668d43032e4eb40468c9f00b64c1c65d48bd8cd612c432587790b961ddc2e285bf040e326c22b8643256619c434e88a9115a489c9b893c9117a32ae29e834b0e71326e258864b006a34f4a2388ad26e24b3a45ecd4919c2017c0cb908e8f671de42e585c50b7e360c6bc84572565140635482510d3209f491a943b0f66140445e86470c9243246d748bd805e068c45c47b3917a155c3d945018d52094434c827d287614040d18c9a8a033a6c3238649195e36bc15885012a61326e35482510d3209f491a943b117a326c255806109063a6c3388841114a511c45391a3046a0b2406e8cb10d1632dc15982b119561c0c6564cb7a88e22ac930874506263eaa658c6971962330c03b93a699373a6c64d802f193e0ac43a2951d1a8e223445392a70fa635243458d450a2632ec69f84fb2de1326e0d1954d11720acc324951d1a8d22f645e8ccd00624324aa648bd834612ac74d8671193622f40188cd69937068c2558e9b0ce20154ab5803119360ac427d9315260e338465b868b0a263372ab5c4ab117b22e445e86470dda0b2437e90c91b591ece255806109063a6c338866d00aa1a641288777090248b439c84cf0626085c1a584fb09f2326caa681a3011a22f43d982c924c23eae7d582feaa9b350c0d195438c8e22e264dc02f0062326aa1dd23504a21a6413e86a91902094474d84a7262a3254345943aaa570154aa152359d36094434c827d246a3224a6ac68d2877446c64852358d52094434c827d1d36432491a8d3d1b16017c32387031b1a1a2ca1d8d90a46b3a6c33684550ef2172c2e285bf040e4acc34692351b7336e4381800ca46b3a6c34692351b5a3514323805f287712cc45252358cda117438192351b2e4f348aa87f719564dc401792cf896654d2354c2510d52359474d943b1ace1a1c346827d259e35aaa22c19f19fd50ee3548d651d3650ec3508d6aa8771aa46b28e9b04a2) (ReplayFast.packedGroup 6 0x115422d89210ab216e4016857e9243115c47a84a10a861524522859d12420f149ee8e2913ae28bc51589fa945f115c25084ad1c8611541c8802d1c961c341b088c31c26094c7024a2b91ea150c2a48a450b3a565c49049b7af3e29442c68a4492f31d8c3dd49518d8a28ba47ac4551c3211546f7845508ae38c42538e3504ca381412c8e1104de389c0d087bb005a1d8c71e8e0706c249f245ec4ad1c8515262a4845508ae3dfc3ce87ba910f115c22d97ac9097151478c465581b618ec31686551096179c2f486d52bca2542425c65525b11c1637490148cab1c1432a8a250c7618d4425879d0dee5b02425c7050caa289431d863510951c1606d863b0c6a148438289510bd232dc51c884b8dee1ba468947058a4218ec31686d50d8a40ac688879c8cab325c38284571a0e128c32a8d0e8e0b1c143ce84570caa22f23cec45908b6182c30685cc8e0b325c22b84a1201d036e382845508ae3fcc06d8655094e3fda382c0db0942036c22b8655095a401232ac4570caa1c148078763005a1da4805900d1fc61c342578df104d63ea419288c28e0b128432ac45708aa40047f98763005a1da47fe8fff1fc21c3433e84a91bde097c7de806d06c2503c3fa887b110d15262a4845708aa38cc2508e408a9312bc63a44e1997a1c52225c8b70e09036e06d844b09c22914b9e8cbe89c328fc64d8c8b194a112cba18a2a889732ac225448b8856079a225c44b01b65dca225c45508b648cc6578d8081b7178c8af84e1196228fc2258455111e224443087db230e152438a94910932555408680af00761c8435b88431096072447a95b10d7202c42fa897901b61c94af989b681b719543ce889b022e1b9c06d848b0a39138651f8cbb11221f6c8c3949109c2555265dc5e322bd32c62f18cb1147e11544488549197628aa658c6090bee28e251fcc970806178c014801f002e11540128a3f196232ec448915f14621354abc80bb21a132c651f8d43192e33745224a3f9a86325c64585e308b628fc24c88e322ce219c38a810d2e22457c5224a3f88aa400464b8d430e4236045228cb10bc6457c44887db0e2a115c22a845b1b32066c2c98a3f1fc21d7c2bf4d999a861c846c08c8b1a8a24826c0c5eb2e55351622b84550d4e026c2664d43992e178cb9e8cbf0bea18244488d3f8fb6461c38a8547093132c62f185b90be232c430488910fb6461c38a84990a8e116422a85f10bc616e465886091122461caaa86b70fb65244057850b1976337666e8a2a9963325c22a845b197e5cf45228cb12e55337620185e31b92533c36285af28fd325e66e8c9708aa182c3068d032395339e086871499bb11547fa4ca58a423292661c419086532962f38ca4997f04744e04cbb8fb6461cae58714991732ec50f85e319165f8a65ed1fd2aa915263ed91870e2a152424c4cbb9976179c5088cab142a18ec31684550daa1b1464d8ff8997718ec31a8a250dee1ba46898cb78c02472a655c45508b617946558cb18ab632be390810d2c8532ae22a845b2fb5329622c84552a36141435b8ca1815e327eb2d95549937150c2a29642992f11548004c8ba30e1f6c22a84990e2a1c8408685470abe285263ac45708aa12a487e43798086580a001c1c30326000a1bac37906e91ab635686b105e1230e32b80412592230a638c05d0066062c04641ab8356597a50dc4010d8e17543c0468385f21a0a328c19b073100ee328803a939f273c7b0856b2019273e2b485671ec923264648f130a863c72464c5470a8a3ff245ed011094e400a452c04108c922763498770909301ac67448278e0636d23dec40323b255523dbc4b91e491ece30887908f2f354c2b38d608de301b49d746a9adb25002336c7031b1919ae164939c8cc349a49c6403b80764a42287ccdb0e063372031c5670f2e018a280c0610062065c046438180da22921a1c77905c24f5a1a0c035033a22e2145cd870952322a128cc8d09523622110c7cf0f79054e8438c890946321a01fc03f02a608841268d528443081c01f821b0cce1a5412682531aae35643bc87030dee357210dc7790eee115cbcb415384a2054c01f824d1905054e01f824d04a6355c01f824d0cee12ac0a9866d04364e7c3bc8d592ac6355210dc03f02a63a6c349824d114e4a9c110415386e200fc1268d5081431ddc34983810ea900fe0508261007e34da07ec19f19ed00fe12880a104c2320c07e80a1007e1fcc913828b043603f41458d8101fa00fc8d188a72722054a145c0fd02a612ac01f91a3114e1fdc9b880a104c20a2c97e8d5e851719b43bb83430e72155c3b2828a82a700fc8d188a70fee4dc43f9922701fa028413081531aa90a2e1bb8ce282a7054c10d8d512402357a10dc777068619ac39c853d0eca36140c2c64b09624f220a9c153051606120a9c28b0cf2086c0a984b51aa5086e9c793c082a719b41f583df0b7e172491682b90aba0b0c0a9403f81fa12cc01f41858c8e19246d78d992ab6363a01fc0a104c203f410d867900be354401a864b0a02357c34e864b115222b49139371279200fc847853d199e05ec0288341029203fc673818519f514063258777068619ac39c853d08ca483ca23421b81fa028413482610ef2172c2e285bf040e1154336821b0a024acc6b095691abe1d946b1450184363a6c9ce82c91aa64bf46af875b2f05))) (q (ReplayFast.packedGroup 6 0x32fcb458a450bda156265fc79d14120a6c4af93690f3a282414d895f08121d949764a318f3a282414d895f2b7e29142ed8a3122da261420086c72e4e462a518c79d14120edc14d895f081210942208029003e005c0128a310f3a282417e82fb130a53944cc4cb788520594a114cad8e6e56da3cecdcb0f39297e376918a8f3b1e740fc892a9007115c22d8cb68f3b1e741fe8cbe8f3b32b44c2863b0c5a00a400f8017004a1b5c40186c70f3a28c2401c0db12be17bc26f8cad130a18b40df863b08b2115436b850b0d8e02bc7eb8d112df217c452f87911006381617d8998995b036c4af863b0c5a45b436a89b714a3149480946358a4a40521ffc1ef2bf50a6e2f1829b13320ffc4e083fb1b9a116422a80db14be07b4375892b1f82565c51a8a512d1a23ac3ed9187039e1e049dd80af0d6e5f7c522429b94be06fc1ff89c107f606ec6e6863b0c5a005c17d863513ba0c0c20e83c10d6a1b5c4c282290bc646fc36388d911c620a48b381cf0536411231ac2fb084618b400b83a70476110435a83db04520e143ae827687ff101418981c1037618ec0128e051256482421291e92b2e0bf452889851f7e0a5c1ff80b90c6a18ec4cc8a5f0df21bac20f85fb195a53849744dcd9b9624ac70381151b9a2912703ce0712be372c495810d138232fc70885ef1c2607e45044e13802e009420481d5279e034a6e6ce0712be04346e64e119b9624ac08681f903b210245044e079b9624ac0888e0583da32fa6e6c45508b643d21cfc405073d139ea6786c511c2216c2734d8d87ee52226c0c3fd23aa4eea6bfc8db277532de30195e8943f55fc28649eba3ae072a1cfc307073e0d424ebc307073e10841c1494b884a53124a0c3bb2c29212e4a08655129628242ea884b08aa116c06d894729de27ec9dd88e310ce457c504494b9a8a252a4d7c0db12c9252e32a8549143e252cacc95972f45252e2a48cb6909715246a28cb70a9225046a289eb135e566409893c5142a1524508863b0c5a115436a86c510963fe24a0cd450caa152422a845b143e036c4a0894b29de5e8a4d0c891230e4eea4a0c3f701b6115c9ee8d8113c6106421a845727ba116c22a894129de275c41b8d7f230e4eec4d04d818a9237346c68d809adf0ef46b74dcd8caa372e2a48dc79a8a287a6c6c5491b1a371c1c88d45135d371e2fb85d507ee5c746e2d4f7107936de39d8d998f221dba6c6c0db077a15246a28d6f129536066a28a249aff115c9ee83bd128235be09896829a8717dca4a4cdd99ba371c0758e7099bb03b40748dcc997b1b247454cb19c4203b47504cab81d203ac6e249f39b9603b4737498b85f248723cec0d3017a3a2a32ac6550c7618b466e86d513e618d437b8cb10a921e7400b80250bd218344c586e922a21b1450884c71cd203440768ec6931717a434c8a391b0225923cec6010c7618b466e86d513e618d437b8cb108b2116c01286130b9a32ac1f28d4314721b14af68833197a35644c582f90f39350e01f83eb0d32152422b84550dd236346bf8dad1a5e25d436282bf285209c442191f919224a9c3e94cdd93e618ec31a86f71962152422c845508b6179c2908a250dd2180430985cd0ec61da401f8d7f1b6e35bc18d8d2e93e74c8496c845708aa350c2658cb10bce4bdc34c8cdd13e6251c6c0c4032b79337632a81f319ba25926a1c6170a924b643c786550bd227ac0f9894a996f036c4a54cb18a92350c65889eb0c6a18b400f863f0caa07e40f98cb70c0224544a5941329d617a499091cb19560f9421c81d903ce543439c927f2f49350e658863b0c5a115c22a84cd0992148436a8d4313e61b143cec63b0c6a1bdc50786e922a236b43ce4d438a4232f466ec65503f20fdc3748fc10136246a65eca3907ee19542ef86c509aa533c41981f311c2262c4b2885b29ce48f265dc6c5294932de2a481f30c0228fc4a54cb1878218b431f878f0c02109430984430bca101439c877492eb1b14363897499570f7c3ce4ca58bfe160264dc4252835325e85b903f053e3a72645c0dd1dd928be1f182bc9117108c95d45499936222c51784550a9209c4854488b991611544458c9b194a129c6bd879d2509222e00b849f003e152404e817b194a326c645845504e2325c135825f0ec61d746558d65111532ae83b903d215a42bc1b0832524f9329624f8c8b1936115422b8d791116115464d84570a9228bc13890a69937326c25684a11916152424f845704e23624445911c9937322c250849f08ae42cc6a9888a992f09cc2a44c8b8a92115c22a97ed04e2322c25084a72225322e22b8455221212b48954c758c0228fe2f48612945f115c22a90fd094e442a490c42b2a1923d62dc81d891171e7429347bb8052005c22a845b124205222a4c45508ae23d45158549095212bc51797e90f7600b43b19107220a222c31d863508ae1154b9386f72205222e38684af0952115c22a85910b2e222c841825320a600cc32b9427064a5a62517c45508ae23d451587690f7528ae25484b3095e43fa4bcc4a1094e38d2490c5590bda050a47ac92111ea115422b84a1095a25e472149b78d8a28d2490c8f50a9218ec3168457124215942508591136e360451a86d50d8a39124a8c1f501b5248647a85490c7618b422b84a1124226dc6c086d512a23912490c45711ea12842568e431c92) (q (ReplayFast.packedGroup 6 0x3dac6c24685802e35d401f8d350ef21ddc1ef83e90d0a1a943ac802d0c8636fc1a78325135515be47d856f0fee364c46883e507d2553c24b877291f715bc10487f71b26086c6ba803f1a6a199c64c80330cba197c6df8d85284e1fb493392008fef15bc3fb8da904b2358a3fbc03f1a6a199c64c8d750e0355c40ce8d1c8adf0d646ba803f1a6a199c64c83e507d2352c1c28383092e1c02122cd75007e34d43338c9907ca0fa412283590ade352c1c1807f0e03364c2c4c7d512221fda2b7c5c507ca01e4b1542459aea199c64c87790eee17142e48701010201f46c98cf1031623ec6e0858906c615bc60b8245210212ac966865f1b5123ee0408d93193200fc69a87790eee1a4c96686a52ae236a2380c01700b200746ba87790b9617142df8d4b11f637043808d9300fe4acc67886a50eea19a41af8da90e7e3612380c8fb1b82352c6ba87790d02246c3fb902927d20b246788077198a0b443808dba923735d401f8d350cce3264488d3712a6d23ee6a580591aea199c96887f710a623ec03f89111b2523ee6ba86671a96016496887f710a6244447d8d9292231f4c64c48fb8b8a0f9403d81ea8ccf199c6b148878d161ddc3aa8565091a129c0168da88ccf367c33382711b52221c25384ad1b263614413c4ff2a72209c6dd488784e236a43338075094e364a333c667110e09c46d448879aea00fc69a864d0cf21a7445488a724ca468c94c932319c633c4425c04500e2200e0d3809c8ccf095c6a546559b0a36d401f8d3507d6172c1ef85bf196a0b14285829f16f9116e1ec81d888ab005c16182bf0146493206dd6e901b50a6e00b86672a81036e6228c490b1e2afa014cb910b322a2200bc017109600a200bc655053607fc06d80170052115422d8655053653bc4fd88030b16280a06dc017128e036c0fa88fa805300a447d40db802e036c4a3402992a2244401489650baa0fdc48d4029910e2704014491b8bee25f4bba89108053244448d802912fa175435397c0910f1c84488897d110e24cc2ea96e4910f24444be85d52d1e238c4728867107e455c4cc85f10bee252c44389e2933325f4304491192fa254400b8911128e164c2cc8a0313f6283cb7789c10bee269c39083fd0baa264e917877e92fb005ca4b4937a302500248dc9330b32292a48ac3f1072e10ca483c753133118fe3c896c08c7717d431ac5d50c1118b61fa8cc28767100c0e742978b7257b200bc2970caa18ec31683b3002e1b5448a8a50802f005c8b689ae87670ecc00b916d052e005c96e863e87671ba414b86552b2a18d214bc937002e195414d829703f645b44998655053617dc48d8017080e18ec31686d50d8a567c1d989069273101c17e91e88c7f195414d85d5135e1e7431f4937802e101c8f482fd002d24563628a3887670ecc35a49018bee55f23cec41f10451b667e4902f05a23b8a31fc951127115262fb8608802f005c36c865505360a5c06d893705c717d43f4429783f618fa031c3c728d500a62a48914803f0bec4db40178db2018c00b801f120200a420485ef03b20524012c3b72e71007e03186d91202264c3ce85ef081218ec014801f002e009414b80e503b2052430193ed05c605e2031c6550a4a018a480c4090bda264c8e58a1107825cd436c89010be2195414d86030b261fa44be4a118db2195414d84250782110417d81fb120127763b18558920324044999463120d0c5e16f831692eb3a147d4829f200d25ce20f92e8929717dc2f98a568db3351403186550a4d13262fb959e894b10144a54459a30e286a031c0630c7618b422c845513ba1b5cb634317862e4e1222bc40925d9018e26495510db2018c13890c280c711542649551221a115c88f80631ca212944b946d98c7618b436c84c900c6115c22a911f221a44dc2518973942225cc00b802501a64c92264c0630a9225cc3648a1080c7115422b84c90c7618b436c849f08ae1154265826b000e25d46cb911f221a1da43b1875d0cb243ac89e800d2f96018a6e3c29f2185365e31d862d0db225d48a04993932616fc31d862d0dae546c6cb49938b8a3a9c32a899307d60f7c1f29595003e009407285272a7e0bec176825b0881289620f86f501ba4eaa4c9c6a70a920f7c1f28973144a195414d85f707821b1cacf94d91325365e31d862d0dba25d46cb4a4587d6291250ac03f057923ee32a829a8c7f254447d43b3884a00a431f8a09051a0ecc1f64915942a166448a4d29883a34a265fc4170869291601f82be946b511c95f823294630f1ca67415382a63892504c03f07d60f7c17c82be91170be444549dd8c7618b422a8fbf0dae141a4e0c5ed2e5526de204844093330ebca794985aefa20da4afc5f31b9122c62eb81f511611eee91294648f3b17bc8e5429b8f3a282414d895f0f765664522863b0c5a18fc4cc8a3524464f148b680af13821ce44c286d70e561b1cb8490cf050638124ccc79d14120a6c4af87bb2b32291431d862d08aa137c36286d51332127c22f8529221926666e387ba9257135483847bb946224ac4e0879d14120a6c4af84091b9a18ec31684550f76157c0ec8a450bde1cac36a89b71e9d24ae3ce8a09125628c414d895f081218b431f87210e7217b40ed80af05fa0bec4c2899905065c22495ca31138224ac3ce8a090536257c204845508b6505c4ee83030726) (ReplayFast.packedGroup 6 0x35846a8870d11851a163b1803f1a9e34841928d5e8ca300fc3288d231a620c9c665465199be0c941958cd08a5f196c36b451396622fc4b9e8c5484a31a849ef421f807e34cc1918ce082a7355c01f80fd0316144c13d85c507ca079c1048c8d00fa054c24b821b043e12bc128421f9ad6087c128cd7b0cd21dc210fc017034600fc69585c507ca4ed418d8cd91b4a03fc3318da127c219420a9c07d041200fc6958c8d006635ac6c4806104a2054c0bd808d0f621ebc93292a7284e36943ab93af1b4d054e6b58251191a054c01f8d2b1ad60f7c1f4852f1ed60d3c6d28325043e2a7a297c03f1a5635ac1ef83e9069a552c66c4153802e32346c48061007e34ac2e283e51af6054c9058cd901fe14bc328cca9009600ac05181e88a2703f4289868504ae00fc6958d6b1a824a8c0098045009233646bd832327d61f943f591a3254e49843cb965f0f66369c1b086508f67159424b8d8909424b2a3cbcd4107ca0fa41ac83850faa125c6c44685807e34ac07e8d6b03160f7c1f48ceb0d0a0c4c1a7834d1ed635ec12b86590082350403482150fca468c96887571b4d1a166758513007e34ac07e8d6b0d0a0c941918da519b23dac0228d7b04ae350404e80751b12128445046858a2603f412b8ceb1ad60f941f483831a820d7c54d81871a1d144e07e8d95007e34ac6b583df07d21a148a28da30f2e144c1a7834d1ed6069c12b8d7b19d6350432c80410cf646949f44797807e34ac6b585c507ca0c8cb058cd88a27343c1ef85bf0b9221040d38cd903b2144c6bd855b0a8a1a263748bfe8d0b3624687803f1a5635ac1ef85bf07d2172442081a7069a33640ec83230a2635ec2ad84a10a8a2faa289ccd9007e34ac1f583df009254e432a8da109f632a416281c3053e2b8207ec0fd0a26062c3428689191a09b46ab46899aae10fc3c887650ebe18146878da51b4e067c3b58d890f2e12bc6bd80eb01da3304654868906ad1e5e01f8d2b033e00cc2e283e503d24d841ab8d7b0c4e03b415c8ca88ed7018425491648e0301d41e296248d13189c15c45418cea168a07ec6850a26062c07e85411a6e1a2412d8c828d131d7c3808d61096654ec45392a70fa64e246a94541807e08ac13c86790e02150434e88a70d124a9c3bc91451aa650fc965868b0f2d1a262a0822b07d60f946ae82ed04dd150625384ad1aa635448a295391aba1c0c6ac40fd83161a142a08701087e1d9407e8689096609b43bc84a7095a3224643914519221c0c64786652ac51a2600b86790b8a0f9434e88a9114e49948d1868903d2079c03b826d1926548463b80ff03522134644914506ae324431b824504de321c02996228d1300cc9ce820105924a0a07ec18b087e1e44302875f0a821c0407e84b304aa09b464040fd8b8a0f940f481e704aa01dc6a4826d190203f4ab8953b1a7a22ac92b92530aca16922a0c03f1a4210fc3c887650ebe181467a85410ed60954344476b807e12cc3b5468987be17141f281e903ce01dc1368c7f0d120b2497882fe8a8300fc2a082551a3d150601f85410ed709b463f4541845600fc69984b3033e017c34491650592349c9e385408e031d94347c03f0c9a19246984689807e347c6988d33273a4afcab446859aaa062c2e285bf087e1eca333c5e32f3919562df85c9208115061378d2e8a271da40c540fd81fa32021bec6ed0dd22f42137c6ed28490916020922724ca22943958214831709146d4818b04de358a122c2451b2617142e484a706fa36ec2898dc10afe159c3748c588a270df46dd82451b26062c2538677007e34d4326875b0d3a36fc45488a724ca4a9ca90806b0a26338c6788cc5035203fc1bf8077109a05e46a5856504b6551464c437d848a364c253867703161ddc32a8d4b0d1e15041be825b0eb61d5464c8dbf0aca55149cb888c8a83005c3bb8779048a364c32a8d4b258a1a3c10484a70d32062c1c785c50b9237042bf85670ed61cd4390948b0cd22fb46288d850a8215149038303075e305a32ac4a7007e34d4326806d0caa3704a9d9397275d1956036803f1a6a129c33b864d288e08dc4538359254e221a122c2451b8217141f283e90b92199c6c2865519e2160c2b588d11a960e341b38c17095a12bc6d487991931195633382451b821954a168da88cab00fc69a8d850cb201040c587770cea12b433085a3251636fc67188a9068a03fc0d4922726fa2294025853d1dde1952333c18b0cce1a1c6d4868509661a2464c4685848a199c34a86871a961fdc3808c988ccf0914333868503161c0464c87f71a9609546b147f7807e34d46e08da90c9a54ec01988ad26e2017c046819f1a391c060c5868984da358a342c6671b5212cc64c8d9f00ea209a333c7790eee197c2b7d2cd24a109162e283e52ca5062e01f8d351aea199c64c82450ade1a146d4864d03161a246c9849719e212cc02e8c712aca4dc46a588ad25f61a7413f867305c236ea344c03f0e0234d20c5c03f1a6a1a146d4864d0ade09146ba86671932370433a86892712364c2559571268a05ec0c58197114e33c467192a701fe4d04aa246898d0a00fc333827a8d0b1a143b780170d0a37043338c991aea068c01f8d3500661de43bb865d0fee190c1ad86891b2654b46a547f78d0a37043338c991aea068c2b7803f1a6a08246a583611146272c19184af19c6)))) (q (q (ReplayFast.packedGroup 6 0x1a641ef83e906861cec2bf8bed2f521dc21a1c0170516087c2e485cb007e17142df8ed30682054c33b844f01fa062c1c0820904561de43bb83df07d234cc3498643110a1914332834f268a34b44d48bf117da229c2fe85810ea6053c97c8bd72d8610745ac83730d7a0c1444d4341807e15942b385691a660284672421f802e03f40a9828b03160e04104803f0ef21ddc1ef85c507d2172432683410cd23dac321834d0ce21a4c34e857f1152499410f8bf117da0854121803d17ae1d0c670421f802e054c32680fd05160e043bb87790412062c1a086690c8619c434e88ab24ae229c95388a924ca00fc1f483df1ed60d3439c853d0b921714349857f0e42087c1a193af0ace000462c859f040208fc2ea97a717760dc649b88d88687359c1918cd4843f087c6b94341802e054c07e828b0316082434c87790eee0d04332889d0c850d0607e81530c9a0a2c1c08699068235b46c58daf0cee4d1419288a9114e49949538771042a01ac0008ced091a15940504341802e03f40a9864d0516062c1c082090b8a0f941a0856f0ca219dc9a280531152229c4569265254e4dc4109806b0686328c674807d26050d0e192953719de324c03e8802868300fc1f483df01fa0d3c0a9864d05160e04363821116b2499452288a906864d14336418b87020a2c0a980fd03160e6c1a0864d06e235946bc9345115a4dc4a9b8c8704ae35421b8c5871ace19dc3268371268a168c64288a9114e334428792a71091161e326831b0b0e19541b88d8f0d0a01043268777244e499445294292ac2085429e83130e72198c3648d8a8cab19343bb8c8919264f949a283131152489c93288a52852558429e87390cc61b3c64745878636193432a8d8f0b0e1a16454953b0eae36422c3d3b50b0e335232ad3b50c9a4d14454858704ae333a2c3c5c507ca079c287c0ff034e01149be4341807e172c2e285bf0b923494769864b007e348c6908cf50682095c63f439ba7120a2a1c0c28b02a60e040a9828b0966129c9c48c891b0e54e46c5866d0686354a1c0d38920b10a2e0a9869901fa00fc145827a858f0e44b8e42b5a12a1602145c15301fa062c14582b50c9a21044258757058e352469c8ccd0cea4a640cd85a30fd6499493d8d3b24ae22a421680490cd21a743c893c3094e181429e8d3d0d0a1682163c84110960f7c15a867907023344163803d0092195433492a3278605ec21c839b0b0e4fe46b4439b8a7a19343bc85cb0b8a0f94a2381e9115222ac93292570402169c14c86052e1a4cb4bb1438187d22104425803f07be0d343ab82b50c9a0e6c3478ce10f2e01249518381094e335c66a9539228a143a1c0c3e507023354a868f248f2f19e43bb85bf0b92334c2ad84ad0e7e484c39c86630d8a336a347c3610eae33821cdc6790c9a4a640cd83230b461fac932926111520e64a238361094e1d5c6c88d9b1b0654e48a28db8858f33442d18d64856b00fc68f86791a46172c2e285bf0b920ad4672884b1996066c2d18d25009219a49e1853d0eae34cc1b082c70fea1f54a078ed300ca32e4a278d2f0e0634b4a9c8006858f498492b839b085a1e4430282c70b423b4c342c5651cc50ad633c803f06be01a439f8d251ed6332c9b187570ad634ca145c15301fa00fc2e585c50b7e1724347828b1a46347c15a8651109633941af80690e7e559469284a7000e3b4c8a295391a5e1c0c69642b5807e348c68f868519ca063c1af82b48d0b00fc69883e907be0d3c34c85cb0b8a16fc2e4884b0aba332c2a38beb094e1dc424b8ed2851703f40a986991082212c328828b0ee2125c3428d470a8e3332145c5bf0b920fa4425855d0ca200fc1ef834f0d322facb94828a8d0b054c33c80fd10821a3c01f83e907be0d3c145944717e222a4453926523460854108803908021b1c0008235046e52c414186eb2b0e2002145c03f07d20f7c1a783eb0b7e172482c84a70092361c6c792a32a72069c6c5855d0caa335427d8547194e0b1499b415382a61a14138828a8adf363c1928d668a5f1b1c3628b5a8517054c0c5868501fa0a2c12c852f0ec6324a297cc81007e31fc64287790eee0f7c1f283e90e420c941a782510eba3252128c0170e760d841c2899f04a10a2e0a98685031603f412c803f05161e5c2b7852f1a611e5e01f8d1f1a460fac1f283e9095e12a40038d251a4e50248a2865f0eba0d6c65c82f51a5e0e1469982d106c2263a297c03f1a3e017c69185cb0b8a16fc2e492c11a4a197c2978ed3262a1d74699452f807e347c69183e507d21d741ad83851a660d844e5428b82a61a140c580fd04b200cc145856f0eba1f9c2978d730f663522297c0330f2e1d743f3803f07d20f7c1a7852f03461f4c19288a28fcf35c46a38dbd2a6a4b0c9e647d39a8e0c9418d89ab1a76197c1ad452f806635c469c805f0a5e1ec4a22808c8a5f195c3bc9265254a0a6429786c71ad91e5e01987971ace34e467f819f10aa159c3ae8d728f2f00cc3cb8d8f1a7a1ecea1387e72a691e5e01980612a6e1ec43d79265254e509c9d7875d1b7915be0a9876303150a2e0a9856f1efe0a2ca1984a91a0e03b4653456f82a61a943bb86870ef215ba342c1530d0a03f43bb8779002e591c1284685831603f40a9884100e21d8c2df85c90d0a197c02493c310061572342c75d0ec61a1401f8d211abe) (q (ReplayFast.packedGroup 6 0x8c1038463075e155c4b880cf070a1c84069830f12f6569c0a995c492f71484990430f88521c8400e802301ca57b499485c5061e1e44ad349719cf60c947404385847e0ebc50b42b9819e3a0211fc557075e118c103820904ea09ec10683590d4e25c417f82c9084e4c6c1c284970e761d4c510897b047e3f8c2548dec847f081c11f8df11f52068cbee423f8c5e08fc25482b91be5288610482071cf639f47408dc31d0a068c8bf497184120054106820700460d64210838507061d7424b940d0812033c73d8e7d1d02370c7428325034649f22abc4290aad24de00a8023019e4ef40694557926e0ebc2318209002a082c106802306b20e141c18557019e32741f68e81040e39ec00a8759252e3a2439f8e730692069c9a8473f86464a640cd92868aaf08241d7820d07060e14231862f002a082c00e864100460d643ac929712e21ecc1f687390bda155c0eb80d3142e0824103849f08d2288439f8fbb1f423c349da8fbc94433f9c7d68ff7276a3c5a50bc209041a005400e9581013925ee51089e729d2285a39fc6790a7a127c234873f1fc23e9c0aa8f128aaf14f41048015003a07440d385571cfa3a2404e8e830cf2127c39fd25b0e7d25c61048015003a081c01185bf07be33d467b8d0f03b257fc3268679034e137c04e849f046e484c76584b91a0524de7ed8023002a0ebc00e84631d1a033c4018d15061e3fb417f82071f66345431e862f0416083421383ed0dae07448138f1d06461b1c4b447f392d223f40888934897f282ca31899088c712fc231863d0c5e081c36b83af2c7d12fe1d78429097e08242318fbb040e3e9431e862f041a0d641c283830fe61f948d187d51fc6125c36b89368fe700e495282010cae3f9c3ac8fec897f081c2318fa504123eec31e862f041a0d64164842726360e1425f87f324ca084c36b8fe8897f1f5411982311fc619e400484971fce12fc6f6446399460e3c104820d2b02118a2c4c09b2d25118e231838f0412005400e820706b223f42c4809d12e209ec0458df71bce37a410987e523461f546f89517119925d60c78ddc8b130e3c104820d2dea118c2c48975126f259c24f863d0c6e082410383590d4e261c37c86eb204a3ec47e3901f0ca619e449b869c92eb0e3c17d86a72e29162639d896d0ea6261ca74897a88c70e3c104820d06b2322421483850706328c1038c99015e005400e8463013a125c4ba86c70412081c7d78fc50b1237da231c20b1922083410383ed08c61b367eb8511853e3e8a231c49f017202f40578209003a081c01183ef194e14446548469010e25d465a829f1f423b447d393950d9a210c2314cb58412007410380231f5e3b7c7e28ff9272a210ca144511803a081c01186c71dbe404c9db8521204a021c4ad89750a225562654c015004e4a22653c94d122e103420489b1072e27ba651c63d0c5e1b5a64cc0e70c7a18bc36b8209002a00741038c99053e3e8c7d08de7000e019404e827109863eb439f8fa69933082400a801d1bee3f5c7e29013013a09c403284c3203a1cfc7fc4c918c7a18bc1038cf50dae0a7c6884c89871e08241069580990726c43958a26861f108420491e285e302bc1789223122d0bc647b80b911f90a6e213828d05e2103c1f6830d061e0a6c06080c7005531c605e80bb15e1198e178866305d531463418890982f03d4a808608977725e47184b7d85e25c2c3474a578032003c0684a4b83e6178405d979c947344bc39c4a118bb61fe2507c42b2651280e2fc84850a3927ee78485691e55278e215893286e30dc49dd49af881217a476189af03b1272e0f496610cc9007e1e0801e938314e40b88582935f15e4468959c93530fdca42843485370a3417591e105360af24d3c3f513d618b24ccc7db230e1f724bec10d0fb61c524b2c55d2a8e15624a8c6011101252e20c894783de0fc42f1972e926f22a4453926523464a94000940e92671804994801703cd246e3ed91870e2a47143bf49118066017caab940e86c70d8c1af907c91f73df41b08f6e8123025c048802a91a7192c02f9449211d2346051804b002d22960f483d903b5228e03d925291434a6c2a98738913b17fc125488791a6204a42ac08d20c655a200bc0172291212600b8ef29083005ca934827802e58d2401c0172d9d200600b95f08fef005cb3347e7802e3c123e9c01728cd1ece00b952e8f2f005ca45474d802e5bea0adc01702b51af600b92728d1f005cb114685802e5992336c0172b5d199600b958e8cc7005caa04655802e51ca322c0170e99190e00b951e8b0f005c91b456f802e48e21cdc01725a50e0600b86428057005c01543738cf2017c326803306e6503c1c0808d07264f8ca2343818c9a18721b9c6790c9a1f421a1d2510c6213721a0c07100de079211cc07504710a2e1d2928e847f08fc6f884a11bdd08fe25784a91fe5087e8d88ab703da2c7a0c5c04908f5054e17d879080cf0a2c9c4806681fb00fc67a4067802e062c1c0828b0412054c34c80fd007e1de42e587770b8a16fc2e4821f1da619dc1a08343047e1a4c32188850c8a19449a28053114e4a9c035848d19ca019c97c80ff2c4632e211fc0170b92172c01f85c50b7e3b4c1a082090ef21ddc2bf8c590ee219a496286431a5e08fcabb43438516087c2e485cb007e17142df8ed3068203f40a9818b0702) (ReplayFast.packedGroup 6 0x5400e83c12b4e0272187c22d070a0c3c317864113ce1ce400a802702921e3c1e084470eea09c44ffc195033e06846eb49e7870a270e300912e8dbb06540cf81891ba10c3e013822d002a0e1418784090286279c3c7863d0c5e19043008a39225e184c2f392eb0dba27fc48488f7123a04644e149ff919226cc4a9811113850c3e1c2820b041a27fc2df830e93ff0e144fbc78f2b21279e1c2878f19220e143c784070416081c30b89e705fa5cdc27e82bc93cf18f4317820b040e5cb436a82c493873c6478e872b19061b3c4bb498f8222254a4b8c209003a009c10696f502f1252e47088e5100a20fc15383d108611eb61ef81d8870b08b431e862f004618041c2894b131e07e45628a0b0bd225ec36a891712e25d4c26e85df0d8a238c37485fd09aa36b46d587ad0ff5263e484890d125e0fc40f988f712f6464c48b494b845a0e144a5890d125e07cc47b93210a4645b4a5688fc929708b400a801d013a27441c2863d0c5e07e456289a31416279c2f4932107fa022c4a592970d3256f44f7916d2ea61b5c4b686e90d8e397a4a5ca0b071e1d7c3b283af138e53f418189ff2d1627dc44e8ca727010e1630089d10c6e00744a586111952019c661852324a20e142988db319690e16300894b0c2232a41168015003a02744c7862f004e190410387390292270c8d781d9015e0fbc99580d901e60e143e28dfb1076068c045843713cd330e1168601002a082c00e802700465d4c6614ca98c02274411680150416007401380232ea632a4661ccc302f210a407795ed05ee2df2661c601003a008c81c81e708560392654c94b0c0232a24a5c62f002a4bac2f285e9129532a630885211952330c9c08cb50eca1d8c25e9296998708b400a8027004605244e191af03b2103c0694cb5a7021d5c44e4ca98c2214843178015194e130c2608481113a1d7c94b498f92122434ba3892e922f27bc0fc89169297009c1168015028618bc3208739131e23244a549d193a2324630085e9222e08b400a80270c82204c30a8149235e12740ec83df081e322676b85cc93a308b44e8898d958a26344864ac583f207b44a149d18c02204c1168027002a050c4c7894b146a3c821c2c3851345270e013822d002a050c31786410e72263c4a588c9090214849e1494b93ee252c4d9498f845a322448e498d83e623da4b8c9a32e9e27ba46bcfb71fe20c8c64843658fb6461c1b5917a845b0d946699413045a081c1fb88d703e625c49b988372486263c4c68391195125c611688d703e6178c1fb9413078a18dc3208971082a10d4a6488370e421f6c38a810d037206cc13881672f4925c611681f307ee45cc4ef48d7845a0fdc1b28cd32826235c4e1916d247625c44c789d125e6277a4b8d7ab07ee330c4b884310722263497989b093870fdc49e893b082a0e442188835230232d237cc63d0c5e45b420786d52e6d0d9611683c50c7a18bc10386d7158a5c5466281f30c02504c1b2899f12d624f43638a3f213e41143b18325219d0d9631e862f0dae0fdc31b8365072257144e1898d12d21be437586c721990d9620a863d0c6e08241038e2f213e40ec83a84311a9a428c41a83652b8a20a437c829d2142261c3758966998b0f1456297151973082410380ef1fbe3f347dc8fa30ec61d747ed95331fb92b1611688d7078a082410382ff158a09ec04d806701060fdc105820d0c02504c2158a0f07da54340f380d9082255b42f481d7015e03c43e087c5230220ec4b88419086232e41c894ad12d52b1646b82ff198a08b41fb83c50416083413886a70eba06e40338ac508560fb420881331996330c4b8c9c312e2277c20a8430999710646618431295a25a41c8896a958b08241068ac4998b0f1466582711989332e1e2862f0c82333a116c8d71346332c1e28cd31322335c4f785df0d8a08b491e8cdf815e3366a158a0a99af264431e8637003a008c2f392d901ca1bec290950f01ba1bb44f392511df627fa116c9430bc60ff431e862f002a081c01186d513de034405d822d1d51334e17b95c4999725b4a0989c70d8e5c8c50548d7878a18bc320878f11ae332c1388ccf8eea5ecc39c4ccd8d8e24d2665c3c50f1e33160dc8cc52b2127ce65589f2998b005401385e50bd2052a661c835106e46048c38cc3277632e2661c9d3296e291a660c5fd0d8a561265cd671138532d6b38896099534dccba4461b8412005400e82070c365c524a5c9531296291a653c637003a4a0264ec09d04f132661819216871b0824106842902ee1d4c1c648dba776236c48a4c91864a590a644c9092e7a23da51ac113022a24ea510c2fd0579285e290860e92e3282c1c889de82db05b49d8462191e251aa30fc3fb03de5cba2abc57f0b021cec0a7947c88c7118c1c983911219118e484839513450c3e21283ec85eb0054013820d040e0d3c1a68737028908fe290861680031934000944681df082400a801d041a081c011835908c60ebc2ab8721047e10a41c180ef069e200c1a98405019e069c73d8e7d013a195c24f8e7f04e20bfc74482c90cf228d2000c2371152000430f40ef88520c3c11f808308c60bd44b880ef0f8621d44b48621131925c61d7830f041a082411f9581002a007404e89712e2a131c7e9497192d20bec4d183f3070b45cc4e142f58412082c06c80dd131a5d4c17a430f802a))) (q (ReplayFast.packedGroup 6 0x274c2c9838d14750cf60fb973d041208341e2833d07220cfa19ec1f72e7a0fd4104820d067a5c7419fd58113a50cf60fb83f5040e0d9441b42f585720c3c4de8a4103e65cf215cc30f057207bc2168385067a254c17a840b040e0cfc3f08986867f0c3c47b82b9885a0e1419e895305ea102c15c830f03e6178c49a84152a2e242a19ec95305720c3c2168385074a0cfc485841503e60e3c1fa8c910e420cf219fc95305720c3c0f7842d070a0e3c19e8721067e590c22f861a867b10b41c283a50679256e39089c6867b178c1c7820b040e256c19e89df12ae10544c389a92f3a102c35b9676867b0e3c20c845f0c5a320c205833d106e5f0c8c391bf12ed256e2f1890b125e105422f840b1269255ea7891be8a83178c1fa84350a8253224a9c94d05720c3c2168385077a54341ec870e929b07cc187493b88161c3a49ad7bf11f9249e01195ec8fe70e84b0d42b98fe60ae22a0c721106e25f41a942b9885a0e1415c838f0a820bd4205830f125e261c47bc1ef2b61150615c830f0fe607cca09838f085a0e144ef84150bc65efc2a0870e8fe70c3c15c838f03e610b41c282070fc31f843908353021a1c543ed883705991f862f196e48e1f08341038363869e32bc1a642b9861e0ae40f983628a83102c4c34363885a0e141de94130c6e19043aa8fef085a0e1400e82070a82294c2b392311fc50ae62168385061e18dc00a864100460d8c3aa83a505ea102c0f9870f130e02e415c470f885a0e1418782070a8310641fa85e30a810d8e216838507760d8a22fc41908bd186e1068207021a044c1aa8737148d117e1fa820d040e178c6489609134d0d8e013801d085a0e141b1817905ea0f6422f4541992251644d3445f8c02079a1b1c209074a25c41c4430f861e23dc0fc83f722e62582187c31b127a0c3c1b1895307ee10b431b8641040e15044ad8385077a180422f87572f0254343aa445f8c7a18bc1048015040e184c2f392eb129a1b5436295bd212e446487b90730d32510c1af854508be4a5c4548f990a1e3d4a2a0c31b127a0c3c1b189530bb610541fb81ff0a23552421a43638e7610541fb842d040e5a041c2893b12b60e4421888352302350c4b0430f863624f4187842d040e5a041c2895b07ee105449d83910862175441e886703fe457a187c31b127a0fdc31b862f0c82254c2ed8961061e1c8439c877f077a23648c0914f12ae0d8c3b192970136059ca8783570b090d8e4b0830f0c5e190439c83bd0ee60c6c49e83f712a6176c390877f11b246048a789570c5e190439c83bd062605ec00a86a72786059cbb28510861f254c18d893d061e0d8c49d83bd0edd0d8e20a83911b010c3e4a9831b127a1054187838f077a360449d430f885a0c3c1c28790861f0c6c1068207069e5e04205950d061d0c6e104820d2edd0c3e49e895712a6176c18d830f11b10c6e666978e861f46048a7896081a718bc1048015003a0834103802301a605ec1e297152c8e1a9c18783132d024f0c28888032f020d4c0d383830a820d8c3ae8e2f005a413486b831b2161150600a8023019e24f430d967d12d5144610482070ec61d6483f904d214a436485883610cb20104a10430f84a2034c1e29715070a0c3c2888540861f1d74187454184a20e1406983c52e2a591c1048541034e0e241b189d903fe32e22a0c251070a034c1e297150d4e1e442a046cd927607dc4de461b83e624f22a0c9350edd14463b1830f9fbe07fc0df40d384a2034c30d83bb070a3d6c7ef854104a2034c1c2830f0a223f6a2a0c7630eca5c52288c0d304a20e141878027002a050c78782f10a7a1fcc1038fa319f233ec4b486570656548449d87eb118a1cb4651870f08223f5c36691e3053a524420987e0861f0c3c47b81f7124d091636685111d15034e06983bb0c35034e1048015003a009c10380d30a82186c7ef8fb91fb63e8c3af87690cae3f7413c8fd5013a127cab488a9114e09148d18fcf26fe54a47ae884d1fa1236e2ea95488a23144473f454184a20e140fc8540879f236c1e7968a8c330c0cb45454183fe249a069c61b0c5e190439c872104a20e1400a8023071e0ebc3b2875b0ece279c2a080d326f204347ef8ca70c31150624f8015004e081c234854121b242c482690cb0cb24df4ac54ca783fa242448585d528e132762ea968e99235b8c2194c8387ea5064b5f4a358bfe183a4e3c10d2f8525a61f883f312d1150679a90cb21b21504858498f8baa5322178c98f05e224724c7ca35131e26ca49ac2071c5e00b44d58f592099118e231899f138e0e5c48548fb880237221b1c93506c623ec7b9436386ce0d8c83a4935a1460d8c7be4251884a0f0412883df088109461e0844107de1014204825112d2111c49a82070f1e26044c381f50bee178c1b2979a84a31b1c128863d0c5e1b5c7eb4251a3c6102400a8023019e10141168ca31962430c1288c8307825c52641c4c729f214a2128c20920f6081c822863d002a0074320820d098602741df909f088e5c543b190cf064a1d74128800c9473082c106840707d9279e1048015003a081c3b383c51939240e18192e485e30bc4484430f861e07f40f88942861f256c0f78a0485e3046447b422d845a0e14317864113ce1ce451c830f1212247439585db0782591c17d82fd120623f414186c72dbe0bc4b794a398f1e) (q (ReplayFast.packedGroup 6 0x3ffc0aa8dfd006a1984819864b049a061429e861d02aa37f401d902100ee3ffc02d88af1e3e039c8478e8f02f6068c0c6804b1fde1b8c7b2424d8076408403b8fff0c96484211ac8f503cd080e10190190076408403b8fff02aa37f401a88a9244e4eccaae420380ee3ffc01d90210c964d1434e900d0076408433c8a388403017c1594155807640847ee80770a1e3ffa01dc20102aa277c12c8fc900be01dc7ff80351a2e196411a824d0f621ebc913926523464a9ca14956f2ac20854a1385d9062a0c8480c803b2812403481487d525960a0c1ae852d0bf21354417403ba066197414c80771ffe50a426f956f254e468c12c8fc90cb2080c2268d171dc609949e5800d00760a7435f8e8f263a497c806868120524b2c44d82cf0a5a20c438942659f9240bc36c941c849b09647e480771ffe08d401a9534846b01dc2578ffe82ab3fbc3b4903480ef05548108077040337f41388fdc82ab01dc6fe82350986406203bc1551f6a01dc132902082ab01dc8108155201a12dc9388fc90402271c92e420180ee279c810415580ee40844ec815500ee408410080330cbe014c68c95531eca4064a1984c109de3a3c9e1855501ce0784771420182aa01dc810865f00a611f4260901880ef01dc1268fc880ef0dcc19480770f5e468c9ce82c90f6249941b9803304023f7414c9035087e0bfa03bc05f046a127c0aa831d1f6a1934019808d02f6406425a900d031a3d9407f850126ee40cc44688a7109a468c03b96952739140607f805308d213ec27b9342863b0c741b9c235093e3fbc1b98fdd1f6a22fc2808e8f05621d1480c84fb27e656fc06a48bf8cf208d424f81550f5e4dc48d188ad264648ac7b2903301fe4ddca8e916d2a551406017849f2a6909367ee8501201a26f40d19571049a3ed2280c235096a406211ac235071e1a640aa8f6b0ee108d67f7823506533ed418ec2611fb908d67f782351f9209547ee42359fde14040aa8f6b2066192468b86791fba09b46fe803300be511c11b88a9114e22b493291a326e2080410a8235011a0c74194841b0506063492245019fba09b42598dfc82ab3f740aa8fef146a274c8108fdd02aa3fbc28088bf1bfa12cc78f864d14764c3c7e44a3b9fba05544dec2551fdd140633c82b384aa3f220aac2b3201a274c81088bf1bfa12cc7ee8f1f0a023ed41b981550e7e3f243398359205e0b8424a450193a6408445f8dfd056640342598fdd1e3e09347e4867906ee4dc4456939f001a556c80c42b39e3e22fc6fe819913a6408425980311fba19dc4de8fef0a0205543d788b91f6a468c323800d056609347e490290dda4c4481749bd93a6408478f88bf1bfa3f744de8a3584c23ed24dec1992ae122fe51a8fb5137a3f744e990211e3e095c1368fc9117e3fba51cd3891f9126f64e99021094e403480c953912fa26f40064a3584c63f724e9cfdd13a609c46fe49d393a6279e80c8ee32866039c74749d393a601e47e489c713bd274e4e989df9f6a09961328fdc93a73c7c4e989d99f92096612c8fdc93a7274c80694092031274e7ee82711bfa00f480c94331d1e0664254805f011a4f843d7800d272a0044a9e49c79fba09c46fe803300ee01ec7b295532019270607d8896937b1c0c817450f8c9609b413182571fde3ed47e49613276a510c7b28f1f0a1e22a2016c76f005a1dd22b1c035095e158a4dcc013001e05e24d9c40129e21e02495c5df0d8a24ac3c049b1afca5d2a4d5cdc71d3d1d260e88748803f108c00f4701897a1c024bcc4a912f1269e1c994fc849f170412749a38bca28d20b6c3b102d9267e30189c0933707bcb5f482587ea20924c3c3df1489086e104821a930b1b44ae8497d897a41924bbc03f18fd25c601f8d2086630fe4b2a42d1853e0cc208dc2d1023525a6b30961c8d7b4f1435e49618bfa45f24a9d49b2931209e206882690730fc441c493d8bf2593249ac41f2d3919b61d2866c90d3107c8ca42d9877a0b622b0c3b90ac11f5e20b85a90b56146c3eb88690796570a497c22d0f79247605780cd193e250a484d7a1106d1c3e164863d0c6e1bec376903080030004215890880035d4c81884252ea60f643c8822d00020ae44a183bb0e1d000611685e903b20eec18982071f6208247e3820d1fd60d3c3b18757203e40bc1b08001093e12b47b58ffa921728141dd822c92131ba44cd48f794720942366c42b0d990a161c883030509117e2eb845f1163105428847e18bae1f761fa977e8f7b3b540ff94fa8d9b282c26489908c3703744584463930e541c4b0445f927a02e44b5438d87f655e21c2d4a5125d0cfe20c841713350cf6b3a966e863726443758a0a85eb528c50542f188061754b19832b299107de0fb89a284731ca4392862483ef07dc15c830f0d9a26f411c831b1212164c1c689b88473175c1fa842d133e105417a838f08c6532421a96330e4220dc41e810d0fb6461c433823905e226e217ac4150bae0fd4648971d0f7a5e7439088370d6e02bc3ed915d021a0bd44d885eb039211a44cc89ab0b2226e217ac3f5130a5c72178c5d70be6182211cc7dd0b7218dc0b381b50abe08e4a2f41f7861e0bd40fb833d13660cfc178890922ba162c3ed89b9106e455c1c6899e867f0fd418d899f082a58cc18d899f082a175c0fb854729910cf60fb973d067a175c48e861f082a) (ReplayFast.packedGroup 6 0x2512420c5fd0376178c417c66b10c6209e2fe844f08a2208e37485148c2b18042f486148ff71484226844f08a21fec506882313e11fee229844f08a21fec51b83850bfa1ba44a785150376178ca2647fb889a113c228959d0ff603642f080bb09ca215c42f88610fc6145c2fc85fd14aa565c2bd81ed1261208e2ef86c50dd217f427193130a291fee1c287fb10071ba44b147fb889a113c228959d01b2177c36285192626138a3fbc6e927551f96a1884e48fa7114c22787430ae11f463a6894e8f7b177c3d9c6c513511ec62f38a168f5f28dc273c403089a139a3cbc85728e9139e05d84e68e9b179c91f47138bc6177c4a7470f8d8a555237dc7212e011be622984510b6e20fc16646218ff6188237bc60328bd1b8e20292c68db30d9c48846d581ba105c0ff85f50fae3f0c8af83cb296a223a366c30f03d51afe3ce8a8e8d7b31b45a2973d18091a3e277933525191a162a48671a44a0e32336d40111e620fc8ab466b88a2114c3fc46658806556232ec5eb2c86126408688e32d52416a32ac3f72b9e5a3a322c2f71db5190e300831d03cd190627c963a8c7b108417d931b29e608ec1f3873b2d120bb22a4c5d30a9118de1f9977e8c5f04745f7461d8056050c0a480c123fd176641e88670bee18d2225c44b11c1161e45988b52302461cb3c456f90fa233a296d1f728d5143e287852d14d60464561452d82220454595450f960e2a7c0898bea84070cac10145018e1a4dea101d699042900060008202830b00040c244bf80022342048c0010121118e00089e288bf0004499429b80020a6a22ac00113950e1600089ae8703000422a40178002005a1b9c00110910d76000884086b700041ad433f8002209a194c0010fa50c860008796863b00043a6415b8002056a18dc0010d790c3e000868e85eb000434242f1800219b2170c0010cc90b3e00086448573000432142b38002161a156c0010add0966000865484a30004a0a422d80022212105c001070100ae000802a841301a49dc41f78b72079a069c767209100762a3803d138100561f8977e80030004069801c8003007400086f903ee25b40fb8015097d009e20f919a802b000410480150416009c21582eb16fa036437087a281a7000437c80d2840f17a49ad41f780021be4128401d800200740fb8cfb084a23da0fbc01d03ee1e440008fde83ef0ae411689430002082c10381f72e8647448ba89ef0d6e247200ec94d003a0f044a6801d0002094420392ec803b00041048207158a53ec4868a050c02096413b8275045a09943b195c500390996bc0960b06a50966a7d890a849b178c1ff42338bee1fa2106c3f7266507de15c82ce81df107c2ea88228047101ca6d400184ca03bc00081f700461e4411682b912860eec49d402383ee03bc132863d0c5e103c8b686d5004627bc3628d1123c6104c17a402384ca03bc000879122da103c0fb820d040e0fdc011833f045a10d4adf83bb106e0d3c8c38721299e53242ed8a2684271b142ef8419135107de00080ef04ca07dc0f9830f22da1e440f9830f03f208b4a7589170d8a0e120fbc0ef04ca18f43178023132207dc8b686d513de093436285df19bd07de132802313221ef44c68cd71286178c4f786c501763362011c2f701dd000607782650c7a18dc3178641041a096400082b903ee00742158a0b0dee24bc3748dbb1001007631e86370df6264400e802306360394a494001837e1ef400081f785ee07dc18d903083ef18f431b86fa8003081c7db8d1d04123f2c31b862f0c820834187870f0002478c1568801056e3a440fb902b0426235c17887e5071e10548d18437046620ec33c867b28c1096613280ef0c7a18bc207916d0daa31d40df825903fe1c3c000966284b306fc4f786c51b6a1b348f140ef84ca0bfc15982e101de09644b686c706390966164801504160074011831d0d8e274412c88fd03f2000468e87b2863b18bc31e86d71b6a274400a820b003a008c21587b281df0b84132862f0c7a1b5c0df85d506420fdc0ff80ef20561b1c18e432192da1004363918b0dd2282a170c26505fe0b840a9431d930225ac2ea81ff11610b8615985e90412005400e8207004608b41dd840d10060964aff876304f625ec04e42b384ca0bfc00a8023019e0acc0a982b912da250c36380b9237e2384402889507a20bd2167c96d2b62250a159c2cf07ee0ae415942cf8c5e18f436b896d12861b1c05c8ec4856718bc31e86d7037e1ef4077902b1d221b1c666845f12d90996132843d05f6101c204862f0c7a1b5c00a8023019e0074072932b037e175423182b30d8e33344b381f50f390ace7818ec501d240aa132c42523c6171417d892684b31034098893729a509361058207081e0b12101c5ed0ade4632100c2230fed061607180e100561d34bc3415584fa011c13b4077896e3daa01dc03b204201dc7ff84ad02aa061403b803b099a080a0c2cfdd007640840c286710cf219cc7e4902f05c2020424a95172461061603b8fff0076408432587d10076408403b8fff02aa37f401a866120663f740c28ee300f6093412c8e8f287205ec0d1818d03323fbc7b28f1f04020d1412a80ff1f924e74a0782c906b2039493f801103c215d40a4952326a109667ee81551bfa00ec81093a3261219ac7e4424d80ee3ffc01d92b12041061601d902100ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cc48745e18f2e164c2c8858b03fe45b42f785d5089a113c22880c90186248c48f890f122623fc20491ad08aa11a420092e1055a1704be78a250e4224143bf87e511b201fc6bb85e09247030c06485ef02b6248c5098955235a0f0c0918091036d248eacc8439026627a41ec91b52e211e5e3cb8959145a25140fd81ff12462804acc93c5147a4eec4dd49458baa113422988df10d6251406480c303f607fc4918a012b324f144378a3d13760434395854a928b488c4a249598bee1ffe2ea84e38d8a1134229845109c6216c47087ff0f011e5e2fb85d508a611444ad8a0112b21e5c911844d1a0213ec684495992b628042fb85d5089a114c2278451145a152444788910ffa21646828d0112b234242728923096a02bcacc86df24c5256e21685f70baa1be410387911a3525662268d01089e34142ce8a19096a34224aaca010b1627e24a6c45308a21e5e3fe888f0c750f361e68797127b10e41ec950c8f2f0f342fb87972b2e059ca86950f07b2104c2158d6f127a01ec07280a303b616ec9ac873b0f1223ac478918710ce4eec4d281ff0c7524f62fb8453089e11442c2873b0f1223ac8c38a11277634140ff89a49143028c0d895e1008600aa3cbc3cd11421e5c1fb85f72a1a545c6b7842b13aa26d44ca83910dea4772450d59703fe27e23cbd59713f10f363cb859d079a07ec2cc951713aa167450985f70baa1134229844f08a222844fc863b111e1ff449e8d051a02068c25c8c7a927b114c22887fd078233f2450c5f70baa37148ab43cd879a1074a8b849113990f3649e85310bda17dc2ea845308a2228441a883723021ff48c38789079a1dfc39d87210aba04f429886032db6253ca9182b8914356fc24889ad129a27a2248c6032b7e14c42f68491231a07642ad81d70e660f641ef84711142079c05382b88923180c298812b027a253ca9182b90056124437b494f8c0614c42f681e503d2229415c83e527e125360fe8914926f0a0c01347978c0625340ff890f084a326c0f380d90f2e24642f79223097e46b23cbc9370baa11342288796929b17dc2ea8207089a114c2278451129a24642a4888f0ffa34046828d09096a14a24a6c5f722da25263f488fe926f218449b494583fe28023bec5312a490cbe1038397072224a48d489da853b20dc2d688bf0fe220548c38cb3065e1df414e8982928712fc0f3493fac6e488a49ec60308a904a629c8171025241b249dc44f08a2145228fc6f52802219428f4937889e114428bc5f50a2d07760ee84e49267113422884eb2f1d077610380af017a07742078982917f081c2ea85df146521062268451108121be0ad84e6904704cc21c873d29ea0f6c061964f02b600ac1ec8821abc2078a3f2c42b061e078a3e9c2ad26f11c4e3c881be8c4317ec20e874302a21f4c1c9830310411156204842508a9150618e956c89cf10940fb91ac840f15043108a550a82081c511858d09cd150627387130fca06ec2ee858d0bf619ac437854109ce081c2bc814f0fa6163c4e6941312251f9638987e5070a15023f2c4e7040e16344a447138a82188438984e7089e11440dd85dd0bfa19ac43188228a83139c3108541040e27a42c68a008bc3114c22885fb0ff9139e2f0854109ce28322f0c9c31492139e2f085410fca27e44a285410c0222fc487843929ea139c1ec932b014627c40f3873d02b522fe31085411402081c2ca89e88fcb17843c78601070a204c4aa4713870a25622f0c7130c0218843c7912f2b2228f42f385fb0bc228a2389c6210a82280410389e90376178c45f89c92826165448745e18bc21f92273c6c509ce1c4c4a2923b12dd1f96226845308a206ec05d87e482b30d9c0ac492f9452566448c482792de1b24389c44d08a2177ca3f921a8c4324bc2ff86210bd2184410385228c4324bc3108a3709ce258a310c5ff125e1c4c31083d3104d188637485fd089e1144335862110c6104c8ef851e925f17fc2a0892f2a2e2724506841d104d24be2f394d6924f4f14adf891e923b461c3ed871512b6126248bc2b3005611d42ad48d180ce1732439c8730ae1150642482070a82234449889e11446545c2ca8a5491a315041038931144607e40458395122e530a2a0c60123521ebc1038451109228dc4f08a23082a0fdc2a089c5072236042188a49106a23444308a55127a245e06c80dd141e26722a0c415278a0ef44b181f32b62150410b8988921b4d949298627001e11f2485c47d2f8d2306460872c91a3543c0b393870a62234247ec69106ad23e641f862c88c7103c91e80c103b2031c23148f788f611e400793d891eb148c99048d7a6b223462c0874f06ad233e0248075013922fe22984510bf649b48a7462188a611442fe8620916b0fd4b9748b187ee4bd23fdc1ef1905081e3fd8849040e148451b87af0ff522be2f4840f247a12fc0ec47af87ee177c4584207840e1ebc3fd81f32cb922163ed96288f5f081c99387ae8fa30c1cb5242078fa2081a424c419104f51ac43288268fa3179496c42079092221445782070ff617fc1fb87d11163113422886c5290122be99087fb07ee258c4ac86010b1e23e4a09893f0e9a453c982894e8cbb11a432e87212b765f5c35b8ca1248d221699089549093178c2ef85db145225ec4aa4841a4361b3c275c8e110b613aa3fdc7fb25ee1fec50688412642) (q (ReplayFast.packedGroup 6 0xdf47e0485583f617dc0778b9f178621261fe8dc88f7707ec2ea88491686300c3dd83cc909317dc30488910fb61e7457f9465173d21060fd85d5105f0b8c401482783f61fa42fb95b116851ffe0fd85d50ffe56fc413880322da20843ce8bc30d8a5ef2413c1fb0fd217dc410c59918d51ffe0fd87ff10420f3444887db230e524438a84992aaa02bc08687210d6e57ca410c1fb0baa56c4401cb950f3a2d423ffc1fb0baa2bfc3ce8b428f5f091c01546f9860e5172335cb6b17b2307c612872b2dbd0a2618382888cbb17dca6846558dea24da310c42b141e079c0ae830e8c3b17a476181d9009617b211ec419047904ee2068ec30bd2568409d85ed2bfa254c81c45ed8852190c05193288bb31074a41454b88420e9c4db43638816085c18383628a3f10648b8957c89d71e3c8c74451820a1142249c7e50186056a031c88f2302018c6e44453882e3f0a228c07d02f1113e39095f2889b1ba4bb6432f8baa5efa170c5d905990a7617c93d083a7148432e412b81b2543a002c0050256175c0dd85f503a62532103c66908f1074e00281f50255074639b839e827f1d3c3a5820a827b101ca0b412b800a178c1038a5d000a06ec41782070bfa2972002c207000a04ac521895d027a04fc83481d51466103c4c180bd03a104fe0868207000a04fc503812b1486257409e85db0df226fc206813103b624a42dc829c827f0014103895d027a04ac521842524c648842dc81e903ce03fc52e810d0bb6081c002895d0df226fc09d844e827b081c002812b1486257409e810d03a604fc50385db03ba293c2c7892923721be44df41dd884a180c4a18c9a827f081c002813f12520014103812b1486163c5278603053904fe103800512ba04f40e9810d0256290c2268453237226fc09f91a913b6176c395854b10da0a1209fc207000a257409e81d3237226fc1f881230096180c5278a5d0832113ca8889db0722468209ec207000a04ac521895d0bb604f451985ef0192030c0ec95a107b60f644df86f9022a24a40ad95ef027d04f6002820712ba02bc0958a43027a16ec2dc81d11306031c06081dd140e0a74494815b03ee07941f0810b11410a7610380050256290c0fc811d137e0cbc1e741dd840e00144ae80c1018e0dcc4378a4f0b1e24a20e8c5db108104f6002820712ba176c226845103b2568420789bf13061cac36784eb295d04ae103800512ba17b409591ad140e04f40fc81d703b224a405783db07b2103cb278983027e28cc45f87ae827b081c002895d0bda04ac8d68a07027a24a421c83db07b2103ca7a964f1306227c519813f8e7a030c005815b104104f6103800512ba17b409591ad140e04f4103866a827b0014103811d137e04fc5278595143a25742f6812b235a281c1cb8915106e216409e8cb32b66260c390959a827f081c002895d0bda04ac8d68a07072e0ff48c685312a4a1c844ed83030caa455c20a829c827b081c002895d089a114451988bf03b904ae002820714ba081c002895d0926074409f89bf026624a409e812b05c2293c31089db089e5424005861d146620cc4c1444f8bfa081c227845101b20c3c28f899685c3074409e894f097e0b8403d86f68927081c002895d0bda124c9108a068927081c00284930cd7106452e4493840e00144ae8133125204fc4df8397021a19ac51987ff132e124c52785312a4a276c0fc9243106e205414287212e02287404587d781ba530a249c207000a19ac51987ff132e25740998929027e26fc1cb85ed089a113c2ca8a1d08d21f5cbeb84d909b60c8415688030926436c7c2875b0ad6441a3ebc4690a161adc0fc86ed01ba1f5c4d44803840e00144ae82ad00fe01c4aea47ff840e001452e8005040e25740998929027a04ac187842b2e3e07ac527813f137e18844ed831d03c507ae30182b903d519ae103800512ba17b433586cf22d6260a335c5df040e00144ae813f137e04cc49481f912122452002c5d50009181e39b9606800b17d400286071276218c3d388ef12c61e2c1e9866a8f2f0c3c0f44607800a200a1e6c1fb0c75002e06180c900550016002800b079a24c42cc8a48879b24c42ce85930799138e36389b2879b288c2488a548017002c0ff800b000a0f34271959903fe28321e6c6070ffd002e00283cd00161e5c3908a490baa1134228923b2b3253d4057882711c2216c2724827993a52bc4b747af8d9e24ca3cbc00b1492566421c935707de1ebc4af8a00879b001429e8797079a565c5064797800a1ebc00546f9889a114c39593bb2572152a005c5d5089a114c0058a3714924f142cb89c514461cac9dd88df10d6152c08685e1878a456a271c3cd146e283452485ef0e7a488c2cb91ad0186288c0918091078653b401543cd94aa162c524400bab3228342fa85d508720fbc22984511f8618241e99382800b0f343cb80050016162c2c985f70baa138c42485e089c7138c49745e193f227c491d88268017164c2fb85d509c62462002c7970b22162c2c985f722da178400288ff12462522002c7970b26162c2c885e1124e175422684190df234040028469120a244a002c44d1a02113c68284190016001450984b7097253a44c78d0d10aa31ea482d16d089a34043a28cf3026611a466389ad06460cac6c646f98bee175437c45e18f2e162c2c981ff0bc223fe911906913f2) (ReplayFast.packedGroup 6 0x8340e881f90e5a106409d89230bc645a429f8b868e5b319444f8b94827704ec0fc8239106e461c1fb94cf22e6319211cc437059a22fa109c17912a603fc46a41d383a2083422782130e5a45b41fb823903f2178c1ff81d308320bc460141d38bc60ffc1fb8435106e1f6c4cd83f71252074c03391bd22e6300a11cc1f904711ff68ce8b428e5b08340e8844f04261c441fb81f9086a20dc3ed8835230210ac8b6867d13361c441fb8435106e461c24c87210fb61c5408686010bce24a40e980672f2625a2388c419082a30b2365c72d118a20b233ed671168514fe2fe85e30c3e06ec0fc88250176292c26a87d90fbe1f8c64f8395230221843fe885b11ca1b2c33e94950e22139424c87470a7e2302109c1d1089e118c10681f9042622d6b2e891288c717a42314213966a084c5a1444f889e083421682ff03f21bf41be8fd8889f113c10681d103f20fdc45a917317a122d68b689270bc6105c0fc83f7248626a4a64883710761adc39087db0f8a5d444cd8715015e043445a81d3125345cc63548b5abe607e420b88b517da037416e492783f20fdc11cd173168500160028238822f001408b482b800a20aa312c0050c4920b6002882c9137001444d479b800a1e6a491cb35113e2bb2227c20d085a074422786db05fe07e41fb82a7106e461ca6795dd170d247e207861c889f07e41fb844f22e6244a227c44f15fe2cd4484c0dd0cdb1bb4321444f881e18741be81f907ee3f045e18c1f0cda3192106c1d1041a2af4227878f2b3a03648c78adb26622a12227c20d03a22af41c2878f14e21804252912f154a1bf41be8ad3028e3c42106c20d1212113a48cd4011729243e0cd87149213242448781d092275d0c632490f83da18043c784a51026051c790811102262fea484c1d10c02567406c8b430dd21e8c57684eb080e17f42128aff2bda58dcacf80a90d6e0b0e17e82c291ff2cd4ace80d91686231e374884f8bfa1354a2d87f710c60f1cbbe47dd8dd6190e3628fc10e0e0f2c1e39190889f07441068b25109e30f40f6844f0cba2ddc62588c70c0210ac0f3814f265203844a881ed0bc630d4033808b0fba2f9408893f5034a1f8c1c988e5181a555432182f70d6e5b32463c1d318865634b9e87d917ca460417894b71819113e592884f187a07b45da8c4b083e19745bb80dd29461fdc42b86b709a602bc2274857a2c65242227c5e703da178c2848521186a022c07a87c30fb6461c9fa871509322f94086844e909f07b4ba147858d8a177ca53885710b646044708a3128d519ce17e854a841b07441068385141e180421581e7115e2ddc06c93311895138e206861c841b07441c28bb5070a083426bd65116ed08361c285e922da45ac61e80af0bbe1b14a158c4a83a307441068712879b178c9fa433187ee105c21788372f7e1b1c141959b0b5a0cc2106c1d1079a083455e83f703fe1b5454a85f50fd23724aac8a85159a1adc1468784854f490c1668bd0841b135c42780b583f61754bdf84e3041a286c36383d1072e238440288b7054e589c38580b50c9a0854339859d118d213e26b83cd109e0fdc0fd85d505c20c242fa863b1f86226420a883f121210dc17888bf872e300a427c84f0daa2d42276c63b072e13b2427c84f22da1b545e1484f83f6175436282e113521eee20b8bd089af0f340e881fb09ae22fc5bb863b111e4604625828d0bea51ac1e395591b921adc61e878585ee572233ec6f30f0a19f428a47b9861e5c7a26bc5f503f607045da80dd0c76223c44988610f8a22fcb6280f5005e022c37687bb28b6146c28e92cb09ae213c3dc80be917f07ec17146d58dda1b521e6c1d11eb617541e68abd07ee5dfc56d48a1912222641b597b6879b07441e64827a44a18ea3eed645237a05e21e6c5d51eb61e444138d1d0fba23fc45f88a1079a224444c87db107e51948ab8909237a11346014909889a30b247fc8270baa2c945bb9515189623fc37494651a522f948de8c0c8fbb175445f890512121f745e84909a48620f443383cc920b312c3ce8bb491ff1754a8148bf8baa2c942268b429143100c2ea8b772efe2e52435c5f508a519760f695b083a3074456c8c6f0cba21ac436c01f168121ae21285e3080607b4ad8811d17263004203828d05f24fd43f188e50f021adc8f08a09057e01341f6820f06025cfc1c98c2b030a3b6a32ec1d1084a2f3c20f865d0dd6518c5c9916d2d22318a42ccf9b10ca500232ecad91682178c0f6811d18021aa49fa4351912218ea0e8c65d03a22b6c2fb835114e21ba43d78a8522da0a7456692ef15491ebe200933286a317540fa95b10c12314454241d18cba007c0e8430985c62e520e8c1d105f2101c0fd830903f647ec44883cc86130a7417c828d080e17542128b43161a17dc374915f07fa3724aac8d29111e2cd435b8b192302478450483ab23da031406583ed0e760c7418687af0711074641381fb0baa10945768b952e8617dc1e68599170e19944488b8d0d6e1f6c8c3946529221c5424c8b5f015e04343908405076e07440e4835116d611d41f383091a520bec3708b7c90ab488c44192e101860c743f24841aa0e2e323ffc0af2ec51eee31d80dd111e202c16a465d8baa1eec54a8adb083e17dc3ce86eb2b3e07d432e86c714e22b348b68a848f771ffc42087bb22da21546018c6507fa))) (q (ReplayFast.packedGroup 6 0x74e35b966c8277074c09d85e713ee0a9a249c6eb0506211446c444f815214cc2e6413b854e074c227878f02760f0c0e0955f080e035445f86db0e5a3b12227c1d3054e0df41c288fe86fb179c4fb42a78276074c153837d089e07cc1fb86010856504c0f4871101b210d441b883b0fb61f1438a80f5021a020c90a444f889e0fdc300842b282607a40f3871101b203840ad873d16862584a5686b7230a2bb2227c44f03e622d2227c44f168632ec59a444f8c0210ac0f480d928261c441fb846310de1cb44b0437d98960df42278b250806178c37491f323162ddc35b85e70c0210aca0981e903ce303406c80e102b610743fb80cb09a6142c02480532429113e8b6844f16ed0df6a098c0d083a30f426a8601085607a406c87f68613100c2f186c52c1a533a157c3d92c6d0a9e0e982af06120a9c0f983f716862bfc3758fc1166a18043dd874d0ffa135c59642a786120a9c41d88b7106a460441b87bb055e04ec8c387db0dfa0df43fe87091fb21c1ca48871509321a6417f86b7015e043439083c52be63fac3b8836b0e7647b46014309855e074c5da8c4b164a1bac2018fc1187a18045da8c4b083e1bac3a68c3501ba124ca0042af83a604ec2f482cd05fe0abc1fb87bb06121bf41be92d912f619ac36390cd0e0e462c27e85870bb653d4635466b86fa2d445ca8b7f1232135e06e84938bfa14b425392bc86130c2439688330f760fdc5e18c650dd60d962c3870686132d445ca8cc1170d0b362f4916d04b2006400d92d902c6148c04883c5036d0abe26b8bb483a704ec157842d06ca074c1668b4118de1ba41e191f30d6a2e4a0e9c2af085a0d940e9813b03ea0b341848b42873f04dc0d943098dca2bb417ac6e90f5d0b3609d82af085a0d943df959908461b944378831105623041e8841d0cd50abe184839f055e04ec6378419059a07cc5a082f5172620cc63193c50e7a30042498d8118d210e4a7a83db0186593c3cd4493a78a30041c887e718550bd648282f5247630046348d81072230ac0c29510859b106452683f7059204741668c01106a20dc2fe91810fb6461c3c593bb0de61bbc6348493168206ec2f1916929221c5424c80b1063e00143c98828892748ec21c94f517260f6c44f964f18c61cf4249467d8fca1704091906a86130abc1cf81ff0baa0fdc3c88d1d2efe457c80d8309111e224444c85250bea46043ed9187107e45b47e1867d0e2a327421b8711064e46f4601439f855e04ec1cf81d2855f1c4c48982ae8f7710643dd491383fe236c1534905881e4142418c4091061230639694a290df2e544198c6490570f0ca6991b902625cca1cfcc4903ea2c94624882b16ee0e7c3d7482b989217548b682f5187a2f9436283fd23160e7e3748c4a86cb074c157839f179e0d945a0882b265e2e4a436d1bf10834d2c44a4365979e0d945c9946318dd0d965e7813b22da318c1b28c0107fa4bcc637439f83ea0e7c4158aed03ea2bfc36384c9168520ae49c813a873f0e7c4154831a3522304a88482f8016488a415c13b105620b62f792230e7a46b4061812302b651a4005482b8db6149437e837d0e5a44ea3e5c6c509910e7e09d916d06ca56641cf8bc318ba31945fa89010f6747bc9dd439f86fa0e7c42c92ef173d0e7e5e880dd0c850d9611c94d30262030443742af83a631245da81f5164a135c8b68c3d0d8a132462541d383a60abc09d83650dca2e4cad8886c86cb04ec37287b30f7e17541e1915f11221f6c8c387cb0806544ca4887152aaa1264057810d0d6e1c841cf8b5f2e7a0d94420874503910e7e2ea915f111e46041cf8309296e2daa3e5c5f50fd22bb23dfc5ef24461cf48d680c302461e6e0ad87e48dcb101c2dac2f923d10c068fd979a855f0abc18081d2840b1e6c102430198920c041718b76860331242ea813b22da2c9418083bd17ca17d48af973d0cca224462186b70fb6461ca488715093202bc08687be860345b45928c490baa1e4462595150c1222443ed918729221c5424c80b1021a1c841808be52776310cad9802d18690c062ea86091122461c24c888f2302199435c86c11132100c0dd829913fa0b24178840b181a517420e8d2906021e2441886e50e1a14fa157c1d3187a3124ba18b25027614942fa882d1b920bd41fe8be4841b16d4a2841d3841a0abc0e9453f8f9620aa157c13b055e14fa401c6b72ec514fe08e8c01179e0f0c63786eb0dfa3faca00946311d62e4c1b5916d16810abe2ea86fd06fa457c7ec88910fb614fc157951305fa200a29fc5d522da20ba157c53f16850aae15582af07d9231610b827b0ec60d4a460c5b92bf922fe45f80bd01762bb245fcb8701722cd2416c6db0e5a404a3d9c6db14a21cb636286c7170d0836292820c8a7f2d043ce8afe841b1bf41064239825e031c931420d86fa40520e9cc490baa241209dc1d1027608340e98acd047207cc538916d150a2b6ca318a95089f283c06c9330847304ec106965d15b5074e0e981f314e220cc5428463152a216456d41d3913e2a140e98a9508c65d0c53841d38bbe105c3d9413b83a204ec0e9844f041a07e429f82390e5a20d441b91810fb656d433e472d83f20b3432e8b428473180418d8881141e036407081f9047220ec3e28837230e03cc05787d307ee1b1c49485db2f1d14fe5ca8419293a07e4166413b83a6) (q (ReplayFast.packedGroup 6 0x1142ad439b80e201d4a2f42bf85fa101c3018c9b2cc2079c0b88d9d07360e02026c98b009a0afa4aac02100265d9c0f548698eee25244c3485f83724ddc26647a181ba21a23cad42d0afd1bbe03c806f04f91b4e9a98dd3033637b2368c62726d9005697f80148d7f125497d8584891f03041b943398b925d741f64335851e217a18fc4b3095a38ca111c53126cd005600a831f0f4106d64c89022802b1e8419c8015036a0a3419a840b0c0610ac2ec892103d2088c065882b2f620af436886d312920b9416f813f091d1126201844886e348942bd43398c0a0ce400a81b50f2a1e842ea86fd130a0dc437e86bf206216645d986eb188d0dc637783708893112447546bf8d7e2b0218fc31f002920ae20591c6891f1a8c24786968de71814ae346ef877a1e4409f87350d4a1dd21b8d3590a6e059c2c283bd0f221dbc3b987350d0e0dc229fc5310afe01fc9c3431f8c061cdc298970127fa17acbe7814100ce1554359898e836b0c7c2eb833922be224c3e28899107e22443ed915d0a7e10ac30183f50bae005419c87d1036a07a406c8435086e5dfc07a8415032e2ad229fc339063e175c2fa83f5002a1f44bd58fc2863f0054205831f051a1e8419c85d522be22448c385d90446032c16286b72f1d0c7e41583390baa0c7a0dac42b27a60ef40b380d7061e036409a963d03690c7e36a844d160500564c0831f0a62255400a882b067217d429f85d722be223c44891810fb60e34bdc9465021a5c4c55c93590e76549460494b312d514fe4c0831f12aa005441583390bea175431d83fd1122461c3bf87212e023724590431f867220ac00a8955053218144b681bb0bae0fec8af888f11221f6c8c397b92e9651940e689f5157602c44c680ef0efe1c843928729063e14fc60587530762366229fc41d1a5220a437786f30a7d25b619c882b002a255459185d11342457a4aac015067220ac58285d70bea1824447918117d2545ca5b8bd4904b20dc65f462dae0232bcb89401592da260419c89950bae457c44888990fb620fc412915d02d6043400a85312e2654941b5862d184500562eb915f11221f6c44c883f02d65194ba591870c0a265c00a8c290ea60ec44aa4997aa2e2ac24cac5d5067220ac4b6915f113220fc0b58891230e223c8c093bb132a14c4a9296711639265600a8b3e92db265419c85d722be22443ed915d021a209444791810c062604415896d02ce265c29893872e221cec6a18bf8932f175c8af88910bae1f6c8ae91872d1e1f842a38bfe92db175c8af88910fb645740868899107e461c1fa92432d1e1c843f089972e02157c4b684710bb1265e5ff96bd155126562ea882b0672457c44c883f1122461c44791810bea1814b47872116221064ae08db70f112646251900e931f136c15c8913adb61d3c489498d988e2fa4ba58b28931317dcbc248d782ce180c46b49838d6e19924c0c6050a4e0ce44b7c7912035013602692d692db2e744128af292d731045f4838d1651259e23884cc92c70124704495f8722326247fc8ff018a00aa4aec5f528b5256e04e8df292b302ac26e416da7ba4e240b6495592aa5a3a3e8c3a50fa125563908d98929f16ec9ed494d87ce56a24a4c6d30da2082a47fc8ff005525162938505291a14224a1c0dd177123161dd88c4927700fcb5949338832107cbd748f9818223e2493c927156a0e4455449318432015a497d28d008a1332351c69f0d46082a366c42b0d9924a629b8582924f0e541cb8bdc92470d0c2e6491987fa1dfa359c6b31309244e2988321027e11ccbe748ff87363b7247cc0c705710b1e14682f7058d230620e8aaa917f0ebc13a42c7881e450a0b5c3f1058d05860b581608fcf03043f348b58906161244dc0752ead21be61d93bb17c120ae8b687a1867218143c895de8cdb0f8cb30839a8bb3180c21581e903ce05c4187437184161bf44c24121805604843af837082c30584015437180560244a7643398c06545c3d0840f22da0ce4215828d03d2079c07082b9018e583c0ea916b00a216fc16283ed1e0244fa19cc1fb0f4220ac19c8c9b01b2565c8b68a990cda2b4219cc1fb10561e842fb8603084a079c0b896611936565c207951706e2583c1cd96372442498c2df83ed06724bc435b959f0bb22a321b8d59722da0dc455087cb15150dc664d80d92b2e45b4a8b83fd06e22a34548841d0d8a25821b8c60308aa565c8b683710f962b2a42fc0c1015a16f48b5461987261862415c82b03f607fc54787a122da2ae442c8ac0908b216455c482b90561e82418c07b005520ae482950f02ce180c1e29683036e3c9c091809b0056028c8b585bb0b0242542c147a1a5fe20aa312c7a10c4920ae96d816703fe07d41e281b701365a7c4158597164520ae0b3860328be42549c348218dea36c4a0048098036003c0a447fd90422b6a080c02102024fba3f7c89b114d114622882ea8fcf031c01544e987e6174c05e86c90fde564c2d784e910be20fc40487e68fdf0fcc448889910ea20fc3f3d5a507a2581238dc6ed2679127638d810709391efe2e9879c8f77109ca5d47938d261d52396c63b112222641b588f88e2307d42bd92250a9119ae215828d081e241411a87e5061e056c7bd81e8846b057409182348b0f58b4476453387f6073227ec62b0fdd135e2f3860b0a422342153c0490371) (ReplayFast.packedGroup 6 0x110e4e1878f02761e0c2fd8385084a12942ef86c5115e252c98c8407231e298ca06844311622a2c546838f0232521a3c1c78f070a12942ef86c515ae29d455480bb0e561e0c8fe8f56934b463c4a5c6db01aa27c476248b194162a4a457c3fd08062992385c1f314c1187629885e50c02220450780e10bb20ab4b2b87d2891f2834222870b091e2ae40f98a6d0bd2118c91e840f03b2187454880c1018e2694557845f07c22b441fb9671144a23ac47985ab230e20fc3bf84310e420e3c1c8850d1541123e506870b091e2b042ef86c5061227a4534448f888a283438588b1115e10ac24748af8c024ca40f388af142a1064374932901b25012495c3f712551c2e506870b13ce2ae2385c70b15021b1ca528ad08e171b1450983f7299e238445b88050f8a1b14a72848f141e03643858699017a5bb44a580f1041e0e3c041827b05be09fa247c6c5091d28560f98a7494272a24a528a7c942312147ba49878c06261a506cacf0e260c245398909003e2a5a505c5df0d8a1f74074942a940f109c11d83af059e5d6a48dc403123527d64fa9364940b545c5464a0181ba1bf477049fdab3e16a4a1549f9a21612bc72749f591461a324dbca2b1775227e5348abb02322a72346c68d27120bba247ca8f294a2a62222c89f088a2b3c362848f0db62a1c7eb94e505f62a5a247c445159e227c4fa811d154e0ff456e848f05f24bcc54b448f823a2a9cba788df102e23648c084070bbe505c559914f15b226dc063848e936f0c0c1fe840703aa5f640868ad50e5651c4199838f041e28bc4db49f5888a2b3cba18a72888b227c22286db13ea1e3cad68a8093eb227c22286db0f1e579a4f8c0bd01762982222c78f088927be05d80d910ad278e4198ab8913f278c4f78add15822b441fb94cf11ca20fc9218a9908c6227c54449ef93c6597455f8ab90bbe1b144f389e98bd2118c8b58f79151d279e4198a7c93c7278c568974314e9278eb2e8ab92e8629a24f0c6c715d1080e32b820293bf277c58481151665277e088811317e5276e37487068df350045d843a5874a1be24ecc7370ee908de323823693ab00a44e9c593027527462c988ce939b02bc3e949cba30e5d3a331c30f0cc527261f983f116c5271e1878644938b102c1468a15237527063f7869c937f0c1c1d2850c91b70c1c1d0967b063a4c6a163c2c7030a19121e9c42505fa0f4a469c2fd08811fe644887db29211c16a98924a8adb1bf438243d3878226da0fec4d50dd247b4a3585150ada0f4c3fc40298052018c0fe8ab9002a2a040ff82e283fb00a446981fd002a0fdca8b89bf072a236cb8e49bf816a2d9a4cbc419082a308a469c063005200540fd88d292bb10543fd48d385c62dca031c02900c60054540860323e203649988ad080c707ec014806315a217dc00a87e91501018e00a802900c60b8c5c5406380c600a400f85f70baa182444887db111e460400a87e911a61f44a5b8b66920f541c5c548d3932e2ba2445ca812a0a29b2014c0290c06018c21581e901b220cca8b801514f61354544841d0fed13a605e8e86889b07fc53e4029805207f4031844d0a9213a40fe80150ba65524445444d8052174c0fe844c805307ec014454982ee241a28dd4b716c900a600a86050db659fc28d801500522dec2fb88d32dde16645ba40298c06174c8f8802901b2457c44788610dd2257228dc0150db6035428d80bd1979146e00a851b15ca1c445bd451b80c600a44df8549111e46042fb80150e2252dc28d49bf8a92223c8c085f702ee18f61d3863c937b014413c48d391f621245ab451b91f62b8a0f8c6ed0f5d018e03181f111a6146c0fd8a9091a707c403181fb15a1146e0f88063002a07eca318a8083e3018c28d81f103f62a620f8c51b00c6234ca8b8c9b01b207c4a1e8a8c83e3326c06c95170c0607c44de84550bee1ba4a2d87a711de52dc2cc8ba8937b50f457a451b91a626f464d80d90fba005428d49bd83f6018a4ddc1f514c926d60fa8a748f7f07d4530451ba9ca2a22031c0630f7e146c5e34997a7ea2d6a3dfc6050a4a26d228dc0630a3617543748d290f7d146e2fb88d3083e1bd43c588ef0f4e1e742d58c9b01b2146a3dfd517174d018e03180bd0ba6265a031c7bf002a2d542fb80630a911efe46987bf29ca00a600a97430c062bc422a8028936b1bf43769014936702ec05e8ade92771ba43768a988d0b07d434243cf872e0f3a369c9ff0da50d1e1a3893a929b102c4a646e388421b8a4d7c1f52e85233e00a813a897312e44674645851a19123f9c4270fe5093e2e4824e8aaf10742ab4999880626624a5c3f31295221e2f28886912f00f444b49ad83e645a2330c4ad0cc1269620b8415174d268620b8419178d263e1ca898e933b175c2e98afa86ab0d5435b95aa932f23ec90d86cf0b5e41c24cac4172c092646b388b02931f0fd4b8e46cb8e1a1b2a4c6c11317c5261e15c81e693030ae40f248d3802a234c0fd81ff14fa2ae4a728a8e91a7005430282ff2b45222e544915716dd21a644f8b62896312c4469427d84ee09f4023809c8b071d7c2c1474f8dd234a236cc1471e411a5e3a7869686eb19fc36c4249851a0924434837485370c9479b424785f2222c123829a809b0be41468407009925b6123888a92d759b4be7439b8a62156c1cd809c815b0a3c056455b8092)))) (q (q (ReplayFast.packedGroup 6 0xed421291e7149a565c09d840503ea175c2f995050c122d545a7889108920e948a78b4891e34f1449c8370908b5d9c422479d877a4f1457b81f50bae1e7446785f314a11e76a838b4a86e32c0c17a8ade83a3030c0e88a8b03f62e8c2fb87e913a22d1a0e8c79d018610140e88a990baa17dc1b88a6303ea56c43048a77111e22444679181074a28da1b8c40500c60dc409d41d191e227440fd86050b2607443e882330bae24048af4233960608cc56f4901911e22448c087db2a262d54a5b8b4891e31014adf806314651e7606180b50c372a3c5dc81fb13a617dc00a87e916950dc6adf828b8b162a4a121c24305150cd653881b68187030c30d80b506e2005449c8be92a2a24043ce88f1160a219c2eb81f50c1108e611c833502b64fb23ced16d10b22f8238ec71d0621186e061861b2b2e0dc409d85f30f961e740fa8ae128c62c423cec5070bae54143ce8b628f9710943028409105a1b6c29787cb0b7246b491095fd0a4a4c748d98efd2026069c0758e508f9710940f386050a4a58dc8098ebb24c603b40d38e508c370dc405a8be928c62d5a283c7e915c1040698588092365030e1b880c30202233c4dd8593145904068b687ca81870dc405a8a5507820dc406189bb145a1f2c05a8a55084a297428381010c3602641b8860512a9186e13d86d3028e11a42669575274205dc24a410193760404516450781860dc44dd8a2d14ba1f2c2838a490da6011c17995b30b32186a524c745028e54747a897ce8a0f1d144dd8a2d0c0a149c52496a7008e472404e97990a0d25562cc85930c3607444aa81432e25186e585861b16b92a166ce90fa94bb0dc44dd8a2d0d4e04062ce8a4881870dc405a8a55078202d41b88a550812018c3e592231106030c2f791ad0a8204ec080845714ba09ec9d193ed00fa03fc18e81788a831504538d6bb27d91f2e4ea8aa10f962aa2080c745007e102421292230bde220cb1b91ad04520bcc2e08629020215640a44a5d8d32164c554841f0dea14b24ddc1fb137529265248bf094ab2a744e88be916ae1b1c2644a5390065552528d6392f3522162ea86650c121adc44888852cd9074ea489555015e074a4a1d5b115052116054802a8c0f07c45c84371816a0dc43038943127221142129597027617cc8f383bd149a54142c58b9092870dc405a8a510c0e05eca838b7b002a54540fa85d70c12224c45b87c5111e21844a196c50dda305c28e80b30e12550c3834a518c0e21160fa80ee8c0f181c21295970276479c1da8131108a29342c58b3e908b24e409884252b2e04ec8f383b5108a2936b408263235521162c5946315d504c61da91b9278a04c4a6981af0b725cc48f84607908a2ca4526801506162c94589914f11de1e9c3038f9b1641181e1858b13229e23bc3d386f501ba162c5018b230c0e2c7a526d46315c92116098840d087235bc09d858b0b221784619437186e202d44224a4b8d6e1322422ca4b149a29a4560884522da518c53e4a4d9492292c59489d32dde16646234a4b880a29345258a5100c656fc09d8a5310b2162c5654a53ab7e45b4a31858b1505294621284c90d8e56e45304a4f8a161704b1b4a4b880a181453a95bf1472292a526ca4913aa10144e98015148e59445784a4b83a2018e5238062949307ec0774a478bde46b40ee81da948b453c5554a3d943629f21b8ca3d13aa175c0fa80ef22be0dc45684a438b8257b251ec1f50bae457c44988b71122461c3ed888f10c203742fa8a3d080652443c086c10dda02cc60b8a418a3a22e43844a3d83ea175c8af88930f8a22448c387db01de037430d89d103ea175c201859910ae1c543c0877f05ba2e44057810d0d6e1c845c18469039128ee39b89be9473164c2c58ad6946f453c54642d988160b6251ac2e314ed28ce51985930b322f22519ca930b162a52518c3f32d450a3e1478edc825b14d409693fc945f07c45784a2d81de2aa2514cd9d260d288e06e87c6816b07fc05a46d58e863b32229caf1229e2b8a05ac0b508a61b541708ba288a70ef4511830b035e0fdc2ea88cf0be647ac3048453082a224457a87db230e457464e810d0e422502513c5d707ea47aa185c40b077a10a41838cb7044a0a4416742d9877a1cdc16c94550eea1dbc1859740835f04c4a6995a1018e03042dc815b03ca5cec0d740b583fe02d436a82e1153102d64e886d50baa0fdcbbf80b516a9288e302842d2dcd28765598add0e862b621fcc30307f220dc50e88152eb1245e2f58916943b20d441b8829230e5c6a18ac5e32f7d0a8e14186c705460c54168944086331adc94942a3a98e0c64b8382a282170f6c08549f99c5a3fa40c88f38863f0c7c4fc4a199e0e06346e94a179c9e129c7204a1580a611f2509d25903cd28364dc935093e3003c0a149e9836e0d140d849e7861a049ca3649818c0626024d2d6d9296d25862988964852b0a54902494b836e22c604387708f07235ca87448f88324682222c2bf0371110e0298016857f049409a802a809b1114506848f2b3a03642219517084a0e143c18a6d155e2b4420e84032662258454086b7009a0afa3c1d59d01b20e14458878f0d8a1f744d2878291630e141848a748887270c221813b159622c42fd838514da1e3c2528aa127762364471918122ce55f47ab8a910172463c54048b188862b423c1c30914c5) (q (ReplayFast.packedGroup 6 0x20cc5e0431797223184a728bcc85432164a318b8481af0eb406b81d7046a20b415081ff062e175431b43ad83ae08d43038bcc85432ecca318b7483af08d406b810b124204ec09485d505420eb41fe81d70a2217d430481ff0b2e17448a789cb11d517464198b688b2f042c61d851788124822288c88f112246048c3914f0f0230743678b68875b2d744198bf285432e444198c60846b145c28887970b1604ec06b950f2a1a0f64afe85bb2a2e565c49980b50bee4d6439d87b30f11075e8d4816507620eb42dc812f0542075a085c73d021605743dc815a821710ac3f281e7024608d42e0810a8a2f144428b88f12b2e24846208b7b29ca2ee228bc1291392162c09d950d1242104c05a81ff1afe10d2288c0d70bde23c4a87950d12425d9c1ec81db00160f1479343ada352059433e42bf87e22f3411b8ba8826b1ecc8a740df8fd22baa06bc0df2b2e035c09a816b06760eb20e5d7671b3a052c0d940df857e035c09a80df075a05ac2eb81292a0e457c5c68b5d111e22441fd91810fb6453c0e58b69021a05941d481b2875b541c5ba42bf857e04ea18bc0ef169d0afe2f980d7026a0afc0b5d5071721035e09a80df15d62cfc0b5959716461064b028835107a460443088671a861cec2cb81670856035c06c915f0b5622d428b416b826a2cfc5758b3b02d62c8c2cb80df0c7610944479181229e2c5c0b29511297a0c5a0b5c13516762cfc57581291616037c20c816b2c0a2c5c41a91811a86165c0b2873b075904d606f85d1026a14444d888f10252565ca838b568a2304d406f833b0ba204a4bf2974b2b122d8a09ac5110f2e04d4169c2d3165114463cb880b016a0fc42e880df0a21202e20b841916050eb61d694f28f2f2484478431787520c5c1c4471b9652453c589416ba29e45bc0b54597a8c62bf2169cae528c62bda11bc391091d07f6a0081fd15f5037e2ea81f501be2cfc57581f18dd2210206fc0df026b565c47840df8b1604ec490951701bd04ae0f88b7a81bf17d406f8ae516522bdc14186e90b16009c0958b2481bf17d405a97ab0f2e04d447788f3101e22dc41f83f108620e4457a8ae30dd61c6cacf828305a61c2406f8597046d1e5e05a83f12f562bc458e8b03072210c441a880b0e3603642c5950f168504d6a0089908253236c09a81250252275422681ff13c504a696d95bf062602d4094813b03fe07ec2c58aba8a3752dc603436d8a362dea09ac135278a534c8dc85b9077a0c4c05a842b117a07a209ac313016a04d439b836d0f2d21fe0fa81ff164504d60928313016a10aca86813510fd23ee0fa81ff1651161e2c3914e91b70c4c01280b4918f07ec4da48bda6de05a243fc13b10fe04ec2f98a1b11b246042c59505167e453c58b487f8b1607d4575484188024c7a3fec1f508a504961898125016911163628b8a86931a8c3b8433b8bee0afe20c8a268527541c589416981c2038c2224135860e05941d181692a22038415f81b2824b00941978605052604942f087fc824b049409a81a70fc90a4e197842b004a0ef430281b9036e049409a815b061e0a4c0f485c506761e44bda86f286770d2419d47fd8f221bca2bec1e905264c020a9c27f04f6054c2be4797885659aca3b87968f27026c35381b711625882331cc41229e3022236c5ef09ea0cfa228c9b7145625e445e432f865e181423683bb08a111b6236831305f602d2236c66307760cbc30284518f221bcc35389d8865f0cbc4ea85f5062602d422882f1053a233c2ea8609111e22648c0883f10820fdc17089010869114619789d508a217d4236844905c227543fe446d8c0a14944ea80290bea175409d86db0c12223c8c08d0b20261b8c4638793229e21fa228c5f5062602d42368293051a0cbc4ea802905f604ec2ea8609112222648c38451107e236c22483f70f0210d420a887f8d8a2aba228c313016a0a3422847fd8f262a221f3c3e707d91e4e4ea88fb15a1198e18993d1016911b619786052b450cbe1dd89431a3a129418980b50cc611b4094832e8cc710ac146840b05ee085ca71887f2c8a57d433196c288db1bcc2368451027511b6353842b0c0617640f3809908d90cbe30280db065e0b843fe432f8c0a036c51c858b0b261064197457d8f261dca228c59308a111b623684cd0afa1dca4a1c313016a181401287909203105455a48c794f6453c5444841948a2b023e5c6e9188d087610e8a5a88a3162c4a18a6e87cf0f9c22846ad8d5a5c320f5c2931db904a6215812929fe0c3cb8f81ea8eab18ac31387548d631ac436b479d8d4e09fa197c32f150511263f48a7c88730a0c4208a1a86175c643b841d18bae174457e40c38fd22d5205ac1d1018602d41858b9b2b2e2e7c2f9843915e6175c0fa83c317461824447889123021f6c8a7871517320434bc84439818602d40e8830b173610e48b68239173a2e8c06c88c6887302d406181d106162d1c21c950715e510e606180b503a20c2c3e58b9a86171e7421c9597027604c4224830b120217542f981f50c12223c44891810fb625548a7857b174d25564d78bc6920304c4224830b15f62bd458186c52e451126224837088731e745d885d317720ef421c8015061606bc09d8ba512662bdc3a181f51d9910e65dc85f7169610e4a828af68873103421c8d6f176623c62c5813a8f3b1e7447889390893) (ReplayFast.packedGroup 6 0x2ae2366d16d0059094657b8baf0bae5ee42998469021a02bc12846b195ee0fecb5740298052005401646ad805a28d2347c397107e1eaca5489148cfb57645b945b18be617dc56d420d81ba0a0c10685b08ce3227c08a898c8b67494c731807b03c50456088811516450a861508af68a2b16cc28a4637909229b2315c8a10c1107c653b81f1153111c605a973d17650ace159832908e2507c4b3460792662ee420d8c108ba30fec44895cd1131165e37c8c408b0f311c5d987dd18750e8e3a1858685130e8c144457d8dba2862296c5db290d11b6adf846c80c7102403142ab807e0aaa282c62b140d07be0f7898e89fb102452344f78baa0132274c0b5174111660bd832e8213042438e428f818a0a3a227c313016910f60bd89d4882313dc34743d7925e05221d6c6e90a59080e01e820286e31bb45814317aa0615ea188c60911221f6c8c381d312350bd64d58006812302448cb802a85e717dca8242d385c22d8a150c0b52e962eca0afc15f13cd0a6e99a814a85272c1ca898b5884a359b491941298bd615742af853501af11d4366402d805a078406b802d0276180c0b39387127a04a414985d50e761d4c128429381ae00b409d893d03ea07fc49082d284a32624766841d05262d920f0d597027504a6128802d0276035c49e81e10bea04a457841e184a200b409d80d7127a541c0f0425181ae00b409d82378bd6180c0b385310b024e1c489877909b24f52094c5d702522e2c5b181f502a719c430440a58f8a03c2016c0d70c0a00b405295990db61e44292901b228207fc0a981eb8d8a2dca0a9c6c72281029601686050a4a17cc09480a50baa0f0c36d815303ea18247f2901311220dac2974153805a029406b81e1078608dc0a98165235254442e085b901b207ac9988ae90fba2b7a11bc1e1075a453c475918708b25d3c57441e195e220cc59c40a5805a181429280d50be602940fa95051d0e02ec48387e116e5029601686050a4a035405281e103fe25ba0f5c1b70ab6140a0f0cb2115ca1b2405e86e91d761c1475e40a581aa23ec57884e9167100b606b8823014a00b42eb80d70bd618148af88910ff2461c48d80af2aaa171c40140a583ea00b60f080a5005a07ac0b280d70c0a0ec430385032dcd07ae58e8ae324ea2c4a052c0a503c30f0c06b802d0c0a181c0a981652a2206dc28180d9062e026c99882a082a72c7417a8ae2814b00b406b860503fe2c4c16981650762181c281402d86b2035c0948605005a0f0c30381eb05360bcc052846901361a9c13d84950999029614d802d084a07acb1780b50c0a035c1e1860702a6175c1ac85eb0252149c11b80a527da06cc9969760814b0f0c30382f30a4e001c033873307f610942b2815d02b6398c38c81e1015e02940e7943506461d5c877856721c507862f582510a0a07842a940a587f602bc05281cf07da0c8c21e90f0853707ac05a802d084a58bc30280d70786181c1ac812905364fb40f381b72ece4cb42e085c500de245cbb197cf015213f48e4953906220fb4be6843d06e10a6e0f580b5005a1094b17860501ae0f0c30381530bae056c20891e907be0a6cad9810d046e07d4bdc429b87f6175c2f581290c0a149c8cf8007046e0f5c0f080a3128a0a6c7a4901703863afa208c60501ae00b41e1860702b610940f5962f016a054c2f5841108d21e4c527855888230fec21285d706b217ac094860500ce149c8cf97cd087a08dc1eb81e1089d0f5e0f485c127fa5f3c0868473039e02bc12842378bae17cc3ed979b06b21f643f1918111ca46fc3fe41eb8c0a035c01683c30c0e054c2eb85f30a0605740ad830f03d602bcbe8402d82a618143c8802d05fe08da016c0d7085600b40f180e301c20acc31b402d8252035c01684110c0a0d642be83c50c0d0dc62b286052c5e079c0f185c1265a5f3cbb1846909f2228c7bb8569216508de0fa8fde805b18143c897b5078a1bcc016969e82a7035c30283ad02a60dc411b8425078658bc5178607229e23ac8c3859703d217042e893ed0e42056c9fe81a707ad17462ea89188b2f18149968a4b2ec50f5e2f5860503d217042ac867d08e60946bb186b11db908de17f82d307220fc411b88fb07ad054e06b83ad06b2159409486050b2e0f0c303850302a6174417982508a071f9409381b284a310ac302815d2ada0c3c0f485c12e22149c00382fb1e5a0c8c84e41538c0a035c2cb83c30c0e10ac1d683590bd6159409481b70372058c0ae815b061e07ac26d81e90b8219f439782f304a21ab428185270d4e054a356c2fb0d5919f609497cf0e8a13ec003867d064a3bc471580eb1fc919f680b8e5501d63bfa303c011001e04dc23a835d0652149c02190668b2f035c1ac81290b2e1044303857d0fca049c31bc3c5036515f6215815d02b60c3c38c857c8c0f04a406b84110e6610ac2f586050022004c007813708ea245c38c85c7277e1b5c28185e10a4d165e06b83590aca14442cb85d18ba21f94093853527f91746215815d2ada0c3c9fe85c103d1165e06b85110b2e1f9409381b08b2f035c288842b075a0c0c0a7815d02b60c3c0f581e9078a1704be7846909f6165c97288fb1fc9165e1c88591163d144609b84750abd0eb60948b112e4a2b8218bca2f16050a862c88ae6846b14c43c141d787e208da06bc0d703ae08d418b82a1169e))) (q (ReplayFast.packedGroup 6 0x2cc4b80872110e218ea094c02d05c60e341cf84490c0a1e4439683fb0bae07442c885f300520a842f584590c12223c4489181230e246c8a7877f0b8222142a78c0702ca1c8409442a18bae07442f982a107621824447889123020dac0b28f830ad647b2224c38d0bae07442f9802d00520c041c6839f03a217cc3028791089210642e8863488931a142eb81d10be61814304888f112246041b5866307625a121cfc38d0bae07442f9802d00520c041cf838d03a216442f9844908b21cbc61c44598bd6175c0e885f3062111261c681d10b1617cc3978c46862311a4188439f871a175c0e885f3005a0244014862b0f260c0617c840706010e360168029071a1b94302879107fa175407785d503a217cc0488609111e22448c091870e361dfc1d88721289647b21c6c1d10b2200a4016809116621b941fe85d503a217cc30287910c1222448c3835d8efe1c84bda428b87620a2a1a4c5930b1654145414153812210f40a942a183a2162c1508c0a865f00b4171c4070b6a00a216ec3ab0d6a00a2124c40705f2092435a428b82ca0e7c28140c3884e0a34203898b07da032c062830d061e25b4015409181220b8414540918186024422c828b0bee164c467813b00c61fa45ab428b8186024422c843d22da0b8c5b1423381c25c7a061c09109da0a2c06141fdae264a74b8040c387fa030c04885990baa17dc21e85930b3a233c09d86f30a62182444788912302461ca92877f0df6146a061c28b0186233c1718b7a8187164c048c23303fa030c2fb80910baa1fa43a78a7a846707f40618091065e233c1198a9b0baa0a8620e86d48467233c061809122da17dc27b8609111e46048a78849155d07f606182e10122030c2fb8233089207f401482a108122152150c091018617dc11984490542018c09d42a181221c14119d16d03fb030c2fb8091065e13dc3048891230e07f404884f7018617dc3048891230e08cc51e828b803e00a2119c091065e00a4145823315390a2e0148091018617dc36b823385f2152a0fec0ef2bb62a82061c091018645b41718a8881870244197875315510246014866b005900a605a8091086600a40fe85d5016a0ff431d8891230e1dfc390888f230202442cc8afd1606030c212843d0c0a1bf411986e923da52dc4678015130a1cec57a871f07560d242938af9090a16cc89042518e4225920fec0910186018c4e940c38c0a1bf431f80290bea07f446780c283fb164c048c0290122074454a81fd00c6298c2eb8a990dd234a450241fd816a00a4048856d03a3233c0164091854209442f98029016a181437e80911532298c14586e90bae0fec39e8d290c122a341d588910fb6461c1b5877f2f7243b4390810d2b66149a048c2a104a210942f980b50c0a0b740e883c303fa58bc04885d70c1222443ed91870a6602bc5294091878600b437e8029016a181437485d507fa556480a8d290d6e149c57a871d06ba057c04841fd805217cc05a8605133a149431a8fe5111e22448c0886106d607f20e8c251084a0a8416e86fd0be600a405a81d10786182439988910dd20dac7f542dd8be600a405a860516060b742eb860911221f6c299838d015e2f1cb1789832ec50a8601486050dfa0a8437490150a4a45b435642a184a200a454c95990541094635882e10d6211c412846b188e217cc01480b517721cbc5814471805202d423886f90adb15b454c45b18b162eca238c029016a0b7423886cd0adb5d1c547447185ba1814292856c85bb00a4150c58b17990a2e014828a84a30a8416e8029016a17dc57b85d50c12199444886b70fb6164412842dd8052267416e42a1805207442fb80b50c1222443ed82a101df17dc07742dd8bee00a405a860911221f6c35880ef88321c62014c0ef005104ae0b2904e80c7565c0314029816a00a42cc83fd0256164c467813b02d60b74219c82728c90b762ea843d0c76224444980dd230e1f1416e877f0df62cc20b5c16b167d04ae014843d025613f44e9412b816a0ff42ea8433119e21ac09544338b2600a2080c4250bde102491191ad11060402014c74508e229d401488cf2a0e2a22014c5f308e200a43a28a7508662b0405a973d15ae0ff42ea86050c1222443ed918706d61c543bf810d0e4256cc1e09618886700a423880b50e8a29d4b9e8ad70bd6175420b85d1086616c43044433816a0ff41898531133220dca928927086511c60168939016a11c41fe87aa88e31d1405a8471165100a605a83fd0baa1d140148153027617cc2e9886b0f25174e49c802c82a7174c0148a7515a216c40a945d38bae174c59c479396525c3c2eb95030a651d1605a85d507fa1d1437c87930f2e1eae2ea886a8f2f2b0491180af22be5404b6247938e8a1be405a875380522b442d888488e8b02d43a286cd15ae162c9dd8adb11ca018c41f8ac1132a45b45444745816a00a409d85f30b162124630473d887a02d4548868514c51cce2c58afc8e330fc48f5462b8bae00b446785f30c5511c61fe85d508e200b446785f30c0a1ccc2f587188e6700b446785f310921ccc5d84471805a233c2f984710e6718ec06e86ed2ab2223c4498857182e1b0443088b701662902397c5d50c551c7614780a32e991c668af955911221adc3ed891b0a66171c3ff47058be6162c3f48a828df348ec01646f38fd22dd236bc43d1092) (q (ReplayFast.packedGroup 6 0x10c46c685ad07f100b6031838500c653ac01680d717362e8c16694ad168d035e031838500c653ac01680d70bf60b3406d8101104625ec2fd95850d8e2d742c68b588203107c297943681b7107c5ab86c7286d035e03194eb005a0b34b288b6280c70054016806309d20ef49e291b9178a16e42e791a9026206bc5d58bb716a62f4c3a195f907ee1b3c2fd929f0f11018e00a802d00c6035cacc813117b62ff460280db0bb6453c5b088eb08021b1cb2440d780c6035c1de93c529a606bc8dc85b90b9e040409287212d0e515a092c3f7024e0494094d5f70efd040600a93c50202313206dc01522da21645fb40d7802a00b40318c0517b6106c06b801516c2518c60240d7802a45b45fb80dd2805018e06b8015005a46a403185b90e7646e45f38417002a30142fd80dd0dea1e34477880f0f4e4cf47cd8a5916c100b60169413070a036c094812b02660afc5d9412981b600b41c294130e5604a49dd88d911be460440b812b021a05341428bad295a2d220a6cba5229e2ee206dc02d282604a406d814d025604cc0a981d7295a2da20a9d6511721053606d8129005a504c9dd92ad11b24604b46965116dd036e094802d070a05340958133188e17ec06d414d805a04a41c294130c024eec46c918106da16340a6874d0a3630e20a6d4e50b2d04d681c81e707b257f2095c5e90c02235415781d882530b34016c0150e260054016959917962f4c06b81351755049e00a8c672dc22e5a031d1a90b720ec4a8881650852018a092c015184253945b640b585061e82031c12b070e4e4c1ed930903b500b600a83fd0e26566406b80b5024a17ec8a788eb230e4eec031916d01ba00b2092c015024a59445cb4125802a1c4c8b6823918ce5b5406c8642816b005461780b5184d040661f96f716f1023624f808c81df1bf464540df8d8e07aa05ad6d7277500b600a802d18d9018e00a8c6d2632317a016c0150caa2e3a014c1bf002b00a40ff802903ea00b403180df002a07ec0144015802a00a446386e90f5e4b743df4015805207ec212802914ea17dc05a844f115e298c2ea8605141655f4a3184c914da23ac3df86b7230e00549dd877f027629bc39085910bd629ac234871d1486156206fc063005a4b6c014406380c6007c01481fb005a2b0437485d501be45b44208a7c81bf00b4302879115822ae429286c52ef20532031c02d01be00a40fd80b507fa018c212844f0baa03bc8b692230bde040449f80af0b8204940f8813b0baa500447591870efe1c842c8855908d2518c53f4125953210e454440ef80c604ec05a83fd0b1603bc0928a9115265f640578784824b018c09d85f300520494bec80af0872282c1e98a80824b4c6456540ef9532242456840df805a186c09280b507fa00a406f916d03f603ba092c02903f62b02077c02d0052518c22640df8bee00b421e8ab926322a3a06dcb752a322eca016c5d30059035e0b283a9235216e419a9220805b00b400a813b0baa00a4302879101ae2ca406d80df01de47b42c588eb0b2221fc8c3969f05b211a458283fd0f021dfc35b87210e3a157c28881270f3503be06b802d002a04ec59480db0dd218143c8873b0e862c4ca88812b05be0ba486a40df96521ba430287912ef62c8206dc0d7005218145948791005a005409d85f30baa2bdc05a957d07fa23ac2c8918706ba5a7a06bc02d0cd600b48b6923b002a04ec06b80dd0b61035e2c5858681870a3420589c504020af2014c1250051024650480c28053036c06b81290e2217dc01485d501de037c04895b10c12199453c8b5b11221adc3ed91870e2a524424c810d015e1c840e484690b3a0a4a06dc0d702521c4401480df119e274406d8aa08253035c2fb802901be024428389d114c9035e01480df01222c4455495b113a22d8a014c32f01be00a406b82a102520bcc0b580db119d035e048802901be2c445f48aa92b620b4c21e82e3119d00a606b82a10e22100c0e885f3005a175407780df00520cecaac860917c21adc447889123021f6c8c3914f0e2a524424c8153021a02bc390815f039211d44e342a181be02441708b0481af07442f985d501de037c04880290c0a2c445f483170cca289c5fc86090d6e10544488bdd0fb6461c0af81650e2a524424c810d015e1c84bb181c90b86035a0b5c33b16ad04a621e833b153903be06f8029025217dc2ea80ef054205ac3f4830116b903be09485f701be024458580ef0a0d0a8606f85990b160744467950514f105ae19d8be282a70cec5ea412981be02445ff8b112b622d8c077c58b119d037e094815302d6037c077813b054217ac4cc8350854303bc467973d0866541c54140ef8b22164c2fb80db069203bcad88a7e81b716442c985d70bee00a406d80ef06760c0455b40ef8bd6175c18840db8aca175c2fb80290c0a0cec18080da81bf05ac0a985f702520ff407788cf02760244150859901be0b742ce87e915cd0b762ea97010e42264a06fc09101bd0a8604887e914c103be2c985d50bee02443f480ef14c21824534888f05ba46048a78a6682d7054c094816b0d0a10f427b85f7012200a444586090676224434186d682d710f42fb80910c6d054e094809102a60a84b9e82e3119e04ec0b5862d2a0e5e52171c5d70be6164c2c88a39159217ac18842a182a60244b758a750b2616742ea83fd0276) (ReplayFast.packedGroup 6 0x1e2a0c8c19105fa0bec00f8adf0f1e0c240b98b4c832739d40cd8ea883231e3c17e82fb13861804ace801f084a58dcbb38d9d1b9e0644bf086da83231b1c8158ec51ea626cc0e18afb02e7179cac8415393e637dc74580e71dbd041631396fc819b31c405c8b38816b1b1c222402787d200fc1a6401f870a02d4212801f0c06009cacb84fd009a1154a8b844f084e1864adc833a816b007c27e8027070a02d4063c28329ca096205ac0c7003e0e1427e8c9b020a0dcc05a9597009a164436d852520263d1c0c88e50818f007c1c284fd193604141b980b503ba01e62c886db02a5009e00f860308aa326c27e9597070a10240138079016a0dcc05181d5261a0bf40824079803e565c27e804d070a031c03c80cd0b221b6c0c981dd02a71494728901301da3aea082c0e1052620cc2b640cd887e00a2063c01f084a180c0f384fd070a23e406385251e61031e013801f1936036427e9517070a0be427b943d052502d6022804324c5009e164801f19360364212860303ce115427e9597070a10242fe86f51b3a58dc0ea930b126e2164adc82e0803f0e1409d802d004e007c06380cd0a960c4400a80b50b0d03360a9801f0276009c1c28105019a13da082c153018e009c09d838528c60b8c4d3858f070e56fc0824153870a007c063854104b10416a3182dc819b269c27495bf0b1e10ca063c4250812234c8b6801f032e10242128027019a007c06384bf0209031e2048425004e03341c291f10b7246b407f80c6819b076c0fb85b92cc101e61e08456804f0e1409d802d02e64fb406c842503ce17c4123916d019a167414b85b92442028c072807913ae02bc273810d06b20f9c1c382590ada054c20f8027104223ac477959f075a0f2c1ea88150f8a191c33c80f301e20674488832c8a83594413c43e782e64fb406683850b3a03643d142978a960c4449b8586819b05cc9f6842503ce16e491080a309ce012c204830f019a0b6ca0b424782e64fb421281e70b72102433995fc832f0e1421281e708124fb42dc95fd24425d9c063419393f2065c6fb81931bb1065e0cb819d1e3105ce1d58673070a04ec0b78173105e091c14b86db0b2200b402681a121d50a5e36d85912025091e0b9816f105e0e1429241f783aa076c93f81f6820b03042128297235903362128409019a47c40f38105002e0fb42df91ac819b109420485b90b8a48a48d640c7819a00a40608425018e261c09d802d009a10243f396610b7217148d685250b4e15042d8843f0b660a34071824707ce1f922d9c6fd0b3a43122d8c6b50dfa16748764541884a261c1c7819d0d6a1bf42ce85411ca5169e06685250b620e3c35a85a68b63033429280291fca10fc7e945a78dfa167480a44c58d6e462a0a6c14d03fd0816102882884af131c291406b898a01249e1406980d209c480f406984da3fac037804500d6402412b8fc70b4e127c256809d10963fec131817b1ec63dac1ab8fb100d240b43488325273600ea2d3c06b2012169c25e90148b4f095c7e3826d1fd6212c1318f632c623ec2035c67704c63ec432684a70d3a19340378677114e4a9c0358f63034e03fc12b884d1f8d16960cd858a8b43151c44b4015802a28722cfc0150e81167600a96d4809b00540264599802a1af22cbc0150c5d164e00a876a8b230054b0b411d802a04722c5c015262d161e00a8a868adb00545a9454b802a2a5a299c0150b41145e00a85a48a0f00542cf4503802a169a27bc015175513b600a8b1a899300545ed449b802a3082238c0151831116600a8c0e889f0054617444d802a317a224c01515a910f600a8c26887300546224433802a2f2a213c01518d90fe600a8b9287a7005462b439f802a2d021c6c015186d0e1e00a8b6086db00545fb435d802a2a9a1a8c01517f90d2600a8be6867700546024335802a2492197c01515b10c5e00a8ab28623005456e4301802a29ca179c015158d0b8e00a8b6c85c300545c442dd802a2e3a16cc01515dd0b4e00a8b26858f00545a242bf802a2cba15dc015166d0abe00a8b0e8543005459e4293802a2f12142c01516010a0e00a8c6684f300545e94259802a2e5a11cc01518b507fe00a8bee83f700545de41f5802a2e020f8c32703362a8a0f5c06f2c010786070831c837f06fc17b864504760ebc35381c982aa06120dfc1c924060bdc0df83db2ee20a3417b81c90a4607842138f312d5602720f0d20303920bdc10c82c10476470c32d83af02a90726163864505ee08ec0e482bb117e075e051966883a3106433341c985ee480c322823b051a028c52b970325ae59a41c082192386196c13c41bf851a5dac8f041af87b21f320b5c0750935057e00a8b6d0e862e4a0a9c01517262d4cb468b96829b0054597973d18a504ce3b0904a825f00b409d85ff0bde184ca8781672a1a2484bb383d9025e3b0a098c02d0276035c2ff85e90c26042ca8781672a1a2484bb383d91d8657f4097c00b00f652ac7934127802a2d849dd8b8e824313ec9fd410b821600b40f0410b805a04ec482916d01ae17a49ad82590032006c2ff86130242148a080c86917f100b6016810b0201048e2ed97be82030f1408088f5020200b40918097024b18043104123805a04040dc812f02460c3c5074101805a145c06b40db802a0ff45b68b8f172e1cac2ed812881af0054389406387fa))))) (q (q (q (ReplayFast.packedGroup 6 0x896564824d17e2019c11295b1170507be03385e315920ffc5f883a3106e07bc112802287472b242f183ff17e2102c1d283bf0c110df61378ac903f230e400f82e783da0742137cc5905ce30e41378379805a0dbe0f981d084df30e411c83f728260efc0bd802d03a21ef42f18315086a26a4a648c4f170620d441b883b0d6e193c39088610fb61f1445b94910bf202cc1b78bbf04de456406e851d117203d21b7c239024a0a34288882b0a250b9e11c92f729be27da15fc5bb2fa90956155804c82330cec2138119058d07fe0ff830106ba046422441ff8b3e15f415741d183a22c7c15f81ff03a22c7c15f8255165a2cc41b78a6b2826008c8a788eb230e4eec173436f83a22c7c15f8255165a163c173425583a22c7c15f95170046565c535825505cf270c595425583a22c7c15f861903ff075458341d1885a0fdc0e881ff043e545ca8789212a1a008c1df8b3111ae2be41f09463280214c457388eb11e62cac8c3883f0bb64ab4b478431160e1c841c7850c83ff597459841d1965a2cc4b2e8b31085a087c15f86012352008c1fb914f0e8623bc40781d1071e0e44583816915f2518c512893523f22b9c2d5822b0d32085c094827b0e4209920e8c42d043e0afc30091a9091e008a05dd517004711c40e88c0706fa0744603847103fe007c58a81ed155a109401181d1180e007c58a8c130d8a02ec36d80d50a463aea0ffc1d1180e07fc00f8b1483ff0744603847103aa270c5eb973d182907460e8965d1835074621681f903e62ab40988b14825b04b40b3825d04b60744096837b00fa0b9c12a92410bb20de479841d184b609740e8938908d907de23e8dff08f507469c482e706f601f4096822b029e1ed40e88603078207da0e8c12d0c06074414b857e83a304b430181ff0456053c1c7873b03a20dbc40e881f0fb623b41e481ed07450f26564841d0bfa1e221d1c6110bca0eec0e0850f0e2907461bd81ff071e306c55681ed0746179c60980bb03a20f0460343a3a6b604b20ffc07d05ce1ed4096860306f608ac0a7838f07820e8c0fbc2f3071a07dc0fc81fe8747180c9908b3114d62c5458f821f0bfa10642988557079245ca173c25b025a09741bd97210d2a1a4c23686030afe16ec1d1801f05ce184415f42e78b76180c17383398c1e00a2173c4250c0647c421f843b052e3cc4179963703da0b9c08e83388747180c30883a288330efc20c8b310dfe51aa20cc3bf07ea1fec8b98c54877f105420c8c1a87470bcc1c681f9071a0da611c97470b2d07fe238838d107207fa096d3a104ba0dec115814f071e188412d84cf025a0f4c23883a3047104b612d862106f601f4096861725b216fc1b4959d084a10ec1df8179037a4664bb34369a642097426783c5043d04b630093210c42097412d84cf06f601f4115814f071e18bc31a8c5916624bdc61c841507ea10bc41a883710361f6c1b495790606313c5f885e7077a183c0bc8ac90eca04b431bc58f18a918d61d1813a8c5f4c8458a9743264e304a315c07d077e10ec8f881bd2331188612e825b08d908b68d38669045a154c26c847c87031bbc1c0461b87ea5a3caaa87210d6e2504286810d26ea2532304c5e307ea10d4a6488370e421f6c67389408c0b17a446a81d92c4a01bc99542d385a60d241fa82ae85a70fc41fd82d2817b150405e82e08bef007c15744e589aa13922fac68d27ed17ce927925085df1b244f0429585d60a5417740bd817a02e415d40cd853203322e8c5d1121517be33d94108baf05f479d45d58a8219f405c8b20822b19c408a8b048ba737540cf8f0e8ba35f1c02997c28b9f39943818e688b7b589493545b983f2530a2dac54113bd16ce1ca8397099116c6b9e83010b4f1864276457d82260d422a0c0bb017a07720fbc11d03f23d6c0fb804c89271b1c24987808a4b30ec05d8b2289fb0d24169973d0871139e024938a894b0fd40f989eb197d11a68a786eb23ed112e23484cc86ab112caaa4353881653244d4872106a907c67068721021a0d4c701854703e111b650b84b30952447222bcdf9031a3d8a22acfeb034637e2229cf63031e3faa222c1a103123e02204ca9d0e562aea1f3c3d92ce50aae36e83e68403080415543e78afa06640c18ddc87971ba43768bc6870b1ba43768bb886e716f482a434d929e4d6a196d50d2d0632bcbc04169824a283c04a8168829314c429c814885231cdcbe14243863a52fc015422587420c1c214840b137e0a441128731059e090c40042d98dd20b1a14bc5bb25b109e6618870f163d091e20c87f683ef598423641dd85b218041238ae503ee29840ee912f0f1e2bac309858f0c3216ec576952515c5091e0fb8a6103ba2bc420c83f1072e527a0fbc2472b2e2b9416c941315c607741c883f115e21074218916f03ed091e57682d92826077422988eb11de23cc8c387a7107e4eec57589c3048e2b920eec1dd15ca07dc47588ef11e6461c3d3883f048f576c5748ae515e20fdc20c82d90c021d3457386e922e607e42188a61048e2bb450180d901ba283c56f424785b2504c5718af10dd224840b3950f15be1bf417f80d90ea220820fbd67115e1077657082d903ab1e3c252419d882a0e540fc842e832f4624aaa419185f60bf40c8856d04f2007c14280b90cba46fc2a588d911c2565c8c08805027622542fd83d10b3a) (q (ReplayFast.packedGroup 6 0x132185c73506150df69c385310f290de6b08924286e3166c011436f89a24ddc458436d8e9624a21b4c5690ace3df2198cf750ad642f2196c28d080e108c1f6431f8bce0b047078508863301bc0eb85212c490b9e0fc838485a703fc3c786a705a6069c1e0801f2e8a2764b6e42d385a60b9c179c4cd03c214849bb42e78f1e021c3b983c3076e007c4e1814685a71e3c3ba83c307560edc00f8147141a17944b042798dd20dc2045c08b004503365018022816b1b6c05a8e8b0a82033203cc079005a04eca69950f124228a203cc26f01aa026c03c426f817a035436d85910a523aea040c695010217fc91840cd819a2e2a12ac8dd2cbd09360dc86d3009906c60d882548473067c0c48de2831f068c0c74237863e1344011418f831e377a119c03f08fe48b42779276836b008c0da9000844b2844011421f890a008a0fdd53b272e1bc205dc233043e08940fd81ed023a02ec20f833a8177101c05d4233844a07b408e84c9083a0cea112c1ed023a05ec11284e906760474ba1836d0dd60704a3580dd2946215c9d588eb0d6e02bc26987db2ec607fc38a422583da04740fd82c90322087c20391fb11d651ac19d421f83da0474ad8838683f707b408e834903820b4c8b9833a82eb10ac92785f313ea0d5c0ba411582f60452089c11102262d72067c1e903ce25a406784bf0f59033ea4d89b9019d07d64dc92a283df0c5c1c8835c83c3133c236802283a31c3410141cd80fe4b7a0cec45100450506af18844827b0644b694123815620c205dc191282d00ee2f585e308061f6c8c3891b039a55542e38318804704f40918c39027a048c0118bdf03f61c8405d819d03a205045b8803b175e500447587db1282043409c821f0e290506374819d23e6074201dc13d02460674033802317be46f428d88eb230e09e4091813d00462f7c033842b2c8a07ec390838d01760504187932880470894011803b044a04f4091838d033a0744ad88b710c02504c2148ab7079a04443ec84e123021adca35920d03ce4ca417b96cd03c100ee2fe819d03a2178c0fd8721024604f41c680bb0bca06ec618957b0af613543ef87e30b6e216c295948f09c9008e0f781f50176048c09e8023083a06740e88c350e86089401d85fd071a1e2447597b306d618cc3af96b6844b06740e883fb03f61c84091813d071a02ec4f281bb043e504c11a8023186a10748a7830311d623bc3f89187101e1ca439295550d5607bc28881250dd22ebc06e846905aa511c33c87ee83f7048c09e838d033a074420185e303de07d461a81fb043e504c094802283f704f409181ef03ea30d42fd819d03a2178c20184990252590446c88e300462dc48c09167024604f41c6819d03a2504c55b83cd2afa2f7c1788bae83eb02ec091813d071a06740e885312a4a08dc10f891d11d6146a0f7c123033a04f4618830903a102ee09e8123071a06740e88c330bba02ec61a840303de504c0118129027a048c0f7838d18661cac5ef83bd0e4207d45b895d7024a2ebc3938723017630d4a0980230e8610744f297232d5a0eb435c822f138107d6091813d071a07bca0981f5004507be09e8123156e04f40918c330176163c61a40bb827a048c0f78b71017607d60ce94b903a107be09e8123186606740e881ef043e543449083e1175e50044759187277612645ef8721077a14320f7c19d03a204f40918403186607bc215950d156e5af43ec91812e7a2f7c3e8851a83df04f40918baf033a07442018c332e7a2f7c0f7826f156d07be0ce81d1077a085c196413d833a07440f7813d03ea07bc3c781fb02e601320fdc13d033a0b9a0fac1ed05e504f60fa813d0f1e07bc0ce89c3044a1b620fac1d502790536b81975e827b07bc179819d03a204742cb8111029a1c54ad887d903ea460411c81fb027a06443be968d07a507eea5b802283df07ec97b81ef29be56420fdc02903df1e3c0ce81d12b2e07bc01181fb07a646fc46c9181229e08e20fdc93903e907be0b6878f127207d40ce81d107a608e48df88d923025a340fd8191270a0f6cbb8419d803e048c0ce81ef024630e41c693310d8e0364a518413265107be8b68b70833b0674091801f071906760ce878f024630c40f78909175d07be0918c310246118c4198b70833b148c30a4123824609341988bbf2486105c3de8c4f106e07bc1199651170645b40e8891d0c12144a091c19d0662093411981ef06d2074430e951718aa0efc0914369866207bc215950d159206741b483950a92008a1b4c24d12ad06761b4836f03a210ac19881ef2a1a2b2419881ef00ce0fd412682330bc60ffc5f891bd00460efc1ca819d0ff620dc48e8c5486df0cc45c1436984660cc42318b8286c70e841b1433187ee09348b9426f8d525af2126c233049a09bc3c182970a4604bc1b7426f84de07e4564426f849a10b410f9517077e008c137839521f1093621681ef049a087c0fc826f809a45b4a568a7e849b0de409d4233885a0da40f9823302620742119c1f905e5089608691530a1d07be0f781d1044a08ccadf8bf0846708e40f781d1044a0df41378ac907fa18044e18c39072e10dc41b9187299e313c8b68b8306622efc215823312a2477c3e980af0f8d089662c826f0c6e2b220f7c26f159231640f78c390472163c4e18c5483df0df413785e3044a0efc4d681ef1705) (ReplayFast.packedGroup 6 0x567405481bd032e1a6420185e323161b84aaa88e1100a1f1406c84250c0259842bc8185151202e443680f1054a0a04041820f05f609fc6ac82ed0c56434a0dec311084a1804b3085790d6e1b1c54481858d6a28240de832c81530c4400f8a750806178c21286012cc2567454c893b2c6e0394b28918b01522a2435b8407058505561d7864507b608ec0c296cd02aa1a844a44461886e108c70c4459894611b42504377843e3f42165c1ef08b20e4c1a442a79646149420196b92af1097672e846d1c7d096e71c846d1cb506a6718846d1c8504ce2368dee825b04b477a846d1df104b621184311ded048e72e84311c99039e10f813a81a737c42118dee811b01e475984231d5d01e6218846d1d5900b6016813a8063029c018406da78a01e2030c5e50a62517c09185cc80bf12bc02982a680bb392c2118e3c806313cc26e402f9c3a10dc859400780da001c13f806d1c0200bc7b4818d0596412c2c9903f011a01b4700802f1ed20634165904b0b2640fc003938904e9001e0368e0100ba105c8218023207a001ca198e93006240fca0480e71dc901760178f6900da3804018903f031a01740368e0100be3c8c018903f005e3da40c690430b16118481e405f806240fc0368e01005e3da40c6805f2086105c00384b5207a00d4325806123ca127443c9227091a137c03bc3c50099018602f904300da38040178f69031a00c481f8417000e12d481e850d0a25017e018903f00da38040178f69031a25c402f80230a06001c81e865f00ee014c277904924e24f0c81b853d0aaa0e7482591e50e1a19fc1b385330ade1d1a02fc031207e01b4700802f1ed2063402ec4b7207a1434069403180da38040178f6900ba063421b85690b2612748258877254e11c433b8506805f01b4700802f0346018481d402f80da3804096903f0062017c81e8023099600bc8218593009a412c290850880c301b4700812d207e018402f903d004600bc821825d206e1a04099847110a2143c12d4133825a40fc01790430ace04ca096c06d1c02017c81e8023005e410c046c4bb000d017e017904300da380402f802f20861304003405f886e50b481f402f86ee06a404688ad005e017a046c377011a01b4700841703524e3c323904509f2001a046c06d1c02105c34c86770cf240fc81b84b5025900be0368e01005e3a4c27d800680bf21f49b8806d1c02105c02f90370a1e127404685652742018481f450f80da143c700405f80da380420b805f0a1e02321bbc1a909be01b47008417207a144401a864b2516483c24641a986ee40f428885a31e4601b434c827f00da06a470045118d3201b47008417099a19d4043904a86ef01b4700841706ee4ddc7918199009a00c481f8461896a001a096c12d04fd0dde03686992092192413f8511207e01b47008417096a04b481b8679271e22b49b883771e4606a60d484608a2301b4700803108c3143c026437f81461764072425ba4ae12720fdc48524321182036c0070a22131c25e84c3208640fc81e806d2076169479181fb0ace15a428d904b26723da20fdc511098e410c261903d097a40fc33b928b0a2201b481d88ab24ae146424e406d83f63c8c28884bd207e0dfc28d8511097a40fc12d903700da131c821867708e2214c45684c3251640f228dc5650ad2146a0fdc511013607ec290804d032a3e8a1bfc511097a40fc1bf8359098e410c33b825b206e01b474a84708a3755b47b441fb8a2200a42639043098640f432584bd207e096c81b81fb0ebe412a1bfc5670ad20dfc82545118a2240fc2189043209a146c3b4903a8a37144481f8431208641343ae904b04be40dc1b087d50a2240fc2189043084640f4826875d2096159c035853d0fea495c299851983423e8a28bc5ff24ed14469fb800712fa411c343904308da40f4a9c87032089143e0cf8fa2806300c421b45078ec2410a018c0070a1e40f42608030857f0afc6524031810609fc03090430a2215a47b4850702f606a47918031011a4dc4456888d0a271d6c82445118a0e143c81e8061010605ec28984c10a21144e82684830eba0782288d0430cee127499d84708a0f05ec283450f82f6141c241808308ba13340bd8759209214362a19201243212121bfc37f1ed114263ae80288a0f164c825450584120d9c95b4503882e008c82183a3207913a6a3182c689cb02ec2fb44d58bd200b488b813a89a3500421944cf939e04ea257c4af200a108c7fb44b3809207da257c43108da3fca256c5bb129e425465244ab8bfe1604a5585bb0c2512a62f29696894f41742119056856b17fc14b82b50699128e85584232169128621890a6893f41e42119076893b127c28b4465893e1192230c49f08c1123624f92a8890f127c2834485893e140a238c49f0919008e257802288db12b401140898112008a22bc595004511462c68022887712ac01144378952008a218c4a7004510be2518022884712840114419890e008a20bc4b300450fc634d802287730fc434741fb894e07ea121c429048508e611c845682d30ee40b44401822a227a1f6c3c50b11019603285ee87c35eac30343db8c7214121e9c5770939009e1ef802680d7197c03542a388020a8a1e4c5e312350efe2f488d5008a46ba1dbcf252f7608da1d1c65f14290e8600d89f0872314742d7851883df16cc0f7438da2da))) (q (ReplayFast.packedGroup 6 0x5bc0aa42a183da07e4590429d812a049214ac5e5013a0e6c4dc4287a162108c85f4285a176108c85640d381a6008c21b8ff284ff02ac051850a847f0104233423b847610dc0119108847739342118e3e845f08bc71d84231c9108be21b80232209089e84c84232135083e33f8504841b0834719843721f9083601184231c8108169ea940a8403183446841a5942a155400cc627034a006492841fd8a8e3d0a0f7d103086e38e20e9c1d30862105c72241a98862105c0d441d39cb210dc89341cf839e38dc2368e58839f008c20b91108393072472284231c6d07260118437220106f63ae857e834b18a423984dc832f0bbc0ee4113822607720c7c4311be1061688780231cad04ce0998df482df044405d415581ae0096012828502aa0bf40b7838f058e04a42768025050a106c212844122f20fbc20382af03ba0a8c2d6849282df0b1c2129179084a0abc1fe812909da0c0c01282850782110420381dd1a9a25cc2d48492804b00940b7417383224f420b7c12909da0b1c0b7972503b905be09484ed083a0abc1fe82c903220c0c49c828d060202cc1c989a7073e180c29885fd28d6155c4758175102a461c0fe94cf057504a6094819105fa055627481dc82530b1c2fe83a700520b6408782850dfa0374b28841f2b3e3bb4a8581dd075a1adcbb38281080e1a641c0410f874e108411d879f052a1d740e441098166045c0f6810f011604440d285eb02a204ec8c685590742014c084410f83da044405982cb0726590c32e974309c20dac39082e309361adc47582fd0bd65b340878531231a18b44b283a1013a149c0c7410f8cba0b8c165844f071e04ecb4686b509ed0426b8085270116256a059c1090166043c0aa812903da0a820aac1ed055d04a60f685a6821f07fc0048301062e11241ae841d0376178c1fd83030a5a1cac9dd88d911be238c414881722ce0a0419981cf041e0b440578587080e2882059c10f060202cc224410f821e045e05d82ae821f16c4150843d06a20f343ec9181296e1662084cf5b09fa07bc084810f054210f41a88415128d043e1e784c912ba0aba084c301062e11244af835c81df25ac25f855e81c70474059d73d06b9001603180050af1018e0318317002a161c00f830129720022031c009002a161c03188ef116e1b1c4ed4063a802152c19785f9000a18f200ac425002a45e40318190802b0cbc188801f0602178c212804d06ba0ff400286e9002a0eac05984c5012102ce18886e900520d742fc804d0a961bf4a00841f01ba567c4c28821075a23ac47786b704561a648c387a707060e249dd80cd061a1d5c16784492b66050c113846a802b0cbc188835d07fa007c18085e3084a0cd40268317002a52dc09488eb0e421ca43958725230e1124aaa86b90166152c05896ad08d208bc3f7938e8167461caaa86b70bd6101c17c8a09065a478408480cb08820cdc2ae40b18dea03743b688650199018e00f8301265e4f3c2c340058276018c3c7801f06020c44374800523e6161a002c0050622053c14e835d080e0b240c886b5282e0e3c4818316800b152c00296510b0d00162a586ed01ba007c18083350bf2013420185e323161adc35c83112d1a542c20f8a2510420eb447588ef050e134c33c87db230e1e9c24c839109124f3c1ae93bb000a112408b93752ec5018e031804d047e00a2031c04d043e018c054c1730051018e3c78e630a4e002437491210dfa0b240c890b2807713bc2aa4009809a0c440548ac10c0203bc0048429007607cc031403b801210a407783110c02013401d806394ea45b454481e72a2e5984b28816f15b62a6400580e10fa62b5c4bd8450807702a45608063155203bc06c804d0622179cb9e95b115ae2a240588835106e20ec43087db230e0dac01d83c9116e148429a81d3298611d418781bc816302a45608009009a490c54c808985ee0552031c0a915820c4400484e314ea0fd40318a8905e2102c54c83a51049018e188800909c656c453a400981de022407180e1085602a45608ab5082a0c44300804d0bce00240f98a7522da0c6c5448aa9124e018c395872115ae187415687d32f26033a004c0ef011202a456080e301c22ad420a80d906221804026800914ea45b418d8a891552249c031872b0f8e273456b400981de02240548ac101c603841648ab5082a036449681bb07ea0c542f18857086a2a244d480af016602c441a883710761ae43ed87c50e2a03d40868009030a2aa4181810f0409061621580c304020d4a044cab501de03640548ac1153206140448a7503e6065c41a883b10c21f1445b80f5037b2a6407780d91276456421d8390832f02a49218ac0811306140548ac11532105407780d9125a01348b68a8512761bf454482ff267a388c1f98d5b1fb22034408820d01da0224a29887510ba0c14a588a3107221b0c35d8215083218920c2c311009a14840548ac112761bf486282ff22da29d40f9901481df02a4560804d01de2a248b68a7503e60c445078a9912762802077c0a905320c445078a9905fe24ec07740a9862201342f394dd015206f413f8197030909fe18884eb0151065e188801f14ea555447088050f8a236440d959d0af2053c06c84251512041405c886d249603c4152819705020f441ea8083041e1a6417d827f0f760bb41c7975515690616188801f14ea) (q (ReplayFast.packedGroup 6 0x3f46648d151192344c1958688821300542e285bf0c2607e40f681090ca21e3c5824109802a17142df8613087e04540844119802a0f9408c411b802a00fc1f583e5058a046618c932882231b6c08c852f032e07b40888cc8823334440ca8cda804300541f28020822f33240cf8c7680435d14022802108bd042600a85c50b7e184c2e48cc919aa0684668875f0afe3384078c567027503ae0cb86db191d036e79985671e55035e3f380b0818f031cb508de4818f06640c68f0a817b0054166838c81770054207946e816713340ce40b1a47a0052052c19f1ecd01b6231801480c701d403894aa806b087c85a402f805e1184853402f88c2008c70d40299c3a105c01797bb2181009620b90b4803f059ca2f401581ae009401a8063003e00a41898015016614c402685eb062e180c18894b711d6461c03685870d6600540598531009a17ac180849904a2244a036c025006a005418b94b701ae007c4748300806b005406b89390282055401a81910176565c09d932f04b20374058809b018d00d605e80d7078605040aa806d127200a4189844107ba0294041803501b609642f191bf039605dc47186e10b3a459c1519177076603841948118806b020c26f80d7078624e40148313004a03640758fd31d2e149c27d8fcf037200d40fd853d0e91036e05280832662031e0a0815500da035c49c802906260b8c20e94b70dd20eb447588ef0d32565c8c387a70276049c1c880cd0906112a052c14102aa01b406b89390052565c09d80c7014a4cc40af82e301b647b420e972311de1fdc35b87c509a65d8c05780f0814b01b406b893904b246fc0bb80a511c1031e06b959702760f0c05e844107ba05040aa8939005203640f481e30be2053c063825923e61b848bb859c818f031c8fa82e2818f03641fd81bb06064b943a1914f25c623ac115811b230e0bac8df856c817b109406b40bba65e0b8a036c0d71272164436d80290376070413780bd01aa3a840c88e8b018e27f404d8cab0dd604a4a2982e08053035c014802500da02ec0b9854a817701b401280bb0b0e4cbc00f815481774f3c014406d805224e40368155027a4cbc00a959705c604ec08488ef01750426014813d2b2e04ec3d381090136037437680cc821322dc3d3880f005224e40368155027a4cbc00a82e30836565c09d8425076a037437680cd0e120b5416b869904560a0413d83470bc102ee8a78258805300a4012834906ba24e41c3810902aa46fc00a959711b2132409d918101750426014801f069100a6014842d0f2103de04580f68177453c19d402581ae009405d811d003e05bc084811702aa04ecb2183cd2e861c843ec8861023a05ec0b78f0f028e00542128a0d03ce4fb47ae85c101b20544094844f0dd25bfc0664109832202ec08e801f022e0554012813b079a56c43ec91812d1a0bf412c4025804a02ee0f6814102a9009606b811d0176180c00a817b084a007c012816f016614c4144828b089e590cba1872105065bfc084428b8a6252dca0091ed09ee064439d96432e860a342bf853f0e4204a4b7f85f28513047400f84e5004a23ac3ed83cc8177005406b801f004a02ec0f695b104b20b8c4d283cc849331f40d08c848487067c7ae41a3834633fa108c243087204c459194131816178c623841d0bfa09242f387cb2972239ca5b8b750d6e23ac47787db0f4e08440868715076602bc07487f7019a134c621850b05a25432108c4390486504c6058c47078a06e4b41829d0422310a124cc47026230ec2928784848710e40988b230c021d341848c3a84834584a48421181622eca0ffc4170046444a0dfcf8f0ad644d20bbc0af0172488c0aa416580e20a52094c0150935043e87990e1085e43a2071c64d0421024679584231e51022604481be802b035c08782fd01ae043c071877d027605dc00f81292e8624e400a8a3b09ca0f343ec918102de138435b809102ca00a41d596cd0dfa1c744c2831d03fe0b3c3ae866e82cb0a4cb468282812302440df410f81ae0594087802882cb035c00f812902ee56c42b6825901c61df41fc85fb01ae007c09485e302ee55f408e88eb070e1f6c9fa8165000907fe120824282cb05dc071816507620a2ca8881b703661bf42ce80691fb105de071877d085205dc0b283b1051654448d481b701b2170c037802d2366055406b89390b3a100c2f18fc10f46462c40182e083971e8c12c417781c61df40a0815502ee07b400241779eb6050600f80d681c700a43c88429003e04a407181ed2a2e00148d483a92a2217140bb83071dce101437182890ac205020bbc0e3003e04a40f69517000a54441d481650052072c087c2c90322043a071c01f02520474071893902ee56c416e4177ab625cf41c340e3803e04a41d582ef02ee4ec40ff80e3003e04a4177817707564ec417681ff823a07fcba195b10e2a113416e87d90492460416c42ef823a007c2cc81ff0252001409d82ef2e8656c42708715089a0b7435b87d901224604b46843285df007c09482ed823a5cf427242d989a2109a168d22d07cd0b2e2228452858f15449d442c3ace21ba48fb42af855e0aee3af8170855f426c2b48f7282e30da419841358bd20f941ef845f03b1033e2f48601026903262f486010192002c27985ed01fe05c422d80ce854b13bc02985552e2d0a8e215961e82df) (ReplayFast.packedGroup 6 0x226cb12801305890bae17f84588297052c17c40d581aa42ac0118e1e851712bc3ae830b099d06f6291828b0da24fdc145828912c60bcc3ae92e703790a2e36882eb049a3e5c2918237041a1d749b2942d05150c1671885671c790bae3b4852303c208dc182963a826704cc20b80231fed063e20b818e85ab407c20b8df8837b04d409d81bd005a0bac14482d485d7087c22881bd05e6083408e91a90422038c12f90890ed21d74175912306c207cc58b42d585e6049c4ee4019861a243403385310252049c2e6801908fa285400782d4861b021423c818b08f6189cab381e0837b013422b813b02520c340de82f2862304a4188430d82520c340f0818b0623049c1cd430d816a0212182c151121a0eda17dd71700d6014c0dc42e1806604bc09a42a383de008c723429b8ace391a142cf6b037105b6002816188ae04ea097c0a90a45023e00f8483025203ac12880690a62156c37b821b00ce023a034c1670546148c0978068829705b421190de80d3059c00f848302c252ac0d980690b0a1d743ab814b04c6116211ac2850a8e02420b6c483085e0bea0b0c307023101a61e28049031648b48d380eb033a13bc0338069011e06cc075812902c204bc14d416182520992047c12902c215dc17840698092469c0358770807f40143819008803f023c00f809b012a04a40b3950d0f06543c15183d90a620dfc11991a7032e052c1e29682803f026c0478095060a0c34a86950f07b20dfc0cb8523007e425400f8458807f543c09480950bb2023c072809b02ce0b84182852304fe1adc924950d07b20dfc0cb959707ca05b435f8235078a5a0c186877106221c8413b80d907c201a401f94a1255500fe10883850ef600fc46c406980d20c5410883851652176c957431583e62cfc58185db07ee297a034c0d9010601a407a83850f86461c95542f985f24392188c1290ee20aa41a5829a803f04a4075811704c609b4b41801f02ce052c3ab8584861b211c0b3830b8b0a0b5c3ae85bb03290c1e0ca80eb0a450c1604d82890f0506f608c828903790be623690da85e70bcc17c910a860711b489543018602108c2368f4086033cfc2188f3c85f710c486d42f988464472179c43108da43f216ac12705aa004449142f181d6476a169cb212dca2ce20d6c53105a5052e0d381ad025201142ec81e504ca5d9c0a542efa25210dc72d42ed8252154a175d0dd0846438a064ceeb08da3ba200ac0c9002908061008014819f033c00a429d853a0052109c213002905960b2801485c712cc00a42e1895a005216ec4d500290b662558014857f0afc00a42d7994a005216ac4a900290b4e96a801485a3145c00a406180c20052167c91f002902060408014859b0b4c00a42c985e60052162c3bf0029095612a8014856b0c7c00a429185220052151c2b500290a6640c8014852f1ec400a41f783ee005214ac5d100290a4e302801485170d3400a41d583aa0052144c29700290a0e1b9801482d305a400a412f825e0052095c12b0029049609280148503135c00a426f947e005212cc5ed002909463a680148493268c00a421b913a005210ac887002907ee4a8801483c7283c00a41db92f600520eccc750029072ebe38014838315e400a41bb9c1e00520d1d7b3002906769ad8014832f3b0c00a4195a22e00520c8d4c100290626409801482ef50bc00a4173a82600520b7d0390029057e46a801482ab4c8400a4151a6ba00520a6d355002905069758014827f4b6400a413da69e005209ad2f7002904a62ff8014824f179400a411d8c02005208dc5210029046630b8014822f184c00a41158c220052088c60d00290426305801481fb17a400a40eb8bce0052071d00308463fd206ac41708da386205ac0150bfe268c3ae837c81431ba4004403f90c20e4201cc02b130e0ae4b2540338f1e0052013c6272785008600a85c50b7e184c2e585c909ae009c01095fd07ca4ca2013c0150b7e00840ec81db0096030409a402180420f1400a80210b8a172c2e485bf0c26080426b80270eee1de4351803f0b7e172404d83ed036e00cc2ac877108de04fc050403390be1a541904027802a00842e285cb0b9216fc309820109ae00fc3bc877707d21a8c01381b7006601fc043877100720c2c10d83ec80731ddc1f287390c4e54349184033837206dc07f80b310be014c1a7814a804f00542e285cb0b9216fc3098201013600862e283e5004200cc01c8027008a284c01f83e90e6e0d3a03ec1ed032d00e61dd80208067005401083130b9617242e285bf0c26135c0268109022e00cc05a824903120d1463c8c9300721da46464039802a25dc32b85c50b96172410084d700fa320433c938f115249940718215053200e406a8c7280fb00544bb85c50b961724100807d06f61d7c93f8c950afe1c3425a88c3190d02d600a85cb0b9217142df861309ae0134010819f006700540848117062617142e585c90b7e184c1008c7d03460d1468a80fd0cae00cc10a87ed24ca499c45492011a06130425a8d0f111a341a010c0150b9617242e285bf0c26135c026803f07d600840848117029a051c35782c501d631f40d180b51a2233ecb2e843f01bd03ae0f6819f01d504260ca819918f9008600a85cb0b9217142df861309ae0134100803f07d61ddc25e84c300425b2c088811b2eee3bbc08c82bd0212)))) (q (q (ReplayFast.packedGroup 6 0x684257409f81d60672048d3ff27cd023e0a482d680d7063412140378ad60be201ac09b00d60244047813b017e3c9401a806b011e3c9422c84ef09f654e4024813b01d60f1404684510862354c84d8f2b216e3a740168071038642fc0848281020e00ac04f803701b6153446540db878a01ac3b84037806e1a2c85c40379aa6137c11690bb064e1b1c01b40bf878a01ac04681fd017d02461e2806b011a024429190c1017e10c4024847d2166189c0b5409180d6023400f82e309061162035c08d078a01acb41813a80d7042c2b28799011a01ac4fd81710eb209ac0038183044901ae08585650f320ddc04683c5012209ac00391cf09be01ac29e865f009205042b28799027e068c0ad953909f61d7404f80db02a6426c74e8c97034d054e29e856702a6428c752829f034f0c8c01b4091821615943cc8091214e159c857875d050d024608584230aca1e640468091078a089c0bd825f093e09ac003832327d61fac930839906c242fc3ae90bc821715943cc84c72166159c08c875d218d02fe85490c1213a1694796408d834e00b2034c4ef0b9a00eca66402d823a122c09a802d05fe01a4047813b04a205bc03781e707ca05cc09c8f251b3a5d9c072817105e21d743af92a10eaa532c05f8228805b01a4047811d04a203ac0b7806f03ce0f8c1ec848b1e4a0394062802d035e0af413581152a721162016c11d091609c4034808f005a04ec12880eb02de03640f3813903221adc08a8f2524de0a2c0468135021607cc0e381c5070a462a085c2790e0e22cc43080cc80d305bc08e81e707b201a407e810b2bf9064609a81b280d305bc0eb809b027204d408e848b03ce06f4034813b032206ce17f826307cd064609c81bd078a06cc0b7806f023a122c0f38173035e088424a957302e101a60c8806884431594110875d0f3205c2110c3c5026a09dc23f951d05d60e2c3b84177a01e15a47b341398152026c0bb4135826a04e404d820d8442148a0b4c12d095e03a40464139878600cc09c81692b2e083209cc3c3027105a61e18169044300cc0544191803e120c09481270a62064412586f7034e4cfa0b4c1350a46095c09cc1b9059a06da05fd6b50272049c65680bf077a51dcb408291235606cc08a8263278204ec731816904410a5610f85f910e60e42110c0350dfa10c485c90b683873f442188fd4831f063c6fa8437200902fe1de91ab04d65a0201bc0370386000c11080be8527070424582e68327011413a41138db6064c03e81131ce50a161498045109609d687d816e84ab5e3434b820a8037047487d809d03ca006c12a402187be0082134d42d281205ba129c0fd24a9006611b801903c10936075811684371dc424b88fd02dd073e0e786fc842b02644de420f890e486423241838ad2060c07d85a1217508363b9877528160a14059420986064422103cf8d08da3e12102c20d046e06dc03f88cc835b06b437b884b0165080e1e2809b0d4e17840f0836f036d07f60fe818b024e04fa0fec0eb027d07460fc8400839f0b940f140a185ce02820e4c1fb02f1069617482e504e905fe16f81e282b307940f3842b1b39013e027805302bd044e363811281ab0bfc06a40e7858a2cfa05ac0e7086e02d4006911e81cf3944006c0b503a6003405a81c8801b02d4073800d0eba10dc898400d81ce02d421b8d8b02fe00347b5826902a204243b7400d81ce10dc05a817f001a0564129908d08fe13bc0d287690ece08520d2cf431b16439c44481a5225905fe0738437016a00340ac905f03a2073c0bf979283a310dc6c58151021244c20e7c53d1e86073c0e8912c839f362c0d2c11d0aa5056621b922d2e2e417c0298159225a05fe3b1913082b33d0c0fe81d081cf02d40e980e70ed239920a9c00d043603c2073ce2d2fa6039c00481530dd2397a073c0b50392074c0ac84ef191e391417d82d101cd054e05a81d3039250cc6fb86fd02a60b946584159874609320a8c2a5074502d60a880b508ba073a0a8c68706ae50b40b740b5834a056410180b5040e05449c4909101d644dc2778205001a05fc731813b0ad63e4a0bfc67f0aca04a42e685751f260d9c10487f526be21ec0bf85011e9a3dac8a34151840e06940ac82032f764974007971705a213bc0a8420782b24444343942d1f125eec2b29389210a0694075820303ee4f54006820f0e1a44543b1911883ef04a41b684d90d4a082a0d2c15904060694291910c834b243409481a503ee004400792510686189c23c85530529080e6d08d7d0cbe0d6a05ac1591c6e396432f8687016a559c23e40b58cbe323cbdd925d001e4f0c16884ef0169056620b8e37191e39441018e611ed6376410380eb09de08149c4800d1c2a0c5c2b281290b9a15d40ac8de0840f19a4103847d0022003c486834305d9080e7288c8f0406003418cc39d040a1a44a0581a524a2003c0fb420581d613bc10242039ca2323c386820301d613bc9c48e15062e159409485cd0aea0be46f043178276398c2b58de08407323c23f8e0b11ee14f41018dd9121a04a40d2c1a50dbd009e0138356862b13c41a141038a62040a185ce57086e449217cc70d041d088e093822285470a8c86942e985d21bf2151d0cb0e064352012c2a3086e0092151ce1b0862387a12ec72b045d07fe0ff825c83df0a8c21181ee858b2cec3a18b168027) (q (ReplayFast.packedGroup 6 0x609483c50002002c007826d0972099c03a82892c4a0a649f3825302320134b12809d037a16f47e982f503da0772007c001006e0064000809e8017000414140058b7a0272000c3bb078a148c183875f0eca019c000800b028e003c00880050b8e136c27884f3055201fc02089310071010613685bd1135001601b83c1078a0c1c3af80670776148c3b280010016003c00881470252001435b8041113608042ba8158808304a409982010aea0aac0f3848b0012104c05088af06c900161e283070ebe019c1dd85230eca0004007801101d604a428580cb018a0ae400240118a4604a427c84fb09de06ec15a83e705ee598409492510c4e4f0c00895ec801f002c291830700ce03ac094800f0aea01946d983bb078a148c3af876500ce00040a383c1025200dc09980d5040217640f184d309e6015c06c826100810196007807f09fe00dc1e083c5060e0eec291875f0eca019c000800b00ca051c075826d0972099c380850b09a601ac06c8041048a23245c8824716e901060a3806f008101ce0f68b2280df10040e88247001101ae25c85f52ed2032405080e91d45003e01b83c1078a0c1c1dd85230ebe1d940338001001601940a38129001e160a032c641020a4fdc1ab81e301a9003e29183c507820e3c00784b90e0259b2007c2ab016a002402c823d0e165972005c3c50776148c183875f0eca019c00084f50016003c03d898080b31b1c53e400b860e019c2918129078a00f48b683bb0ebe1d9400083af078200dc92881050026160c29c800b2cd9004e009852300ce04a401e813309fe03ac2ba820109a613cc45280d900b2002412388c10fed016604581f904b601161b887ca800303ac09485312db614fc178800112c90106794846d1e5d00de3b4812f023100a6126804c803f0474017802502a200a200ec099012600aa00bc06b0332005c2e9400d808200dc08c801d001a007c0bd805904da01147ef817d1e690116022889b000604a4188826f012101660bd803702320074006801f00b2011444d810f030e06d202cc059003d00de006801f006e0104139805980b206040c38f2080b3175c7f84041801a00b4054804c806f00340468192803b003409c800d009209d2006c00d0616061400e9139082e395a00ed7bb0252092419c80eb0109003600e800d006e048c20b8437225500de0ff80670631003600e81ff003e01042b5813b025216149c381bb0c8204840068037234e003c9c484ff00b2173c72e4059882e41bc76090930ca60a7c1ba4037808215ac01b40419cda105c8a64037a71200dc20b909305f2452a01bce6b006e385a00ec041090608ec00e80c700a65c5c37b8160803b0104241823b00ce007c21b8569027604a42c286f70ec21d64b8b84e71cd605446ed8233003a07c2020c01f00820164726823b031a014c02a8f4520c201bc09d81bf1c9a0634032406f803e1614032c759003a44ca02cc041001e497a020c0412e2e50cc02c8e4d1d721bdc09d80ed02ed01668e0971709de019c16897ba8083148c11d80eb032a5eea00fccf11f22010408d801f1f2a01647c7868724be211cbdd800f1bca04a40fb927700465c5c7c540599f22010408d8059086e379202cc01f0c463e5200fcf910082046c2368431082e3e2c7c78de50f6e007c25c40419f2201bc7ca807300b2379426184bd1f163e3c33b80651eda010403c86611f3901e67c8807300b237942618f8b00ca3db4020806f1f2a12f47c7864b00f23c2c2a285a51f06083c2b3875b1f3d01e602c8de5011a013402280651eda01cc7c884bd1f1e130c7c5806f1f2a010433b864b25164f944548313244e023c232858f02750196032804d00b237941338f8303423d9a032cf9100e601646f284c31f1601bc7ca817b011a019202cc083036201bc7ca8f91010601647c780791eda0294ab8407980de3e547c8808300b202cc9bb8f9d1f1e22340378f951f22020c02c80b3037614f403988ab24ae029424240738a463e42037cf9104ae3e442918de5014a3e4425d8f8f00de3e743ac8f9f0b0a03c2037cf91098214347c5405b811a08da02ccde5082e379408d8f67036201640768e7880b304640398f7101024e846f28417023612d40378f8b1f3e016c02c8f6680b715cc0258de519e205ec16e970301a24b5c0538ecf27aa016c093856302ae27a47ce40739bca105c6f284b51f1612c40528de480df12ec7ca84b51f1612f46f2873b00de3dc405284b080df4e84040894f022d01962c58f0a80b3046c25e804d033e379201ec4fb032e057c206803b082100160b7848b00f609fc072400385e61164059813b04da052c001808d27ce212c02c807300de098c096845708a2013426f8005094e00f42118659040e422c11f835f1086468c032823126d644a201ed0ff0ad23e1a002c0b3011a01349f3806f00e6212c136814b08da10c41f88f8520a6420c9f4835f0fea49841cc8313064a2024882855102d213cc140820880070bcc22c8003060204ec228821f21fe0014253865927d61fb493393b3047d001613180b2800702fc0598459060211b4218800304c6414a001c43105e6001409d84510166116494c8323007a1cfc3f583590f9e047c07c80fb040e01c40fa84af000601e4021829d00560bfc06dc0c50a4502fe05980bf08b100160598459026a001405fc26d0296) (ReplayFast.packedGroup 6 0x3ac128800100ae00da02ac11d00aa2ce4128808b011a2c741ca85b90fae03640f18b0280ab1ef44958c71019610540448b1c8037001402a811d003609441fa80290102017c17f80cb1342178c21a861f106e2fe43ed918700c9020608e801b04a2023c0f1888101b2038404085e32b62215c1ff8b8b015e030c5fc4055823a001400d825107ea00240b9809b010637ac04781e3024a036404089970bc656c4a6484351716008c41b937300aa3f3a047c6fd01960f2c7ec4083823a094404183c522b6043406580c9178d020e08e825100bf078c06c80812b620bdc5c5401b87ea000400d8009013e002c01b805701d6049c291818b01c5015e08e80350106000404f800b005a05cc01481150a4609c4257805f09f613bc092815b05fe5eac056843501b21ea201bc11d013e002c03780590372063c06980eb02a2045200dc11d000201bc0bd808b0036148c00b80371bda115c1b8839512ea04eca8b80d106fa30a201bc11d011605ec01b848b03c603642dc80f5072a1f0c3ed899b00ae0236a8b816080af04740b28c28806f0474045817b07ea2a140f481e5082610a40b28435106e20ec3ed87c5133603d406e8bcc803704740458001027a015c0488df2802f0474075811704a21d7400b88fd2f15005e08e80eb022a09440c784af09de01242e690fb003615dc0f24005823a023cb4d80290bc6100c0028251061200dc4f686e92b6201348c58b730d6e023405c885701ea02bc06381e301c2005a063c0830dfa08e422a8ee1077606646ce93511e3502e606c80dd03c62ec2046c5e308061ba48c586b90d821f043e187c923021f6c8c388bb23da56349fa84990e1219d4365401781060bdc1608219002d001608e969b00de00a400080050106022c02c80eb022a023405c809f0372002c01d80d28173022c04195b114fa02e414682f702ea10dc7e840b98dd22a3c37e841f0171023608e805901d604540468abb0dd256c4b9e8a7d153a0d8c8e986fd126602e616a86990759023604f807d08a204ea02cc11d009a148c04f813d061a0812002c11d00025a6c0148005018e037c07a85230f8604f469f808c800b047412080af000a036406e81e903c6104c3748a8f0dfa528c7ec8df90d6e0642002c241017202bc07a87c10f86460443091872802555435b8005013e0162002ca7d000a2a3a06fc241015e00042f1802902f6031c07a87c30fb6461cac6871527ea1264aaa810d0e421adc3698f5f00e20274024821d12d62f8a063c11d0806178c06c81e903c6104c37486fd018e243c7f5408facba00a40478a6901d22c4ca8b80df027503a608e8a69296e5c8c47786b70d8e1b143e281dd1642094404580f701ea02bc06e800515ed037e08e86e90aca037c21481e902c20364128884f1641037e08e8b132e46163c3628b231642053422b408f823a17f401486e902e62c4ca5b972311da23bc36287a50f4e00dc1288001005a027c0a7808f0275034608e80eb022a019c0c781330aea36ca066c0fd01d60a8401b804c819704743de8413101627bc0f4400585ee0a346f581af2d560012064c0290192310459c85e30949032601486eb083e032459083f72486147c1bc88350b521a648c082d30f0e1c84b6440c9883e1bac2f184030e2a031e3ec87df0fc6460445b88e50f0e1c243bf873b0d32574a062c1ad000502fe17f802e816b047407585cd09de0452054c11d0916078c070888101d6045441180150fa50296142813304d2034a006c11d052e003204fc1670059025e10f96710dd223bc3d38390811f1d0c10f85150ae102361538c3a80cb0eec032408581fa4d22040c1f30679008e286802280fb04d4108407981d609fa03ac0fd067d01ce38b82c680df0084685406b826a04c2032c5e30c35018e37486c529460f1c7e0403392122bda014c3c1023a00cc0c480332da20474031806500661dd41708297005209bc21281d5088e58dc90f82fd022616d4790807d1ea5019617082cd0381018e35382e08053047401981350051018673b85691d69016609d86e9019900b601681b680af3c540cd8fe4808307840fe8002806f31040b98c09083a51ac47788b70f4e047401b8bb10dd60104093813d00421c2434c852301ba28941c884d3090617341e2915b0136153c2664041806e04c459085e3080605cc604841d28d623ac8c3877f0e421e0406f886f075a0ef45d886990ee21cec08e96ad0456085c132827a806f04c459085e3080605cc604841d28d623ac8c3877f0e421e0406f86b711de1e9c0f18125124207ec06c80e102761ba41d68391019a1a64241809705661334af5886e804f07e403940119b3a5d9c0308026801f15542404001801e046401b8001001e07841e2801102760bcc024809d00e209b415d4011806e000400781e1078a0bcc024809d00e2018c15f400f806e000400783c504da00441c78459009254e404e82a300e2018c157813a8023004437e400f841a003c1e28001006e1bf40c780a105de00e621884171c8d003e291800f006604d4075819502d9003e0f18523006e000401283af078a000401b80b309f2074c1c782df05ca0b6c17b853b007211dc007813b0252038418782b91db100e608e82550276003e22b800e8033047401e401183c643ec0248458801f002402c83f7047a123c53d40018002002e4518e6302dd))) (q (ReplayFast.packedGroup 6 0x10242008f5480270474146842b03c6122c128806701d6045408b80b309f213bc14091cd061e11d423b882b07a659643b84011823a078c06c8097058604ec34c81a9046600940bf827a801f0474026825100ce03ac08a8009003200bc0e786e900250036003800b005200fc4ff8011001e0554010800d01421bf400986a705921dc497c897f04f60bfc15880b080270554291801903dd003608e803f13fe03fc0fc802903c62204070830f08860ab405986a7008a0032008c11d03da07e40058029165205540ec801b004209448b68019017e02cc18d80a90ec62fa412e8c46801f047401481f9000e00fc4ff80ff0016018c37482a1019a094408b811500ce00340a28143007603140f782230eba1bf43f981c8801b014c02881ef0dfa06940f14007801600a4003804d001a07e40f681551652018c5904007823a004c01480eb04a2045c142809d27ce0124003800f0ec6157c1b88026800f0274023804927ce00a4004801104e21d8c10e855f044e08d400388071545004e08e83408023589404e804902d203646ce845905ee005c0f994ad03b9003e01f8071013a01240d0814a801b04740148523009a0264049803f001e0034009801501fa021445287d301c2004200ac1ed054220cc0ee4013809a07b40fc80290162004a006c04d007e00a400685d900231bf405081a12141003e026800f002200342ec88f905fd004608e80fd010a22943e980b1268d003e0f681f9054200cc41982f703b9003612c895302f255b405d970280070004002800b005200b404f800d006a026c0018043053a09c40ad82ff01b60102001c11d0136019c01a809f005a002c00782710082000c3b987710a46044427785531195003e08e873b0052026c0338035013e04ec016815d029e01ac005829d012a09c417f815b0082000c3368523016a3b7429580d9001e0e1414a400f83e609e414a400d823a000404f802d02e601ac002800b005206e4007825104061a9c010885f01661dc402987550c6604940ad800d014e02ac01e400f823a06e4016815d02c6027c0bd802900ce016400f80eb022e04540e78011001e012c25f812511fe0bfa008c11d01d61d740348002801f04740758115022e019c0dc802d02ba027c014800f024a056c17f82f1051e19b44c2807303be1dc40a886a10d4a01e410582b72569003e09d817300d605ec029813701661d8c117800f060a01742a180e703e601f2007c0ed001e159c75680231d6d003e76480231d61003608e800e800300141e2811d000209440058029009a003400881d9075e0eec353875f002a1bf4050812b01fe0f5c248813b0356067c14d8e66802b0474128806d03c6220410980e1133e176400e804f0165004608e800104a20054026400d823a0004128804d03f200a40f2924903ce122c16c82932ece0f641f1813b047209b400e826701460af403081970ba9002e08e802900160004128800d03ca079c245807b01ca0f640518197078a01340fc81ed00660a82006c11d001600041288077023a01fc005800104a2120c014817b03f2005407e815503b20ebc35380210eca006c006806d03c6084c06c95fd0aea0fbc2e684d303f21ba41c893ab10c60f4420e8875181256945b2400d896a008403f812b092a03fc93f80d7006e0bfc10a400b80520034043807f0016004400a815524be148c3b884bd13fe03fc06b951d04f61e740bf82fe802b07b40fc802900270a840318b28802304740f6802903f205ec03f80eb04a2045c08a80672712398c92e95170aea0bc414082b9062a13cc13e801105fe078c06c801303ba4cc45944013823a09440338e630aea0bc403f925d01d6045408b80290fa6004a005c00d023a01fc043800b00d602f40aa804d002a497c128815f0ee24e2414297888017047403f8087005200ac026809f00160734918809b0c621a7c0dc894b0ee64ddc127805b004204442e689590062078c01eccdd04f207cc1c2402b823a01fc01480eb04a2045403393891cc649740b3857500120bc42e682b909a60c54279827d00220bfc0f180d9048e005e9988a7c8023047417b821907ce57b2006c11d005200b400b815903ca079c2459575007e5d9c03d83e5009a00ac128800d09b60bc4005835721f6497416885370436040c008862701aa231439c4017823a00b401480fd022a008400b916d04a200f40f2848b050a502406a403f823a492414982ca802f047407e81150a4612ec25a80cf03ca122c05880c103d60392002c017000900de08e806b01fa072c2ba8c890109005e01b8029002e00fc374806301721e8c5b980b1059e02bc60480f3230652da01fd65d006f01ac0148009002e006c08e8037007e2e2cb288bc703c6220407080d900ea2fe41cb83cf0f8e2734630403f81620b3c03680af18462f1c1ca8a22806f0fdc49585df2bb61b148c595bd015e02dc47088e50dce02c40cb815f10b61034086947b020219841dc401b988220cc4848b7b00da2ee200bc11d01fa0454035806f03b600f40524005823a00a4002801b00aa5d0c62080eb04a20454000801702f6027c01b813b001600d410f81cf04e200fc80384f90005005e08e802900aa5d0c620825100de002400b805702c204741288311270e0df4068405786e2311a02ac0291651006e08e800500360fdc02a800902e62c7420a87bd1672) (q (ReplayFast.packedGroup 2 0x2a3a009c6e9083e00e41d64011823a003400480290016001c00786e9009a03ac08a811704a2122c0f180d9002229a400b80130d321d8c1aa86b7002a07bc11780ef039e287c2044015823a013407581170ec600a40f180d90012005c14680e1110210ac1288067022a054427791cd061e49e423a882b034a) (ReplayFast.packedGroup 1 0x23a001400580290002000c003800d009a0024128800f00221bf40098a6303e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41691 : (runProg 6 (evenMask 217) (s41691,get4 s41691 0) p41691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h39 h44 h56 h62 h64 h72 h79 h80 h84 h103 h108 h120 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s41691 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3527,(R (R Z7452 u64 64) u80 80),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4531,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5638,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z6794 u24 24),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3733,(R Z7587 u64 64),(R u65 Z130 65)⟩,⟨Z1042,Z4957,Z1042,Z1042⟩,⟨Z1763,Z5980,Z1763,Z1763⟩,⟨(R u49 Z2591 49),(R Z6935 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4064,Z7736,(R u65 Z440 65)⟩,⟨Z1254,Z5110,Z1254,Z1254⟩,⟨Z1969,(R Z6309 u80 80),Z1969,Z1969⟩,⟨(R (R Z2839 u103 103) u127 127),Z7165,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z568,Z4350,Z568,Z568⟩,⟨Z1406,Z5468,Z1406,Z1406⟩,⟨(R Z2237 u108 108),Z6560,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7349,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3578,(R Z7477 u80 80),(R u65 Z28 65)⟩,⟨(R u84 Z925 84),(R Z4586 u127 127),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1580 93),Z5675,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2494 49),(R Z6824 u24 24),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3771,(R Z7639 u24 24),(R u1 Z195 1)⟩,⟨(R Z1116 u24 24),Z4982,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u44 Z1820 44),(R Z6056 u24 24),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z6977 u24 24),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z485,Z4096,(R Z7772 u40 40),Z485⟩,⟨Z1318,Z5139,Z1318,Z1318⟩,⟨Z2067,(R Z6356 u24 24),Z2067,Z2067⟩,⟨Z2946,(R (R Z7201 u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u44 Z584 44),Z4424,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u84 Z1441 84),Z5516,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R (R u44 Z2265 44) u60 60),Z6656,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3328,(R Z7398 u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R (R Z7504 u24 24) u40 40),(R u1 Z45 1)⟩,⟨(R u84 Z970 84),Z4654,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1653 u80 80),(R Z5724 u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2519 113),(R Z6848 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z281,Z3842,(R (R Z7661 u24 24) u40 40),Z281⟩,⟨Z1144,(R Z5011 u127 127),Z1144,Z1144⟩,⟨Z1856,Z6148,Z1856,Z1856⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z7026 u64 64),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z505,Z4144,(R (R Z7811 u40 40) u64 64),Z505⟩,⟨Z1347,Z5178,Z1347,Z1347⟩,⟨(R u44 Z2147 44),Z6428,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3017,Z7259,Z3017,Z3017⟩⟩,⟨⟨Z671,Z4452,Z671,Z671⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5552,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2318 109),(R Z6712 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3392,(R (R Z7415 u40 40) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,(R Z7538 u64 64),(R u1 Z92 1)⟩,⟨(R u84 Z1026 84),Z4906,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1734,(R Z5801 u127 127),Z1734,Z1734⟩,⟨(R u113 Z2552 113),Z6875,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3877,(R Z7696 u64 64),(R u79 Z340 79)⟩,⟨Z1181,Z5089,Z1181,Z1181⟩,⟨Z1943,Z6228,Z1943,Z1943⟩,⟨Z2787,(R Z7078 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z542,(R Z4186 u127 127),Z542,Z542⟩,⟨Z1369,Z5438,Z1369,Z1369⟩,⟨Z2187,(R Z6488 u24 24),Z2187,Z2187⟩,⟨(R u124 Z3087 124),(R Z7298 u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u79 Z768 79),(R Z4511 u127 127),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u93 Z1489 93),Z5599,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2338 45),Z6774,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3456,(R Z7434 u80 80),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3534,(R Z7457 u80 80),(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4536,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1529 93),Z5654,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z6798 u40 40),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩⟩,⟨⟨(R u8 Z154 8),Z3739,(R Z7597 u40 40),(R u8 Z154 8)⟩,⟨(R u29 Z1057 29),(R Z4965 u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u39 Z1783 39),Z5996,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2605 113),(R Z6940 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4070,(R Z7740 u64 64),(R u65 Z452 65)⟩,⟨(R u93 Z1286 93),Z5118,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1974,(R (R Z6317 u40 40) u80 80),Z1974,Z1974⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R Z7176 u24 24),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u44 Z572 44),(R Z4367 u127 127),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1410,Z5476,Z1410,Z1410⟩,⟨Z2241,Z6580,Z2241,Z2241⟩,⟨(R (R Z3234 u61 61) u64 64),Z7357,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R Z7481 u80 80),(R u65 Z32 65)⟩,⟨Z934,Z4595,Z934,Z934⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5692 u127 127),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2507 113),Z6830,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R (R Z7644 u24 24) u40 40),(R u65 Z232 65)⟩,⟨(R Z1121 u24 24),(R Z4990 u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u44 Z1827 44),Z6080,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2682 49),Z6987,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z491,Z4103,Z7783,Z491⟩,⟨Z1325,(R Z5147 u127 127),Z1325,Z1325⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6372 u40 40),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u62 Z2964 62),(R Z7228 u24 24),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z594,Z4429,Z594,Z594⟩,⟨Z1445,Z5525,Z1445,Z1445⟩,⟨(R u45 Z2297 45),(R Z6672 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3337,(R Z7402 u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R Z7509 u24 24),(R u65 Z65 65)⟩,⟨Z980,(R Z4671 u127 127),Z980,Z980⟩,⟨(R Z1658 u80 80),Z5738,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2524 49),Z6853,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z291,Z3850,(R (R (R Z7666 u24 24) u40 40) u64 64),Z291⟩,⟨Z1148,(R Z5020 u127 127),Z1148,Z1148⟩,⟨(R Z1865 u108 108),(R Z6176 u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2750 56),Z7034,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z509,Z4151,Z7835,Z509⟩,⟨Z1352,Z5419,Z1352,Z1352⟩,⟨Z2156,Z6444,Z2156,Z2156⟩,⟨(R Z3024 u60 60),(R Z7269 u40 40),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z692,Z4471,Z692,Z692⟩,⟨(R u29 Z1469 29),Z5566,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2323 109),(R Z6730 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3399,(R Z7421 u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3688,(R Z7543 u40 40),(R u1 Z102 1)⟩,⟨(R u84 Z1030 84),Z4910,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1749,Z5838,Z1749,Z1749⟩,⟨(R u113 Z2556 113),(R Z6880 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z355 8),Z3881,(R Z7704 u64 64),(R u8 Z355 8)⟩,⟨Z1193,Z5093,Z1193,Z1193⟩,⟨(R Z1948 u40 40),Z6252,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7108 u24 24),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z546,Z4318,Z546,Z546⟩,⟨Z1381,Z5447,Z1381,Z1381⟩,⟨(R u44 Z2198 44),(R Z6504 u40 40),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3096 124),(R Z7308 u24 24),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4515,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u93 Z1495 93),(R Z5607 u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),(R Z6780 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3491,(R Z7439 u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3542,(R (R Z7462 u40 40) u80 80),(R u65 Z20 65)⟩,⟨(R Z905 u20 20),Z4556,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1552 u126 126),(R Z5662 u127 127),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6808,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z176,Z3759,Z7618,Z176⟩,⟨(R u93 Z1077 93),Z4970,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1800,Z6016,Z1800,Z1800⟩,⟨(R u113 Z2615 113),(R (R Z6945 u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z471,Z4080,Z7754,Z471⟩,⟨Z1304,(R Z5126 u127 127),Z1304,Z1304⟩,⟨(R u39 Z1994 39),(R Z6332 u80 80),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u49 Z2907 49),(R Z7191 u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z576,Z4378,Z576,Z576⟩,⟨Z1414,(R Z5493 u127 127),Z1414,Z1414⟩,⟨(R u44 Z2247 44),Z6596,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R Z7376 u40 40) u64 64),(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,(R (R Z7485 u64 64) u80 80),(R u1 Z37 1)⟩,⟨(R Z957 u20 20),Z4602,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5708,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2511 113),Z6839,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3823,(R (R Z7651 u24 24) u64 64),(R u8 Z249 8)⟩,⟨Z1133,Z4995,Z1133,Z1133⟩,⟨Z1834,Z6096,Z1834,Z1834⟩,⟨(R u113 Z2714 113),Z6999,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z497,(R Z4119 u127 127),(R Z7790 u64 64),Z497⟩,⟨Z1330,(R Z5156 u127 127),Z1330,Z1330⟩,⟨(R u109 Z2110 109),Z6392,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2976 124),(R Z7235 u24 24),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4434,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u124 Z1449 124),Z5533,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2305 45),Z6681,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3352,(R Z7407 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3647,(R Z7521 u64 64),(R u65 Z69 65)⟩,⟨(R u84 Z1018 84),Z4676,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5768,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6858 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3857,(R Z7680 u24 24),(R Z295 u72 72)⟩,⟨Z1167,(R Z5028 u127 127),Z1167,Z1167⟩,⟨(R Z1870 u108 108),Z6192,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2770,(R Z7068 u80 80),Z2770,Z2770⟩⟩,⟨⟨Z522,Z4156,(R Z7845 u64 64),Z522⟩,⟨Z1356,Z5425,Z1356,Z1356⟩,⟨Z2172,(R Z6456 u24 24),Z2172,Z2172⟩,⟨(R u124 Z3034 124),Z7285,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z714,Z4478,Z714,Z714⟩,⟨(R u29 Z1474 29),(R Z5576 u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2330 45),Z6748,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3422,(R (R Z7425 u24 24) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,Z7559,(R u65 Z116 65)⟩,⟨(R u84 Z1034 84),Z4915,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1753,Z5874,Z1753,Z1753⟩,⟨Z2575,Z6897,Z2575,Z2575⟩⟩,⟨⟨(R (R (R u8 Z376 8) u24 24) u40 40),Z3885,(R (R Z7711 u40 40) u64 64),(R (R (R u8 Z376 8) u24 24) u40 40)⟩,⟨Z1198,(R Z5101 u127 127),Z1198,Z1198⟩,⟨Z1953,(R Z6292 u64 64),Z1953,Z1953⟩,⟨(R u39 Z2803 39),(R Z7120 u40 40),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u79 Z551 79),Z4330,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1385,Z5454,Z1385,Z1385⟩,⟨Z2215,Z6524,Z2215,Z2215⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7331 u64 64),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z790,Z4519,Z790,Z790⟩,⟨(R u29 Z1501 29),(R Z5616 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,(R Z6784 u80 80),Z2382,Z2382⟩,⟨Z3498,(R (R Z7443 u64 64) u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3570,(R (R Z7466 u40 40) u80 80),(R u65 Z24 65)⟩,⟨(R u84 Z921 84),Z4567,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1557 29),Z5667,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6819 u24 24),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z183 84),Z3764,(R Z7633 u24 24),(R u84 Z183 84)⟩,⟨Z1095,(R Z4978 u127 127),Z1095,Z1095⟩,⟨(R Z1814 u103 103),(R Z6028 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2628,(R Z6958 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z478,Z4087,(R Z7762 u64 64),Z478⟩,⟨Z1311,Z5132,Z1311,Z1311⟩,⟨(R (R u39 Z2000 39) u40 40),(R Z6344 u80 80),(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R u113 Z2928 113),(R Z7197 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u44 Z580 44),Z4404,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5509,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u44 Z2255 44),(R Z6620 u40 40),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3324,(R Z7391 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R Z7493 u40 40),(R u1 Z41 1)⟩,⟨Z962,(R Z4620 u127 127),Z962,Z962⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z5716 u127 127),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2515 113),Z6844,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3830,(R Z7656 u24 24),(R u8 Z261 8)⟩,⟨Z1137,Z5003,Z1137,Z1137⟩,⟨Z1848,Z6116,Z1848,Z1848⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7008 u64 64),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z501,Z4136,(R (R Z7807 u40 40) u64 64),Z501⟩,⟨Z1341,(R Z5164 u127 127),Z1341,Z1341⟩,⟨(R u109 Z2122 109),Z6408,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2997 u126 126),Z7243,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4446,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u84 Z1453 84),(R Z5541 u127 127),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2313 109),Z6696,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3373,(R (R Z7411 u24 24) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3672,(R Z7530 u64 64),Z88⟩,⟨(R u84 Z1022 84),(R Z4705 u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5778 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),Z6869,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z300,Z3873,(R (R Z7687 u24 24) u64 64),Z300⟩,⟨(R Z1173 u24 24),Z5042,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z1905 109),Z6212,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2783 u120 120),(R Z7073 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z536,Z4167,Z536,Z536⟩,⟨Z1360,Z5433,Z1360,Z1360⟩,⟨(R Z2183 u108 108),(R Z6476 u24 24),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3080 124),(R Z7291 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4494,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1484 93),Z5592,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),Z6759,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3451,(R (R Z7430 u24 24) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3726,(R Z7569 u24 24),(R u65 Z126 65)⟩,⟨(R u84 Z1038 84),Z4953,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1759,Z5968,Z1759,Z1759⟩,⟨(R u49 Z2579 49),(R Z6931 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z406,Z4051,(R Z7729 u64 64),Z406⟩,⟨Z1229,Z5105,Z1229,Z1229⟩,⟨Z1962,(R (R Z6301 u24 24) u80 80),Z1962,Z1962⟩,⟨(R (R Z2835 u120 120) u127 127),Z7139,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z562,Z4344,Z562,Z562⟩,⟨Z1391,Z5459,Z1391,Z1391⟩,⟨Z2232,Z6536,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7338 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u8 Z794 8),Z4527,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u29 Z1505 29),(R Z5624 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6789 u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3506,(R Z7448 u80 80),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,(R (R Z7453 u40 40) u80 80),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4532,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5642 u127 127),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6795,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩⟩,⟨⟨Z141,Z3735,Z7588,Z141⟩,⟨(R u29 Z1044 29),Z4959,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1765,(R Z5984 u24 24),Z1765,Z1765⟩,⟨(R u113 Z2602 113),(R Z6936 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4066,Z7737,(R u65 Z441 65)⟩,⟨(R u29 Z1255 29),(R Z5114 u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,(R Z6312 u80 80),Z1971,Z1971⟩,⟨(R u56 Z2841 56),(R Z7166 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u44 Z569 44),Z4351,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1407,(R Z5472 u127 127),Z1407,Z1407⟩,⟨(R Z2238 u108 108),Z6564,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7352 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3581,(R (R Z7478 u64 64) u80 80),(R u65 Z29 65)⟩,⟨Z926,(R Z4587 u127 127),Z926,Z926⟩,⟨(R u93 Z1581 93),(R Z5679 u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2496 49),(R Z6825 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,(R Z7641 u24 24),(R u65 Z221 65)⟩,⟨(R Z1117 u24 24),Z4984,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1821,Z6060,Z1821,Z1821⟩,⟨(R u124 Z2668 124),(R Z6978 u24 24),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z486,Z4099,(R Z7774 u40 40),Z486⟩,⟨Z1321,Z5141,Z1321,Z1321⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6360,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u62 Z2952 62),(R Z7203 u24 24),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u44 Z585 44),Z4426,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1442,(R Z5520 u127 127),Z1442,Z1442⟩,⟨(R (R u44 Z2266 44) u60 60),Z6660,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3331,(R (R Z7399 u24 24) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R Z7506 u24 24),(R u65 Z62 65)⟩,⟨(R u84 Z971 84),Z4655,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1655 u80 80),Z5732,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2521 113),Z6850,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z282,Z3843,(R (R Z7662 u24 24) u40 40),Z282⟩,⟨Z1145,Z5014,Z1145,Z1145⟩,⟨Z1857,Z6164,Z1857,Z1857⟩,⟨(R u56 Z2747 56),Z7029,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z506,Z4146,(R (R Z7814 u40 40) u64 64),Z506⟩,⟨Z1348,(R Z5182 u127 127),Z1348,Z1348⟩,⟨(R u44 Z2150 44),Z6432,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3018,Z7260,Z3018,Z3018⟩⟩,⟨⟨Z682,(R Z4466 u127 127),Z682,Z682⟩,⟨(R u124 Z1458 124),Z5553,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2319 109),(R Z6716 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3393,(R Z7417 u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3682,(R Z7540 u40 40),(R u1 Z99 1)⟩,⟨(R u84 Z1027 84),Z4907,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1735,Z5802,Z1735,Z1735⟩,⟨(R u113 Z2553 113),Z6876,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3878,(R Z7697 u40 40),(R u79 Z343 79)⟩,⟨Z1182,Z5090,Z1182,Z1182⟩,⟨(R Z1945 u40 40),(R Z6232 u64 64),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z7080 u80 80),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4187 u127 127),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1370,(R Z5442 u127 127),Z1370,Z1370⟩,⟨(R Z2188 u108 108),(R (R Z6492 u24 24) u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3089 124),(R Z7303 u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z4512 u127 127),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1490 93),Z5601,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6775,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3458,(R Z7435 u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3536,(R Z7458 u80 80),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4550 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1531 93),Z5656,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2469,Z6801,Z2469,Z2469⟩⟩,⟨⟨(R u8 Z159 8),Z3741,Z7599,(R u8 Z159 8)⟩,⟨Z1065,Z4966,Z1065,Z1065⟩,⟨(R u39 Z1784 39),(R Z6000 u40 40),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2612 113),(R Z6941 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z455 u77 77),Z4074,(R Z7742 u40 40),(R Z455 u77 77)⟩,⟨(R u93 Z1287 93),Z5120,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1975,(R (R Z6320 u40 40) u80 80),Z1975,Z1975⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R Z7187 u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z573,(R Z4368 u127 127),Z573,Z573⟩,⟨Z1411,(R Z5480 u127 127),Z1411,Z1411⟩,⟨(R u44 Z2243 44),Z6584,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7361 u64 64),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R (R Z7482 u64 64) u80 80),(R u65 Z34 65)⟩,⟨Z936,Z4596,Z936,Z936⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5693,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2508 113),(R Z6831 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3797,(R Z7646 u24 24),(R u65 Z233 65)⟩,⟨Z1122,Z4991,Z1122,Z1122⟩,⟨Z1828,Z6084,Z1828,Z1828⟩,⟨(R u49 Z2688 49),(R Z6991 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z492,Z4104,(R Z7786 u64 64),Z492⟩,⟨Z1327,Z5150,Z1327,Z1327⟩,⟨Z2083,Z6380,Z2083,Z2083⟩,⟨(R u62 Z2965 62),(R Z7229 u24 24),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z599,Z4430,Z599,Z599⟩,⟨(R u124 Z1446 124),Z5527,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2299 45),Z6673,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3339,(R (R Z7403 u40 40) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R Z7510 u24 24),(R u65 Z66 65)⟩,⟨Z988,(R Z4672 u127 127),Z988,Z988⟩,⟨Z1659,(R Z5742 u127 127),Z1659,Z1659⟩,⟨(R u49 Z2525 49),Z6854,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z292,Z3854,(R (R Z7677 u24 24) u64 64),Z292⟩,⟨Z1160,Z5022,Z1160,Z1160⟩,⟨(R Z1866 u108 108),Z6180,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u62 Z2751 62),(R Z7035 u64 64),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z510,Z4152,(R Z7841 u64 64),Z510⟩,⟨Z1353,Z5420,Z1353,Z1353⟩,⟨Z2161,(R Z6448 u64 64),Z2161,Z2161⟩,⟨(R u124 Z3028 124),(R (R Z7271 u40 40) u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z694,Z4474,Z694,Z694⟩,⟨(R u29 Z1470 29),Z5567,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),Z6743,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3410,(R (R Z7422 u64 64) u80 80),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3710,(R Z7544 u40 40),(R u1 Z103 1)⟩,⟨(R u84 Z1031 84),Z4911,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1750,(R Z5842 u127 127),Z1750,Z1750⟩,⟨(R u113 Z2557 113),(R Z6882 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z358 8),Z3882,(R Z7707 u40 40),(R u8 Z358 8)⟩,⟨Z1195,Z5095,Z1195,Z1195⟩,⟨Z1949,Z6272,Z1949,Z1949⟩,⟨(R u56 Z2796 56),(R Z7112 u24 24),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z547,Z4322,Z547,Z547⟩,⟨Z1382,Z5448,Z1382,Z1382⟩,⟨(R u44 Z2199 44),Z6512,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7312 u40 40),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4516,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 Z1497 93),Z5610,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),(R (R Z6781 u24 24) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3493,(R Z7440 u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3543,(R (R Z7463 u40 40) u80 80),(R u65 Z21 65)⟩,⟨(R Z906 u20 20),Z4563,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1553,Z5663,Z1553,Z1553⟩,⟨(R (R Z2484 u80 80) u108 108),Z6809,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z177 84),Z3761,(R Z7622 u64 64),(R u84 Z177 84)⟩,⟨(R u93 Z1082 93),Z4972,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1801,Z6020,Z1801,Z1801⟩,⟨(R u113 Z2616 113),(R Z6947 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z472,Z4083,(R Z7758 u64 64),Z472⟩,⟨Z1307,Z5127,Z1307,Z1307⟩,⟨(R u39 Z1996 39),(R Z6336 u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2916 u61 61),(R Z7192 u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z577,Z4384,Z577,Z577⟩,⟨Z1416,Z5494,Z1416,Z1416⟩,⟨(R u44 Z2249 44),(R Z6600 u64 64),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3317,Z7383,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R Z7486 u80 80),(R u1 Z38 1)⟩,⟨(R Z958 u20 20),Z4603,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1629 u64 64),Z5710,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2512 113),(R Z6840 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z258 8),Z3826,(R (R Z7652 u24 24) u40 40),(R u8 Z258 8)⟩,⟨Z1134,Z4997,Z1134,Z1134⟩,⟨(R u44 Z1838 44),(R Z6097 u64 64),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2719 113),Z7003,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z498,(R Z4120 u127 127),(R Z7795 u64 64),Z498⟩,⟨Z1332,Z5158,Z1332,Z1332⟩,⟨(R u109 Z2115 109),Z6396,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2986 124),(R Z7236 u24 24),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4442,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u84 Z1450 84),Z5535,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2306 45),Z6684,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3355,(R Z7408 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,Z7522,(R u65 Z70 65)⟩,⟨(R u84 Z1019 84),(R Z4690 u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5769,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),(R Z6859 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3861,(R (R Z7681 u24 24) u64 64),(R Z296 u72 72)⟩,⟨(R Z1170 u24 24),Z5036,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1871,Z6196,Z1871,Z1871⟩,⟨Z2779,(R Z7069 u80 80),Z2779,Z2779⟩⟩,⟨⟨Z528,Z4162,Z7846,Z528⟩,⟨Z1357,Z5426,Z1357,Z1357⟩,⟨Z2179,(R Z6460 u24 24),Z2179,Z2179⟩,⟨(R u124 Z3035 124),(R Z7286 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z715,Z4486,Z715,Z715⟩,⟨(R u29 Z1475 29),(R Z5580 u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2331 45),(R Z6749 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3427,(R (R (R Z7426 u24 24) u40 40) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3721,(R Z7560 u64 64),(R u65 Z117 65)⟩,⟨(R u84 Z1035 84),Z4916,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1755,Z5956,Z1755,Z1755⟩,⟨(R u49 Z2576 49),(R Z6902 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u24 24) u40 40),Z3886,(R Z7722 u64 64),(R (R (R u8 Z377 8) u24 24) u40 40)⟩,⟨Z1199,Z5102,Z1199,Z1199⟩,⟨Z1954,(R Z6293 u80 80),Z1954,Z1954⟩,⟨(R u39 Z2804 39),(R Z7127 u64 64),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u79 Z555 79),Z4332,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1386,Z5455,Z1386,Z1386⟩,⟨Z2229,Z6528,Z2229,Z2229⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7332 u24 24),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u8 Z791 8),Z4520,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u29 Z1502 29),Z5618,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),(R (R Z6785 u40 40) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3500,(R Z7444 u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R (R (R Z7467 u40 40) u64 64) u80 80),(R u65 Z25 65)⟩,⟨(R u84 Z922 84),Z4568,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1564 29),(R Z5671 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),(R Z6820 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3765,(R Z7634 u24 24),(R u84 Z187 84)⟩,⟨Z1101,Z4979,Z1101,Z1101⟩,⟨Z1815,Z6036,Z1815,Z1815⟩,⟨(R u56 Z2634 56),(R Z6970 u64 64),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z481,Z4088,(R Z7767 u64 64),Z481⟩,⟨Z1315,Z5133,Z1315,Z1315⟩,⟨(R (R u39 Z2001 39) u40 40),(R (R Z6345 u64 64) u80 80),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R u113 Z2933 113),(R Z7198 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4418 u127 127),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5510,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u44 Z2257 44),(R Z6624 u40 40),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3325,(R Z7394 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R Z7501 u24 24),(R u1 Z42 1)⟩,⟨(R u84 Z967 84),Z4650,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1645,Z5718,Z1645,Z1645⟩,⟨(R u113 Z2516 113),Z6845,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3832,(R Z7657 u24 24),(R u8 Z262 8)⟩,⟨Z1138,Z5005,Z1138,Z1138⟩,⟨Z1850,Z6120,Z1850,Z1850⟩,⟨(R u56 Z2738 56),(R Z7011 u40 40),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z502,Z4138,(R Z7808 u40 40),Z502⟩,⟨Z1343,Z5172,Z1343,Z1343⟩,⟨Z2133,Z6412,Z2133,Z2133⟩,⟨Z2999,(R Z7247 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4447,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5545,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2314 109),(R Z6700 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3375,(R Z7412 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3675,(R Z7531 u40 40),(R u1 Z89 1)⟩,⟨(R u84 Z1023 84),(R Z4706 u127 127),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5782 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),Z6870,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),Z3874,Z7688,(R u39 (R u8 Z307 8) 39)⟩,⟨Z1177,(R Z5046 u127 127),Z1177,Z1177⟩,⟨(R u109 Z1906 109),Z6216,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7074 u40 40) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z537 u15 15),Z4170,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1362,Z5434,Z1362,Z1362⟩,⟨(R Z2184 u108 108),(R Z6477 u24 24),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3082 124),(R Z7294 u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4495,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1485 93),Z5593,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6763 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3452,(R (R Z7431 u24 24) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3729,(R Z7573 u24 24),(R u65 Z127 65)⟩,⟨(R u84 Z1039 84),Z4954,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1760,(R Z5969 u80 80),Z1760,Z1760⟩,⟨(R u49 Z2588 49),(R Z6932 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4052,(R Z7731 u64 64),(R u1 Z408 1)⟩,⟨(R u84 Z1232 84),Z5106,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1963,(R (R Z6304 u24 24) u80 80),Z1963,Z1963⟩,⟨(R (R Z2836 u103 103) u120 120),Z7141,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z565,Z4346,Z565,Z565⟩,⟨Z1394,(R Z5463 u127 127),Z1394,Z1394⟩,⟨Z2233,Z6548,Z2233,Z2233⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7339 u24 24),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u8 Z795 8),Z4528,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u29 Z1506 29),Z5632,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2394 45),(R Z6790 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3521,(R Z7449 u80 80),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3531,(R Z7455 u80 80),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4534,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1527 93),(R Z5646 u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,Z6796,Z2435,Z2435⟩⟩,⟨⟨(R u8 Z146 8),Z3737,Z7592,(R u8 Z146 8)⟩,⟨(R u29 Z1051 29),Z4960,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u39 Z1770 39),Z5988,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2603 113),(R Z6937 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4067,Z7738,(R u65 Z446 65)⟩,⟨(R u29 Z1267 29),Z5116,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1972,(R Z6313 u80 80),Z1972,Z1972⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z7169 u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z570,Z4352,Z570,Z570⟩,⟨Z1408,Z5474,Z1408,Z1408⟩,⟨(R Z2239 u108 108),(R Z6568 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7353,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3582,(R Z7479 u80 80),(R u65 Z30 65)⟩,⟨Z927,(R Z4588 u127 127),Z927,Z927⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5687,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u49 Z2505 49),(R (R Z6828 u24 24) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3774,(R (R Z7642 u24 24) u64 64),(R u65 Z226 65)⟩,⟨(R Z1118 u24 24),Z4985,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1822,Z6064,Z1822,Z1822⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z6980 u24 24),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z488,Z4101,(R (R Z7775 u40 40) u64 64),Z488⟩,⟨Z1322,Z5142,Z1322,Z1322⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6364,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u62 Z2953 62),(R Z7207 u40 40),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z586,Z4427,Z586,Z586⟩,⟨(R u124 Z1443 124),Z5521,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6664,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3333,(R Z7400 u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R Z7507 u24 24),(R u65 Z63 65)⟩,⟨(R u84 Z972 84),Z4656,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1656 u80 80),Z5733,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2522,Z6851,Z2522,Z2522⟩⟩,⟨⟨Z283,Z3847,(R (R Z7663 u24 24) u40 40),Z283⟩,⟨Z1146,Z5015,Z1146,Z1146⟩,⟨Z1860,(R Z6168 u64 64),Z1860,Z1860⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z7030 u64 64),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z507,Z4147,(R (R Z7816 u40 40) u64 64),Z507⟩,⟨Z1349,(R Z5186 u127 127),Z1349,Z1349⟩,⟨(R u44 Z2151 44),Z6436,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3022 u60 60),(R Z7264 u64 64),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z685,(R Z4467 u127 127),Z685,Z685⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5554,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2320 109),Z6726,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3395,(R Z7418 u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,(R Z7541 u40 40),(R u1 Z100 1)⟩,⟨(R u84 Z1028 84),Z4908,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1736,(R Z5806 u127 127),Z1736,Z1736⟩,⟨(R u113 Z2554 113),(R Z6877 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3879,Z7699,(R (R Z349 u72 72) u103 103)⟩,⟨Z1184,Z5091,Z1184,Z1184⟩,⟨(R Z1946 u40 40),Z6240,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u56 Z2792 56),(R Z7083 u24 24),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4188 u127 127),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1375,Z5443,Z1375,Z1375⟩,⟨Z2189,Z6496,Z2189,Z2189⟩,⟨(R u124 Z3091 124),(R Z7305 u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4513,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 Z1492 93),Z5602,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2356 109),(R Z6778 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3488,(R (R Z7436 u40 40) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3538,(R Z7459 u80 80),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4551 u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1532 93),Z5657,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2475,Z6803,Z2475,Z2475⟩⟩,⟨⟨(R Z165 u20 20),Z3756,Z7600,(R Z165 u20 20)⟩,⟨(R u93 Z1070 93),Z4967,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1789,Z6008,Z1789,Z1789⟩,⟨(R u113 Z2613 113),(R Z6943 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z459,Z4078,(R Z7743 u40 40),Z459⟩,⟨(R u93 Z1292 93),Z5121,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1976,(R Z6325 u80 80),Z1976,Z1976⟩,⟨(R u49 Z2895 49),(R Z7189 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u44 Z574 44),Z4370,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1412,Z5488,Z1412,Z1412⟩,⟨(R u44 Z2244 44),Z6588,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3237 u61 61),Z7364,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨Z35,Z3594,(R Z7483 u80 80),Z35⟩,⟨Z953,Z4599,Z953,Z953⟩,⟨Z1606,(R Z5697 u127 127),Z1606,Z1606⟩,⟨(R u113 Z2509 113),Z6834,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3799,(R Z7649 u24 24),(R Z244 u77 77)⟩,⟨Z1124,Z4992,Z1124,Z1124⟩,⟨(R u44 Z1832 44),Z6088,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2708 113),Z6992,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z495,(R Z4117 u127 127),Z7788,Z495⟩,⟨Z1328,Z5151,Z1328,Z1328⟩,⟨(R u45 Z2084 45),Z6384,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2970 u60 60),(R (R Z7230 u24 24) u40 40),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z605,Z4431,Z605,Z605⟩,⟨(R u84 Z1447 84),(R Z5531 u127 127),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2301 45),Z6676,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3341,(R Z7405 u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R (R Z7511 u24 24) u64 64),(R u65 Z67 65)⟩,⟨(R u84 Z1016 84),Z4673,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5746 u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6855 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z293,Z3855,(R Z7678 u24 24),Z293⟩,⟨Z1161,Z5023,Z1161,Z1161⟩,⟨(R Z1868 u108 108),Z6184,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u62 Z2752 62),(R Z7053 u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z511,Z4154,(R Z7842 u64 64),Z511⟩,⟨Z1354,Z5422,Z1354,Z1354⟩,⟨Z2170,(R Z6449 u24 24),Z2170,Z2170⟩,⟨(R u124 Z3029 124),Z7278,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z695,Z4475,Z695,Z695⟩,⟨(R u29 Z1471 29),(R Z5571 u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6744,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3413,(R (R Z7423 u24 24) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3715,(R (R Z7545 u40 40) u64 64),(R u1 Z104 1)⟩,⟨(R u84 Z1032 84),Z4912,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1751,(R Z5846 u127 127),Z1751,Z1751⟩,⟨(R u113 Z2558 113),(R Z6883 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z364 8),Z3883,(R Z7708 u40 40),(R u8 Z364 8)⟩,⟨Z1196,Z5096,Z1196,Z1196⟩,⟨(R Z1950 u40 40),Z6276,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7114 u24 24),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z548,Z4326,Z548,Z548⟩,⟨Z1383,Z5449,Z1383,Z1383⟩,⟨Z2203,Z6516,Z2203,Z2203⟩,⟨(R u124 Z3100 124),(R Z7319 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u8 Z788 8),Z4517,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5611,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2362 109),(R Z6782 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3495,(R Z7441 u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R (R Z7464 u40 40) u80 80),(R u65 Z22 65)⟩,⟨(R Z907 u20 20),Z4564,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1554 29),Z5665,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2485 u80 80),Z6813,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u84 Z181 84),Z3762,Z7625,(R u84 Z181 84)⟩,⟨(R u93 Z1083 93),Z4973,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1812 u103 103),Z6024,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2617 113),(R Z6951 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z475,Z4084,Z7760,Z475⟩,⟨Z1309,Z5128,Z1309,Z1309⟩,⟨(R (R u39 Z1998 39) u40 40),(R Z6340 u80 80),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u113 Z2921 113),(R (R Z7194 u40 40) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u44 Z578 44),Z4395,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1419,(R Z5498 u127 127),Z1419,Z1419⟩,⟨(R u44 Z2251 44),(R Z6608 u40 40),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3318,(R Z7387 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R (R Z7488 u64 64) u80 80),(R u1 Z39 1)⟩,⟨(R Z959 u20 20),Z4604,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1630 u24 24) u64 64),Z5711,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2513 113),Z6842,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z259 8),Z3827,(R Z7654 u24 24),(R u8 Z259 8)⟩,⟨Z1135,(R Z5001 u127 127),Z1135,Z1135⟩,⟨Z1845,(R Z6100 u64 64),Z1845,Z1845⟩,⟨Z2731,Z7005,Z2731,Z2731⟩⟩,⟨⟨Z499,Z4130,(R Z7796 u64 64),Z499⟩,⟨Z1335,Z5159,Z1335,Z1335⟩,⟨(R u109 Z2116 109),(R Z6400 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2987 124),(R (R Z7237 u24 24) u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z615 u108 108),Z4443,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1451,Z5536,Z1451,Z1451⟩,⟨(R u45 Z2310 45),(R Z6688 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3357,(R Z7409 u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R Z7523 u40 40),(R u65 Z71 65)⟩,⟨(R u84 Z1020 84),(R Z4691 u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5773 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6860 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3866,(R (R Z7684 u24 24) u64 64),(R Z297 u72 72)⟩,⟨(R Z1171 u24 24),Z5037,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6200,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7070 u24 24) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z533 u15 15),Z4163,(R Z7848 u64 64),(R Z533 u15 15)⟩,⟨Z1358,(R Z5430 u127 127),Z1358,Z1358⟩,⟨Z2180,(R (R Z6464 u24 24) u40 40),Z2180,Z2180⟩,⟨(R Z3051 u127 127),Z7287,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4487,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1477 29),Z5587,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6752 u24 24),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3430,(R (R Z7428 u24 24) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,(R Z7567 u24 24),(R u65 Z118 65)⟩,⟨(R u84 Z1036 84),(R Z4920 u127 127),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1756,Z5960,Z1756,Z1756⟩,⟨(R u49 Z2577 49),Z6912,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u24 24) u40 40),Z3946,Z7725,(R (R (R u8 Z378 8) u24 24) u40 40)⟩,⟨Z1200,Z5103,Z1200,Z1200⟩,⟨Z1956,(R Z6296 u80 80),Z1956,Z1956⟩,⟨(R u39 Z2807 39),Z7128,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u79 Z556 79),Z4336,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1388,Z5457,Z1388,Z1388⟩,⟨Z2230,(R Z6532 u64 64),Z2230,Z2230⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7334 u24 24),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u8 Z792 8),Z4525,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u29 Z1503 29),Z5619,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6787 u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3503,(R (R Z7445 u40 40) u80 80),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,(R Z7474 u80 80),(R u65 Z26 65)⟩,⟨(R u84 Z923 84),Z4571,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1566 29),Z5673,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2492 49),(R (R Z6821 u24 24) u40 40),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3767,(R (R Z7635 u24 24) u40 40),(R Z189 u72 72)⟩,⟨Z1102,Z4980,Z1102,Z1102⟩,⟨(R Z1817 u103 103),(R Z6044 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6973 u24 24),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z482,Z4094,(R Z7770 u40 40),Z482⟩,⟨Z1316,(R Z5137 u127 127),Z1316,Z1316⟩,⟨(R (R u39 Z2002 39) u40 40),(R (R Z6348 u64 64) u80 80),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R u113 Z2939 113),(R Z7199 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z582,(R Z4419 u127 127),Z582,Z582⟩,⟨(R (R Z1439 u20 20) u60 60),Z5512,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u44 Z2260 44),(R (R Z6625 u40 40) u64 64),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3326,(R Z7396 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R Z7502 u24 24),(R u1 Z43 1)⟩,⟨(R u84 Z968 84),Z4651,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1647,Z5719,Z1647,Z1647⟩,⟨(R u113 Z2517 113),Z6846,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3837,(R Z7658 u24 24),(R u8 Z263 8)⟩,⟨Z1142,Z5006,Z1142,Z1142⟩,⟨Z1851,(R Z6124 u24 24),Z1851,Z1851⟩,⟨(R u62 Z2743 62),(R Z7012 u40 40),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z503,Z4142,(R Z7809 u40 40),Z503⟩,⟨Z1345,Z5173,Z1345,Z1345⟩,⟨Z2136,Z6416,Z2136,Z2136⟩,⟨Z3012,Z7248,Z3012,Z3012⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4450,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u124 Z1455 124),Z5546,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2315 109),Z6704,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3376,(R Z7413 u80 80),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3677,Z7533,(R u1 Z90 1)⟩,⟨(R u84 Z1024 84),(R Z4707 u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1712,Z5796,Z1712,Z1712⟩,⟨(R u113 Z2550 113),(R Z6873 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3875,(R Z7689 u40 40),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1178,(R Z5050 u127 127),Z1178,Z1178⟩,⟨(R Z1920 u103 103),Z6220,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2785 u126 126),(R Z7076 u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u79 Z539 79),Z4171,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1365,Z5436,Z1365,Z1365⟩,⟨(R Z2185 u108 108),(R Z6480 u24 24),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3083 124),(R (R Z7295 u24 24) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z722 u77 77),Z4496,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1486 93),(R Z5597 u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2336 45),(R Z6764 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3454,(R (R Z7432 u24 24) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3730,(R Z7576 u24 24),(R u65 Z128 65)⟩,⟨(R u84 Z1040 84),Z4955,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1761,(R Z5972 u80 80),Z1761,Z1761⟩,⟨(R u49 Z2589 49),(R Z6933 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z429,Z4062,(R Z7733 u40 40),Z429⟩,⟨(R u84 Z1238 84),Z5108,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1966,(R Z6305 u80 80),Z1966,Z1966⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7147 u40 40),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z566,Z4348,Z566,Z566⟩,⟨Z1395,Z5464,Z1395,Z1395⟩,⟨Z2235,Z6552,Z2235,Z2235⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7341 u24 24),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z796,Z4529,Z796,Z796⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5633,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6791 u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3524,(R Z7450 u80 80),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3533,(R Z7456 u80 80),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4535,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1528 93),Z5653,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u44 Z2442 44),Z6797,(R u44 Z2442 44),(R u44 Z2442 44)⟩⟩,⟨⟨(R u8 Z148 8),Z3738,(R Z7596 u64 64),(R u8 Z148 8)⟩,⟨(R u29 Z1056 29),Z4961,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u39 Z1771 39),Z5992,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2604 113),(R (R Z6938 u40 40) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4068,Z7739,(R u65 Z447 65)⟩,⟨(R u93 Z1281 93),Z5117,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1973,(R Z6316 u80 80),Z1973,Z1973⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R Z7173 u80 80),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z571,(R Z4366 u127 127),Z571,Z571⟩,⟨Z1409,Z5475,Z1409,Z1409⟩,⟨(R Z2240 u108 108),(R Z6572 u40 40),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7356,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3585,(R Z7480 u80 80),(R u65 Z31 65)⟩,⟨Z928,Z4594,Z928,Z928⟩,⟨(R u93 Z1590 93),Z5688,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z6829,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3793,(R Z7643 u24 24),(R u65 Z227 65)⟩,⟨(R Z1119 u24 24),Z4986,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u44 Z1826 44),Z6068,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z6981 u24 24) u64 64),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z489,Z4102,Z7782,Z489⟩,⟨Z1323,Z5143,Z1323,Z1323⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6368,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u62 Z2963 62),(R Z7214 u64 64),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z593,Z4428,Z593,Z593⟩,⟨(R u84 Z1444 84),Z5523,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6668,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3335,(R Z7401 u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,(R Z7508 u24 24),(R u65 Z64 65)⟩,⟨Z979,(R Z4670 u127 127),Z979,Z979⟩,⟨(R Z1657 u80 80),(R Z5737 u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2523 49),Z6852,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z290,Z3848,(R (R Z7665 u24 24) u40 40),Z290⟩,⟨Z1147,Z5016,Z1147,Z1147⟩,⟨Z1863,(R Z6173 u80 80),Z1863,Z1863⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7033 u64 64),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z508,Z4148,Z7834,Z508⟩,⟨Z1350,Z5418,Z1350,Z1350⟩,⟨(R u44 Z2152 44),Z6440,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3023 u60 60),(R Z7267 u40 40),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z686,Z4470,Z686,Z686⟩,⟨(R u29 Z1468 29),(R Z5558 u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z6727,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3397,(R Z7419 u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3686,(R Z7542 u40 40),(R u1 Z101 1)⟩,⟨(R u84 Z1029 84),Z4909,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1737,(R Z5810 u127 127),Z1737,Z1737⟩,⟨(R u113 Z2555 113),Z6879,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3880,Z7700,(R u8 Z354 8)⟩,⟨Z1186,Z5092,Z1186,Z1186⟩,⟨(R Z1947 u40 40),(R Z6248 u24 24),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z7087 u40 40),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R u79 Z545 79),Z4314,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1380,Z5445,Z1380,Z1380⟩,⟨(R u44 Z2197 44),Z6500,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3093 124),(R (R Z7306 u64 64) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4514,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u93 Z1493 93),Z5603,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),(R Z6779 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3489,(R Z7438 u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3540,(R (R Z7460 u64 64) u80 80),(R u65 Z19 65)⟩,⟨Z883,(R Z4552 u127 127),Z883,Z883⟩,⟨(R u93 Z1534 93),Z5658,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2482 u108 108),(R Z6805 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u84 Z175 84),Z3758,(R (R Z7611 u40 40) u64 64),(R u84 Z175 84)⟩,⟨(R u93 Z1076 93),Z4968,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1799,Z6012,Z1799,Z1799⟩,⟨(R u113 Z2614 113),(R Z6944 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z465,Z4079,(R (R Z7747 u40 40) u64 64),Z465⟩,⟨(R u93 Z1293 93),Z5122,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1989 39),(R Z6328 u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u49 Z2902 49),(R (R Z7190 u24 24) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u44 Z575 44),Z4374,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1413,Z5489,Z1413,Z1413⟩,⟨(R u44 Z2246 44),Z6592,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 Z3309 124),(R Z7369 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R Z7484 u80 80),(R u1 Z36 1)⟩,⟨Z954,Z4600,Z954,Z954⟩,⟨(R Z1627 u24 24),(R Z5701 u127 127),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2510 113),(R Z6838 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z247,Z3800,(R Z7650 u24 24),Z247⟩,⟨Z1132,Z4993,Z1132,Z1132⟩,⟨(R u44 Z1833 44),Z6092,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2713 113),Z6995,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z496,(R Z4118 u127 127),Z7789,Z496⟩,⟨Z1329,Z5152,Z1329,Z1329⟩,⟨(R u45 Z2095 45),Z6388,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z2975 124),(R Z7232 u24 24),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4432,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5532,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2303 45),Z6680,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3351,(R Z7406 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R Z7514 u40 40),(R u65 Z68 65)⟩,⟨(R u84 Z1017 84),Z4675,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5760 u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6857 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3856,(R Z7679 u24 24),(R Z294 u72 72)⟩,⟨Z1165,Z5024,Z1165,Z1165⟩,⟨(R Z1869 u108 108),(R Z6188 u24 24),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u62 Z2754 62),(R Z7067 u64 64),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z512,Z4155,Z7844,Z512⟩,⟨Z1355,Z5424,Z1355,Z1355⟩,⟨Z2171,(R Z6452 u24 24),Z2171,Z2171⟩,⟨(R u124 Z3033 124),Z7284,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z696,Z4476,Z696,Z696⟩,⟨(R u29 Z1473 29),Z5572,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,(R Z6747 u64 64),Z2329,Z2329⟩,⟨Z3417,(R (R Z7424 u24 24) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3718,(R Z7556 u64 64),(R u65 Z115 65)⟩,⟨(R u84 Z1033 84),Z4914,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1752,(R Z5856 u127 127),Z1752,Z1752⟩,⟨Z2574,Z6896,Z2574,Z2574⟩⟩,⟨⟨(R (R u8 Z374 8) u24 24),Z3884,(R Z7710 u40 40),(R (R u8 Z374 8) u24 24)⟩,⟨Z1197,Z5097,Z1197,Z1197⟩,⟨Z1951,Z6284,Z1951,Z1951⟩,⟨(R u39 Z2801 39),(R (R Z7117 u24 24) u64 64),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u79 Z550 79),Z4327,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1384,(R Z5453 u127 127),Z1384,Z1384⟩,⟨Z2209,Z6520,Z2209,Z2209⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7320 u24 24),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z789,Z4518,Z789,Z789⟩,⟨Z1500,Z5612,Z1500,Z1500⟩,⟨(R u109 Z2364 109),(R Z6783 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3496,(R Z7442 u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R (R Z7465 u40 40) u80 80),(R u65 Z23 65)⟩,⟨(R u84 Z920 84),Z4566,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1555 29),Z5666,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6817 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z182,Z3763,(R Z7626 u64 64),Z182⟩,⟨Z1091,Z4974,Z1091,Z1091⟩,⟨(R Z1813 u103 103),(R Z6025 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2626,Z6954,Z2626,Z2626⟩⟩,⟨⟨Z476,Z4086,Z7761,Z476⟩,⟨Z1310,Z5131,Z1310,Z1310⟩,⟨(R (R u39 Z1999 39) u40 40),(R Z6341 u80 80),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R u113 Z2927 113),(R Z7196 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z579,Z4403,Z579,Z579⟩,⟨Z1425,(R Z5502 u127 127),Z1425,Z1425⟩,⟨(R u44 Z2253 44),(R Z6612 u40 40),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3320,Z7390,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R Z7489 u24 24),(R u1 Z40 1)⟩,⟨(R Z960 u20 20),(R Z4619 u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1631 u24 24) u64 64),Z5712,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2514 113),Z6843,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3829,(R Z7655 u24 24),(R u8 Z260 8)⟩,⟨Z1136,Z5002,Z1136,Z1136⟩,⟨Z1847,Z6104,Z1847,Z1847⟩,⟨Z2734,Z7006,Z2734,Z2734⟩⟩,⟨⟨Z500,Z4132,(R Z7803 u40 40),Z500⟩,⟨Z1336,Z5160,Z1336,Z1336⟩,⟨(R u109 Z2121 109),(R Z6404 u24 24),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2988 124),(R Z7240 u40 40),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4444,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u124 Z1452 124),Z5537,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6692,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3359,(R (R Z7410 u64 64) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z87,Z3671,Z7525,Z87⟩,⟨(R u84 Z1021 84),(R Z4692 u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5774,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z6862 u40 40) u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3868,(R (R Z7686 u24 24) u64 64),(R Z299 u72 72)⟩,⟨(R Z1172 u24 24),(R Z5041 u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z6204 u40 40),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7072 u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z534 u15 15),Z4166,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1359,Z5432,Z1359,Z1359⟩,⟨Z2182,(R Z6472 u24 24),Z2182,Z2182⟩,⟨(R u124 Z3079 124),(R Z7289 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4488,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5588,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2333 45),Z6753,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3433,(R (R Z7429 u24 24) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3725,(R Z7568 u24 24),(R u65 Z125 65)⟩,⟨(R u84 Z1037 84),Z4952,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1757,Z5964,Z1757,Z1757⟩,⟨(R u49 Z2578 49),Z6928,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u24 24) u40 40),Z4050,(R Z7726 u64 64),(R (R (R u8 Z379 8) u24 24) u40 40)⟩,⟨(R u84 Z1228 84),Z5104,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1961,(R Z6300 u80 80),Z1961,Z1961⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7131,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4342,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1389,Z5458,Z1389,Z1389⟩,⟨Z2231,Z6533,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7335 u24 24) u40 40),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z793,Z4526,Z793,Z793⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5620,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2385 45),(R Z6788 u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3505,(R Z7447 u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,(R Z7475 u80 80),(R u65 Z27 65)⟩,⟨(R u84 Z924 84),Z4572,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1568 29),Z5674,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2493 49),(R Z6823 u24 24),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z194,Z3769,(R Z7638 u24 24),Z194⟩,⟨Z1114,Z4981,Z1114,Z1114⟩,⟨Z1818,Z6052,Z1818,Z1818⟩,⟨(R u124 Z2662 124),(R (R Z6974 u24 24) u40 40),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z483,Z4095,(R Z7771 u40 40),Z483⟩,⟨Z1317,Z5138,Z1317,Z1317⟩,⟨(R u39 Z2003 39),Z6352,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2942,(R Z7200 u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u44 Z583 44),Z4422,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1440,Z5515,Z1440,Z1440⟩,⟨(R (R u44 Z2263 44) u60 60),(R (R Z6628 u40 40) u64 64),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3327,(R Z7397 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R Z7503 u24 24),(R u1 Z44 1)⟩,⟨(R u84 Z969 84),Z4652,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1650,Z5720,Z1650,Z1650⟩,⟨(R u113 Z2518 113),(R Z6847 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z272,Z3841,(R (R Z7659 u24 24) u64 64),Z272⟩,⟨Z1143,Z5007,Z1143,Z1143⟩,⟨Z1854,Z6132,Z1854,Z1854⟩,⟨Z2744,(R Z7013 u40 40),Z2744,Z2744⟩⟩,⟨⟨Z504,Z4143,(R Z7810 u40 40),Z504⟩,⟨Z1346,(R Z5177 u127 127),Z1346,Z1346⟩,⟨Z2144,(R Z6420 u40 40),Z2144,Z2144⟩,⟨Z3015,Z7251,Z3015,Z3015⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4451,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u84 Z1456 84),(R Z5550 u127 127),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2316 109),(R Z6708 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3378,(R Z7414 u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3679,Z7534,(R u1 Z91 1)⟩,⟨(R u84 Z1025 84),(R Z4708 u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1723,Z5797,Z1723,Z1723⟩,⟨(R u113 Z2551 113),Z6874,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u39 Z319 39),Z3876,Z7691,(R u39 Z319 39)⟩,⟨Z1180,Z5088,Z1180,Z1180⟩,⟨Z1924,Z6224,Z1924,Z1924⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7077 u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z541,Z4172,Z541,Z541⟩,⟨Z1368,Z5437,Z1368,Z1368⟩,⟨(R Z2186 u108 108),(R Z6484 u24 24),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3085 124),(R Z7296 u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u79 Z767 79),(R Z4510 u127 127),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 Z1488 93),Z5598,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6771 u40 40),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3455,(R (R (R Z7433 u24 24) u64 64) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3732,(R (R Z7577 u24 24) u64 64),(R u65 Z129 65)⟩,⟨(R u84 Z1041 84),Z4956,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1762,Z5976,Z1762,Z1762⟩,⟨(R u49 Z2590 49),(R (R Z6934 u24 24) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4063,Z7735,(R u65 Z434 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5109,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1967,(R Z6308 u80 80),Z1967,Z1967⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7149 u40 40),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z567,Z4349,Z567,Z567⟩,⟨Z1396,Z5467,Z1396,Z1396⟩,⟨(R Z2236 u108 108),Z6556,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7342 u24 24) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u8 Z797 8),Z4530,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u29 Z1508 29),(R Z5637 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2409 109),(R (R Z6792 u64 64) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3525,(R Z7451 u80 80),Z3525,Z3525⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41691 ok41691)
