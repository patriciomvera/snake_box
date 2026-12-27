import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s38914 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 140751448227862) (lf 57349)) (node (lf 15772016811) (lf 11543085072) (lf 15772016811) (lf 15772016811)) (node (lf 630859) (lf 9150593965840568942644) (lf 630859) (lf 630859)) (node (lf 1117020815994978472) (lf 138005219770486) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1138699) (lf 3408241) (lf 130849266139174) (lf 1138699)) (node (lf 1482805) (lf 8264916051025648255006) (lf 1482805) (lf 1482805)) (node (lf 7852433429) (lf 138553498501216) (lf 7852433429) (lf 7852433429)) (node (lf 68727329415221) (lf 134148203528200) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3556941829) (lf 10940039198) (lf 1107993268392067128) (lf 3556941829)) (node (lf 516147) (lf 98967321215016) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 96767426330644) (lf 1827019) (lf 1827019)) (node (lf 66528306077753) (lf 1098975075497836556) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15033958558) (lf 12885450816) (lf 9076861061328427384936) (lf 15033958558)) (node (lf 17248559293) (lf 7896161321232462676012) (lf 17248559293) (lf 17248559293)) (node (lf 1990891) (lf 11812429880) (lf 1990891) (lf 1990891)) (node (lf 3178765) (lf 7231862348601457147924) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3211591) (lf 140748494520356) (lf 1204363)) (node (lf 130304007577765) (lf 1135007169977434128) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 9150548930943806783542) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 1130538762238869612) (lf 7315497005) (lf 7315497005))) (node (node (lf 3020038157) (lf 3342711) (lf 1107994367903711270) (lf 3020038157)) (node (lf 134702322573461) (lf 7084369466302363254814) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839151175) (lf 107762541953032) (lf 5839151175) (lf 5839151175)) (node (lf 139104664576181) (lf 134148203675656) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47832447049751) (lf 783720896249823267) (lf 140753326932024) (lf 47832447049751)) (node (lf 2056371) (lf 8265042157312772997160) (lf 2056371) (lf 2056371)) (node (lf 761941) (lf 1130512368188047382) (lf 761941) (lf 761941)) (node (lf 1007731) (lf 9076861010750892507148) (lf 1007731) (lf 1007731))) (node (node (lf 88255274414891845003001860) (lf 13691543628) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943859833552900) (lf 9150404811357684154414) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 135251742646390) (lf 7852564517) (lf 7852564517)) (node (lf 3326231) (lf 891794094777892884) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 936856485638996004) (lf 4630814725)) (node (lf 11142328842320922066958) (lf 13690830864) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707854109071898083468) (lf 7896161332227578953792) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909419) (lf 96766955520008) (lf 909419) (lf 909419))) (node (node (lf 2080514063) (lf 95668450738192) (lf 1108019656671526950) (lf 2080514063)) (node (lf 65424767508519) (lf 112160789856286) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108003719927611542) (lf 17181925384) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9298276040562678857908) (lf 130855843250184) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 118209782145171) (lf 864786796906020910) (lf 1153049061109858372) (lf 118209782145171)) (node (lf 12953559221) (lf 9150593959243499175976) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 1130511269615927332) (lf 6376054815) (lf 6376054815)) (node (lf 9335178535360133824700) (lf 1107963581577871374) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 56628003266567) (lf 15033983072) (lf 56628003266567) (lf 56628003266567)) (node (lf 6912794631) (lf 116559910174766) (lf 6912794631) (lf 6912794631)) (node (lf 7047274535) (lf 135250333057080) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 792723704437309462) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764917767) (lf 3473761) (lf 1153055656032239652) (lf 4764917767)) (node (lf 106114751766697) (lf 6715371534432717832222) (lf 106114751766697) (lf 106114751766697)) (node (lf 123159329734856) (lf 116561923440716) (lf 123159329734856) (lf 123159329734856)) (node (lf 1990771) (lf 90163711868936) (lf 1990771) (lf 1990771))) (node (node (lf 149534722342920) (lf 548880) (lf 140750777352262) (lf 149534722342920)) (node (lf 66524279136309) (lf 7379472340983537303592) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549304248285167688) (lf 140747891376140) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 135805995245751) (lf 936830095748923404) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1279072875734794252) (lf 864791194952532022) (lf 1153052359779008582) (lf 1279072875734794252)) (node (lf 12953575583) (lf 98967589650476) (lf 12953575583) (lf 12953575583)) (node (lf 827459) (lf 138001863180326) (lf 827459) (lf 827459)) (node (lf 3285391) (lf 1153030365788028942) (lf 3285391) (lf 3285391))) (node (node (lf 10920940896786378424328) (lf 783718697226534928) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 4899528713) (lf 7379562419573154644020) (lf 4899528713) (lf 4899528713)) (node (lf 8121032777) (lf 114362498113606) (lf 8121032777) (lf 8121032777)) (node (lf 3522863) (lf 96767090032662) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 548871) (lf 3440961) (lf 1153055655092715542) (lf 548871)) (node (lf 59926403915789) (lf 1116988373152940048) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772246155) (lf 138550545711156) (lf 15772246155) (lf 15772246155)) (node (lf 15906726091) (lf 1130533264412213352) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 3539313) (lf 891820483057057830) (lf 9597722763)) (node (lf 64324987412517) (lf 7084333437505344225310) (lf 64324987412517) (lf 64324987412517)) (node (lf 117112149942421) (lf 137998238859272) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528305913909) (lf 107763951239176) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14295408787) (lf 783718705078321192) (lf 1098987168514752568) (lf 14295408787)) (node (lf 11585104751533025017898) (lf 9297978760649094119464) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2056403) (lf 1130531059751780372) (lf 2056403) (lf 2056403)) (node (lf 141303956300021) (lf 140746884055052) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 417827) (lf 954873085252239432) (lf 9076870070726705397868) (lf 417827)) (node (lf 565315) (lf 9150548925446248644652) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 108863463579718) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 81367618863124) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597587) (lf 3375437) (lf 114361021792292) (lf 1597587)) (node (lf 130303739076749) (lf 954868679756480528) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 9298276005921082507318) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 140754334629998) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 130855843250214) (lf 81000834017446539126980612)) (node (lf 134702322458773) (lf 7379562407478526738462) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 13959913480) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641205973) (lf 114362363183112) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10256777044239291965446) (lf 864785697394393132) (lf 140753863868472) (lf 10256777044239291965446)) (node (lf 9224227824150015983770) (lf 7822338313941447966760) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305045) (lf 1130537656955863062) (lf 15101305045) (lf 15101305045)) (node (lf 2072701) (lf 666610812726706190) (lf 2072701) (lf 2072701))) (node (node (lf 125905692598437) (lf 1117009266760155220) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377215173) (lf 7822284274044454305838) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 107762541953080) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 1107966880112902164) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074183301) (lf 3277145) (lf 9076689887159191650340) (lf 11074183301)) (node (lf 131404458762415) (lf 1117010363385823248) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449665551) (lf 9298167925027583557696) (lf 7449665551) (lf 7449665551)) (node (lf 7449960495) (lf 1062930883167813640) (lf 7449960495) (lf 7449960495))) (node (node (lf 3154370575) (lf 109955994902544) (lf 13960085560) (lf 3154370575)) (node (lf 93696104730989123407855654) (lf 116558836432926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839167561) (lf 137998104838156) (lf 5839167561) (lf 5839167561)) (node (lf 66528440148023) (lf 1062977062656868360) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7896026205551422750854) (lf 13087653934) (lf 1153052359644790852) (lf 7896026205551422750854)) (node (lf 16980091061) (lf 136350717116456) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 138002669273124) (lf 14967038111) (lf 14967038111)) (node (lf 141304157634784) (lf 891809492772634638) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1384489) (lf 16912769148) (lf 1384489) (lf 1384489)) (node (lf 127007083520135) (lf 9150593962542034059310) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986798631) (lf 891820488761327684) (lf 7986798631) (lf 7986798631)) (node (lf 3260711) (lf 9076536757075279380502) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 108863462883366) (lf 13355901063)) (node (lf 105564995961000) (lf 7822176178857304195102) (lf 105564995961000) (lf 105564995961000)) (node (lf 14430150867) (lf 136353133035596) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395719213236274) (lf 1062939679260966920) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3422740499) (lf 783715955963707422) (lf 134154378674292) (lf 3422740499)) (node (lf 35737953542185) (lf 9150359772062875484200) (lf 35737953542185) (lf 35737953542185)) (node (lf 761931) (lf 85221680922638) (lf 761931) (lf 761931)) (node (lf 1117028513516011702) (lf 792723703766220812) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1288081174635470870) (lf 1008913531129298998) (lf 1099005866386817128) (lf 1288081174635470870)) (node (lf 864796144030826654) (lf 9297978762848117375020) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 942187) (lf 16846028838) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 1098992667818098702) (lf 3350935) (lf 3350935))) (node (node (lf 127555161366692) (lf 954855485616750608) (lf 127555161366692) (lf 127555161366692)) (node (lf 57729259970569) (lf 105565196386356) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915977) (lf 1130533262130511942) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359031) (lf 1107982275423682582) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 882795691481808932) (lf 1138821)) (node (lf 11068532865973856059404) (lf 900818886352863248) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551661581) (lf 105565330604086) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 140753058881640) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 3277173) (lf 1071964470836232230) (lf 13624270987)) (node (lf 64325255864341) (lf 9150368773764572102686) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 90170355646472) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676557187077582389300) (lf 130853695766536) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14295670933) (lf 864783498371137576) (lf 129756331606072) (lf 14295670933)) (node (lf 1548443) (lf 7822284270745919422504) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 1130538756333289492) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1153058410315284712) (lf 8560181039900245147660) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1351717) (lf 13422362659) (lf 1153056760912593012) (lf 1351717)) (node (lf 1614019) (lf 123156845821996) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 127555161251944) (lf 7315726437) (lf 7315726437)) (node (lf 3522833) (lf 1044916484390043668) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409359877) (lf 3539277) (lf 140749300858916) (lf 1409359877)) (node (lf 8707709976289488486540) (lf 918844280247222288) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629957) (lf 7822320312737077985344) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127393965) (lf 140754334695542) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112159649513604) (lf 3416479) (lf 1062977062656868390) (lf 112159649513604)) (node (lf 1098977826827436180) (lf 9150449838557864919070) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116164759) (lf 129752774836232) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664461493) (lf 114362497417224) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671546503) (lf 954870334929666092) (lf 1153030369411907652) (lf 10671546503)) (node (lf 532541) (lf 7896161319033439420456) (lf 532541) (lf 532541)) (node (lf 16980353237) (lf 140754333909014) (lf 16980353237) (lf 16980353237)) (node (lf 141304224719085) (lf 96766553014286) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125906229502117) (lf 14228676692) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 9298059828740921819182) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 16846028856) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 1098992668220751892) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3391835) (lf 1071971071530221604) (lf 1105927)) (node (lf 1071961176731410602) (lf 1135030259721961488) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 1504262754990112782) (lf 112163608428616) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 16040935598) (lf 82465922400264) (lf 16040935598) (lf 16040935598))) (node (node (lf 783713206178758790) (lf 112163272884240) (lf 134152230699064) (lf 783713206178758790)) (node (lf 135802505322647) (lf 9298167906335885885470) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120885321) (lf 114359612309516) (lf 8120885321) (lf 8120885321)) (node (lf 13798705064518622036022) (lf 140753326931976) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 1269907) (lf 918833290969448500) (lf 1062963874557165638) (lf 1269907)) (node (lf 4362592311) (lf 7822203208151649861676) (lf 4362592311) (lf 4362592311)) (node (lf 15101321425) (lf 1130537657895387172) (lf 15101321425) (lf 15101321425)) (node (lf 141303889002688) (lf 114358739206158) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 31338833174537) (lf 783713199668314128) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035937878814244998) (lf 136351119769646) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257863) (lf 1130531062973005892) (lf 15638257863) (lf 15638257863)) (node (lf 3162411) (lf 882787994900414486) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40133315338245) (lf 3178857) (lf 134152230699046) (lf 40133315338245)) (node (lf 3691405331) (lf 92369580261406) (lf 3691405331) (lf 3691405331)) (node (lf 14430134419) (lf 117661971955796) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 11811471368) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 900809546275553310) (lf 1108015262517346412) (lf 14161191059)) (node (lf 11511056563710617616424) (lf 8264925063722461151272) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 680011) (lf 114359612325902) (lf 680011) (lf 680011)) (node (lf 2039929) (lf 96766418796556) (lf 2039929) (lf 2039929))) (node (node (lf 12819095695) (lf 13087719478) (lf 1108015264664830060) (lf 12819095695)) (node (lf 1441187619047702584) (lf 8265006130714777223212) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 138004547862566) (lf 1925349) (lf 1925349)) (node (lf 3514795) (lf 9076861011850404134926) (lf 3514795) (lf 3514795))) (node (node (lf 1400875) (lf 11274616848) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 9298059832039456702516) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899561) (lf 140750777180230) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211577) (lf 1098960780235571222) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 1062939679260983332) (lf 1138823)) (node (lf 95119232770189) (lf 12080021520) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 7822338321638029361206) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792478765) (lf 1099008061853302892) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1140957195) (lf 3211639) (lf 1044943972181000230) (lf 1140957195)) (node (lf 93091568025198314593337364) (lf 7527082316872943042590) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098995421161226388) (lf 11812429832) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104933028083) (lf 108856349229064) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 30238650327059) (lf 954870334661230632) (lf 17181573176) (lf 30238650327059)) (node (lf 1564827) (lf 105564391079976) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 96767426347030) (lf 8389402717) (lf 8389402717)) (node (lf 140754200477928) (lf 1098992667683880972) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 55528894341157) (lf 963882483530252364) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 8264952088618760306734) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 130853696135278) (lf 7852630117) (lf 7852630117)) (node (lf 3195157) (lf 96766955814932) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3457359) (lf 1044925280483213348) (lf 2483134469)) (node (lf 25841409253391) (lf 13422362640) (lf 25841409253391) (lf 25841409253391)) (node (lf 8117504253868195217548) (lf 109964048269376) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930401964) (lf 96766552817672) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 112161729912964) (lf 3539325) (lf 140753326932006) (lf 112161729912964)) (node (lf 31339772796967) (lf 7822338308443889827870) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 135250333057032) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298276040563618513076) (lf 1107994367903711240) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14429642887) (lf 1135001675037114412) (lf 1098992671441977412) (lf 14429642887)) (node (lf 8389107765) (lf 116559507521576) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 138000521789476) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345131228) (lf 114358739058702) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8412526037914533249156) (lf 1135030262339436640) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 112161863598126) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 138004547862584) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 1153049057888632852) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764803079) (lf 3539291) (lf 8707908128071660404772) (lf 4764803079)) (node (lf 1071961176664260750) (lf 16912449552) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123159329734856) (lf 123158724870216) (lf 123159329734856) (lf 123159329734856)) (node (lf 202317522370664) (lf 1062931982679457800) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 95668115988614) (lf 136352529055760) (lf 140750643134532) (lf 95668115988614)) (node (lf 135252212596886) (lf 138549069316126) (lf 135252212596886) (lf 135252212596886)) (node (lf 8120967241) (lf 1130533258238197772) (lf 8120967241) (lf 8120967241)) (node (lf 136905775538359) (lf 140753998102536) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 156134677839884) (lf 1008913530995081268) (lf 140751448621126) (lf 156134677839884)) (node (lf 4228309023) (lf 95669054717996) (lf 4228309023) (lf 4228309023)) (node (lf 17248821457) (lf 11812429862) (lf 17248821457) (lf 17248821457)) (node (lf 3195139) (lf 936856484162600974) (lf 3195139) (lf 3195139))) (node (node (lf 57728185999397) (lf 1116979577059786768) (lf 57728185999397) (lf 57728185999397)) (node (lf 4899528773) (lf 8264961099116549947444) (lf 4899528773) (lf 4899528773)) (node (lf 1108016365787996358) (lf 1130537660042870852) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3359023) (lf 1062931982679588886) (lf 3359023) (lf 3359023)))) (node (node (node (lf 79791760605864921497911300) (lf 3342697) (lf 108856349229094) (lf 79791760605864921497911300)) (node (lf 12282388627) (lf 7379472335485979164702) (lf 12282388627) (lf 12282388627)) (node (lf 5704933445) (lf 123159664394326) (lf 5704933445) (lf 5704933445)) (node (lf 2007157) (lf 13958955016) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 963859941058854942) (lf 140753998577782) (lf 7748434236364146507923)) (node (lf 11511308769138242388008) (lf 7084360464600666636328) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1810635) (lf 1130538755930636302) (lf 1810635) (lf 1810635)) (node (lf 8121147497) (lf 882802293383659532) (lf 8121147497) (lf 8121147497))) (node (node (lf 1581215) (lf 954870336271843392) (lf 1108019662711341172) (lf 1581215)) (node (lf 12953575601) (lf 7822338316140471222316) (lf 12953575601) (lf 12953575601)) (node (lf 1925351) (lf 135250333057062) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 675621310516346900) (lf 3211529) (lf 3211529))) (node (node (lf 11745468587) (lf 954857684640038928) (lf 11745468587) (lf 11745468587)) (node (lf 127556839325892) (lf 112162266251316) (lf 127556839325892) (lf 127556839325892)) (node (lf 1117020816129425576) (lf 129756331991148) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3391803) (lf 1153029266813255702) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 8707908120375079010326) (lf 155653)) (node (lf 15771984011) (lf 810743593928343568) (lf 15771984011) (lf 15771984011)) (node (lf 876619) (lf 9298167918430513791028) (lf 876619) (lf 876619)) (node (lf 1925227) (lf 17181573275) (lf 1925227) (lf 1925227))) (node (node (lf 1006739467) (lf 3457393) (lf 134148203675686) (lf 1006739467)) (node (lf 31339638579237) (lf 9150359766565317345310) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 138555109113976) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867093) (lf 135247849373704) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5704687637) (lf 10603749406) (lf 140750642249784) (lf 5704687637)) (node (lf 516139) (lf 7379517376979811090472) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 138000521658388) (lf 2056415) (lf 2056415)) (node (lf 8121131065) (lf 140749300662284) (lf 8121131065) (lf 8121131065))) (node (node (lf 303139) (lf 13087801408) (lf 1153051262549065832) (lf 303139)) (node (lf 17248559281) (lf 8265096202707324796972) (lf 17248559281) (lf 17248559281)) (node (lf 1925315) (lf 16845766712) (lf 1925315) (lf 1925315)) (node (lf 3195149) (lf 936838892378947604) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3260743) (lf 96768029556772) (lf 1335435)) (node (lf 103915728511117) (lf 12214255632) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886871693) (lf 117659958689846) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824868412175078228012) (lf 140754334613612) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5167521805) (lf 3375481) (lf 140750776483878) (lf 5167521805)) (node (lf 103915996881045) (lf 8264961087021922041886) (lf 103915996881045) (lf 103915996881045)) (node (lf 7986667591) (lf 138001863180296) (lf 7986667591) (lf 7986667591)) (node (lf 139104933028069) (lf 135247849521160) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10256777031044682629126) (lf 783720904101576748) (lf 1108016358136594488) (lf 10256777031044682629126)) (node (lf 1400987) (lf 9150485872852442087464) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 1130531059885998102) (lf 8389369933) (lf 8389369933)) (node (lf 2072827) (lf 1153051256375050252) (lf 2072827) (lf 2072827))) (node (node (lf 88255274414894044026257412) (lf 13691805772) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747322053) (lf 9297978763947629002798) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 138005219508342) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 114359141859348) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 8707745998485074772004) (lf 10000375941)) (node (lf 11142328850567594852366) (lf 1117009263874179088) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7449698375) (lf 8265096213702441074752) (lf 7449698375) (lf 7449698375)) (node (lf 909415) (lf 81367618715656) (lf 909415) (lf 909415))) (node (node (lf 3154255887) (lf 98966985670672) (lf 140753863868454) (lf 3154255887)) (node (lf 65424767508503) (lf 7896161313535881281566) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553853078) (lf 698139315498287116) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023543) (lf 134154378182664) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488007) (lf 954870335063883822) (lf 9003074065242245660740) (lf 100615985488007)) (node (lf 12953559213) (lf 9298167911833444024360) (lf 12953559213) (lf 12953559213)) (node (lf 778271) (lf 891802896575283236) (lf 778271) (lf 778271)) (node (lf 141304224751841) (lf 140747018125326) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 88858040197222780681601030) (lf 1135043456478969976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821732469624815622) (lf 8265105211006091182126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 138005219033144) (lf 7449927751) (lf 7449927751)) (node (lf 3326245) (lf 738672806019235862) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 1153056755543883812) (lf 4765048839)) (node (lf 864788446912544936) (lf 7084306415907579953182) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1728595) (lf 8265105227498765598796) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 891802890870751240) (lf 7986913395) (lf 7986913395))) (node (node (lf 149534722326536) (lf 1597456) (lf 127557308907624) (lf 149534722326536)) (node (lf 35737953558569) (lf 7527046293573482151976) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549304248956272712) (lf 140754333827084) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 135805189939383) (lf 8559955859918876213260) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1302559) (lf 900819991971561526) (lf 1153055658313941062) (lf 1302559)) (node (lf 12819292335) (lf 7822239236948668891180) (lf 12819292335) (lf 12819292335)) (node (lf 827427) (lf 108862053597222) (lf 827427) (lf 827427)) (node (lf 3293443) (lf 1044949472289554446) (lf 3293443) (lf 3293443))) (node (node (lf 128104984289445) (lf 819747494782369808) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259986953) (lf 7896071253637961613364) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032745) (lf 138002669551686) (lf 8121032745) (lf 8121032745)) (node (lf 3375413) (lf 882802294054748182) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 155659) (lf 3473729) (lf 1153056754604359702) (lf 155659)) (node (lf 11068316684945203691532) (lf 1135002771930857488) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1053954476615417994) (lf 7822284278442500816950) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726059) (lf 1130534363923857512) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 3359091) (lf 114362363183142) (lf 11476770955)) (node (lf 64324987412501) (lf 7822203200455068467230) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470319253) (lf 85222083428360) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329300533) (lf 108863462883336) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 117110136283283) (lf 878297596123529256) (lf 1107994367903711288) (lf 117110136283283)) (node (lf 1564861) (lf 100066832859176) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 1062934734143586324) (lf 1728667) (lf 1728667)) (node (lf 136905775554793) (lf 8560172032700990390284) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1351843) (lf 963880284506996808) (lf 9076897092324469669996) (lf 1351843)) (node (lf 581699) (lf 117659287601196) (lf 581699) (lf 581699)) (node (lf 1597603) (lf 138001998282822) (lf 1597603) (lf 1597603)) (node (lf 3408145) (lf 882786895388786708) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 1044931881579905060) (lf 7158066364012550996100)) (node (lf 6936768500368374268044) (lf 1116998268757737488) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960662733) (lf 136351656640566) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127590605) (lf 1130538762775740532) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112711552835723) (lf 3219847) (lf 134154378182694) (lf 112711552835723)) (node (lf 846776247694688404) (lf 7527136360068471586846) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 103367511432038389123694614) (lf 16846028808) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905641205941) (lf 1044942872669356040) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10671546515) (lf 900814494413422636) (lf 140753998102584) (lf 10671546515)) (node (lf 1548349) (lf 9150503887250951602216) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 1107970730551590934) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675216444) (lf 675618011981463566) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 99517145063557) (lf 1117009268907638868) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111478853765) (lf 8265006131814288850990) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 138001863180344) (lf 15638241445) (lf 15638241445)) (node (lf 3490077) (lf 140747420925972) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3293529) (lf 1153030367264423972) (lf 13221666949)) (node (lf 131403519221903) (lf 1135024762163740688) (lf 131403519221903) (lf 131403519221903)) (node (lf 1504262754990112838) (lf 123158187999296) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 16040935654) (lf 1098959680723648520) (lf 16040935654) (lf 16040935654))) (node (node (lf 81604190059559036492267526) (lf 109962102112272) (lf 127555160834104) (lf 81604190059559036492267526)) (node (lf 93696104730989123407855638) (lf 9150548917749667250206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120885333) (lf 96767426265100) (lf 8120885333) (lf 8120885333)) (node (lf 65428660084791) (lf 140753058463752) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1237141) (lf 819754099167117364) (lf 1153055658179723332) (lf 1237141)) (node (lf 16980091053) (lf 138549740404776) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 1044925283906158628) (lf 1843297) (lf 1843297)) (node (lf 141304157634752) (lf 114361021612046) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 31338833174565) (lf 16913031292) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023044231) (lf 9298167915131978907694) (lf 127008023044231) (lf 127008023044231)) (node (lf 6912794663) (lf 1130512371275055172) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 1153011674626949142) (lf 3309863) (lf 3309863)))) (node (node (node (lf 108861718642823) (lf 3195235) (lf 13960085542) (lf 108861718642823)) (node (lf 105564995944616) (lf 8264898036627138740254) (lf 105564995944616) (lf 105564995944616)) (node (lf 16309199059) (lf 138552156323916) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 1098968476816801800) (lf 16577896691) (lf 16577896691))) (node (node (lf 10109185075051545919507) (lf 810737553727979550) (lf 135253890302070) (lf 10109185075051545919507)) (node (lf 66524816023605) (lf 9297933724652820332584) (lf 66524816023605) (lf 66524816023605)) (node (lf 1007709) (lf 137998239055886) (lf 1007709) (lf 1007709)) (node (lf 9150697582724241866934) (lf 936838891842076684) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1288081174635470862) (lf 1116992774085738550) (lf 1108013065641574504) (lf 1288081174635470862)) (node (lf 1581121) (lf 100067101294636) (lf 1581121) (lf 1581121)) (node (lf 942147) (lf 127553751547942) (lf 942147) (lf 942147)) (node (lf 3416479) (lf 1107999867072856078) (lf 3416479) (lf 3416479))) (node (node (lf 15570641060) (lf 1008898681950502928) (lf 15570641060) (lf 15570641060)) (node (lf 7047028745) (lf 7527172400960118521908) (lf 7047028745) (lf 7047028745)) (node (lf 136904835915945) (lf 1130534361642156102) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424567) (lf 140749300744214) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 891802890870767652) (lf 1204357)) (node (lf 11068532865973856010252) (lf 954862082686615568) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12249124504285601153092) (lf 7896107283534492270646) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9224444023324234301610) (lf 140754334580840) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624500363) (lf 3309941) (lf 1098986069003108390) (lf 13624500363)) (node (lf 64324987297813) (lf 9297942726354516951070) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364932) (lf 137999715434504) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 112434676557187077582258228) (lf 134152230699016) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 117110136283269) (lf 918826693899681832) (lf 130855843250232) (lf 117110136283269)) (node (lf 2056381) (lf 8265006128515753967656) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 140747891441684) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284712) (lf 1153030365653811212) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 29140078370853) (lf 13422362691) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 136350985551916) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 138004279984232) (lf 7852597349) (lf 7852597349)) (node (lf 3358995) (lf 1071938082556919828) (lf 3358995) (lf 3358995)))) (node (node (node (lf 2483101701) (lf 3359055) (lf 882795691481956388) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 954873077803057168) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 7896107289032050409536) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413930598604) (lf 96766418583560) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 918828891447050372) (lf 3441021) (lf 1108013059601661990) (lf 918828891447050372)) (node (lf 9002857884217955877012) (lf 9298023791147809767454) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068487) (lf 138004547862536) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664330421) (lf 1044943972181000200) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12282224791) (lf 1008900885470511148) (lf 1044949475913433156) (lf 12282224791)) (node (lf 8389140541) (lf 8265096200508301541416) (lf 8389140541) (lf 8389140541)) (node (lf 16980353229) (lf 90170355662884) (lf 16980353229) (lf 16980353229)) (node (lf 141304224719037) (lf 78069083979790) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6641602578041397330052) (lf 1135024766928781398) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172896167502018) (lf 109962840309806) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 127553751547960) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 1107999867475509268) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006706695) (lf 3440987) (lf 1098992669294493732) (lf 1006706695)) (node (lf 1071953480082866318) (lf 15033171984) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1504262754990080014) (lf 7896161336625625464904) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 16040902830) (lf 82467130359816) (lf 16040902830) (lf 16040902830))) (node (node (lf 86871016292486) (lf 116561319460880) (lf 135251742343224) (lf 86871016292486)) (node (lf 104465887019158) (lf 123155906297886) (lf 104465887019158) (lf 104465887019158)) (node (lf 6510256201) (lf 138002669076492) (lf 6510256201) (lf 6510256201)) (node (lf 113038991888536552793096246) (lf 140753461166088) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1269899) (lf 954862087988478004) (lf 1071971073811923014) (lf 1269899)) (node (lf 4362592303) (lf 8264925065921484406828) (lf 4362592303) (lf 4362592303)) (node (lf 17248821471) (lf 1130538757407031332) (lf 17248821471) (lf 17248821471)) (node (lf 1157563659344150720) (lf 1098956382189060110) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 57728185999399) (lf 900806791724777488) (lf 57728185999399) (lf 57728185999399)) (node (lf 8486466154191170060422) (lf 138550143057966) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 1062957274601717828) (lf 16577847527) (lf 16577847527)) (node (lf 3375405) (lf 891795194289373206) (lf 3375405) (lf 3375405)))) (node (node (node (lf 40134926016521) (lf 3211625) (lf 135251742343206) (lf 40134926016521)) (node (lf 12282405043) (lf 6420241643651337650206) (lf 12282405043) (lf 12282405043)) (node (lf 16309182611) (lf 123159530176596) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 3758407688) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 900827138461597726) (lf 140753327489132) (lf 12013723795)) (node (lf 94300641436780481776877608) (lf 9150368779262130241576) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 12765696389844770111562) (lf 114358739755022) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 66528440393833) (lf 114358604840972) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14966579343) (lf 900825489529700416) (lf 140753327751276) (lf 14966579343)) (node (lf 175926223028284) (lf 9150449846254446313516) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990885) (lf 130852286480422) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 1153051256509267982) (lf 3547567) (lf 3547567))) (node (node (lf 3154485291) (lf 783720896249823248) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035269) (lf 109963242962996) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474212521) (lf 140754334302278) (lf 128108474212521) (lf 128108474212521)) (node (lf 3277113) (lf 1107967979624529942) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1071946878649942052) (lf 1204359)) (node (lf 130303739125925) (lf 864791188308672528) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323595) (lf 8265060179407863906358) (lf 130306155323595) (lf 130306155323595)) (node (lf 8389501029) (lf 1130537662727225452) (lf 8389501029) (lf 8389501029))) (node (node (lf 5167489035) (lf 3252619) (lf 1062958370958917670) (lf 5167489035)) (node (lf 93091568025196665124454420) (lf 8264952079822667284510) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002017000365523092) (lf 16845766664) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641320661) (lf 13959102472) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 47830836371475) (lf 1116985077504344104) (lf 1062977062656868408) (lf 47830836371475)) (node (lf 2056383) (lf 7527172394363048755240) (lf 2056383) (lf 2056383)) (node (lf 794717) (lf 138000521674774) (lf 794717) (lf 794717)) (node (lf 140754200461544) (lf 1107999866938638348) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 88253503491431971867082756) (lf 1008918477656555596) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926090784102505085681668) (lf 9297969756748374245422) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693637) (lf 138004682637422) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 114361021661204) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3539279) (lf 1098968476816965668) (lf 4630618117)) (node (lf 34637770711055) (lf 954875276826345488) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707800064226900869260) (lf 7896125303430559924288) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298226494919463764140) (lf 114358738862088) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171471) (lf 3383707) (lf 1099009158747635750) (lf 1171471)) (node (lf 34638441930791) (lf 7896125284738862252062) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108007568553951430) (lf 138005219033096) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040563618382004) (lf 140750776483848) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14429905047) (lf 11544059948) (lf 1107999870696734788) (lf 14429905047)) (node (lf 499757) (lf 8265105207707556298792) (lf 499757) (lf 499757)) (node (lf 794719) (lf 90170355810340) (lf 794719) (lf 794719)) (node (lf 9445872513900345131196) (lf 1044913185855160334) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8412526040113556504708) (lf 15033172003) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 8265096203806836424750) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 130852286480440) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 9076861015148939018260) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543626759) (lf 3318163) (lf 1153049058962374692) (lf 1543626759)) (node (lf 97318524526761) (lf 6346436652957855711262) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027423944) (lf 136352864600136) (lf 14027423944) (lf 14027423944)) (node (lf 24696963180) (lf 140747554865160) (lf 24696963180) (lf 24696963180))) (node (node (lf 783713206178758790) (lf 138549404860432) (lf 114362498285638) (lf 783713206178758790)) (node (lf 135252682399894) (lf 6641602578033813061672) (lf 135252682399894) (lf 135252682399894)) (node (lf 12691900407449786155080) (lf 1130534357749841932) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 136905775440087) (lf 639588116658765836) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 156136825323532) (lf 1116991674574110772) (lf 1153049061244076102) (lf 156136825323532)) (node (lf 4228243487) (lf 7084360466799689891884) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942032) (lf 16845766694) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3219847) (lf 8781532962685419290638) (lf 3219847) (lf 3219847))) (node (node (lf 57727112224777) (lf 1134993975837704208) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 9150404814656219037748) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 1130538759554515012) (lf 1908841) (lf 1908841)) (node (lf 3408175) (lf 1071939182068547606) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9740205152082650513412) (lf 3244397) (lf 13959102502) (lf 9740205152082650513412)) (node (lf 16308953267) (lf 7527046288075924013086) (lf 16308953267) (lf 16308953267)) (node (lf 46734814781461) (lf 136353804124246) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867123) (lf 127550328455176) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1220629) (lf 1008913529518686238) (lf 891820483057057848) (lf 1220629)) (node (lf 516157) (lf 7379508369780556333096) (lf 516157) (lf 516157)) (node (lf 2056413) (lf 140747891392526) (lf 2056413) (lf 2056413)) (node (lf 66528440295481) (lf 891809492638416908) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1843359) (lf 1116998271643877440) (lf 140753864622196) (lf 1843359)) (node (lf 141300197744817) (lf 8265060173910305767468) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990887) (lf 138005219033126) (lf 1990887) (lf 1990887)) (node (lf 3260681) (lf 738671705299648532) (lf 3260681) (lf 3260681))) (node (node (lf 11611234443) (lf 1008900880973791248) (lf 11611234443) (lf 11611234443)) (node (lf 127557309112518) (lf 116560312827956) (lf 127557309112518) (lf 127557309112518)) (node (lf 1049465172316979368) (lf 138004548681836) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3440955) (lf 936857584211116054) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155655) (lf 3375425) (lf 1153049058022850582) (lf 155655)) (node (lf 1417261) (lf 918829986595848208) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 123157382692916) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 17181925584) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885787659) (lf 3482023) (lf 135247849521190) (lf 2885787659)) (node (lf 31339638579221) (lf 9297933719155262193694) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726246480931749908) (lf 129752774959212) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727597867061) (lf 17180180488) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182981059645083369476) (lf 13087522846) (lf 114362497417272) (lf 10182981059645083369476)) (node (lf 1007679) (lf 8264961092519480180776) (lf 1007679) (lf 1007679)) (node (lf 1826971) (lf 137998641856532) (lf 1826971) (lf 1826971)) (node (lf 8121032761) (lf 114358604988428) (lf 8121032761) (lf 8121032761))) (node (node (lf 319523) (lf 918844288233209928) (lf 1153055660595642472) (lf 319523)) (node (lf 1153027620231151792) (lf 9150539918246993887276) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925283) (lf 107763951951940) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 8707601874500905631764) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3293511) (lf 882802294994272292) (lf 1597579)) (node (lf 130304007577741) (lf 900825483422728208) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301381) (lf 9298167919530025418806) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127639757) (lf 1130537662861443182) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42334217707533) (lf 3424633) (lf 127557308317734) (lf 42334217707533)) (node (lf 134702859460773) (lf 9150404802561591132190) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839052823) (lf 108862053597192) (lf 5839052823) (lf 5839052823)) (node (lf 139104933028053) (lf 17180327944) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10256777044239291965458) (lf 810742501865848876) (lf 140753461166136) (lf 10256777044239291965458)) (node (lf 2056363) (lf 9298059825442386935848) (lf 2056363) (lf 2056363)) (node (lf 761933) (lf 1062934734277804054) (lf 761933) (lf 761933)) (node (lf 2056435) (lf 1153052355886694412) (lf 2056435) (lf 2056435))) (node (node (lf 99517413531813) (lf 963886881576763476) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840344261) (lf 100067235512366) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 17181311131) (lf 15906709733) (lf 15906709733)) (node (lf 3391773) (lf 1062930883168108564) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074117765) (lf 3178841) (lf 1153029267752779812) (lf 11074117765)) (node (lf 11142328850567594819598) (lf 1135023662652096528) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5033746447) (lf 116561118134336) (lf 5033746447) (lf 5033746447)) (node (lf 7449927727) (lf 882786895388639240) (lf 7449927727) (lf 7449927727))) (node (node (lf 2080497675) (lf 100066497314832) (lf 107763951239224) (lf 2080497675)) (node (lf 65424633159703) (lf 9150539910550412492830) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 1130484879725854732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440377399) (lf 135253889826824) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 118209782210711) (lf 1116999921649516590) (lf 9076861041537218084932) (lf 118209782210711)) (node (lf 16980123837) (lf 123156577386536) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 1130512369127571492) (lf 15101321431) (lf 15101321431)) (node (lf 141304224751809) (lf 96766553161742) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 88859811084653856798556166) (lf 16644333688) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023060679) (lf 9298122879135705120814) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 17181139000) (lf 7449927719) (lf 7449927719)) (node (lf 3162407) (lf 7305649325995941199894) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 11811618854) (lf 10134610055)) (node (lf 97318457409704) (lf 7379454321087469649950) (lf 97318457409704) (lf 97318457409704)) (node (lf 5839167571) (lf 117661435084876) (lf 5839167571) (lf 5839167571)) (node (lf 7852679251) (lf 114360215437320) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 756694358199435294) (lf 129756332163180) (lf 1204243)) (node (lf 66524816023607) (lf 7822194198753371848744) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549304248956256328) (lf 1130484879860072462) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 1117028513516142806) (lf 936831195260567564) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 1288063580368977934) (lf 954870335600754742) (lf 1153056757825585222) (lf 1288063580368977934)) (node (lf 12819292319) (lf 8264961094718503436332) (lf 12819292319) (lf 12819292319)) (node (lf 942183) (lf 138001997414438) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 1062963870799069198) (lf 3318163) (lf 3318163))) (node (node (lf 11812544676) (lf 900812289282998288) (lf 11812544676) (lf 11812544676)) (node (lf 7047028805) (lf 8265006135112823734324) (lf 7047028805) (lf 7047028805)) (node (lf 7047028777) (lf 1130531063107223622) (lf 7047028777) (lf 7047028777)) (node (lf 3391797) (lf 891809493309505558) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 96768029409316) (lf 77978150488493595035746308)) (node (lf 11068532865973856059428) (lf 11677319184) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1679437) (lf 8265006136212335362102) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 1130537662458789992) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 3424627) (lf 1044942872669356070) (lf 13624254603)) (node (lf 31339638464533) (lf 7895990176750040891422) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 137998641561608) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329169461) (lf 13960085512) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12147925125) (lf 810740302842593320) (lf 140750776483896) (lf 12147925125)) (node (lf 1548467) (lf 7379562412976084877352) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 1130533258775068692) (lf 2056395) (lf 2056395)) (node (lf 141303956300009) (lf 1153029266142167052) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1400995) (lf 1008916280780783688) (lf 1153055660864077932) (lf 1400995)) (node (lf 614467) (lf 9150593961442522431532) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 13960085659) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 891794094777745428) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3457357) (lf 1098975077108449316) (lf 1089541)) (node (lf 8707709976289488486564) (lf 1135012667535654928) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301325) (lf 138550679928886) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127590573) (lf 140753864188020) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552835717) (lf 3375485) (lf 135253889826854) (lf 112711552835717)) (node (lf 1098981675319574692) (lf 7822284265248361283614) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135804116164807) (lf 127553751547912) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641074869) (lf 1062957271447273480) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12282159251) (lf 918828892922937388) (lf 936857587298123844) (lf 12282159251)) (node (lf 4362575925) (lf 9298077839840896450600) (lf 4362575925) (lf 4362575925)) (node (lf 16980386013) (lf 1130538756467507222) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050138345532) (lf 936831195394785294) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 125906229469349) (lf 1135023665269669972) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907571875973) (lf 105564793733166) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443613413) (lf 108862053597240) (lf 16443613413) (lf 16443613413)) (node (lf 3522845) (lf 936857584076898324) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221798021) (lf 3342681) (lf 1044949473765949476) (lf 13221798021)) (node (lf 131404458745999) (lf 14362001424) (lf 131404458745999) (lf 131404458745999)) (node (lf 1504253957554880526) (lf 136352327729216) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 131407344877742) (lf 1107966880112607240) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96217938911371) (lf 109955995164688) (lf 129754184122424) (lf 96217938911371)) (node (lf 93696104703966975552176150) (lf 117658348077086) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510272585) (lf 138000521592844) (lf 6510272585) (lf 6510272585)) (node (lf 65427854778423) (lf 1099008059235991560) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1228948) (lf 864790095440904244) (lf 1153056757691367492) (lf 1228948)) (node (lf 1135012671898681516) (lf 6641611587432091074604) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 193520556818524) (lf 1062939682415673380) (lf 193520556818524) (lf 193520556818524)) (node (lf 1157563659344150720) (lf 1071953477867782158) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 22542605918217) (lf 756691601501437968) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575462789314) (lf 123156980039726) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040927463) (lf 114362363895876) (lf 16040927463) (lf 16040927463)) (node (lf 3326247) (lf 96767089885206) (lf 3326247) (lf 3326247)))) (node (node (node (lf 22541129293831) (lf 3309923) (lf 127555160834086) (lf 22541129293831)) (node (lf 1466419) (lf 9150341752166807830558) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 8265105231896812109908) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 1107975676205760520) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 819744752982736926) (lf 17181573296) (lf 10134659219)) (node (lf 66524279119913) (lf 94569274638376) (lf 66524279119913) (lf 66524279119913)) (node (lf 778315) (lf 96767426281486) (lf 778315) (lf 778315)) (node (lf 1117028512710705334) (lf 8707601870102859120652) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10671546511) (lf 1116992771199623222) (lf 140753059315816) (lf 10671546511)) (node (lf 1441187619047702584) (lf 7379562415175108132908) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 138004279394342) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3449251) (lf 140751448162318) (lf 3449251) (lf 3449251))) (node (node (lf 15570698409) (lf 1116985074618007568) (lf 15570698409) (lf 15570698409)) (node (lf 114912455614661) (lf 7822320306140008218676) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608430249) (lf 1130537660177088582) (lf 128108608430249) (lf 128108608430249)) (node (lf 3506487) (lf 882787994900561942) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 114360215453732) (lf 1335429)) (node (lf 97318390292645) (lf 1116991671687872528) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249052438445024641036) (lf 9150485880549023481910) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1941613) (lf 1071986464089030764) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 3342709) (lf 140750642249766) (lf 7453250302387237781643)) (node (lf 93089501971846011145191444) (lf 95668115193886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 990909030104334484) (lf 10402185224) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 112434528969722038816768052) (lf 135251742343176) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 954862087049461892) (lf 918841537642201128) (lf 134154378182712) (lf 954862087049461892)) (node (lf 1564851) (lf 9150449844055423057960) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 140754333892628) (lf 6510321749) (lf 6510321749)) (node (lf 140754200477940) (lf 1044949472155336716) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 29139809902597) (lf 13423370312) (lf 29139809902597) (lf 29139809902597)) (node (lf 1663171) (lf 138550008840236) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 129754184507500) (lf 7047258181) (lf 7047258181)) (node (lf 3424531) (lf 1098959680723795988) (lf 3424531) (lf 3424531)))) (node (node (node (lf 4630585349) (lf 3408207) (lf 891802890870915108) (lf 4630585349)) (node (lf 8707709976289488437388) (lf 1008916274136809488) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 8265042170506912530496) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413930598572) (lf 114358604627976) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 112161729912970) (lf 3473789) (lf 140753058463782) (lf 112161729912970)) (node (lf 1098981675319459988) (lf 105563719991326) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 122609976533143) (lf 138004682096648) (lf 122609976533143) (lf 122609976533143)) (node (lf 134705544077493) (lf 1071965570347876360) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14429708439) (lf 1116987276527599660) (lf 1062963874422947908) (lf 14429708439)) (node (lf 4094074925) (lf 9150539916047970631720) (lf 4094074925) (lf 4094074925)) (node (lf 1135030266232471756) (lf 137999715450916) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 141304224653501) (lf 882783596853903374) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8412526040113757855906) (lf 14362894422) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7822338331541218279556) (lf 9150503890549486485550) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 138004279394360) (lf 16443547813) (lf 16443547813)) (node (lf 3473695) (lf 140751448211476) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543577607) (lf 3473755) (lf 1107999868549251108) (lf 1543577607)) (node (lf 8781505959783715651726) (lf 1135043453861691408) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085556937) (lf 116561655005256) (lf 123709085556937) (lf 123709085556937)) (node (lf 131407344877742) (lf 891795194289242120) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95667109314694) (lf 123156241842192) (lf 17181311032) (lf 95667109314694)) (node (lf 135252682399922) (lf 9298275992726942973982) (lf 135252682399922) (lf 135252682399922)) (node (lf 8120967253) (lf 1130531059214909452) (lf 8120967253) (lf 8120967253)) (node (lf 13798705064517816729654) (lf 1108019656671526920) (lf 13798705064517816729654) (lf 13798705064517816729654))) (node (node (lf 4093812749) (lf 954870335466537012) (lf 1098992671576195142) (lf 4093812749)) (node (lf 4362592287) (lf 9150368781461153497132) (lf 4362592287) (lf 4362592287)) (node (lf 15101305041) (lf 140748495478820) (lf 15101305041) (lf 15101305041)) (node (lf 3162371) (lf 1107963581578018830) (lf 3162371) (lf 3162371))) (node (node (lf 57727112241161) (lf 918821190502694928) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575395639430) (lf 7379517383576880857140) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 1130533261996294212) (lf 16040911047) (lf 16040911047)) (node (lf 3391789) (lf 114359275929622) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740061023700435124228) (lf 3260777) (lf 17181311014) (lf 9740061023700435124228)) (node (lf 12148170899) (lf 6641602572536254922782) (lf 12148170899) (lf 12148170899)) (node (lf 8929188018558074372242) (lf 136353669906516) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 107756703236104) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 918841536971112478) (lf 1108016362028974190) (lf 14161207443)) (node (lf 11511308765289750364200) (lf 95668786282536) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1827037) (lf 1130531059349127182) (lf 1827037) (lf 1827037)) (node (lf 8121147509) (lf 140746883907596) (lf 8121147509) (lf 8121147509))) (node (node (lf 122606218043535) (lf 918839888039215168) (lf 1108016364176457838) (lf 122606218043535)) (node (lf 175926223028280) (lf 105564659515436) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876163) (lf 138004682096678) (lf 1876163) (lf 1876163)) (node (lf 3383707) (lf 1153052356020912142) (lf 3383707) (lf 3383707))) (node (node (lf 3020251147) (lf 810742494416699408) (lf 3020251147) (lf 3020251147)) (node (lf 1044949476249747652) (lf 7822338320538517733428) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835670185) (lf 127557308735592) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309881) (lf 140747555143702) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 1098968476816818212) (lf 1335431)) (node (lf 103915728511141) (lf 954863182198259728) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082829) (lf 112162400469046) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501005) (lf 1108015261108060268) (lf 8389501005) (lf 8389501005))) (node (node (lf 42334217674763) (lf 3277175) (lf 1071965570347876390) (lf 42334217674763)) (node (lf 99517816152213) (lf 9150395795362336374814) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653250196) (lf 10402332680) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905641320629) (lf 127550328602632) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 30238650327047) (lf 1134999476013858856) (lf 140753058463800) (lf 30238650327047)) (node (lf 1466539) (lf 7822320299542938452008) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 137998776074262) (lf 6241820749) (lf 6241820749)) (node (lf 2056315) (lf 140751448145932) (lf 2056315) (lf 2056315))) (node (node (lf 88255274414894044227608610) (lf 1008918479804039244) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926681079912863791333380) (lf 98967723868206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 134152231018612) (lf 7315693605) (lf 7315693605)) (node (lf 3162391) (lf 140749300727828) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483200005) (lf 3539285) (lf 1107975676205924388) (lf 2483200005)) (node (lf 61026049777679) (lf 1008918473160097808) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 8265060184905422045248) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413527748780) (lf 140747017928712) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1140973575) (lf 116561319460899) (lf 1108016358136594470) (lf 1140973575)) (node (lf 65425170178103) (lf 8265060166213724373022) (lf 65425170178103) (lf 65425170178103)) (node (lf 999917328870719638) (lf 17181138952) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9150688575524852891828) (lf 127557308317704) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 100615985488019) (lf 13087637548) (lf 140751448604740) (lf 100615985488019)) (node (lf 8389107757) (lf 9150548923247225389096) (lf 8389107757) (lf 8389107757)) (node (lf 6510338079) (lf 137999715598372) (lf 6510338079) (lf 6510338079)) (node (lf 9445872513900345000124) (lf 1062927584633077774) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 30239724216359) (lf 15033720928) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 9150539919346505515054) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 138004682096696) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 1153055654958497812) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617368583) (lf 3375457) (lf 9076861023945032040484) (lf 2617368583)) (node (lf 106114751783085) (lf 6420223629252828135454) (lf 106114751783085) (lf 106114751783085)) (node (lf 15034097868) (lf 138551887888456) (lf 15034097868) (lf 15034097868)) (node (lf 24696963176) (lf 90162503909384) (lf 24696963176) (lf 24696963176))) (node (node (lf 9346855575561) (lf 286736) (lf 1044943977013116998) (lf 9346855575561)) (node (lf 35737953558581) (lf 6715389554328785485864) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054145634376) (lf 1130537656284774412) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 136905775440055) (lf 936826797213990924) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 156136825651220) (lf 1135006073083625524) (lf 9076861042636729712710) (lf 156136825651220)) (node (lf 12953575607) (lf 7379508371979579588652) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 10402332710) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 1153029266276384782) (lf 3252619) (lf 3252619))) (node (node (lf 57728185999369) (lf 10603446288) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 9297978767246163886132) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032807) (lf 140750642962500) (lf 8121032807) (lf 8121032807)) (node (lf 3457327) (lf 1098960780235423766) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740205152083120300038) (lf 3285391) (lf 127550328602662) (lf 9740205152083120300038)) (node (lf 16308920467) (lf 7822194193255813709854) (lf 16308920467) (lf 16308920467)) (node (lf 7852433477) (lf 138552827412566) (lf 7852433477) (lf 7852433477)) (node (lf 66528306159669) (lf 129749620146184) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 3556941843) (lf 1116982328389730334) (lf 114362363183160) (lf 3556941843)) (node (lf 499755) (lf 7896017203845363302440) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 140754333843470) (lf 1810587) (lf 1810587)) (node (lf 8121147449) (lf 114361021595660) (lf 8121147449) (lf 8121147449))) (node (node (lf 15101075615) (lf 1135012670153392192) (lf 140753998839926) (lf 15101075615)) (node (lf 17248559295) (lf 9150503889449974857772) (lf 17248559295) (lf 17248559295)) (node (lf 1892547) (lf 17181138982) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 792723704303091732) (lf 3293449) (lf 3293449))) (node (node (lf 15772000427) (lf 1116987273641295888) (lf 15772000427) (lf 15772000427)) (node (lf 127557309112516) (lf 8265105214304626065460) (lf 127557309112516) (lf 127557309112516)) (node (lf 9150634525732254580904) (lf 138004682899566) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3473723) (lf 1153030366324899862) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 286727) (lf 3408193) (lf 9076861016248450646038) (lf 286727)) (node (lf 33538124849165) (lf 954858784151683088) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980235) (lf 136351522422836) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 1062977065811017832) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885804043) (lf 3506545) (lf 17180327974) (lf 2885804043)) (node (lf 29140480991253) (lf 94568603549726) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470319301) (lf 137998104625160) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528306044981) (lf 11811618824) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 12147925139) (lf 774711505823563816) (lf 1071965570347876408) (lf 12147925139)) (node (lf 417835) (lf 9150404808059149271080) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 138002669142036) (lf 1728715) (lf 1728715)) (node (lf 13872496543863466164280) (lf 1062926485121597452) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 352291) (lf 954873077803057219) (lf 1153056760107286632) (lf 352291)) (node (lf 1597507) (lf 116559775957036) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 138001864065092) (lf 1990851) (lf 1990851)) (node (lf 3162383) (lf 96766955667476) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3342663) (lf 891809494249029668) (lf 1335443)) (node (lf 130304812884133) (lf 918839882200645648) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 123157516910646) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639725) (lf 1130538762373087342) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5167751181) (lf 3449251) (lf 129756331606054) (lf 5167751181)) (node (lf 134702859460757) (lf 100066161770526) (lf 134702859460757) (lf 134702859460757)) (node (lf 7986667543) (lf 138001997414408) (lf 7986667543) (lf 7986667543)) (node (lf 139104933028021) (lf 891820483057057800) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10256777044238822162438) (lf 819749701120606252) (lf 1108019656671526968) (lf 10256777044238822162438)) (node (lf 2056347) (lf 109962437656616) (lf 2056347) (lf 2056347)) (node (lf 1024093) (lf 1130534358420930582) (lf 1024093) (lf 1024093)) (node (lf 2056427) (lf 1153055654421626892) (lf 2056427) (lf 2056427))) (node (node (lf 95119098552453) (lf 1008922877850550356) (lf 95119098552453) (lf 95119098552453)) (node (lf 112713432342661) (lf 7527136368864564609070) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 17181925552) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 1098959680723943444) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221601413) (lf 3211609) (lf 936857585150640164) (lf 13221601413)) (node (lf 105015240155279) (lf 14227767312) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449862215) (lf 117660629778496) (lf 7449862215) (lf 7449862215)) (node (lf 909359) (lf 891794094777597960) (lf 909359) (lf 909359))) (node (node (lf 25840603750407) (lf 105564055535632) (lf 108863462883384) (lf 25840603750407)) (node (lf 93694038668630720082395158) (lf 9298113863140357341214) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510272597) (lf 738675560435449868) (lf 6510272597) (lf 6510272597)) (node (lf 66528440279095) (lf 17181573128) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 118209782145159) (lf 11678277678) (lf 1153051260133146692) (lf 118209782145159)) (node (lf 12685058221) (lf 9298275998224501112872) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 114360216412196) (lf 15101321375) (lf 15101321375)) (node (lf 141304224555201) (lf 882802293517877262) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 88859811120682653817520134) (lf 16644595832) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118210990497927) (lf 117659421818926) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 17181925432) (lf 7986798663) (lf 7986798663)) (node (lf 3211559) (lf 936838892513165334) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 107763951239206) (lf 13355835527)) (node (lf 105564995961004) (lf 7527028273677414498334) (lf 105564995961004) (lf 105564995961004)) (node (lf 7718232147) (lf 123158993305676) (lf 7718232147) (lf 7718232147)) (node (lf 7852679219) (lf 1044925280483049480) (lf 7852679219) (lf 7852679219))) (node (node (lf 1543675923) (lf 774708756708950046) (lf 130855843790958) (lf 1543675923)) (node (lf 66524279136297) (lf 8264916056523206393896) (lf 66524279136297) (lf 66524279136297)) (node (lf 778333) (lf 1130493675953225742) (lf 778333) (lf 778333)) (node (lf 1117028513516142774) (lf 1153003977374351372) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1288081172555022350) (lf 963877534855512118) (lf 1062977069367787624) (lf 1288081172555022350)) (node (lf 12819226783) (lf 9150404810258172526636) (lf 12819226783) (lf 12819226783)) (node (lf 843843) (lf 13959913510) (lf 843843) (lf 843843)) (node (lf 3326211) (lf 1071971070053826574) (lf 3326211) (lf 3326211))) (node (node (lf 127555161366692) (lf 918826688060915728) (lf 127555161366692) (lf 127555161366692)) (node (lf 4899512329) (lf 9150449850652492824628) (lf 4899512329) (lf 4899512329)) (node (lf 108807751456828358694338600) (lf 1062958374113345606) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424565) (lf 114361021677590) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 90163711885348) (lf 1106053)) (node (lf 11068532857727317475340) (lf 864790088797028368) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 42336231399437) (lf 9150449851752004452406) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 1130538761970434152) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 3195253) (lf 1062957271447273510) (lf 11476787339)) (node (lf 64325255864357) (lf 8264925058224903012382) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 137998775795720) (lf 121510330671253) (lf 121510330671253)) (node (lf 112434676557187077582389332) (lf 127555160834056) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14295408773) (lf 819747502097350696) (lf 127557308317752) (lf 14295408773)) (node (lf 1548459) (lf 7527136365566029725736) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 1130534358286712852) (lf 1663131) (lf 1663131)) (node (lf 141303956283625) (lf 936857583540027404) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1466531) (lf 1135017068199903304) (lf 1153056760375722092) (lf 1466531)) (node (lf 680003) (lf 9298167914032467279916) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 16846028976) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 114359141711892) (lf 3490065) (lf 3490065)))) (node (node (node (lf 872488965) (lf 3490125) (lf 1107982276363206692) (lf 872488965)) (node (lf 8707655931444491223180) (lf 12885426192) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 7527172407557188288576) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 140754334679156) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 94567463469188) (lf 3391869) (lf 17181573158) (lf 94567463469188)) (node (lf 1098981675319574676) (lf 7896071241543333707806) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 118211661586583) (lf 138004279394312) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461525) (lf 140750642249736) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14429642899) (lf 918841537910636588) (lf 8560181070686570725444) (lf 14429642899)) (node (lf 4362575917) (lf 112161460944936) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 140747891458070) (lf 14832804045) (lf 14832804045)) (node (lf 114852565098911132447113276) (lf 936838891976294414) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 99517413499013) (lf 14228414548) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 9150485876150976970798) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 138001997414456) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 1153030366190682132) (lf 3359007) (lf 3359007)))) (node (node (node (lf 882795696851353733) (lf 3359067) (lf 1062963872275464228) (lf 882795696851353733)) (node (lf 855780697969082510) (lf 1117015860944044048) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 1504262753647902734) (lf 138551351017536) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 131407344877742) (lf 140747420631048) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96217938911367) (lf 109964249595920) (lf 130853695766584) (lf 96217938911367)) (node (lf 135801968418967) (lf 9150593953745941037086) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120967255) (lf 1130512367516958732) (lf 8120967255) (lf 8120967255)) (node (lf 13798705064518622167126) (lf 1108015258624950280) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 1302683) (lf 900818892459933748) (lf 1044949476047650886) (lf 1302683)) (node (lf 1564735) (lf 6715398563727063498796) (lf 1564735) (lf 1564735)) (node (lf 141302345490641) (lf 1130534359360454692) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304157438144) (lf 140749300678670) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 57727112241189) (lf 774706000279355408) (lf 57727112241189) (lf 57727112241189)) (node (lf 963880284776317062) (lf 9298276001523035996206) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577798375) (lf 138002669535300) (lf 16577798375) (lf 16577798375)) (node (lf 3457321) (lf 82467130490902) (lf 3457321) (lf 3457321)))) (node (node (node (lf 40133315338247) (lf 3342691) (lf 130853695766566) (lf 40133315338247)) (node (lf 3691421747) (lf 9297915704756752678942) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 9150548947436481200212) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 140748494503944) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 864780749256523806) (lf 140753059053672) (lf 12013707411)) (node (lf 66524816023593) (lf 7379481348182792060968) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007711) (lf 1130511268139532302) (lf 1007711) (lf 1007711)) (node (lf 1112522164304265398) (lf 1153011673955860492) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14966579351) (lf 12215148598) (lf 1099008065410072684) (lf 14966579351)) (node (lf 1441187619047702584) (lf 7896071249239915102252) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 129752774836262) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 1153049057485979662) (lf 3482023) (lf 3482023))) (node (node (lf 127555161366692) (lf 1134999473395925008) (lf 127555161366692) (lf 127555161366692)) (node (lf 128106595147973) (lf 9150485879449511854132) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 1130538759688732742) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178809) (lf 891795194289520662) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 1044925280483065892) (lf 1597573)) (node (lf 97318390292621) (lf 1135006070465789968) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124504285601153036) (lf 109963377180726) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8389501035) (lf 1130534364192292972) (lf 8389501035) (lf 8389501035))) (node (node (lf 1155085) (lf 3162487) (lf 114362497417254) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 7084360459103108497438) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364884) (lf 16844636168) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 112434676557187076642734132) (lf 17181310984) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1237015) (lf 954855490918711336) (lf 135253889826872) (lf 1237015)) (node (lf 1564843) (lf 9298023796645367906344) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 137998775926806) (lf 6510321741) (lf 6510321741)) (node (lf 136905708437736) (lf 1062963870664851468) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 29140078338053) (lf 954875284275494988) (lf 29140078338053) (lf 29140078338053)) (node (lf 1728707) (lf 7379508373079091216430) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 138004548419692) (lf 7047258149) (lf 7047258149)) (node (lf 3522835) (lf 1107966880112754708) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1409392645) (lf 3440975) (lf 114360215601188) (lf 1409392645)) (node (lf 1433647) (lf 1117002666804314128) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 9298059838636526469184) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1067481769849749676) (lf 140746883694600) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 918828891447050372) (lf 3506557) (lf 1108015258624950310) (lf 918828891447050372)) (node (lf 1499191) (lf 109961766567966) (lf 1499191) (lf 1499191)) (node (lf 135804653068439) (lf 138005084798984) (lf 135804653068439) (lf 135804653068439)) (node (lf 9298276040563618513108) (lf 1098987168514752520) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12282159239) (lf 1116999921515298860) (lf 1071971073677705284) (lf 12282159239)) (node (lf 499765) (lf 9298113868637915480104) (lf 499765) (lf 499765)) (node (lf 1826911) (lf 96768030367780) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 891790796242862094) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8412490009117514285188) (lf 1117015865977405536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 9298077843139431333934) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 129752774836280) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 8707908119275567382548) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 140751448342564) (lf 2617319431)) (node (lf 1071961176731410574) (lf 16643981328) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 123159329734856) (lf 117661166649416) (lf 123159329734856) (lf 123159329734856)) (node (lf 7449976937) (lf 114359275798536) (lf 7449976937) (lf 7449976937))) (node (node (lf 95668115988618) (lf 123158389325840) (lf 114362364067908) (lf 95668115988618)) (node (lf 1107989974220161174) (lf 136350046027806) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120868937) (lf 1062934733606715404) (lf 8120868937) (lf 8120868937)) (node (lf 136905775538391) (lf 140753863868424) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 6241296397) (lf 963869287243235380) (lf 1107999870830952518) (lf 6241296397)) (node (lf 4228309039) (lf 9297942734051098345516) (lf 4228309039) (lf 4228309039)) (node (lf 17248821469) (lf 140754334023716) (lf 17248821469) (lf 17248821469)) (node (lf 3187075) (lf 140747018272782) (lf 3187075) (lf 3187075))) (node (node (lf 31338833158153) (lf 954849988058529808) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 7527091336166825705524) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 1130534361507938372) (lf 16577781959) (lf 16577781959)) (node (lf 3457325) (lf 1044917583901671446) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740205138888510980100) (lf 3309929) (lf 107756703383590) (lf 9740205138888510980100)) (node (lf 16308936883) (lf 7084324430306089467934) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 138552693194836) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 108856349081608) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161436819) (lf 954852741804097566) (lf 140753461706862) (lf 14161436819)) (node (lf 11511308769138242404392) (lf 6715425583125804515368) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1810643) (lf 1062934733740933134) (lf 1810643) (lf 1810643)) (node (lf 66528440393785) (lf 96766418944012) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8191210140077751713934) (lf 954868685058244672) (lf 140753461969006) (lf 8191210140077751713934)) (node (lf 175926223011896) (lf 109962706092076) (lf 175926223011896) (lf 175926223011896)) (node (lf 1876131) (lf 138005084799014) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 9076897040647423164430) (lf 3178761) (lf 3178761))) (node (node (lf 90068884478223274941366282) (lf 900814488306286608) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114362699792580) (lf 8265060178308352278580) (lf 114362699792580) (lf 114362699792580)) (node (lf 1117020816129425608) (lf 138004280246376) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359035) (lf 8707745990788493377558) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 1107975676205776932) (lf 1597575)) (node (lf 97318390243469) (lf 1116992771199516688) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871749) (lf 116560447045686) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389500973) (lf 1108015258960576620) (lf 8389500973) (lf 8389500973))) (node (node (lf 1140957189) (lf 3309943) (lf 1098987168514752550) (lf 1140957189)) (node (lf 134702322573477) (lf 98966650126366) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761367) (lf 16844783624) (lf 1761367) (lf 1761367)) (node (lf 139104664576213) (lf 129749620293640) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 47830836371463) (lf 11275624488) (lf 1108015258624950328) (lf 47830836371463)) (node (lf 1466523) (lf 7896107275837910876200) (lf 1466523) (lf 1466523)) (node (lf 8389369941) (lf 1130511268676403222) (lf 8389369941) (lf 8389369941)) (node (lf 1024123) (lf 1153049057351761932) (lf 1024123) (lf 1024123))) (node (node (lf 88255274378863047984037892) (lf 1117004870861127756) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 8264961095818015064110) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 138005085290612) (lf 7852564549) (lf 7852564549)) (node (lf 3277079) (lf 882786895388934164) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 140748494667812) (lf 4630683653)) (node (lf 11142112669538808283150) (lf 1117004865827602448) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854107422429315212) (lf 112163071557696) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 81366410756104) (lf 1957999) (lf 1957999))) (node (node (lf 25840603766799) (lf 94568939094032) (lf 140753461166118) (lf 25840603766799)) (node (lf 31339772698647) (lf 9298077834343338311710) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553951382) (lf 17180876808) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298262528114529304756) (lf 129756331606024) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118208171532435) (lf 819750800632234030) (lf 8707908145663846449220) (lf 118208171532435)) (node (lf 1024061) (lf 117659019165736) (lf 1024061) (lf 1024061)) (node (lf 778327) (lf 882795697320525860) (lf 778327) (lf 778327)) (node (lf 9445872513899808129212) (lf 1071934784022036494) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 56628540153895) (lf 15033172035) (lf 56628540153895) (lf 56628540153895)) (node (lf 5839069255) (lf 9298113871936450363438) (lf 5839069255) (lf 5839069255)) (node (lf 7047274567) (lf 138005084799032) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 738672804811276310) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617434119) (lf 3408225) (lf 1153051257985663012) (lf 2617434119)) (node (lf 106114751783081) (lf 6641584558137745408030) (lf 106114751783081) (lf 106114751783081)) (node (lf 15034097864) (lf 8265096220299510841420) (lf 15034097864) (lf 15034097864)) (node (lf 24696946792) (lf 96768029392904) (lf 24696946792) (lf 24696946792))) (node (node (lf 149534722342924) (lf 1335312) (lf 1107994371796418630) (lf 149534722342924)) (node (lf 31339772813353) (lf 7084324435803647606824) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549304248956272724) (lf 1130538755796418572) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 136905775308983) (lf 792714907673067532) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 156136825651212) (lf 12080930868) (lf 1153051260267364422) (lf 156136825651212)) (node (lf 12953575599) (lf 8264952087519248678956) (lf 12953575599) (lf 12953575599)) (node (lf 942181) (lf 16844783654) (lf 942181) (lf 942181)) (node (lf 3260675) (lf 936857583674245134) (lf 3260675) (lf 3260675))) (node (node (lf 10920724715757726105608) (lf 774711497837576208) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7047028807) (lf 100067638165556) (lf 7047028807) (lf 7047028807)) (node (lf 8121032805) (lf 140754334285892) (lf 8121032805) (lf 8121032805)) (node (lf 3506479) (lf 140747554996246) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9740205152083120300036) (lf 3375473) (lf 129749620293670) (lf 9740205152083120300036)) (node (lf 8929043885775664726162) (lf 7895981169550786134046) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5704818709) (lf 136354475212896) (lf 5704818709) (lf 5704818709)) (node (lf 68727329415253) (lf 130849265991688) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5704425491) (lf 1134996726899245086) (lf 1098986069003108408) (lf 5704425491)) (node (lf 1007677) (lf 8264952085320225423400) (lf 1007677) (lf 1007677)) (node (lf 1827027) (lf 137998641709076) (lf 1827027) (lf 1827027)) (node (lf 8121131113) (lf 1062946278478807052) (lf 8121131113) (lf 8121131113))) (node (node (lf 1843393) (lf 12886237248) (lf 9003074085033454960744) (lf 1843393)) (node (lf 12953559217) (lf 112161729380396) (lf 12953559217) (lf 12953559217)) (node (lf 1892515) (lf 17181925414) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 738671706507608084) (lf 3326217) (lf 3326217))) (node (node (lf 11745452171) (lf 1135001672419213328) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 117659824472116) (lf 1663051) (lf 1663051)) (node (lf 1117020816129196200) (lf 138005085552756) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3506491) (lf 1107999867609726998) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p38914 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21ec41f8a8e90f70d641a8830505f62102421c52f0929210636587e5150e2b0429d851b068611348f988330c2a48843ba88ad0e5920fe29d851b089a490c41948378bae1fb61c983d48f0b13b4274830505f649023abd23f0a991b2e12e825f14b513c60bc8a6a881f205445587f0880714ac22a8438860318fc32d42cd91361e1215ec403081e13c427684e900de1d5c15e82cd060a0c0417d805500ae1fb4365872d115a22bc3ba876b0fd2220490c865e8fdb0c1418082fb00b2014c38286fd0e061cac45688af0eea1dac419888b1102114c334865f0c86166c91447e595a605e462547a5917620ca3cdc10510321dce43e879a8ee3226c43d44ab8cd61ada166c2bd0eae103c16687050dfa0b8425546c78a5610e2255c40305f601bc02c8053001200043b984ab0cbe166c9248622895713c427684e905f6015402c8005000221fc44087750ed620fc3d284ab106e0572166c2bd0eae100c20784f109da13a4180806f0d960c0417d805500ae016400480010d8e0b343f487ed0eea1dc43d1884302ba12ac23f839b24621372363c30105f6001400086f50df21b24363865f0b4622043b587a50fca057414b883788fe041426e875da45e1e62365c05500ae016402980090002166c1ce88150eb6211c36382cd0fd21fac3f687750eda1dc445188371086114c255865709ba11f438346c78d8a1b1c91442bd8d960af4037840f0eae486c23e847f080613c427684e906a201b4004800700021d74420859b0c3e0e7440a881b0eb61d943f887c105f2067c916484180de486c23e847f060a0c0417d806d00aa0164029872f108222b445984530eea1db4321883f11161f9c2558669241d1d76037806d05f60c04182835109da13c420784030eae1b2c15e92550eba493292ad21b08fa11fc02a805900a621fc44087750ed620cc41f888b0fca114c25586690c86483e27192291096168c3b2829b0fea0be23aec06f081e486c23e847f09e213b4036805500b20024000859b073a205440b875b0eba1fc4423887b05f2138c31184ab0412483a365c30109da13c420784030eae1b2c2cd859500de486c23f84e905f6197c9128880a4a714b4928c349249f1c8c39f521b80120004272923107351b3645588148d9701bc02a805700b20024000839d102a1d6c42384e324361b343659228a49b196c32f924b8c86487a924c39d10f6226c40b520f8536483c41f5247a3ca217a922c76f10711f5645887d4a4871dd442e854ca4831534396923fa356217a420c30505f601bc02a8059106620dc3ba876d115a210439784ab08fa48d290dc2cd243612aa3abc4e90eae1dd442e8376a437210c43287ec8eaf13a43ab876f10c20dda441c25f070921a640d885b0f811d5e037806d081e13a427684f10806486c02980591066114c321921f111620fc182830100aa220c3ab82bd095648d423e866910d248a291ec533087d48ee1a191f2a473185432f52378bea0ff291ac00900020e6c919c4e124632054917c8ab108d48b618082fb05360574915c7e7114e1e9a914c009000e00041ce919f8ada467c4094757910601bc036840f09d213b427884032436014c02c883308a6190c90f87e90602015402b82cd0eae21a62cd865e8eaf01bc20784e909da13c4201921b0c860bec004800700020e7440988150eae1d6c43488470ada1b2c270847f244f153442f92258ed61e940ae52238bea1c62910cad90c622a1a90fc009000216541ce85e7243b20544558872a4370c14180805500ae01640298009000e000426a854d0736217443088130eea1dbc3ab87e91066222c441886908a6190c90c865f0b3615b436286690e060b3290cc7050df20b3290bc14f02a6034a3b9c0a12332037c27384e90f221dcc22652158d0a0ce439552138c0e18d2908c7e7114e22ca907c8bb0fc548360fc8250a417173c2fb520983f218bc0d4822c8c0315bc37345ff8bfe15bc30052078af6160432552058ade15c432552038f5622da900c09723ff18548f951fd8ba61b9a8fdc65b23f31dbc44151d38676474a8f4c33723d147de18e8258a3eb06340c783288ee71dcc41d51f383f208c28f8c4070a2147be391834b0c621d028f6c5e30cb946fe38f91bea3d7019406951e98e3e149c342872aa3830d448e051e7900e479645887a48fa3471c1b7478f8ee21e3a0fbc7570fa207da8f1c1a5068e08aa8f0c80723bf22c43f251dd872a0e5c28848cb919e232c01551db815a06bc11951d793ee29e48eb91cca35b46b432f51d981f619e424b51d7818229e28eac61f0421474e293861f0e59474613991caa39f03048e6c5432351472e0fc834706514726293815ca38f46ac40351c58192274a8e1c231034a09a28e0c26f059546fe293872aa37b16cc1dc51bb8f72194e45487c48ca319442bc865281af035c00c80d8a3730dbc407c773101d1f863b987e0a36f1d5c434856c8fbb22143ee51b586be1d2a3ecc8bb0fb146ce2348496a36306ac0f551af8cb61cb48d6c881235722c445751a986aa0dcc8d3c16b234b20148d1c8bb0f5d1ede43287b6a3430d1c116519f915221a28cec35323370cc41b980a1101a057c3d5c7710f554666050815f232f037c5bec7a511621e2a51fca3f16fa028c4fe4a3f8142029c51f43778a7615321bac37705f60dd28cac51b066205728c9c405086d) (ReplayFast.packedGroup 6 0x14c79b824b213a358c2a8925b2136195c84c83f308bd358e15b805100ae01640298f3702da034c010814900221b2c125909d072235946b1924d2132495c234865724b2426a926c39107e616a492683b924bb11a42885241853e0a941944007851a001c00085bb0e0a165c920525b884e117292bd2570a2149662d784270775495e2aa842508b910ae15e805700a6014421592571fba3ce292bcfdd1e6a33ac674925587da0e4c3b583cf0ade15e425a84af249a144420c840b00220eda926c555084a1162215c2bd00de015c029814b0856422c8358f391f1e41ec0b6824b215235a46b38393056e014406986cb002200840a4849f096a12e425790ad0a221bf479ecf3d1e7e429c32b90a507de486279fc5af08620eea79ec477091a1d7414890aa8857015c0298051248610ac79a83ed00ae014c028921b0ed63cec2ea8f3f0cae3cf4925c42708b510ae1c982b700a205b412580d30d96486c90b80110042052425a84af08560fb43b5856f076e109c21285111aea35b4924c6571ae110ae8488d61211a144432b85550856423a921c39320ce35647988d5b07da05b406986cb0ed60f3c008856f096a12bc1db83b90a5e14423aec00500021d72449c34103011d963b28892a483179c0d0922d10e548d62db804d076d10ae215845ca453216c40d522180ae01540288fd524363f5c382839300da01bc23f8f470f0a127c7ed8fe38baa0f5215ec2bd056e015402b92211faa015c02c814b212e01bc02b805300a23ce47c7907b02da03440108149093e12e47f15221857a015402b805924423f4c15e922100aa015c02980511e56035404880210022035c0bd817924363f5c7e68399012e05347e78fbf1fb61754327826904ce117430381eb087e06942978114a443052c9108fdd24513d1e23f8f468ebb04143ae84e0a45f211c916c8ab0f7548a602b805900a63cda910c39300da01bc02b805300a20024000921b1fba3ca47998f3b08fe16543828785073e3cfc40a85d50eb60f54423921f893e13827eec16d01ad3efe036806f00aa015c382878524961f0c23e84111f7e3f747ec818b009216c411082a90375486e1f892198ba21daa907c0ef06511f0e2dd8595000e000492585e7014a21e40cf87698ed21f0a04ac1530129475e79f91cd88fe1e123cdc5a3051a1e6c1cf4785801200042ca85bb0e0a475a15ec2bd239a1e140bd845ca39b01b4037805500ae01647ea814b239a425c028800900020e4c1e7876b097216e42e88f8f215a429423f86f90b2a475e2f3921d073d47361cc806f00ae01441fe83f70ba20e4c1ea849f09723e3c83d8fe3a15a11fc37e8f47814648d252dc4e124620e7a3c2c2bd0f0a11742ac805500ae3f7a3c2c2bd08ba15642aa855108b61e1402b805921451e1615b805700a601441c983f114b61e140a483d50042054407a8ceb0af2102c288478580a2015c15b8a5b00da01bc02984b91e763d04051878494b7485c06986cb004205242578d7f0a2120fe43e88488d97024406942bd857a015402b80530d9620fc52d8fd4952f0e4c1e74a5b82da3ce241fc17b08be05ec206806d00de015402b805900a620fc52d8f2b1fa6092c1f88fdb1fae492c37886ff1fba3f7c3a987310cae3f6252dc06d00de015c02c805300a205b409a8f371e660e4c1f883d51e7616e4382921e907f015402b80531f9a05b479846cb81421b2a3b5c39307a11b2e15e80970d9614ac1cc806d00de015c02980510ed620fc21c840701a63ce241fc45514b6096c5868a65066247323b5c05720d6014402b805500a60e643b58fcd107e14ac2ac855114b63d1c0fc841b152e47ca7a3c05700b201448708393079e12bc6ad8510952f0164028830b0626477487083d1151317541284a5b96da0cc48eb46cb83020af60bc809700da0af405086ca907f485c6764839853e16d433786be8edf069c01546cb80a601540bf86cb00ae1dbc22e906a8edf014c02a817f0d960d7c3b7834300ae01648f9862903f241a412887758baa192a3b7c05900aa014c0bf8775107e05943da876f1072150c226483f907e2a02451c02102911dd60bf87748f5f483c3d7477589da13a402a8053150e05943d7877510ba15345c846cb84ba1b2c12f8ae702ca146c29e883290f71134420d2450f6920ce92187ae8ed7100c22a876a8fcb181c32547858df216f490f42bd80da01bc02a805700b2014c02882bd0f0a0d641ab8351012e1f945548a631512028453b81f904b6478c83388a3152e052c0c080a3155611541d18f9b02062ab23f2c0a1175a296c43d883307223f340b68135079e3d223c2c35906ae05e454a80a102f2025c051835906a205fc365830505f61f945438ac110820d0c8f986150f0a4882419c87b114605b441948a39fce0fb47f2487b9e8e05b47f148339e960fb47a442bd86b20d5c1a8806d00de014c028839910f60af40508097014605ec5548a63151229dc555845504b6100c3b5cf4b080e034a15ec87b057a0d641a8805900a6028c1cc830505f61f9461f853b1146146c2268c45106620d429787750ed61e8c428815d09e603ec2318494a41f22ec42e4a5b96ea096c58c48b38212043c015487b82fe21ea457c5810d7121ee029805900da0af443d48a3860a14ec28a889b889a20d43b5885108f213ca43dc0a106b20d5c04b80a302f2)) (q (ReplayFast.packedGroup 6 0x48c9568822a583171c25483c2a57f4aa402c92bd90ee01ec16dc85b0ef90b6616c831505b548860c19220a577061495a52b9830a07440e292b7a4e601ea95ac5c100be071a959c39307994ac60c280e7057e071c09392af8f924ab643e879e856b019c1e842b1856a0c341584a5d826a152425f46c187e616a42fb41b3831601140d946bb8182030c52e463d8d8215cc35d46398c7a15c431c52ab88aa14ac22047d7910a1f5a954c5bf0bcd4a9e3e280c303894a963849056a54716dc0dd52a18912144294fc089015d4a7633586b8a52f0d8c16951698b1200aa887d29722d24a5c88751698e0645a2889d10f2226195c888529b8186191c7b35299900621e20cfc183007208240cf52978e0a1bfc88a52958cd647f2949c08901a14a4604480b2a1cf140c19446ed8cd61af2374c6e90af61bb2872d0e521ce195c8714fcf86be3f3a947c0d503f60224119528d872214a429583ba90030c2440888008fd7229c3f5528b811202c2944c15301614a1e2358676a50b2084447c8ab111d4a0e04480d2a50306340fd802aa4ff49a403e527d8582071a93dc01d0b1949e61c58063078549de3df889190fa224293ac273065149ce3298776a4e349c450b8683142549c6342868914891eee3dd926f91561de2936c65310e149ae03c9269903e22a43bb52678036103a932c1f9049d46be38f91aea4c7163439286710a21498602583b8a4bf17342fc48a5830621a40d1476d8eda229292dc38907394966454881ea4af13f42878438a4ab0b04581524d8306067a925c5cd0bed48f6392866d0a2148861468597007a06828ebc59507ca179a8e6c2f522d71f1445487eea16707e404780d0a1571acc39e50a98802145c20a40b9826a15240bb40b5816a004405c508d8a5e0e8c21c507786b603240b5506f86a645aa357c6af0d3e16327edc3330a3214e47ebc54d1fab0dcc7e8c86310ca20327e7c1f904ba09527dfc7230a621a943a04f918902057239fc5330e7d3e3e391873d0e7e19ac2d6858c8eb7012c1da4759801a1d6c3ac4a5b8c1a102a1eac06907a90026004800114b50f561c984b90bae0f527bcc5a9076501be2cb819e800f015402b8059000e01bc7e94f2b870609a2037c00700aa015c7ea800700aa015c0298fcd1e5601bc7ed817184961942037c06f000e05c215ec731247905c602b805500a2486c7eb87051f9d01be02b800700aa01440298f2b057a03640b8806e857b015c003805500a63cac7e6824700df01bc02b805500a2486c7eb8fcd05b63f3c2eb876b07da3f447df92211ef101be028800700aa015c90d82bd00de3e3c7e883ed0ed6305422f85d70ab21c627c7c05500ae3f3c7eb8fcd1f7e05327a3c3f10bfd3cde1548114800f015c02c8007212e001c02b805900a63cdc834816d21460e0c79ec55903013cee243848d0a213cd62a581808f870dac133479b88ee0ee23c2c6d30abe179a207c02101a5001e1c9806d00de015c029805100120014000814b0f0a103c79c8f8f20f6001c37886fd0e0a1c0c85690a5215612e42eb85a707a617e41f781e32116405423f879a800f052c7c787c3000d3ca613d83289acf14bc21e400782da41ec1c980511fba0f540698247049615bc2bf85d70ba2004401090a9214a052400382d5202a09cc0dc825b03751f0e83d814b1f1e127c7a3908b095e12d424f816d1ad2359c1c980511fba034c365824b0022144479e90a8881f015c0298051081e3ccc3e186fd0e0a3d0479d84b91f211f0e0298057081e3ccc0a58f290f863cd27f1c6ad0e2d3e461c983f10ba20f4a79ac05300ae33a4675839300da01bc028921b24aa0f5479d8f350baa475a3e1c05300ae103c0a58f2919d233ac0378051093e3d1c92a8f34881f1e141c982bd00da015402b805300a205b47ee80d30d96486c90b824700220084011840f1f221f0c1ea85d71fc641f437c90849fc71c1437e90b28f8704ec3e18a610a2615542a18b051f2720cc0b34f91a4360e4c0f5825f04b641bc3e183d5249605223e1c4b5097212bc2888d6d0df235ea207c05102da034c011802100221e147ee824b048e486c0a58393057a01b40378057249a3f8c1ea83cf029215bc2eb83ed05aa09cc0dc840f20ee41f484087c3201d103e7c991cd211a3e4420790169f2742447c9840f203547368e68f8b0f863dea8e6c007239a40427f1c051243605b425c813b160e1c641c1906f1fc54936028816d01a6008c00887851fba091c90d8393057a01bc02b81eb04be096c8378fe302760f54925c56f0bae06ec921c27305a93f8e028816d01a6008490b921b0d96052c0a4849f096a12e425785111fc606041f685590e323052837c55503013f8e6b08f4719fd1e160a5839300da01bc02b805300a241ac8328f87248611fc90d906d0e0a1e147a3906f093e3f8a8b5c33306e542762d9804d043a0a940dd509ba136443c37c9116a1371c1437e916a9fb348b43f8484986920d2c0dd47618ec221242704d63840a099a207c5a30012000423f828d073e103c17a47f386d60602215c87d0fe50af602a805700b20af42158fd300aa015c7ea805500ae01447e883ed0ed617547ed924b1fb2015c02a80512436195c7eb442b80ae016421590970856015c02c80531e6e3f7402b8059085641a415e8d63211142661c8818b009a00aa6b1c05700b2) (q (ReplayFast.packedGroup 6 0x487c999d05525a3405493ec18524f9487e3bf8803109a1de4455881526161bc43859053243e4b4c9684827898601649789055104e4052989c2c1057e4c4c82a482785824bf441387cca5f305b47e344c3a612130a435c0e7024d130e261805500a6001c7e38f2f0dda3baa261d01510d6411c261905526164adc2e4818525f14cc695b81c6a61717441c9930aa65f05b4069532d8afa15fc015486b80b2130c82a9015262a3f1c96c84c300b221ac03d531587160b1496092fd25c74b8c412486ba0aa1dfc413c803104e4c32376c16d2505130e80a90370986411c98a86ec898740dc80a805710d6130a60ac05700f521ae3bc877f0efa22ac401885b10d6209c3e58c14a657205445593298ef201ea993c3930b4a011c1f79325886a0eda98bc05500f54c561c985cf1a92351c0168035258641042d483ef07a60edc25684b3086710cc21085108ddb015c03d87790efa22ac42d88150f961fd498b931500ae06142e781c705ea159c14086ed20824c0e2d49302a61700d49855323895a1442261c05700f6048e001812325b23f1a091c5cb00ae0afc252812702461e7c43e84c287a308dc06a40e5808602c203ed04d01ca4c242b1855d00fa4bc41e8530d80b24bd21e8c5630aba0f4403ed055202a015c03e877d10b61f2c97cc1c7058240da93fc7310e950f462ae83d10ac6405402b807d0ef21df4455885b102a1f2c0e382b7261a40dc25c92f91f8d0f4693f83d0a6430a041b582f087a3411c80a805907a2158c2ae807f0efa216c3e581c5046e4c04323905087a3413c2cd904107224c842e883d0a643411c990927f8b9e49fa990c059209e1664829807f0efe200c41392f520aa19ac3bf877d1006216c41387cb25f64052072d30901c94c7e1f785faa63b200c450531b915621ac2b6531990b6227a40dc5cf0bf11d963b2881a912f22a444b5309a02a074481b52d18b524102930c08901a9022e021808b042e02ba3cec021016d1e660e8901481cb41340728799206e1e7437885a500fe1de43bf877d1156200c42d8815109a1f2c80a818500ae487c829870b24fa415290fc5d1243e0fbc8208389006a4b4290fc39307a6487c23b92608f3b40dc3ce905500fe1df442d87cb202a4c160c2805724fb172493e407f80fa000403f479da02a015c03e87790efa22ac42d88150f961fd481b93150f3a015c0c285d10b4a0bd40e382810ace1bb4820930387de17da3cec5d10b4a1c0c82b90530f3a17dc23b83ef20824b561c48035073d1e66072904d208e0e2c02c9015030a172c96a927f0b9e1c2c81b905325f23f1c03e877f0efa200c42d88270f960f0c97e81c5093e0adc11b93010f324142980c6070c9d4b5696a9036a5ef17343274c158b9606140e282370716305296ad0470b96016497c8fc725b2172c0c28059071601e43bc877f0efa22ac401885b10d6209c3e592fd038a0b0411b9055182b173c97d85810cc215b4324864f20a125b696a86328f3b19ac39886b681cb413482792f7202a40dc02b85d1072601f43bc877d1156216c40a87cb01ca1e7415f82c11f8e415425c93028f3b06140e386d58b924bc482a40e58daa015c03e8779115620543be885b0f964c5c3fa80e51f8e1e74160905509724c323cec057030a071c4b682f5182a172414083ef20aa1bb482040e580ae01f43bc88ab102a1df442d87cb262e1ddc454879d0fea1dfc401884d057e0bd414080e48dab015c03e8779115620543be885b0f964c5c3fa81850ba20adc36a81c705ea3f1c2b385c90502415498293090dda4c0298bc0570de21bf482a9311262b0adc15f930d262712e47e35311830a071c0e185c5046e1944828526188fa120482092611f054c3e8f287b0a61b17441c983d30dd60fbc3359041073a414a985d04107a30fbc1e8526fa4de2052984c39302760f4a983c28102291b5615b805500fa1de43bf877d0eee22ac401885b1152205442688a10fea1e7417a828101ca4c1482a84a7260e415a368c6d50aca1b42983c70f20a6198c36853058ba20e4c36f93038e160f4c82983ef20820e7601a92d281cb01549819041071200d41cf839d0dda11dc23f841120aa3e0c77584a7008603940935303822e17441c983ef07a6127c0a684e1024e012c23b80e581ca0452376c035073e4b4c23b90530b4e1bb2980c3ef20814bfe0c285c9058a071a97ec1850b96071a97cc185057e071c97c87c4a5f70e2c0c285cb038e0f0c15b849f0dd549fe823805920aa49fc97a52f991521ddc03e52f7a08e405402c838b0b9601f43bf8803104e0f0c2528fc7030a1df442d87cb038a071c15b849f25ea415411b8fdd1e5e112496e9050a5eb0e2c2e384a307854bce025814ca5e31c3482b52ef85020bd2953c185254d4bb60ee9036a5d7170415f8705257649b496f52e98eee01ea973c223042e0ca2972c6cd10414b8e42d87caa5c3140421b52df8b22179a96ec5d30dde19562c08654a5b7496443852d98062052c7c152d78c6a4b562c086b6a5a70e242cf92d188fa0e7a3ccc77911561e642248f2f02da05240a580e51f06120401882910209130e0b1877b00f601f406092c325063cba260c4c109fe130a967c469097d4b3633585b30b194b2e23f839ea37b0e448de52c980aa049c001807aa58f010c94552c5858a4aea961c033005e3baa091c38b0786) (ReplayFast.packedGroup 6 0x3cfa7bcc3911ef103e60a880f88cef1c9433b440b872a102a0ddc18b037506e60c581b8836b062c0da41b7831606da1dac39107690eee1c883ba8c271c9c309473d8e461cf239dc7230e751ce6391873887a70e4c1e9427f831e09fa23ac39708e905de0a781768e831c8c3a051bf867e46fa1dbc391076d0ece1c883b29a8f175c6a351d1872248d282bc53323dd415621483b6a0a70c7418b82d4a09f11a425d5047825600aa3d0c3e50f410bde3a886a50e9d08d633586ee838f17040c282f7038d08be117830f0469215e969923109c91ffe27983090ffe215a820c05f030a21ac95792b48f0b0f943c243cf8726127c1e75037807e1e12814c5d50ed540562d792f89f8f09a48e5826a9ccb0d8c8e847ff90ca1ffa3e6c8030f99246e0e99308904f101c21e481f8ba61b923e2c36b05f11e8601f91d7243a1e123cdc1d30df649f417bd26d0bcd01f603e8e6525da0bda093d335024d0bde732807d07d60bda3c2c3890b2a4b2a3bec03500f50bde73288270efa052c17b807d206e1c1440f8e651f8e1e1482a891b0bae1df41c987c50f36170480a479b80fa1e6c3d090408f8b01f47e3887111521f1498490149f07058c0c0491ba06e01f42ed901503d64c4c48d86df121d1df681b881f1cca0bdc7c193410efa216c3e5814d09724cca40fce6500fa1c1417b849f0bb6411c1fd838b0b7e01641e1879b104a207c820885b115221dc3bb85e725be01ec2c7904f25f24b0a375d1e706d903661c580d885ef0bdc0a586ea8f3700d495e91d68dd7399480a805700fa17043cd90370e0a3e0c9a0877d10b61f2c93e90550bae1baa450d23d0a2203d423a42f79cca40dc03e87052052176c7e38055202a07ac15f930925d61f1482788a90eee1fbc03d82f725860dac112826a8f0b129c3c2487981e21442375c77d10b61fd43bf880310f201f42f392df0b1e164c82790530cd6415c38487310dd6228435c52a18caa1b92828c48f25411e86025807d0bce4b7c2c78593209e414c3358491259a0eec31292a50d6d1e6e732903700fa1c142ed904707f601643d08fc70f36415480a92d9030a01f42df877f0efa200c42d88790f964b7c0e2904f046e41423cdc05900fa16fc38292f50946209440f898b10b622a443b8777108a179c8eb807b09c2163c820802d0f351e86732904700b24cea3c2c6fb05861e842de8784a693061411e81c4a68f01a43f6439f87120e7a9a2c185038d4c260c285c126114d0e1a48328a0a3191c82885d326014bbe06e807891430adc977478590f222843c247a190061dfc3d092c8a553164c37f92a8a68300c403d52d9a5b201ea991c0670fd94c463048510a5334a643bf52b1a4e601d2826c4b32645352603392829a8f0e4c03484b907a50f3602f92b0877314bc24b407da02a40dc988839300fa0f5c8268e6500ae07449a0800f00d23f1c15f83cd20aa172425383e7113e4ac482090531f0616a424883b8879b4d0400e800f2686399482693110ba20e4c03e83d71a92351c1f390410b520ee41db852f079a12b425986d70a2210142c643cda6220e4c826807d07ae0f329a1ce6500fa41349a185a907ce41029a1d311209a174403e83d70bed227e0e880570b921bdc44f5341a62201f41eb921920994cfe14886f70fed4c46823807d07c23992797c59f09061a523fbc1d10f3f0b048e6927c8f0f22a43c346d591761fdc184407da09a01f479790151cca01a47e38051003e40dc98886d50f3d0f362e883cca67b17c42c6479f857e07440c285d1038e1f143e488a910fa1ddc3cf807b259200d424f904107de0f32988d015206e07447e382bf2606410401a807b0efa216c3e59310a60717449814f2f80fa3cbc82653398cd61b92985c4a526154bc633181229e5f399481b904700a24ce40328131027204dc80a81d1254e415497890371cca074479792a720aa173c375866b20a61c0c0a590530b9640dc7c182b100620a4454e80c925714cee252901526170e2c98553399f8e399481b9047071601442529015261707442e5930b263b0afc97e407d80fa399240ac3891029227e93e866310971b4c98e87cc893b1b7c16c4499893213dc24e481588fe00fc2708847109622ac42d8815113e0e7c2af86d2a54f018c9535337868608aa99ac7a110062132998c6df09814c961c883b8a6174b8c1e152d18a0e140425d48a3863a093a3ccc23704c91bb6187824e81b312941e1407da09a036403e45639146034206cd0370f320362261c0430229036637680d9261617441c984c30ac6157480a805700f61df442d87cb24fa071c82a93130e160f4c82983ef0b3e4102775c4a70da51bb606c930b09861e643768eeb000e01ec80a877d10b61f2c98c927d1f8e4cc482a46eda64a3f1c96880530dd94b4626180d9264a3f1c9989055261601ec3be885b0f964b42376c6ed1e5d4cc698585d10726158c2ae84b907a60fbc820859f20a619ac37582b7202a015c998532589860364985805500f61df442d87cb202a4c662b1855d26130afc0e352f98722011c9924123904a4c6436940d9a612411c26185630aba405481b812301b14a9e97a92e324f9036602c807b25721df43bb823710b622a43e592a7038e3cbc15f92f901b1487e240869489874c2441384c3206d209e02b90148987209c823930b098601ec3be885b0f96)))) (q (q (ReplayFast.packedGroup 6 0x117c24f857b0ade152c35e847709b94f269589181277f0fac76753ada56246048c48ecf00ce42dc9e58f70888f4ac48c08ecf07d6111a9b3d3670341111e9e493951d9e111c7b8805300f6111c9e68f70888f4f24223915d256246049ca8ecf01124eb403d87770ca6019c76780d5046e4efa9e6cecf00a64ac48c091890eee194c85b93cb847a4ce29e4c44722ba3b3c01a9145006641742db9171278f0fb49e04447888e011c0228043228a41747dd93951d9e01649e382db26814f1e95891810b2a4e543e0938f223d4efe99c90b6888f462422384491ee1111e76784470066417494f821f21e1111e0448447228a45c421480b0888f3b3c02c939526564ac48c085951d9e016404b91890b764e5470f807b0eee49641e18443088e4efa958d2b121e14cbe032932ea78b16a41f993c0a787012c96153c1808e22a29dfc39f24b614742328417105a1ff29dec5a9272d4ede3bb8074a7330a3c9db53778b4e1c3c2fb52e980ea3b3a958d39523123b3c9d693771e4200bc85b85c525d24e647b880dd047a4ac40e253b380d248629ccd39922ba4ee48b852e9a31242dc2e2911f1d9e4ddc790802f275a4e549d18f7127664ba29ddc5a324b54ece32981c5271a4eca9dcc5d127394e8e2e2802f01ba4e8a9dbc5a103414ed63bf807aa76708dc7ee9006a763191c0e253af87e617ea9d5c111055d4ea62028612a72709cc16b53779d9e4eac9bb802d00664e4c82e5377a2e24eac9d6939523123b3c85b85c5275e1ddc03d83d726ee45742e882b50bf63dc42d5823d20ba4ea40e253afa312171488f93ab275a4e54329938d038a401c11b823d04ca3dc410f822300ca4a3a7eccfd905e94eb67678057216d4d9e9b38104a757462485b85c51d9e015c0f1905d223e45c49ca93a9038a4e3411b823d200e3dc40329260a7533b3c01987cb05b601ec1eb937587ce45140239374a6ef3b3c9bb83dd008e45129d3cd6303354e9611b90aaa74708f403c93a1a4e607129cfd14507ce3b3a9cec3f105694e6e2e885faa7330f84767539787de0eda9cacecf216e074488f53779d9e0f5c1ee9376a727087c9bf53918eaa1e04054538f807e0a340d0538d80be0afc9a2538b8b6a06e29c4c4f5097d4e1e2b7876aa70b0d1c8f95383822246ca9c0c12f01f14dfe2d581b6a6fb01042d1937b051a20743b481a0a6f711fc1cf53799fb20be29bbd171228a4dd62d488a8a6e7168c9268869073d4dc62db81b8a6df16dc0db536d843e06da9b5c0d9094a1d863b08822a6d30e0c8c753678ee61efa9b2c42925154d8e2ac845ea6c3179c9afc705223d02ce926925b040a02ca9aec24b24c14ce62e081d50389110602b81d5268110ee21d84f90881293e01f933887a3172c031865307a20712524ca49149e131c5214fc9894a3f229adc3830301036603080d8a6b31a642c648158dfa20529abc66325a61b4c42a8818a6ab09cc1555353840216329a8c6ad0d560eea9a7c491077541262bc86329f8b41247e2534d8d5a124a9a5d20524bd4cfe2e6933b8b4a17e21cdc4e524620e6a99cc47f07354cd62d393338b9e1c2c2fc531d907e208a989d2f509464c4a98cd2070ddd4c562968738a627208c41f84e2a61b17543f6530b80be246a984c5290929046e08d8754a5fb19ac384881e8167103405952fb8a5610da97cc5950e0a071a085c10b01f14bb62c987010bcd4bae2cf839ea5b3129c81752d78b520eda7e4c4a31f914b362e7870b26714b2e24a85070871412625284a720914b0e24891bca58317342fd52bf880e02526a1cd431a8a14427e1cfc3058a40f295ec7630f954ae62d285faa56b1d5440952a9a5c64a8a950c5a50bed485638d866b0e3148262d783b6a3ab481492551d3a40e207a006c773001947062e883d2a333018c97d48a1a3ba2282855c057257141561f192bea06f0cec8cc479b8b821e6a45dc5d325411fde02b87f69163018c98548ab867a4752454c39120a9229e1ef92a8913f0b0444f489d80ae4cfa446c05f2631222e1c892cc910b018c98a487d87164b02437c063263901be0c1806e90db1c8c855472f8e3e1cba0cec1830339068e0c181a28337060c0cd41a1830606821cdc38907350e861c483a090cb0b748e041c3830a070a1e1c38b078507160c281c490c7096c904485b8e3e474a42cc71f24291cae38f872a8e5b1c7c396481187ca40da3cac8110f291eb640887ac8f2320443c8482f90ca218a401c865105d1d9e40187668eff200c3bf476390b61d8a412c85b104920b6442882c8f9f22143e7478d910a1e32429c8a710a51d7e453875e8fcf229c3f347f991621fe23c9c8b10f2520ae458882a8cd322ec33447fb91761fea075c8bb01d51fa645d87e890ab21f444e478391561e0a3aac8a90ea919a6445866890a72234334456d90de15b2428c86d0ad913ce42c84f2909f214c27947fd90aa13ca3fdc84f09e51fe642884f286131fec18447978ffa0c223c9c7f9061103ae3c980ea8f2b1e5c075475f8f2a03aa006c75f00191d563aa800c8ec71d8c00647678ece0032957c7310b5a4b5a952c5d525654a8e03192fca50f0f8498642b587260ad291ac18b254548863929286833f16740cf40b9829e02e252dc39514b51cfe391873ea0ef150c83b51ef83b248823adc3910eb542760c5909c9093062c4244f3f8722) (q (ReplayFast.packedGroup 6 0x84c17e820ea85b0cec050815ea85714f455a542988be10ea82cc60908154066734905903aa4062a13c5810d7d095e2da81ba84a7095c18b8252a0a7414c128541d8a5a5072a12c345249d508e27b84bea8431f9c14b541f8b6206da3f0c2430fc211429eec0fb27b950763a3924e8a47148c396541b8ce211d23dbc7b704851f7e2d881b48f6f1edc3ef54198fb2090aa0bc1f3042148463469210a82b100420b54138e865046353873ca81f19e48df539791724e5a45dc2d305aa04ec45d540d86721a34395540b834a0aaaa04c273055d501e35293f8a80b140421e54038bc6432aa00c5af26494ffe08b82d886df0dbc9fed1c70e594fee283843ca7f30d2c3a193f78a5a1cf29a1d34308254fd60888496a4230ce4908872a8f671fac3d953f38b660eda9f8d31b10414fbe23680f8a7db073483653eb845616c40dc53e98bc6197a9f3c6150e594f96398822ca7c7069415653e1a3f219729efc46909794f7633c82aea7b7100422853d98ae6491298cc5d326314f5e2eb92b2a7ab18541185211a4220a629e9c31d04594f462348492a79f0c5c11653bf812e05829d3c51f0d061caa9cfc4ed082d4e5e34191bea72b48ac14d4415a6d210529bad20525811f863f0883aa6d320b43d45343900622da99cc5b503694c7e4168416a5df125c975c49325d3012c90452458b0218ca226d24508994b0e2d581b4a4d301a454b524182d648ce06f8e558f1a1ed2728d2331caa018c0308e509cab48cc73b805f1ca948ce02a805700b23f4a8fdc05707c2172c03d92690785463e23f84e5107e00fc40c937aa31711fc01f9233073d46262d4931e9fb34e641478fd89ee3169c7b851818b4e16a48a1517180824e6443492d2a2bb03c401551458b96071288fc6bd0d6e09cc9a150f181de09fa85bc16d0ac701942b146698f820b6c0cd409d813a43c20cdc66900f502760cd809d04964622803c7dd0f2d3dc62e68f218e1e17e2767c0672051388601a932b25a5387e018934124de1e1248dc16d02911d7e24192ea811f004404792410371066e9ca819a891f08dc32843098b821c148eb419ba2e2066c2ac918e83373b3c7b891710336123c1849145006a42dc029807b0eee194c0a5911f200e22c448d915d23020fc422f448fa73e0c269ca83091e42123c3af9180891f123c1848f211d9e3dc402983eb21e245c421480b5043e4bba247ce1f091e460270fc3091e421d7e9e29170891f1ddc32990b71d9e3dc402985c1091d0c260cd804b216e3dc47678309230207542e0875f2586462c2c983eb0dfe111c94c85e68ebf42dc7678309230217047b881d507ae111c3bb865300a6123e9a2848f223d19562bd8654891f42dc0cd82bf0296401a184c30907e645c2184c19b1d9e123c8ae83e1216e172c1c585a9013a17347b880dd010600bc02580fb030a014c70f83b7081a17ec0e484470ef21ddc3c187590ca6496405481c5254603641e1833b047208ec13884a10ebe0c22247c5a9033602742e6804b07de4c94244848f0a0248649598069097d123e0cd85a900960fbc992848f272e02742e680971c42387421e90512566151422f505d80620f9c9bd4fbb808a06da2b0c6d52671066e0cd936921e1066e8b891fb0ac215747dd8ecf223e42dc0e88031030a3dc40298e1f21e24ba403d90ab0ef21ddc11b8239047648b4329826904ce4d1410282b90336417410f81a51e42020c06e875902aa03f436a8a0f267320141b9419b851a066a974d0f11f7647ec2c78ecf223e42dc0e880311ee202741eb93bf2302173497485fb0ef21ddc0f1922d0ca641749e8828d046e4e9a8fdcfbb1d9e447c85b81d100623dc40299375230247ec1f5807aa3f742dc9ba91810b8243c47dd8ecf223e07447b88053013a18fc70f87790eee48b432991ef26724d1482e8237047208ec15c8267043e3c840aa91fb0f2d4dd68b890f11f763b3c88f90b703a200c47b892e90ef21ddc9168653279e08dc9e852e99d9e014c974807b01ba0f5c9ba8f20a7a342dc76781d11ee2014c0e281c30b960afc8ae900707e24eca9e7c26904ce078c102924d20b94f3623b80e98b6e03a29e5c7bb03414f26337827ea75b01242da82a903714d8602383b4a6bf16dc02683baa5df4174019807aa56303c423a51898ca202722efc5810ae21af2223c02f00a64bba04ec09d200e3b3c8c49395216e015c9e484471e424e8c7b885df0eee194c9589181267208dc7ee45dfa792111c79093951d9e177c334c00700fd177e9e48ecf088e3c84017939500f502769e48ecf088e3c84017939500aa01ec8b8877724b2194c04e905d1d9e01549e49189256246042dd80d922ba4eb4334914507da177a334c2db10ee462495891810b764e549af91d68bbf4ac48c0918905b621dc3bd883f279216ec9ca85b7009a4c949b0847727924ac48c085df079e1382074c04d264902769e49189256246042dd9171013a457407484798eee081e92c80d881d34e549e48ecf088e3c8402a802f00f5027695891810b2e060c76780552792111c790802f231216ec9ca8e1f00f61de43bb82db0d9a48b443b806f0342179c10382810de21c1437f918b013a45141f693ca813b0e249bd925b073e027423c875501d20a643f186690c8246da9e5cecf2792111c790802f272a01ec3bb8653275a1dec41f8a970ed6) (ReplayFast.packedGroup 6 0xb4022925b1962353440e805903b64ed2a4ad4931bf252446e98153016201140218cb11a9a342c02c81db1c3d52460239490a9270f8c658549188524a22a46c3230622054c05880b5008a08b2a45cdf92436379c658948b291a4f146e983dd006a116c2068d951bf24f146e981c903c635346db93bb10d2523aa46d48b039237e4658921b1bce01640a78cd71ade172c90b8cf7291a1e1e06e91c50f0d522e6fc921b1bce054c0a794912916374c2d493af0b9a385422480d319ed522e6fc850f09fa0e64a4554919bf232c490d8de709fa142c9e28dd307ba485c67b84491c2a17342fd85a70b5638646a6849308fa36dc0eb8b1ca91f168c0a9924d271e08146858043015d52361f08cb084cb0964132548b887e116aa3bd4772499092e12580d6a913143c27e8153016a02bc0238436a90f078c6ca5485a42e33da9d0c06707f51e1e9d084468acf35bc0e88db6819706143c38653038a070c065856702321d52a41cd6f03aa381aa40c527067e1cb2678c5270e590dbe293836e99a333c466880dd195151fe0a78180a8fb35640ea8d90801b003408248b187c222c2a3dc4a523f528c606d8ccb146233b406e8c98a5ef030c5464a3180ce019464c8d891ab234641f088b11b0127de30392f693cf28c405389f693bf279c05389dea8f304ec0a648af915e18d2a3bd1bb038951d61f083e71b9151ce019802f198d511e0249446a4d701649359286a8e31734325546f88fa24623f2c5d30fc9066e017819aa8d701641e140db9996036c6c88d81193200bc0ee83eb03360b6c43b946aa8db16fc8eb546b8e0a51ac6c283091ab151ae0a88153213234dc2cb85e70b823562a32cd851b1a4cb62d7932ca2d305440a9858722d14cb621383b681b7332c0a9815101b64cb401588d10cd21694a32546980b2519e0eb807aa8cb0e4c6c483911b0a0f6401d85871932519402c85f9039236046ac9463254e1ddc6d0865324b24662a32c3931b12326402c83911b0a0f6401d8153029e4e7403b80dd01a633b2a31c1d100f54cb6665818b1a6e00e418883230456161406d88d10cd21694a318637081a36341eb818b1a6e0fcc1f88d851b12168c996881324b5518e6ac818b1a6e0c44191822b0b0a16940a8831909fa0c7ca3186370c6a17dc21394650e7a1c2c35286a71b020b546d0811505823404146894aa8cb36140c58d37062213f418f850b26ee36742498d81055a11f41478952a8c735640c58d3706220c8c11585850b4a0c6427e831f0c6e18d42fb9257264a1a946ce873d0e1a360416a82ad1b420a3c160894aa8c30f5c2fd532d9ab2018c2e5818b1a6e05440a7865324b203641e18d19093e052415b8d8103964a8a468c15102a64cb206dc66911a2072406d8d8ca73b0f9c3bc87770d9a49641ce92871b3a1c2c6d040db8b4a036c2fd83f11b12485c3f28ced0892366206dc323063217342e88d9904a2362406d946091cf15e431d48d19932239c2e686690b4a005400b86070b1a23446c2802d19960f9c6c6921b1b12066c4f4c05907ce1de43bb86cd24b20e7497a8d9d0cd63682473cd8d11a2361464c83e7005a19a466583230622239c024822b1a6e168c0cd87790d9a0e7492d8d9d081a18e43988da491cf19a44688d8519320f9c6cc802d0b4a332c191831909fa142c680804f092a11fc0cd87790d9a4174527855d081a27a40d38d811ab2094431b90ab11ce15e411e8d89273a33b24f4c0a313d151862248cec91cf018c0a9814f07ba4e8c47348d18cd20c8c188804d045634dc64c946111a12de61608af691a332640168b7911a217442e78d591b123684a2fc4a323f52de61f98d8c91a3012c27e850b1b1a109c3608f790c721a9424b466991a236546658b791b0a326433483d707c20faca2f46699932013469b802d28c219a40cf546183ae36025bccccb1b2a2344016859b16f2082469b8049193234041f3905d103a1dfc050807700ae3562a2fd45f1b212de627e850f073210fc6658d95082223441888323046251840248d01073213f42858b78a8c313f42878399087e332c6ca88d1005a0c441918231193234dc208859b1b02075c0cf8ae30f8207bc914925b07ae0f74a2fd2191b115176452925aa8b7015403a545787ae01fa5bcc49508fe2de2497c41107d2496a496c05510d5036e0a9814f01b5239e06d8cec91a30c4419182310a1e054427e8153029e365466588d11a6e0824496843d087e0e44015857f11ce356449781c928ae067c6c487b90b96018c32981c5046e036c0648cec925f35642bf8577120e073c9d78d90925b34dc104815102a624b42088d8d1b0a0e4401585771ab20edc1f98c9903d2073448348d19996365418883230462143c0a884fd02a6062c84c802b087e3614208892f01422342a2cc35506e124b60a88153125a24bc01554578ed60fbc0f4486d8a620d24436545589461d8497a5453814e057aa28c111029928de26984d5146d513e1cb8393097951362d785ad09251fae2a486df028a12fa163c351058e0dc43f58808a8971c9c30685108227044c3568498a89311a424a54478552095aa22c391072a10daa21c5172829510635086b10b1950fe29c8c46a87b15ec2b786bca8770ff41fb85d10fd950e628d942ca86f14eca1ac51b286750b4a18d2470a9950be3c888668427141c28084be841f))) (q (ReplayFast.packedGroup 6 0x19323abc7570e59232621391d084cb0994460cc99102335640e88d80894301142504265819619a43ff88110c7e072411080d9001e0c8c18c921704c920460e488110ffe173430385a506220c7c0c580d90442012400b81b50c6a51041574811902235cc0e88dba902320440a681c9118120460e4881111831ffc02480d89023072440887ff10d7013406c4811991616940e48ca1102221ac3ff80d9001e4ccc64e8c9502a20c6418f814f05aa32e40a482c10b92127c40a486b83920c4418f87ff055e0884961481183920f5c1ec8157194919a63348cad192a074c64e47ff90d6324464a81cb1939159e0a985668eb320443ac8cac8ecb1d9479746698cd21ffa435c86b03ae0744699486b9aba073469d4811902235ac0e68d4a902307540ed8d328fff36cc0ea8d5c8eb332540e78c908cd307740e88d6a8acf089405744a18b6208a40db444780b621aa222c42f251109c6325825882af16949cd415582a2054c2c18585005503fe2e9864e81b30884a0f40cb996205546f380d91ba603fc6a6804101960f5c282850b02ae12f413894691b6d09c6065815501b20fe46f38dd307ae1de43bb86cd24b20e749438e19259a38720abc56702aa379c02c80d91ba603fc6a685a30082032c1eb814b1a164dec937934082ab03646e980ff1a9a010406583d71bf20fc470381db02aa01ec0ab8d0b01fe35346fc80cb07e2381c0ed80d91ba6168c02083d702a21de4366922d073e496c0d0806f08ee0a0426180a719ad055e07f8d4d1bf2032c1f88e0703b603646e983d71c3e05560288053290903fe06c8dd301960f5c6fc80ff009232c468581551bce0fc47038811103a1dfc2208d6e82ab03fc6588059001e011466b802d01960f5c0aa807701ba52120aac0ff001e011433480cb077a03641fc81e30b56374c0248d0b08fe32c402c802d07ae1de43bb86cd24b21d7c9438e191c3a055c40d40ff81fe381c0aa8271290e4eb2138c0ff1c0e521c06583d701fe381c6fc83f11bce32c402c81551a1603646e9847f02ae16ac6db823b1036387211dc6fd28a9055e378870b28aa02720aac0ff1c0e032c6fc83f11bce32c41eb80d91ba638641ce881d0efe016401a8db728c635ba07fccb101b2374c2ca85db0316032c1eb815102a600d407f8de7072600aca4180511c3e342c03d87790d9a0e7c1ce84771e6e386207fc0d90bb6032c1de83f881b337e44958df9019632c41f98e07119637e40658cb1088e342c07f8d4d02a6054484c802f07da379c02c838b07e6381c2df83d7190a01ec3bc87770ca64964a3580d90a7e1284692806519ee35bc0418445030a4a8c0e2875904e208ec11c815702aa1ffa223c0ff1a9a01346fc80cb196200bc1f68de700b20fcc70383d702a2111c03d82db10ee229c70c878789223cda223cdf9019632c41f9948281ff32c40178df9019632c41f98e0703b6165c1f68de720aa1c146db40cb81fe111c0658cf700ce1e1a454c5a105264d9a065c44701fe032c69280690f0f32c41f08de6819723246e980ff001e37e40658cb1006600bc6a68cd70b6e22a2065c8c91ba637e406594911182335a065cdf91192374ca488cd701061e1c0e48d6f01fe014465889cd0eee032c11b823d0ca238524e6c0ff00a201d23c3ccb11192374c6fc878701ba24aea488cd68f0f045c07f80bb00d623246e98787290623362e891888f0f03fc6b788c91ba601446fc949119ae020c3c380cb276d1e1e0a780c91399111e65888cd1192374c07f8df91ade111c67b806700ca52446f38d2519ae00bca3d44479ade32c4466814f1192374c07f80511bf2111c69280691bce172ca48878719ad111e6b78cb1119a23246e980ff00a237e40a7949119ae00bc06e844701061ddc8e280ca919b159c65848cb83ba36da464cd95196235bc01a88c901fe01446db88cb03a2518c69287790eee0b6c03486cd0ca6496443b8de7073a49f41848e191c3a381c2e7866b0e164662465c1171192232c07f805106320c7c6db82d303a20afc58192f903c6381a465c8c901fe35340e685a3006a0144007815100f61de4366922d073e4dec0d08477260e342a464c3e719611e162d581e30bf503fea458e0701fe374c1f2878519ae522c70380ff1ba6232c90b8cf70106165401d838909fa143c21f8323062232c406e89e7119208cc02481af1a16284408180fd073e014c95a48cba42e03fc6e9948b1c0e33dc46583e91961232e3c28cd702a2054c46588c181ba32c207fc78519ae522c703832302a20c440a98391213208cc07f802b242e23048148de707be232c050892a918333dc6b783230632385412c823d1182028449140ff8f0a335c0a9815121323534a458e07009632c468581db276a0ec490b8cf707d6014c06e80830072060c22388cd14661de407f8758a76b32c419187850622054c0a890990466335ca458e07242e33dc06e83eb13cd1e16a458e071bf252446e993b5005a01140218cb11a9a342c0ed87851bf252446e9881d0ed2523c6db53b5a916381c6fc93b51bce40a470a85bb072652446e9859502a2054c46880af00560ad41028d6f031633dc6a6805d047a01040e79476a92746ec92653b5a916381c6fc94911ba616540a98d952926525420693b5015e081410f8d4d00824eec40e8769249a076c65853b5a92637e4a488dd30b2a) (q (ReplayFast.packedGroup 6 0x5266022937e973f0d4c5cf5497a89e1632a4ad1e706e92e7e1a88b9ea91f02dc2c6802501a9522e13b8328a90f04840b24c5f9a6e317a5e4cbc9017e2b3aa42c6030565520e578907714d52a3e06180c1151d4e869d0928ea8ef011c1dd54738ce21632a34c78d0f9e038c0f08097032208caa32c45d21d9518e1d18436a8b703042a1816aa8a71ab47e3541f8c7e1972235c46b092550760fe93a8a81b46fc07d867909314fd604b8d4ca7c715040b553dd86aa05aa9ddc371276f201c8f28d369f2303048d441bf980a3e440df5183901e0dca7c8cc4b19024d9c28984fd09f60ccc8c18373100e47948d5872b0a46319c2978f9118e54c1e0fe8612a3070d4c1a88bcd1cca309a0dfcc81189606fc3a68c7f23064c1c40393b6a60f18546258333260d4db6022936ca76f0ccc1ba837305ca0d546138ad3276b09cc6b953af82424e762a08168a307312c63f8333275e19e43418c732306176c8d6939ca307044424c83a32306187463353af98960ccc293934f237e2e4445b88b9068e4eba8d6c61d235a148a9d7c7ab101e057c1ba906f012e0bbc5e68b4504b647ca8c1d1210e0a460a9d1c507086d4e7e1d1852702ba03ec24c45238c3a148a9cecc67271f0e8c9bec11109314dee24e8c78a6e72e449b7c527285949ee139813305ad3f1e1d18498837f3204625874f037e3f1c93d936797224d3e42d8527240650b293dcc4b0c2a0ccc38d87150b4a17d45a2826524f6309c6cc8807260f46ac678527b868e27044de8273256a378439388071cca41bc5e64fc7866627044de86ad0d5649ec63988b711721eac407906f06e62f341a7835506a22b4c613814f04e619fc3938e651b6e2e4233fd2b505a9180e18e823285930a7411941bfa6ce312c1eb871b0bea17a42f78b45059206fc186830b06220c4c1a38fc68593312c1a9934e837f1c5436186f1066627044df89bb137a0dcc40288070fd247946f0826d04ee09cc2c68c270dde0b8c164849f037e138c3019307224244a44238c730b3219fc98d536798960ccc93d88b9101e41bc1b9934f979a0d541a88ad3184e4cb6099932784e64a5a7e3cfc71722187c879530788d2125c07d91c8a60308bc11981f904d149ee33c86ad24f61caa97cc191041d4ad636c86dd0b1949ee28f8c72a4d706940f7408f82a6023a692c3db1a49041601e8104a46b015ca3151c587c251a2665c593199532c62d08cb0a33300c4a2d430983a60c228c4c34727c511061f58440a30316a49d7485380824dca01fc03f26f51c86390885283ef061c0fb5145867637e26b7c3491add353619f8d4c9e6f01049dd4f2f80c6451270fc5a5230121f628f940c873b0f9c1ce475f807e1d7a030c06110f934ce2d88d3281df0a840774d018b66340270ec04d26dd38661a2941c9c2b013491a4e078a2e15326fcc52528a5379e292837123ce514a6f0c33f0a4e47948d5815d27ba46fa6e9c34902221acc1574dbb865e0db26dbc521285934de2928d3687a7175c25683d29b671ab424b4d9985c60dd2006c083006e00326cac363049d13ce200851d09e5364627a84ff1b0b1ab49fa4d7382660d941694d6f8d4e1cea6b5c333274d3536293815e9a97149405180df0f121e2c8d1882b273e05aa69dc6310e7d34de051815e9a67011411481ba8863107c21885109a4b00d42ca85bf00f641543bc87770d9a49641cf84cb28d5342e019859720a90416240829302091e76021879d098503be07793c89a03012c9a74cf7857e3cc2676c69d055d32560a881531929335e303877492db16b44b64ccb8b7a1bcc2f34cb185260682656c00f0ed532862a5874e993b0e8c1fe49e9857e071a485c6a50e79159e03c80cb0086159a03cc079193124266f083d91b9902ce2d180410165111602085a3249903fe0a881531212242c01540b7803e49ea059d25b10d2493203ccd8d019632740598d89016e03fc13289cd1b0a111401a8d8900b228c403c926b0eee4e744f48da10ca649642e791991ab127361f9932c816f0f5c1ee94648167327406580b307ce36346458d84816702cc0338ced06320c8c1278d5900ae03fc2e88265019602dc66593a3194102de05983190646019c1278d5900ae03fc2e880cb04ca02dc03d87770ca62734650d3011b3102ce1c98c9d1ab2015c07f8265019605440a980db005602dc993818b1b0a34dc2d183e700f61de4366922d0165327600780db008e36141f3800f01b6010c68080451a6e011c6c2826526fa3602648c633015a18d24f3c5a3271d03fe06580ff19220f5c80a89e6992332446c84c95831601140154c9181fe32440078047008609946c28d01192a33b40298e1e992b053c9414c9181fe325464880ca992b4a2407f4c91885e363205bc153016d24ae0079216816f00b401a80331b0a34dc21a8229016d03fe6ac80ff1256324406d806504ca3624a3d8d1881ff24ac6c48d9101fe32460178cca81ff33b41f18a3104ca0c64191824f019611246cc860701fe49ac6d04c858b2a496a495cd8d01b624ac18c80670646093c00782650196232c6458c851ab1322e1f6932c990b3664a3980db00a228c44e687cb05b601e44f3cd9107d236124e6c5c5038a08f4676492b8632036c0338323049e014413280cb1b1a232c4648d991b0a35646768d9119960fa49d148c987da2322465c6070baa) (ReplayFast.packedGroup 6 0x149c19f835b017e185439688ad116e468c3d581652392045cab04cf782f20d1c1c2828100da1aec67b81bd01ae3cc267bc6bb17932d04a968527067e29ac1ab80d719ee05943d891ab0e061caa036c6f1168a55b4738906500da01cc0ee906d0e1a1c3c839907105864c4c3318fcd20d2052c4668f870eca419a35dc6bb017e2f245519577837a0b9c832556b82f2035aab3c1b10b4e0ab2ab1ccfb197a037467055579b8e384c0ec8d56aaa307746604af1aac6554457895570706559a5bdcb7b1e11559e13982d305aa0d1c09b812d0276052c15782ab0cd606bc372857d11a253fcab58dc6aaaf09cc16a950705a60d1c0a582af05561c2c0c586692a12270495a4af1aaa209cc16981172ace555c640834715e21aec535835b29be0592abac0fb055555ce2e786e6aae355b484382e718fd4e5e19f91c90f5a4e5aab7c4750a215546ab39563070655bcaa8956d17995546742955f043e3bd406e955099d333ac6748328aadf555c5a2556d837a309aab5c3472ad20ca410a82ad2abe4b340e981d11d9555a666081d11afd559e0bc9562aacb0a741945563aaae09a2ab0c0fb0299557e8438e8503ae4082aaec7ab1a99556e2ed9238aab317d40f5555784c25556aa58c4aaaa73604aa98f44a9ff0d1c19494ff021a4a02aa9c32900ca42caaa8c0d71e85553e8f2815aaa9b0f5c2f3554b86d6077aaa4d5090cfd551e23e9102aa870d9c8e5552f8dbe051416b52f984e6541c97c546981f651a2a92d2770d29548e403906ea9c30ccc39554b19e0603747a75469812e05629b9c33129c14be61398e6506c61c9c33f519d8d5a535a5cfc6ad170704441584603868e180c1554b7b81ba3a920efd5232a5e077c5c8832f06921a9c0508b7b100e2e7c6138273055e0ab45c181910f521f5c105830306e52e7e3538b9116f6201c19794b096f70284197834923ca1f545bd8b8325f1077ea918b9f2a5e077ca92919d26e6309a8cec6a720ae319c19894691a6d2e7ea9181df173e09cc64086a70692374c15780fb179a31cc19883530a42536c0ae4b9f973e548ca9786a706922f34aa18b9103e602841988373233a201c28987d50e82551630a8210aa870cc435390572a72319aaa0c3732a820cbc5c6554186ea0dcc172832f16c954f6a2d80c1246554b606b8f44aa47077ca92952d04e6548c1b18c810692374c3a89373172231cc19880a11b6e51fc3d483290fae07c410886150c421cfc6335523aa5a09cca978dd32a7a548aa9fc7b127c554f6a978751069234ec5e68c672a770cc41a99539a9b634daa9bd30f1a6d54c62a091a896772cec5784f8fa3ba3e3aa96d5312a5954d6987945aaa5b077ca968751190221b46138b9118e60d44198836d23ce36daa99c1ab05612e0e07d811102ba056429080a1170554c661382e518fd54be0ef8c8096f714cc2988b7aa5f31d04158861525f154b60ef83471902309c63f87511a760b9419893b798ce4edc1ba552b8146465aa94c0bb01bd549e18b8232aa4b1c8c6405523979a2e446398521233954861988de698bf04341554b7b8662317c69b8db716f5547e1988d36aa3b14840af551b86aa516a540d34f1501546619991ce83bf4d3c0ef8b90aa2f04e41e384c0aa2b2014a89d1a328b5544627b8507087d543e1b380b8aa1b044413a812aa9fb0644158546986a2536a9f3c18f2951077e0ef8729050206fc62c874f03f20d1c199852728d2309c1a88373100e53f412d8b450bca01cc9f35469a8fe399422f8e04a7cf0ccc6cc82e3100e202ca3491ab27cd542e20890fcaa031cb49018d4ca9fb46ac8f285271a9a1cb404b86152709501627a9404a6e751fc73241df83be5324837880723ca4dcc0efcbcd20de201c8d591e5068e0ccca7e85271bc247246a6872d063a03ec04b86152a02077aa84c72703fa0ca2a83c34703621aac15654fd86a60d1c13994fc8f1f1e3c07050478262411a0efd06f10161f3c40391ab0e520a040df81df237e064433c82b083bf309c62c8b4505c606f403981deaa0b187c0f9820ca9fb0ccca7e8372aa07536c8e45501834a08caa7fc34706520aac0d79280a9fb378440354fb8c2a1cbaa7cd36f16a553de9b78b64825704ac9f754f582421504a79c36d29e346940b44b3b94d64f8c59d54ef812e359aa76c35b02d5533e13994cea9d7054413a91caa9d3149c19f94e502b952fe06794bea9cf06bc08682b0a94303042a194a0a7c702fc1ad93e2a9cb480c8df54e38fae1ea2a70cd371835531e8f28347298d537e6f087b0a9bb1adc157549b9546150c551949b02d5536e8f38372a8c714bca3154d9900e0dd2a6bc2b11c3a1262a6ac1170299534e303822ca9a30d1c18e829d0455533e1a38de0a99b14bc8ee54cba34641daa64d34f16a5531ea63831d1bc1531e9fa8230a98b09cc6f051c3a3860ac2a61c31d061e0c8c9a954c1863a0c3c15654bf819a00aaa5ec14b055d52ee21383f8a97317d438d54b784ee19da3b2c7650ebd52d615682af296701240db54b186a20dcaa57c72d295b460c45c54aba38e3662a54c27500554f869f0880aa94f0d1c8e591f504ee1632a52c52f07464e8c24947b7a0ee0d6c3db54a1a6de0d64a5087a2a94720b4a0a54a1a34605aaa4fc32903e208423c7c78f1019527627e850f291210f29a9d1f526a60ca2a4dc0c11545))))) (q (q (q (ReplayFast.packedGroup 6 0x1b412f95b504e64a5c0a5813b05aa07b496682ae814b06ac62f406d97560d7c0a183490e4601b4ada82731ba63eec5c88b452ace31cc19d8db70f521f5c052861504ca527a052c06d2ace2d140a18349014a1cfc1c18ef72b7638ca052cb9118e636dc3d487d72ace029463386211e0e075c1074fbb84e656547dd55b580da05e4ada55bb83a23bc2adcc3490d6656de2988740ab6b2b4c61395672aed56ce0e8955e96fb117478e40a5972231cc6338db716fa0292ad8c52f087e141c24d55afa3ce36eaad6c57b0bf156ae0e98e84814b029407155a9878a0feaad3c35106d956960e69086ab4716ac2d382b0a94355dc5684a81950252845c855a188d2567e1d18842ab3b1d3c86a559b8b5a18d2accc18d04a14336866902304123bdaacbc2ab299206daabfd1a3184e563456941df8b6218d20a1c14303be01b45b8934f189155f613986ab0cfd050e640814304e655fc5d583412afa0abcacac14b252d564e30f8d96828705e40a1559188d214bc1d18492828701b45408143184a55b4abbc0c1246656320a1c06d2aee55fca508a80827b050c09e802aab1f468cac6c35928b5522e392948aab17010c02282b0ab132b9ca728b42a4bb14bc92e55859d1a3d2c06e8efcaaf711c42885579865e0dcaa97d1a302ca045c169499d86ca54ba4cdc99b133a00aa7ddd4c91f760aaaa7cca8f01ae0e0c7a254c9855616d4157416f82de2282a5ac1f30f6d2eee15685b129692eae5dd834917562f34abf833b014207cca6494f904da09cc1ab86d509d650b43d487d7282e185431087410a66319a108d4e30421528ea5187a8aa670434a9954c986761e8c3e981592992082aa7cc33b055a0abc0c880fb29f153f605081f3041553e6abc8158a99303eca7e4c438a9205da5ddc06d2af653245e54bab977653e4ac481df17561acc62185212b09562603681df16e1561e8e391beab0b030c81b41458a9205140bb55838bae1b9a5ddc17917750d5e1ab8c2697772eeca7c47b78c8e1edaac0c6150e7d2eeeabf8bbb0d662b4c05f8c730a4240da5ddd57f0d662eec0508db70f521e3454780deaaff01b45c854f980da19e4abd94f8aafb19e4a72557b80da3204455cb9103e602849b787a90fae22aaa72d4e526dd55e6a71820aaaef4d3c5b2557582960aaaa7ccbcb16a653e4293833f0c3e2bc63d68af095032a04568557186b62b4aab6c0a1171d559e0508b909cf739cc72e81d91cf5557628484fb0929554e5e58b5329f2552e05087a90fae083aa8ec1f904b608b2a41c0c301bd500e198951ca7db19442ec496992d240ac9f68e8e92d325a40ea81db20194f3e2408706a67f0644aba52c79ae60602949c137252d01b60369554a19f52fc1274d4b863a0a7c1164acf81ba3a1a55ed2c7049d01b603681a504c20792551d3cf070925a672f81cf1ce1023e2be85830c9501b65a2806d011e07e412e834706be0e143a28723154625a47324aa380da023c12e834706be0e143a281f9241a2a8c55e940318fd2af61a3925f267e06c41164aa398fe0b9c613496980f2185411681b1241a497c334408f82f2023a45dd1a32905023e0478383168a023caa5837900da0d1c69d8723117625a45678aa3157a028c2f182732aa6433c2fc85cf05a925a603683471a76552c0478379179a0d6c05f89bd184e270463382730146352c06f86150f121ceca1291a309fa05949f19509022e31e4a2086e305ad22ee949818f04e625a445d55539e3e3844973554b811e0e0c5a2808f179a01b44e089bd056e22ecab85293868e1a9c6b78221055922ee1a386a71ade18b43138221055a09dc38d858d0b9e1c52047cad3168a4a4c0368723068e552c3a2837d184e2f3405f8273068e51f445d814b2aa604dc09682ab011e0abaaa5c38506ba309a949cb4525262f34abb8c7ea52701b41ac83470d4e1d1482b873b0c2a4a4c05d8d4b18cd544e051815aa5272a3c9495501867e34daa7fc2ab281f537c3d688b9281d537e07d94b7867e4722036d54b00da312a35dc46f0dae1a74a5b406d8d7623ec03654b18e1e1d22036c06d168a1aec1be8cf7a1aa41d40e88e968d770de4036d54b18960d1c036825d070a05e46408749068e09741c286bb04e60b5467b947c8d772b4c61383592a261aeaa3ec27305a54ed604b955ca5fb0cfc2939500986b53946a64af191721cba0dfd4b11d2d01b6aa5806d037e30349da8180837f2bc447d954b00da2eac578954b162606f41408e7100e606fc61a506da0da077473850cf868e559a859d47d19313cc664d8d8303ba364a748c6b7055901b6578806d11f706940f2406d979a01b457888fb190138e67388f3101ba3bc259dd0b31b0523ee0bc827305a60b541a38385026e052c09d812d05560abc97e8b3b011e360c83290cf047a554a047c1b12166023c71c8d591e6253fc05f88fa9c73074471c823d1d21023e04780d0a167356c0e88c9a9677537c59d4cf784e60d1c38494bc80db2bc4640806d17992f26547952c8d77149c19f83470f4622b48e48d4d281e1cb407d8097055e185418e823080db05e41a3838519ee01b45828aa3017e035c949406d850201b435d8bc9037a39c48328f3103ba075c032906d201a3f340d882c3103641ca67bc179068e33dc5828aa3017e55b485992939e6238e40e88f44a16742cc9498230aadb) (ReplayFast.packedGroup 6 0x5092a4fc5250c42528a441c35f11052a3e5478b90a937465c69b54178c561a8c39c53598a661cfc39e86250c564d62547c06d151e3012910c0a12a792a3e5478bcc8d0f19f4343856c981b17442c64a8f981a2a3cab89220981b30345c85367808a079295ec6a50e7148860f980a1050e1e2c06f42878142479414384eb2859035600780d4981b01b46028179181905161b28144981b2f34050833503e6300c910942d09d60a1c606522198064794606c80706e6312a601c35318952f66a0b94e31bf12f2e335943d0dcd0d5e1ab8bcc850f0cec8f287d50f260564105c28704152e6603192bd1e5d2dc62fa81ec96cb19e48d94b5384a20c7494b4b43a6ce3202589c13305b12bfe19f8b7095a309e494b4283860e0a0c105476781fa04043b348af8b5a22ba11fcb4502f208fa540d205037108fe11f8c80915701143cbc5ab037113be13d869b24410d3605680ab005622cc13c812d27dd08fe11f93668603025c122c0c101bd08fe122834d07060e0411f835d189222042778301241913be624878b03f218548f980972a52093a1a6c24500da0d346018ad1066e13bc12e8b8f2ada064c06080df0f121e2c8d187d528b60c0c10544ef80da300c11f835d070a0d0c5c7956d032606ce78181b320610d36122834d04ba4d9a1a6c23f06ba0e141a19366848b05e41a68c80848309141818240869b13bc1c1834d179a2b4c05f80d71ead0d3611f949f179a2a041a644f182761272277c179047e0d740368aff1156300c5e58b8f15a20cdc27881f3017e0d6c3e987d72a5e468c136816b09de1e5a455c8ab16a6187c5cc4aff990208fc1ae8343070a527c5e6874915022f22567c23103e21e4a540d57115a60cfc05f8acf239219bc14891bf115a468c9f1816b15020592567c0bf0f461eb48d188b927c605ac0b2887d150331e429b811718e61b7c96747b3a32e3532278c19329f90d36a4f82ed18fd08fe036823f069a2bfc5a18b0509e22c4c16e8b65069a13c45828b1300da2bfc16e959c89e30d345a1823f06862b9c9b787a323462c14ac684f0869b320411f806d15020d34567832b29362f6460687b3043a0dd440391e5235647248df82930e9e40faa4dc23f150201b456787b3293e2d963a7806d069a0874195903f273e472414991bf1172203cad38c4a9537169c35f47b38f662a0611f806d06860dfc540823f06860cac54d955316ca53dc0c980a10f461ea48d187d704160c0c0bc949aaaa708fc1a1838106fe2a6c16f90d4953701b45af936f0f46468c0368bd902f2563454d554b86da471c8f454f9a39240fc612c293237d2a066018c2505be2a02a55cc490f62563211fc23f168919be19b85210206057211fc66f0e9e08fa908c52702064842624c33f0a4e47948d58c488cdf19bc6404a8198062e3cab681931dee06cc811466f984e08fc1c1866f02f22a04abf9200a943319ca10d5012406148a9d7c359275d480619f85270f4622b4624cd4d24021cb2337c66f04d21ece0368acf2b3919be0bc823f29f219bc613423f968a320403687b3159e08fc613806d180a0ce4894868d273e5404624539fa3ca201c1ba8c4a989331cc6258c6706a20db488c880708be47949cf47b38f660d7c1c2825d189255b40bc94a118494dc62e786ee98931ecc1af838504ba05e4540806d17b22d94a7b861f0326552a5ccc06d18922e62915c04d26e131265a981932aa51ece3d98c2696e347948d591c9052246fa3d9c66f16e10b2e090854105961ecc0b44b71979a06f4843466f85be527a11fc679047e562411f86790cde2d94a728c248cdf01b411f93390cf248ac567866f18062e3c624826f03260cd41a88af186da478414b466f80da2b3c33c8af1067209bc3378b71295646fa915c67915e20b7ca10922b171d50860bc8a80a457064c81f466f832619bc9b74af180da300ca728b5e8cdf50843d3423f8cf201b411f818115e219bc57f8b1316862c1419c82dd06a230d2337c06d159e0d9c0fc814f1b8e0ca433793c901e6004c7fa938b207e421c61382c5039e44ac88e870b200f169c35c4af1847e09a45784e39866630d6ac3836c95e308fc0368af100da2b3c86a4af195fe2c4c58282dd21a92b3e5678bd905d23032567c2df05c62f9211fc23f11770d7c12e8384847f05e411f4361a4560a6211fc361168a07c46408c27179a55c40de8ad30e3e02fca4f823f067209bc803436186c20e1433c806d159e30d4119861515e22bfc5a183390a4e1cbc45d88ac95e31854132806d184e38e45e681bd15e202fca4f82df1abe3ccc19480d100424f22a4fc06d180938e6613806d00364f241948e39037a557a71ccb9905be371a674c6a90b1930d604b8679186a3202567c06d043e4e2c0088013001e03449e48b4500da309c56781bd15e202fc6744af195360b7c8434acf97320b7c6e3956306510d8633c806d062e0d841bc8b451f7618546408c27159e08ac04b8527067e2bc46a64acf89424e2c008800f01a238e456781bd05be2e627ddc231045a01149c54f45804600540584f07872e0e442494bbb8d4e14cc5dd4697808a010c155469398fe1b2463c455f8d2e157c3494dd39e0a3a6c06e8f50841b0cbc1064acf9dee2b3c7a2406d80da55525ddc34917761d0262fc2af00920ab25d5d57715a5050e050957680db2eac1af81430692)) (q (ReplayFast.packedGroup 6 0x1baa0f8c34b1bcd04ae095818082cb05ac0b28541022e4dea095c06d180a320462581f1184e0b74137921118e60d9c12d8337137a27040fc82bd061a569c40391e5235635348e48d37237e33c404b80fb18ce19e430a95b102560ec486742bd80da301462582dd1902096c19b95a71892201a0f8c25b00da30140f887e70e9a43520f8c25b03f236544de89c103e20c340b6929683e3096c0fc8d95019a46e432c822b23e606a40d3860703e104a609280e3168a01b4602833702f204a415e8c671a6e55fc3d14297866e54740c88295052e040c33c95b718e50af612d835f06860d340948c27058e01b460282bd04de0cdc31890572a3a19e40c882972afe1f8a094c34d0686096c0368c05066e07e46ca91b90c7e48040948c66a403096c0fc8d95066e18c482b951d046219e40c880972506019494b826d029a218e07d939502b10d361a1825b190205e45699201069a563c613434d868605e44418ad319021d2412d81f91b2a0d0c90091a300da30145fb8c73066e4d9ca50825b03f2365405d91b9137a2704431834d23e6150c3038167256a4ffa9b3c06503da1c3416c5359869618c47dd9056a3ff18c47df51b984b60d8c906447388e619da11ac719046a1c6a780d0f31dff43bc32b90f69df3117c8764df986ce096c906864b0b9a07a26f3c14f06ce1c8c8fa81f90652096c6ca8279241a306c04794be97930b74a6c465984b607e46ca80cf019a0d9c906814f18364a2c431808f1792196260dc1a703c92f262bf85850c95196601582792a910d5e0108013016107c695a813d05b104a669b87a923f207b40f285db034e196494591fe824b2d140928181179a049456980bf00da301419b812918ce028ca4d412981c60494094834b179a55c4318826106ae1ed43ee878d15a602fc323824303e208c404b80de96cb0cc41b94357979a55c4a2d8ad2825304943f9812501c6312c6408bcd15a655c4a9a826100da301438f8343179a55c4569945b0f6204a45e4428583e24f52094d1ab066e149c8e48285052253ea092cb4506ae05e43a88b64800b04a40028124980704cc299814f0a9211a496786e30a2210143574b65979a038c5b2834b1a760d5c0bc806d1806301462587e718ce0cdc9dd4b99866254e25b2c35702f22f340368c03180a31fc62587e719020cc4aa5435786ae2f32225c6a520ad0db68e491bf01f62d921abcb9906ae05e4071806d184e3014625833105ba0db440391e51a6e319c60d8c810e9e0cc41ab836d100e47948e491ab089646fc33c82930e36078c81f4af184de0b745784c3da3ca19ba5fbc66f240621f25ccc17901c601b45cc8bcd180a312c6018c1b17ee319a60dc331069618c47df8c7306e6479c3374bf7aa76312a5ccc17919022f34625833f026641bc40391e52ac24722225c44b2b392df60d381ee96872bfc8dc4acf866e0dca547c18b03cd0a1619c91e51a9a472404b8285159d242e36f8718905b2bfc403444b95fe548a1b0c53112150c1e3238bcc858f1d141c2429b82060d82143c1a7015a08ba141c2eb06e1038e5c8828301c606020fac549259d038e0368c05151e038c14d80a106761a4c1b9880723ca056407d942d09ce13a440287a506ce08dc14380fd0202061c0f8830703ea309c16e814d022e05b416382590c7e26fc5cc844a8d270d4461340e38506060414180e31686028419d882d0d26319a416c5330ea227044de81331ae60b6418687090e82189431592b485370a0c62540e3968a0a0c14d80e3105926ee1f085cb215520b64dd882d06a20cec0368b7d17ee536c6fc4b7d905a0d4419d82dd1bce319a416c0a126e6306c3d48621105a53f24ddc0a1067630f4349d49f1bf1038e141818105362df4547836701420cec141806d184e30144dd8c4b137e1f9c1378351273e5504a168159100a202c27580fd02021b543c681f501be038c05d805301721d5437486930eee45f403d8dbb87ae117a5bec28316860a6c5be80a100da309c6028c4b05ba0d446dd8f05100e117c8f294b91b6e1a946394d33804600540574bab8a66505a5bec283168614cc14d80a1067601b46138c0518960b741a88dbb100e47946db815918e603ec3528499086a1ce214dc29b016a02845be47e798960bac63f45138d4a1c5214dc28303022a3c1b180a1050608dc5a1806d1896301414d8c7f05d6144a14dc9c1137a0a6a289c14f0a66103415b87231e12421c0998d731fea0c3418e827b00be1cfc39e81c30c5634cc21a87c7223e40fc88186cd08ee06640cb83a0853704cc6b982d9061a1b749ac4283968a2d0c5478513053602d412f80a10e8a01b477b82830f4f0af4602428384be3bdc3a28c051de20adc11b828302060a441468f011dd21cc470a8eff1df2166c719805703861f1c36692d507ae118477e429b80da0a6c60242bd984e0b8463f429b82f201b4050829b1756309a14dc25f0e8a4d9c77b8283051a0a4414d8ee91e02101c2028257001e034c0f6947104a50a0e1418c7e85370a341488ee91e02385415e4283867605643d487a70fae1f9c0f282830e06064414d5367aa5e36549b3929eaa5f07fc9b380aeaa5319ac373451382f22a3c5a18345110629ac050833b2a520c0c060903701be144c3c594250faa5512a94ca8f16860d140bc8883244229aaa7ecc1b29ef1494a0a54e38c2a) (q (ReplayFast.packedGroup 6 0x573c2978499092603ec2348b3f0a72153419f924702c157ee07189ea90d321a41d05379965e18741b586f1231a448482f9147051e01049bc9398abf311f48a355f78e16169438685f12bea2d2a93bd2770abd553eaa7885ea5c314ac970855aabeb0d1439d54858a5246caa26c347034a5212988d44d0c661c9c98855f384e64eaa9fec3330c3e4ff4abc55f18d4e57229eac74527a957be2e892b2abdb18949d44283865a0a0aaf5c0c90f6d57a619b815caa27203c1ba54878a4a544a692c0591a49342e0ed8d0aa38b00cc8e2539f86964e7a94ac359290d32c6384929488e700f4658427d84fa11caaefc32300f218541888230a6af00cc03e534d8dea4d5a3abc5190ead457619895de82271ab47838113269a457424c55e786a60d445d255e58676057a998c13b26614676088919cabc714f453855e1abc2262c2638988abc3133426989a4abbf1bac0af5381820e4e02addce8d039a41aa862c5a92b75419e744906703a24312aeec53d0a722b32aedc5b30775576629e89dca9db02fca7655d790be1532aeac019001e02ba3d7c7af0a992abe55784c71559574e02383b6954310d455055d183b607348524b318406184a58fcb31163a131c58f4b3189a6133459855cf964e134c59c55cd8a0e13e424b55cb86760572ae4c3490e81571e8648e8d20d643ac44f90e8ab8b0c5418582ac9fa33f441ba55b5831656d2ac5d58b2515570e18e8250a7a702c40d793d30d2d042e236810aab8311b40a455bf8a3640daadec0e9043e10eaaddc047264956de198815eab6b063411655b3ab164a42acec61500f14e062389380ab2b04eca3e558f87ce45c2ac4d1d107661d6c2d982b0ab0f3a340e8906aaaff169c2d582aca47f16a499251a5a34a55e2565cc3f014628ba562d23f0e552b0e56284cf09aa2b0a562cac5098e2b2a6a5c3471a9555c6ab884cf09aa31c2ab8cc7b098e31d2a20c34928821d02ab6c533086d559e13a832104ee55baaaac33128b1554e0c581eaaa9355244e7554b83160792aa4d14513a93e4e29e8f92aa8b06ac0275541876e00542c6410b84ea042a9c0c2752701239e2b788e6aa170d541b954779c3a1254154849281a3004400780d0a34f0d1c157507d85620abc1a381b6a073542c8885017a3ca4512807c5af07652a862d7947694c7298c5508a6d05ca29823d7c7af02d139ee15f8fd89ccf0d548d34e619cce3a7473081cf03b639ea74ece6703ba074c73d4e619cc207548074e679cce3a740e581d71cf53a7683e81cd1d39399e81c901703a2399aa9cc16d0299432e2d986b6a0db432c8369064a197432c74781d31d0d432e0ea81d1219503e613a810701f154de09a84bcaa5f0194a3e54a9a3ea52a419454e3a38e0dd251bca371486136451954dd8af615bc35b4ab18316063c55854ad80ca0532563cad509aa2b1a748c333295a5382558c5890aee3a423e8cd6b06661f42552c54d0f5e05aa550c2ef05c62a92531ca6315620b9c55054c9a9925372987d30f275d4af600d800f022933a634d8ce8a3cf45148f3957899e314c495e4bd9814e18845ec4ad1829e2b440bb426589fa538c1324165867e47948d58d4d19e2025c0b2429b8d120a6a9b3c67926cd548e9f08374a9fb04dc16c54fb88e21f3aa10c5b50d7117762ee94210b19528670a81bb0b6210da568c329059e2b42a4fcf2301ba3dca5bdcb7b1ead103e032840f0291035600880d4a937004400780d2a8e74774a398510a8e3072c03e5421816e009406853b784fe0ca29cfc62d0d461cea99cc3f908bd472605083552a792b4607987cf8ce609fa165c359059508fe298849283c304b456841b38d5a4eaa071c06d273e30145a281b315a6038c625832d06aa0ba41a640e383662b4c0368c05066e07840718d3b18ce34dc05187a90f1a0912071c06d180a038c5c841e1a73e08fa0d9c06d180a4e7c5a2817918960ba419681b303c234ec9db41e180da301462582e9065a32041ba8bf70252201c4058c7318ce47948d587cf239230948df80fb0cf23f1c62c85e500e607820d9c06d180a4e7c5a28b910326559c0bc826b03651f7e0e78ebc81c74e7c11f80e3032601b41a287df282e40fa3efd3390fbe1ceaa0bd5b31cdd4ffe137829aa7ab0d141b053bb847a41d29cfc1c901c50a661968298a72b0894133537b8dae11bc25d52638bae498a9b9c359184d0cd60f983350f251cbe19c872ea6cf03ec14c5211a47a1afa8e7c331239d34ee1a58d3a824b069c0925201aa6e516a8ffc34b0d321cf28f0d1a52b4d433e1a583289bf3185433c83b90a0e07c2612cc25239107c6297843f03e210f26f3c5b30d791f9e2d8863285370cdc14d866e8fc702ac11945dd8046007406842bd8bba197214bc3b1009d07c61d1845e82cb1854117412b8b5a10fa094c33f28410496056822a81c7038c0368125168a301419b8129189604ac1a581650fce07c4613869304de0af469b8c670c620a5c8f095a683e304a40368c0501c604945a281650fce04ac6258337137a27040f88ad30cb30d541a6d51506e107c612d81f91b2a0d8c1a58723029e0ca413c94bf034e54743138df882cb04ac625806d180a0d343d191a302ca309c34982dd05790596625825b03f236540f880bb15a60d540b2434d869601b460283370cde34dc63991ff18cd0af60368c05066e) (ReplayFast.packedGroup 6 0x1dc3c193c503920f5c2e78e371d0a3aec74b878510a60a3c2d080391322068415b82b905760afc3dc87bd0f7e396c32982cd0ee610ac4488f2f05f2116c65f800b04720cc42b0400b884e3b441048419081a08dc65e8cc11c7a002c727804b264a414425b81750ac5002e01c8481020a157c005906f0f1e02a24c9d5390ac526468e692a2914b3b5c1f0916290d30f8487048579d8e0f848ac48539cde0f848254817aabe07440e58e6e8f3b0a341478fbc8f33458c8518e7b1ff91e0e04385cf28c11a3e1ec83e11d5d11ce202843c888b243c48882dd1219088e0e5907481073db4224917680ef1c3411180770b9e1e6203bc07707ae088c385870d2252021c0e48445009601340238fab207e3a9423983e10f82443416d8d47010646647fa444583920f5c2e78ea507c2446488693c719164ee4784808322423d5c017805300ea1de4916819f10a501de3868ea504461c342e787831e1201dc3ce819a80ef1c343478ff500ee443425284450eed1e0e3868817044501de386822300ee205c041cb7b2772446203bc70d04461a3c7fa83ef25e64ef42068055010e173c88c93c719164ee478491211eae00bc04180770ef21e0c054820910a740fc3c290d48ee346cc959468f84461c34347910d07de351a347c70d210e088c38685cf0d1e1de43bb922d0ca649643b88f09102f4f1488c47718e1a4354111870d0b9e1dc43cec1c90f33460488c47718512127c9518f2f056e08dc85b8f570892446489283f313ee1e14890819f207d1a3e02c9119278a3c240179181039201ea2b4c1e30735138610f8e1c84471c3486a870d044644621cdc21f2931088e38691030e1644a4752839d103a1dfc01a8223010e173c1cd85fb03923054843439b8e1a440c38591291d4a0e7440c883f0446551c04386f107e217d488684e11d4a01641ce881d0efe206441f88130ca612947fa90870b9615a481f868f1d4a00d41cd80770a961dc4a4c81b716f600449974771843e2dec0b68fdd04ba0602347c40d09ca188e2a5845c8ad3073442981c5040a1e62222d259210e0a262e5927884471c345259102842f44f41ec9158832b1a542b2938c810f065404385a90b4a16ac2f7858f0e161c34378821704460a2476b8e6f1d4a010423e828f24ee4e62144c70d0e16163c2f785ab0b52021c0ca85a5042e3abc111c3e107ce41148a591030de200cc14781a10f721efc32988910d2215948988d47212a4e347fc4217842e3b441f39146842f1bc410b83e107ce440c898914b208a351c0198ff92b4a3f6210bc61f0c3a39bc76b8eaf08fa11140208868832b021c2d485ab0e1a42e20b0c28f2271047e1478e92823701f488a80b385263e8a043c1610be216942d585ef0e1a021c0598c37161a35bc678939f17562f846188b6d185e040c0c980a70c423e143ce8eec8167021c2f885a90b4a17bc385870d01662c94678939f17562c74570811b163502ce386870b0bde16ac2d285a9010e02cc174903f0de21c34385858f0bde16ac2d285a9010e02cc08f82e9032a16a4385870d0de244a442b9102823f0ba42a591292206448481f95470082064c1cf881710321dc4448868f0ad2188c206846126f102ce0598bf119e24e7c5d58bed16ba2fac08dc621114902ce6b78c5c810f05842f885a90b4a16ac2f7858f0e16173c38695031872021c0598afb28ba0b8c5ea40b3810e1c342f785ab0b4a16a42f881611872046c58182dd2206448481f861d0c3e02ca08dc70d0bde16ac0b08c3905d2430a043c70d0b9e1c2c2f785ab0b4a16a42f881612a0630e42bb8575010e0d945f98b2705d2435489491211b8e40fcaa3861d0c3e0a4c62a8c5116ee3eaca0b852f087e124c0218217044609a427f80f1297e2b42043c70d0b9e1c2c2f785ab0b4a16a40b0950317e617bc15b870d0e1616ac2d285a90be2058461c83330e3e2c9c62b899313222adc17483550a820dd48819129224240fc40288070c3a065414491a31e6e1e4c0b4816b1026021c08f811aaa07540c61c545da206448481f861d0c3e0104a2e5503856203ec5cf95cf06a20ccca8155fba9b64652afbd1e52beb217c1bb4c57982e1b7c62b55cfab9e1b7c60b55cf8ae61bbc139950716ee315430f88a4ab4b0afc84a5547aa8e44a2528d1e5296d292e1f38ea4874314a4249416182c21c342f7817f2b9d0586afb870d0e1617bc2d585a502c20e84ad295f5149605fc5284a4b89a613345228a4b173e1b7c50b82df144157de0bf95f6abf3072c73c55f78e1a17bc2d585a507421c2c0b095a501c6573cafa84d3099a31dc63e8b9f0dbe302416f8c2cab9f117c88c55a5abea3172a0bc50709f2124a914c54527bd463627f855a914b57e48c643a18e1a16ac2d2816120be1c342d5870b0b1e0584452861f081a573c1d090c3a07e569475243a1a82e01040e595f721861f0423e9229074157de0d181cb051e430aae7c1610b5216ac38690452206072c84a54298a5e124a85cd42907ce41140eb9102914b16a42d585ef0b1e1c2c38688a5217150a67378ea503963a12452c61f0c3a05fc230807d227a45ec9bc804108fa22941d0537980fa45ec1479118a1731c342d585a502c2417e890905f039642e242bc47d10ad05860bf816095470d0c55141618e1a1c2c2f785ab0b4a16a42f895f726f257ec28c9429012e)))) (q (q (ReplayFast.packedGroup 6 0x77e393872303bd223602b927d0ca621c43e582db0df616f43fb828107d61e6c03d819b25be163c01681bb0442087c66c48858e4e1dd2429c1e3039232bc64b8c8f0df6214c4378cb50baa329c1ef888490df1c9c39186571966077e11081de90a70724962865310e21c9c392818b0f1e328ca368ca7072616342d88cb30cae192c65a4479898a078c190831b05a60724392847910a632bc64b8c8f1976170498585d70ca61e3c373887119461bc48eb485387261c9c28683270a0613ec0c588531ada345c6bd80550bae498c3c785b51ac235dc452877c90a7015c42985b90bae383c696930b0f96194c16d887107d622323bec3e90ef9214e02b83930e4e1c940c5878f0b1a163c2da885312ce25c443786ee92e334b4715870113d121be2e080570e4a140c28484bf0dce1bc44f485e71a3e34a4437887292cf214c6e88e211c1922963bc886f8d9a0e72429c3eb07ce374223cc4c503c60c8418d82d3039211e43c788691ca21c944528853195e325c65d8ca3057e1b9c2ca86f1038d214e452886f10a522963928d231a5a348468f87730dde1b9c24f86f107864b6ca36486f857e2294437930b1bc9229639287c90f964ab416d92c900f6127c01a86ef1bb5214e3928d6d1aca35ec6b086e70b2a00d4378905488f3394426281e3039216e44298d6d192e345c6b283e308f20f8c0cd807b199200c410f8cff288e35dc9768207840e21c2429c5b91ca213140f181c910a6174c7078cbb1a5a37bc1f1930b0f96194c16d8871111b066c03d92ed19be00c4715821f288e3442429c5b91ca213140f1832106360b4c0e485d910a60afc6908d27114a1ba444688711247194c3238f2e914b140c28484bc90a7140c28484bd039216e49a2865310e2078c37488530b7207246f288a525da37cc3848dec914b0fac65348538dd207242dc93450ca621c40f18853111b323c69183e325da34c43848d2890a7129461144c586420c6c16985030a12062c0f685ab10a622342f585d1098a229465d8dc31af634b44588dee914b0c6c19082d31b06362c4528d17058612a461148a59a360b0425486fd184122360c5832106360b4c0f685ab10a61c9c392878f111a163244acd5f1a3a36bc4428dc2911b0e4c190831b05a6072444a8c9f1abe34746d7888d1b55225628185090726131444a8d171aca35ec25182c312cd22561c98869112a34b49538d20912b0afc4b8488d806a51ea434c86919460f846e5486987b20f9c65348538e4e1c9428185cf292e1bba3f8c6f90e0a370a3f7c5d709721bba3decdaf00c6357a3cccd6900c6378a3c7c7270e4a062c1c885b70b191e0e2ac87488ee716fc2e08d648ee337946e883dd195d1da6074845526bd1a3e2d994848ccb18743ab456b8946171c3694565853a43c22b1c5c10bcd06d62d581e3044206d22b0c70b2539157e148876484870d4c1b982fd0485157605f82cc896f0d5429e8fd6884b0324a5a42f5867a187c3ab42cd8a7a146455242bb8a7a1d5a11cc3431891068e1a4852d2825041617295a681a300f42d081a280171c3400580d1212a0f9c74240eb8f764e62068c6f10e1a1c2c03b8783001607241eb85cf01a2452c86c87850d1e3abc82291310066351c7ec82bf1ff1034638683d707ce0f640688d471d750346386878307ce03ac06881e31d2d03ae386870b07ce3b5a068c6f10e1a01dc3c1847d07ce0724068828f032a396a068c70d1cdd002e386800b215e002c386885700161c34701870d0e16002c068917b01d60f5c6a390010f06072403b80870b9e1bc403e818b01d2474423b819505223ed495983910dae12cc082858c832b0afc17a87ef032a194c44640eb80ee1c3400583d71a8e400415f87830392021c378828f0b4203ac992847705ea06563f887ef111e194c0ca4175863e0c641694105880a4142075c02d1fb10346005870d1c09002e1c883d7010e173c38693c500164ee407580d106360c4c39283250e4e33f4325858d2a8238a40c584270466355c6bf82591c46082411e892281a303ac00583d71a8e1e0c0e480770e16173c38686f101a238b46978d7d197a0afc0178fd91b4a1e146aa40d187ae002c068800b07ae173c65640eba78a1c3477a93c50e1a01dc1eb800b1a8e3b9c670870b1e4e338c3c181c90de20afc068802d009a3f6477740d18072021c38585cf264a0edc212841920a21dc201cc4b327ad002e386870b00ee1e0c9e281c9114a002c0ba802f007212dc3e3403980161c349e281750de21c2c04380770f06072401c805701a203ac15b92a3268a070c2e282370ca24582068c02f0072015c45283d7264a03a4025885304720a3c2d093990f7e1f0444882db00ea03740688237038a159490f40d187c21e647b0816d01a103ae005870d278a05d4378870b00ee1e0c0e48039020a109445285cf08ee0b3407d802f00ae06141eb88690f0a214c14785a127323f643dc87bf05720aec15f842b11220be42af86950e3e0ccc2b5866506e620140758755010a1b52166c477005e1c3438588a50f06072403b86f1236608e414885610aba159434a88950ed20b322b0c02f00ae07249c681c5046e0f847fe856100ea037485b8f608ac300bc0e48779096f48b4166d39910a6078c434423987c23eba0bac3e11e2504161eb845a80730f84851400b8e1a1c2c45286f1010e) (q (ReplayFast.packedGroup 6 0x1b3444b82b9093e1b4c33183e50f4232dc1cf8c8d0b6a27da15cc069112a1fb20e2c081194e17040e48725061221c4329927d268a32ec15b87ee81030724184859507b6018c3cd8cbb071217040c281170e3a21cc43888770d9a194c92c81c5268a0f0c11b82b70572127c29f92dd196a1124221864919124c6c032926107a2119c643808100761d8c1cf925b0a3a13cc42787950ebe1c820e3c07f0bb607b41038005039224bc0e383cf006a165482a43cf87c616fc6b083cf1bb613141f180590b7e21c43299259038a4d141e18237056e127c96e8dd7089242dc67743cfa60a49b42de41c7925e01fc2ed81ed040e00140e4818b079e358402b81c7260a194c43883eb0b7b1704262d2df03be37520e3cdcb0e4a376c42984b90bae351c2c786ef07ae0adc0e343cf925e081c00281c90b2a0fa41e785bd098a1b3443985e70ac61dcc1ea8d7a898b0724103892f079e0fa42ca888d05b621dc2b184c4911b0724103892f079e223426245bd87d216542de85e710e621c43668653260a13161ce8d76879f0fa42ca803503921c9c39287230b6a13142de85e710e621c443b86cd0ca60b6c96a925b260a11dc20686bf0356069431d8d71079e01ec6648053252233aa262c5b507d21654393850d0e4a0c9c28184fb031613141c9858d24c616e42f3887705b6239a4fbc47705521afa262c3e90b2a00d46b2856310ee0b6c262492f8e0a081a473cd7b111b015c3be48538e4e1434193850309f6376c6e5839324c5164e99592d480ff081c38282070bb607b4429888d11ce072403f892f0b22164c0ef8e1a925f00bc82a48e7925e1244568407f8bb607b403f878f0e4616442c98cdd1c36087c21a88e680ff072410385db03da214c446892f13ee0f8c02c83bd0f1e16e4002879b0ac621c443b865305b6071403f823701862b842e98a4b0442087c66c865719b5292e0e4856310ea10ac70a828114952b862ec8cdf19f201949ae49f78f1e27dc0178cc9043e3854a238d77114e21c492c92871af6174c6ba844919d635a421495b293ef27dc82a82210b26511c6bb492f839224bc67f87050062077c4fb492f8e0a0f8c3c785b9039224bc57080311a0d24be1f1878f0b7201345818031125e087c21492a72522344467285d30892343a581c3e315c3415485585910c8e08dc32881df1c2d2b461f18059077a1e3c2dc85b7009a176c0e487250e460eec07486b70d7e0fec3788281034a0aa42148427125e27dc03d90ab0ef608dc2158a4b8f8a099a4fbcd7112cf164482a492f805e00c4662488d90a6176c0f68207192e1e3c0e483df254e32ec2e9888c8f0f01343c348538f1e176c0f68853194e22562ea888d90de32d2429c1c9040e176c0f6878f03be214c6b28de900ae164432b8deb0ba622346f748538f1e16dc1c887270a1a0c9c28184fb0316498c2ea88531c4e195c04e48538f1e17544298e171aea164402b888d87d61e6a429c5b70732195c4b38dfb260a4f1c3e58cd905b600bc262c3eb2469081e1038dab0f1e13146d785d10baa07b44298db4898b22342628db4911b081c6d5878f193e357c02b81c90bb60f8c0f6848f8b72077c6dc86571b7a174c6e186f925be21c4329848f0389081e1038daf098a36d464f81c91a4913160f18d82840f1c9c392818b0726081c6da85ab1819081e6af818b000a327c02b82071b860e4c2ed81ed098a1754429cdbd0cae077c6dc44c58b2a172464f838900ae06140e487270e4a062c2c685b10b6a06b46dc8dbf111a198c43988712636194c30281c51b7a08dc326420787260724393850d0e4a0c9c28184fb1a8e12e42eb926307ae1bbc372858f0be20adc37881c71b6900160e4831b06420b4c26281e3000a327c6af8db51a3a015c2e088531b8622541038dab125e165439285e70de2077c8fe84791b7124be43b82db0ef9081e64f81e31b6a22542e087270a1a0c9c28184fb03160e442db92631b5e081c281818b072213ec393850d064e16dc9318daf193e078c6da88950b8207243928723114e36fc49781a5044250846dc86f125bd24be281818b072213ec393850d064e16dc9318daf288e3414018947a912b0fa41f18dab1b5e175c3c74853800a327c6af80571a3a13140f18db503924b143e5865305b621c442983eb199636fca2393411a09223639287230b2a0fa42f38ccb0de250846df4853898a078c0028db50392327c1108db907d61b0c44a888508f3195c6de43cf805e164449742f18822496a002c4c503c607243938725031611e43618853111a35b469180570582172498287c90f964ab416d89f71ba200d403d83d70ee20e4c1788281079e292c0d480050b19292e12b81bb1c1a15bc44f849f25650f3e00780491a120f3c1e642f1a60a1f2421582c10e461fdc17886f106d61d2c70949f78392078c6b693050f960b6c3e492ad05821b0c3c780051c2a0a044b8c6fd0fed00160f18d6d00ae072410f825b19aa00bc0cd807507ae037467a93ed01ae019c0b18a97093e0012446c4c508f222340ef924903be1bec42981c900ae4c143e582db0cae1fdc14089710efa37524b8c1df0392385410f8cd907d6066a4b3cd691ac235944648d70911b11e4262885303922232452c0570f35223637d85bd03be22346b88d171aea16444b385e710e2496403088a492cf0f8c452c8851ac9) (ReplayFast.packedGroup 6 0x427d85090eba4eb424987828f2b000470d84a119b91e0e3ae808108861d7c6fd8001275a37fc391847d0ee32cdc30e8b2885e300ec178475f8e4e1c8c3f3475d9a0e02063ae8081077a071c00083f9164d1d76040871d195e1c866da81d11ad918662da86188e3b1bec64f81d51abd1bee0ee864983a6325a31dc4a30eba08ea004c4a300125152302c059268116f65928b1d0d1a2bea2b6c2d503a24952262c4c51965157e6dc81dd1965147670481df1b25044e1c1874e8103157c2d580810ada044c30c850909f6124c28183bd0d8612ec6c3851d1b3d044e28183bd0a121b0c25d85ab00021c9c39284fb031617a42c680b7004a005c3cb81131b0e128c4d2847f08fa340c9d68d9e8adb02042af85ab00021c9c39284fb031615b42f4858d016e009400b87970226361c6d1870b1b3e2ceca37456d8b560204000881b1b4502062d5800103be15b42fc85cf0c32020428484fb0926140c1de84bb1c36375428e809c8103142427d85ab0c32124c04081df0002497c2fc85cf0b7a16e41cd838b0c0a18ec6ec8d611bb616640c292870cc64fc231dc6490c751bde0e893048c931c8c23e8c610c3a31da31dc7230f0638ba30cc0010e4a1c8c9d6955d0d6d16f60e380011bae385c71380350b364a1c41086cd25a600fc71293ad1a1d15b61cd81df0abe16ac00087270e4a13ec0c585e90b1a02dc01280170f2e044c00087231346272c4d8861d1baa11fc23e8d0d275a386a2afc55f0736116a2afc001038e2cec5934081810213160ef8c9a810332cc2d583bd0002140c27d85091946166c2628cb7010217e42e78493097632ec28ec47d0dea128c63740818a3a020465d451d996e328c2d583bd038e1c9c392850309f614240c586c3092612ec23e84a318a626942f4858c898b328c2d581c700021c9439193ad191a557435b86f10e1632ec251918a87b71c9c39186328737000428684fb03be0e6c21f41c7838e0f5c1ed80e910d1110e000850d09f610e4250843687b7110c1ed8001009204443cb446788ce378a221c3db07ae000422185fe88cf0f846554443838e00041f1922b10d10f8e27d85091b650f6e1ed81c7195e0f846f243db838e0fac1ef8ca6840f373c1ec8de2838f071c10343d18002143427d886b09c210f20e3c3eb038a071c6e885030726062c27d87270a1a0c9c2db92631c1e35b4000922b050225c46da42b985822c1a103c1c719460f5c655878f0baa32d40008e1d0b6e07146578325062623249e0886f0461071e1f281c507ce32ba0e2c18b0b5601fa0e1c6630abd06ee392958281db1bfc8eb40058f5a056a000c005040e00040e281c703da35b415c86f101da383c1e8804d07b6070c0dd8d0887b7072470793050f960b6c28684fb0442098410f8cd5005e0f6c07491d1087a1c5c38c855905ed0f6e1eb923487a303b46e880350392383c98287cb05b6015c1f3807a8387511c38b41bb913a1fdc706828104ad03b60dd8dd10f1e174c70585030386062c27d87270a1a0c9c1c892631bca1b6c95a8389089233d403280ed12350e262248cf51a1200c44dd8237132506ee0e18399006a0f440dd92350ef21b341ed8e090b360e2482e94471a110f6e3938723044218eca23840d149e34220ddc39907a206ec0ef8e0887a30f5c6a38770837738342cf81c306260c841c494bd0c2a38341cc850d09f614240dd8049008a342424d8cd5087e0a44241841117e90e2601a80570392087c66a84112656496a0e1c05703921c942b785b71ba200d40e18de50ee2172c1c49345056e1bbc24f91fa8387374402b81c90e4e1c946a384b907ae1bbc15b8389268a070c2e282370c9a382a1c4c035256d0ae60e381c50002081c00281c90e4e1c940c583d10f1e37441c482b9072616342c785b10b6a06a47048e0d07b612e437243db9ada061418d872306420b5470785c905824c1437b86630f9a30a45b386190ad90ae60e3800107a21e3c6b681c91bca1dc415c82898e4a1b94373849f056e0a221e8c1c50002071c6b6805703da00140e485b90afa0ae42eb85d31bca382c1e786e9056e4d143e582db07a233541f0819a87a3382c6f283d1089233d21e8c04503160194044802b027a499a1e7c49f23f61124016802f19ea335410f929e857300040e38d6d03da071410381c906360c8416a8e0f05824c143e4842b03921c9439181df1c120ae437b8e131c1a1d2c990942085731c8c614861f16ce384c130874a838f0714103831b0642078c0e385eb0b9e17b416a82b906260c6c1e7838518b6305c1728c38879f1c8c184c74902fe1d2a15cc18b0b5601fc1f08d8a838f062c2d5807f03c6071410380050e4e1c943c7858d038e372c01a886903921c9418482b90e1a37ca184cd651bde4c143e582db2469071e0e383dd0612368c1e785f513290f3e37e89c68613071c1ee84fb0a120c24386870b0bea124c4c4847d1c5d0c2639282b98dca04ec3734289a5520a220e3c1c90e4a35842e581c71bb60ae437286e7093e0adc43492a325c651aa15cc70d1bbd071e6b081c9260a1f2c4129286838b000465781e3193502063868cc080ff1c9c39283931819000610380050392176c0f6807f038e325c65185950102329c0e2800100ba32241ea8cbb0df60b0415c856307ae21bc7678cb4857332ec2ca85c103921c94391887310e2))) (q (ReplayFast.packedGroup 6 0x235c03689588b77154c2ab91dc8adb269426789aa891f47948d5940d296d115e2a4953687b7123c4c6852707260f6c2a684570a6e14f429c898911e6262c09a93de87b70f6c42f455f8936124a2a7d2032901120e8f291ab296e120c8df43a187220e5c29483a10937503c24a448f87220e5c24789850a5610e42ac849b1312124ca0788428a3b03eca74449b8a5610e4215840c891f04a446743a187220e5c1d0448d87220e5c8f291ab296e46fc07d86790935115e23b851907b6578442f854d0a6e14f4a27813511e510e61ca8391288a10e430a8443812e4bf2215c47d08fe53a2206c3911bba377c2a891dc87b746ac8f28391237e52dc33c80fb090212644c443d187260e441f0912c879f15bc2bc863680eb037403a438980aa00cca3342f98d6657ca178c33d0c3e1464396423984ba08e20e3c59b05e1071624a93f3092d066e21385ad0766123424387312622153c22b40ed80820e7a01dc5d71115000601d80ed000211dc1e8400181da36c401d878f038e00046fb81c50b9e066a000c0ed1b6200ec3c781c7000237f42ea85d30337378c3cc823b1c0100060768d8f01da000401d886b0cae37ea076c001007648ac2db87250e46066c9d682f907121bc435b83cf081a03b423c43cf8e4600ec2db819b0e4a0e2437886b70f1e0fcc1d183cf0ebe14721e7c03b07e60e2437882f9081a10aa1c4c03b079e0fb41c4844305f2000401d922b03364eb43c787250626140c39183210a120f6ca6484c50df6123c59f84c71689131636d84ba891f2ccc59b851b1bc257d21edc6ad0df62d221e7c38908860be40cd8001007648ac0e380e90d5a2c8c20695508713110c000803b24560a043c785b70722071c393850d064e140c27d818b07120f3c0e29263195e35b43fb8e0e879f329c6f283f307b50e262218001007648ac0cd93ad05021e3c1e780e907e635b46848caf006222c40e887f71322348c8fd8e0f056e127c2e983891c150f3e2218001007648ac0cd93ad0f1e16e414081c708ee1ab49b5848f07e634246578d230c76383c2e98e0b1ada07444c88d93079e0adc1c4448f88860be400081c716461034ab44443800200ec3c781c7193e110c6da81c50b9e0fcc1ed8dc30f7a03a423b94548887000401d922b0336071c64f84431b5e0fb46af80e903aa1ab45914443993e016401d878f038e357c0ea848f1b050be6000803b2456066c9d6878f038e1da423b86ad098a47441f983ed0ebe157c17c8db91b6a327c6d7805928aa110c6e142f988ee152c140856d0b7632346538cb30c760be465d45bb8e4607745a38b2b0c3a1564711456d9a1232bc01884e5109a1dfc91a8d6c8abf00040e3803b2456066c9d687690d5a13148e8875f07e61e3c28e8559085514766dc8db508861fc2262c4550ab203b462d84799b8e10ae3828e12881b1c8c3a4419b80761e3c2dc800124560a0470e81c7064a0c4c20680e926be0fcc21484270462066c7068db5195e3354381802f1ada074491a90ab0ef608dc21587c504d1066e000803b081a03a41f683f30ed21e3c0cd8c9f098a192465b8c9f0e02140c284851d05f3174c32b8cb48337071c01d878f081a1da407483f326be109c000847903ba1c142dc922b05021c8c5a4871b0e9e0dac17c87f508560b6c43a819b25da4b7c3ca451d8e2e12ec59a8b3d098e2d0223cc7231b72110c38b87491b8d110e2e98478881b000401d922b06260c849d543e38a06142425d8c971976329c16084a318250f469af83d11b1d0dbe19f836e8737362c2518da283bf198c97a92850d2903b61f185fe810312f4374403b810203b401d8caf038a329a01dc0ed0102077c6f2808100020c6c1908daf081a00ec2e785e91bde359416a86fd03a20ae201dc0811b5e16ac01d87270e4a062c2c684431b1616ac0408dcb00020e6c9b689150822333a221c08103a23592206c1c700020f6c3c28d8a87b736bc18d83210b9e37bc2b68d6483bf03b40e2872103be03b40e28dd1007600d42cd81c5038e00046da8d6d00ae48d471087791c1a1b342da93ad05e200fc9b68ee283bf07146c980ed8102077c0768dcb110a375a076c1df01da0f6c0408ca687b71c9c3ba8cb481db077c04080ed1bd600d401d85910102071c3938d650ee6015c6d7879b1bde174c9d2864c81db077c01d88851b7a07740e38dbd006a062c3928727072616441ed858d0b6a389407685c11ae90f6e2eb8d75114a389a0efc6570077020401d8de903be362a01dc1c50a3a1c9c3ba803b03be375470b85bb196600d41ed8dd5038e00040768e1b275a186468686f10f4103b6969921d01d90f6e0ef855e807700ec6ad81d5098900ee6c3803b0b2a0e4c0e387270a1a0c9c28184fb0316366c6cb85bb0b62179c93186f91b4500ee0e3800110e61b346cb84a1199a00ec642840d0ebd0206040875d07b637dc6d881dd19550f6e04084430b560f6c2d5877101020ef40e380010e4e1c940c58dfb0f9a16342e78e010f321f9c6699499043e363a3f3c59b05e2204c92c92f48f9b02046fd87710b56110c00087e726da334c20889a28ee302046e7475d8102373c3e6875d01f60204221800109f61c8c28487ef0b6a126c6ff84830ee11fbe3e68081088600043f3936d19a6104459747e78102363a3e6c08108861c9c39187e71bf51e0e1c1874a8ebb) (q (ReplayFast.packedGroup 6 0x3c647828f1b113a3bca00fc2ef06e9005e00f8029120a0d5400b89c1072a1ef2014c7730f46053c014823f07261c8c29891dd0a9226d21c9c393136508fe26787a30052272c11f89c68f7b007c3d7c3310a363f5a3d1c17b072627044da84c71361007e00f89828f431d4443647958e8a34ea00fc17902fe27041ca851b003d023e7a793bb21ed00961af825d2419007e2a6885d23461e54047801f004a034c7e7894920ee24123cdc7451add1e661c181ee8f2b05fc4e0817911c6146c49e89050a7a50ca3c9c345058d1e3e28d854c8107020c8ac4765864a1d923c2d5bb00f91dce00b89c08ee30304adf4765800208b23afc34928211d76a1891448ea70cec5ec472d80020c94189825d04591c8628d83768e03097424146fb86aa2d92348c2dd065a47849d744b78a3612da33dd55b0e3512de19884b68ccf405c42f464f86a60dca326c34b249d192617283748c33030cadf44578f624794a1c439786ca49ea1c9c393072e115a2f3d1c728b116ee1a094088b170d2415745878ea2038a165c26f05c21b24165458386ba0b4a2bac1a5056115b605d81668a9f4f6c3d287a2872b14f448243918d5a4df2103c0c91ee902f619891a8802f238c05e82070a9e11542ac801f002e0e4490b956287231c8c1ca40178e46005c9448394840f081c4ca839307220fda2afc25d247502f610380bd139515762a284ba8a9f081c4ca449b8d7e1c6a247c5450979120e1af9264887315142ad42f3a2d60bca215c5c527190f0601993990b420a3c3df88910d21081e1eb8207078110561f083eb07ce44ba208c3d907be3aaa11fc6a507220e5c11f4207840e117a206c3e51d650e561ca83970821085e29e83590f5d0266320919e805300a404c8207881a0e4c1c88207042e24242ac83d91be1081e20683930722081c2ac83d91be5085e1c9839507220e5c2dd8217082315542a8851087a346ec9cc43c187820e4c1c8841081330264014839307220f44208cea907b70f6475843d1813200a41e0c3e707a10e862a794b6870f09cc1a3940a857b061c0c48792838f0d6c2ae40999b7600a604c8029017a269c5fb85e6817b105421583db087200a44cb812911a500a61d080bd013214bc01440bd87220e5c2af40998a4e0ddc20889a3082a0e1c1ca839110ba217c43088670fb21e948f291ab09061e348fc94b71a9a46fca4080fb012e071c33c859f0c2a204c40e95b1087e22f427d84fd11a64d3c30b80990a7624c415e80bd0d02199c4aa944d12320f040618647048203840ea865c878324c419f871f128607dc11c8e65100225e41a88964817b167c3b291b70ece190c05e83c108a50af645e83870cf646dc32182bc88231054246885f23ca46ac6a68411290112362938376805300a400f8017004a18644cd4415881a0cfc2938029003e005c1c88025091a126c247885f06ee266c46b84011a6e028c20a449b891a160c206856d134d12362c1840d07b6149c1cb848d237e22dc3d5882f296e03ecacf8377134d12361ed8583091a0e4433c86490936162c48c91031d5e074484a449b881a160c33c8649134e0cfc1ed848d093614ec3ab86150a4e0ddc42f91e51a9a025c433880f11a64d3c49885750b0e2552324c52f1e0d15d61408575002e162c0dc82810052005c1c886490c9e0a3c6a08f811a7e1932327c029002e0e447cf8dab1b521936a6681148c930a4414990328b170e4c1c885f507f1161e8f294b701f651341a394c71bc224641c1827312f236644b24583881a149c5fb85e70a76153442f857da3ca46aca5b8481237d126e29384f50a6e126c2a6885f23ca46aca5b91bf09020e541c885370a4e13d424d854d10be46aca40861523ca353404b843f091e15b62be8996893710341c883970bce2fdc4d3849b1e0d123620685270c92160c2068649091a025c2c3856d07220cfc293853b0a9a217c8d59481274e185421d848f132d15b62938391133e15b421d4587881a15f4324448d891a103432485270b0757dc6a6448d881a192419f85270722123446c853b0a9a217c8f291ab296e46fc9d380fb0cf21264469457d867e149c33285230c3a13b49a1448d812e1034324857d01460284246457d8a4e15b630a9481116e20bc1bb448d891a103432485270e52162c2c1857d0aea161c1c8856d0c9a14bc35b87530df624dc1bb885f0472523c4a2864f0186191c7ad46fb8a4e0ddc19f852710be21848f291ab23f252dc9d3885901f624c44aa8239289a250c48c864723d9193620686490ada13d42938729072214d44cf864d091e217a326c393072e1534267853d133254dc47a456d872a0e4421f899f0ada03ec9cb94b7132e1eb445c91bf0cf23c1a2b6c391072e135424a8996891b1034324833f0a4e0e541c88ddd1bbe15b48ee85370a9a217c8f291ab091a3534a4080970c2a10fc32693a711a634dc4cb456d881a192429387290aea161c1c8856d0c9a14bc35b89ab229612041bb9247296d193646c801707220094058899f01463c322b6c391081a192429387290ada123cafa456d8722135427a85750b0e009435b85350ada234c8a5842d289e1c0c9978b7a881b19342ac8555081919361c8913d1b9e37342dd4649936e149c39485750b0e0e4446b85e700da2fdc42c86b9134e22dc24c87ab29bd10e622a852b0871186609488d68bcf) (ReplayFast.packedGroup 6 0x1d942d680fb0cf20e1405b87270e4a1c8c356849104a21d242ac891929d2272248cc2b9112a17341fa481382fe0d04190800105560c941af8813047a093a409c32106820004156867905561c9c391835f070a52c4acd8813123200040f3491981f61c8c79894e915d5095612a95990f7d24560f38969120d242600c800f016124161c891d1173d23d6088948491e71c7c28f87f88a9f153c69b453f8a7e0efc22948e7840257b2471c5a7095504fe238813f097d236629e94ec91af0284108943891a70ccca57436da3ca46ac1b648cf81f62942464c52d0a8a156c67886a5290a4f449ef804b191522f68f291ab296e476439542278066073402b94932689086e10d8227065122ce2e786730571229616182bf20e51df67f482c11f99165607188d48ac7165402b81d50efa4a642b1489fa92a50b20cdc34b23fe4e7c9278627057103b62d1819b24de03b244ec067152d225630385d50571224691e8f3b0d7d01d6029802f00e92236199950a801b52dc0068d4c90e30c84391831300020aac35f44a98a8a413a030c0610952048a434c5b30e81214e304808d0815005e00b9440909f005c9f3481d802e52a23fac01719d104f600b813c8fe3005c60147ef802e411a3f3c0172af91efe00b94be8f07005ca53471d802e4d4a357c017298519fe00b92f88b7b005c64a458d802e19fa286c0172569119e00b88b287c7005c940439b802e1aba15cc0170b1900ae00b802a85131dac2bc840a847b010c94f41bb84be1d3a0cdc033262d02de05b85db05720004192832706260c8438e81eb03761efc144839b047a0fac6498cb707ca328c2d993c303364f041558c8d1966321c119828d04122b6a1cdc3eb193d0a261f58c96847b000419083130cf20ab42ed81eb0e3a0c6c1f58c93051e0f7c1448ca71a8e0b4c64782bf15ed06ee05b85db000207ac38e8b268103140c28481bb010102de3f782b900020c4c19080b7193e324c11e85ff072a1c3c1568cb7051e0a2665d80011926327c18d8321192e0b540e58b78847b327c000872506260c6c3918321047a32dc41093770556173c2e893c305aa21a41f1423d802e325c0008c93193e1c9c392831306360c8433c8703051e0ab411e8cbb0e1a173c3f88bef12b616342d48868847b005c36182c105aa252c3fa8bda816f1fbc1cd82b90b7a072400080b7047a119c1448d50847b000469a8d3d064a0c6c19083e707c201f46a08d45277222142d487f100fe339c12c8d4f05aa354c11e82c1127d0a260008d3500ae34f4286850309f614247108d410b521e0c6a192a70512354a3c1c0011a6a34f418d83210fe201fc16a8d530582258a05bc7ef07360ae42de81c9006602dc23387830fe2214c3f38dc3109e35ea3f3c0330f061fc442985d100020c8418982ad0fce1bf440e828f0fed214e6df8d771c5648d493986f68fe30c6c1908d4705a61fc240ecd77051e45c44a78d610b5201fa3f3c0331b7e357c02b9329002e168439387250e461b3491692d3249a36ac10285a9103a16346dc861f131d1e0e3f38db100661e0c6f68d65109f4e643dd92348f0700cc02c91c50ef21ddc916925927324bd46bb8e2b05131c3414444678fde0e6c15c87230e1e1e0a05bc39b05721c8c23387ef07360ae439187830ba24ddc2de87270e4a140c27d85090e1a17c403f80b7002a470424f84bf109e4c940a58496909f214c1f38dd91bb6227c6b045bd80021c8c2de811300f916f62de88cd109e2c9c0eb81cd1abd213e39184678226119a2dec5bd0e46075c0898db08b7b17fc387800106420c4c15687230b7a044c6ff958f1b9d0e6e3f787230e4a0ae4427882109f61424438839b0b52124c6cf88251936361c23e83e717d916f628484fb09261c8c6df88530b790e6e3928727111a0e6c2bf85fa87371c94393888d0e1a1c8c42788210a06142403f84bb104a0e6c59d8afc911b005caa587f490e31c8c18482b890df05fc3a448539b560f9c64f484f80020c4c19082ad0e1e07942ff48258002360c69c828f1b3d20863879006903b169431a4813800234e466682091b2d200662e8bf317ee31523fac5eb26791fc638687c48fdf364c15c8723022637da3f3c7230227156408947cd80b20f8498947bf87d632aa389c041269911e63238bb2857300046ab8dc71982075c3e684790fce384c2cb82b90e2637cc6a38d3107d601544f48d7e8e2700046858d5685731f9c71882b90e26384c6e380011aae33040eb8d7f03d61bdc3df87c707d248b46ef91ef2786345215cc7e70f9a11e46e380011aae33040eb8d7f03d60ae23f3c7cd08f2371c0008d5719821f9c71887ef1c5e0a3c3fb8d7e8fdf1f9c7188cc11b8e00046ab81d70066169c3f7807f1be6517c6bf47ef8fce38c46608dc70f9a11e40008d571afe0b043fb8963051a0f9c68a93c31bbd1f9e00b87cd1b8e00046ab87270e4a0c4c19085cf0f8a021c385800b0b1a38bc156828f129d11e66e386f108f21f1437e8e308f9b0adc6e380011aae33040eb831b064235fc16a82d31a8e37cc95187cb05b647123e2c7252ae50a262e782888f7f0c6c19086c305aa49523ded4db02bd1dbe00b8231045a02243b747a3802e0d8c0fc82731cca53ac0a995df0d2e00aca97824e8ee70c7418782aa872b17fc2e78393810e17ea11fc017192a036a014cee11c6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30d440386790d0a47944af94b701f60acc1a3893b26de237a4a8c96f05ca271249ac3470465249618589508bcf0ccc17585e710b123166b988c4923b1464a70490fa96e229607d9484904b02840ac48138a323a4228ec8052af10e061c08813114a0c2c0c7818b055a0aac0a586a70cf220943be870b151e25a428e891c914b2094409838106ba0c2c2bf8589031e062c37395750efb243c452877d1fc1229616288a520c9243e86988a51fd12096409838106ba2094aa5890e904b0c2c0c7818b104a0ab44b4870f0447062c818822321a92096412835d12d616242bf86e70316246681789158dfa408a412c35d12d620940e5837d21a920962c4835d0afe1b9c83986fd20c9204e1c0835f06ba257c49d896f128e204c410d54b123d204e0c581bd032640321c0c93507020c4c39185850aee0e1431a882110262a3c48a9593123920862c285770e4618d42c48821124a1c8c41289191b2d24964128924926b0e04189818f031624d44b183850e1e0ab24b1c38106261c8c0c7818b12a30aac0888ab0929f063c0c58949a9fe0ab249ac38110262a3c391891d122a16142bb86352b25204e0c58d931a72073c6ad4381831a063c1c0834512910e064a8894f1272149c1a0892503160e044098935004e24cc47c95f4902724e41a085770b121bc440986b912c524560c5891492c70d04492818b070253a4894906101f61e724a7c9510702253c6998f0303160824818495392ae397a4a8c18d031e25264a483288d071a0c4e1895d0d1226b2341c95112a61a0c4ad4961a05a41c40e68e9292b31c3416a495783a240324aad0231d0e073483249518d0a1a344d4494f80f247d42c285770c6a0e048794949802a007401180af01b525160c6818f068656d4ace8328928718c41a595b4927f040c486493d8b0a15dc0c6818b1e8a18cc119492faa7a23ba480c93d1201245e7ca847d1f1523ae16e8374804f05fc4758027122e25f446d817b11fe0d54a8a8ace922f23ac0bd890112fe0d5419c8373100a468c49e48f9a356479419c8aff29f123de0bd890091d7009c461895d02fe05ec4a6951911d5160e0c7858291e30d5448048ed8a52156a464c4550ab5009e0bd8901004e237a1a6c015004602bc69d8f44804f05ec464802711da0d54196834c91db05fc0bd8743118e005400e802301a603044768d3b016225d40518eda91db231c00a8023015e24a40508eda84e33f247e2402791921d0c0c5802704e20c2c1b088f702fe23bc16e82e911da239427888f909925564478427182fe23bc16e82e911da23940c782d5031607ac138870b27f1009e49788c90e861c8c00a80270316008c46f891727f234ec1a586a5016247d408a893f0146268249fccc3051a331a48bc17f122e24de4bf82dd12dd246e16f82e912c1245e00a88df02fe1d0c0c782d305aa052c48d8271002a008c057818b04d624dc74e86b7122e040c76f49378a5a16142bf8577003a008c2fd93330e72034c31b84552b0909c600e802301a616142bf818d2a9609c4133492f91921d0c1858361069e05fc49b88c72a6a24ba49bc8c9065a1d0c1858361069e536c49b493da8b6237a49bc66f135d24be337897691931d0c464895302fe05ec4a688eb11860d54a9a88c31b6e547c49748c98e8600540c7836112360c2c195834b01f624940bd814b11d6230c46482d30142255c4a5930f02b124c635291b2925f249469d895092371d0c2968cf10d4a126438d8497139a463248cc61f12b921be3a8924e9027249434289388f471c342fc47839cce0dd23b2c30b05a51ade05089068b7b13e4309459985ba4ffa248c6b32705018622e845f07e610fa014c0292bbe12441af81f906820c7c128838500c20abc15581a51ee216f4409818b0f4632c46d090b304720c7c0a7834114e22c2c59f93af0d921ec45a48de10e8a2d2a11cc5050a1612ea014c49106be472c73285990eca352c014905702f2146c1bb885f0d6e08e461646b790ba217c8d1823915b2563452c402983f200a41af87652342011435b476586be0d041c28061005207e4248824f004a022411482b10b5a1cc40fc8607192252b440e46b7a516093a2ccc17f00da294a014c49103f20d049c2822b0b3200a22e3c6310e9116662d8835f004a181c2e6878285430384a17854c805312441af834123ea07e411591cb053e4e142d8948b070a009444a87e505421adc1fd9385068241b40fc822b035e16c48f18061076e1d944f2802901462cba150c55908ba52ec22f406183f212441a0835f00c25344aef832880c312441af81f906820e1412882a1234206c40d2829d05520ca42de88130b324b041eb925f0de21c340a58d811b1236846ce8d190b8e198c16180608b330d7c0fc82a123420d04248829d065216f440983850b321564a4893389027019c127459983f20a848d0834106be124414e832909fa166428784370362010c1fd8111264916661af81f9054246841a08491053a0ca40a993d283bf16640ef42a186be07e4150862f15791d9620a83db0907104475342a186be124430a807923960a840fc8341008609441c286070f06174c2e6848325161ade318871710dd12461af8341070a0c843918725064a1c9c00080b7055a204c3b2822b0b5a124435b8aa10e1e18cc21783fc89230d04190800105560d7c1928813055a) (ReplayFast.packedGroup 6 0x9c463818d0686025c05895b51286185497e88da804f088c07f81db004e0df459d8298804f0e0400e897d129e088c00e80268703076c07f801500460e0449480af118e02843c8422383b603fc11146b789464382342c481007a22a20edc0ff1041063607f818d03164cdc1c041cfa032073c85881cd1d91073e0ed81cf1cf918d61a486bc8bbb145c10b42078c8e081a2cac373101a20bc39042b393160aca013c74b004e1d3a2c4c817218516160e590b4888b447484381cf207d05f671b82091da103fe4e189c911be05f44bf817d088a270c07f85850aee00540c580230706097431a80af0d6e417c30f893a888b03fc12f897e86ff14ec17a417d82fa0dac2a589c3031e06041bf8d73031611144af897512f111161b589370d090dfe4e1817d0a960dac0c080ff0316096c3a788cf129e257c22288f929b105f64e1837f07061d3c1bf8383138605f449a897c82fb0e0c4e1817d0706270c3a5894f004d160e06085430f050dfe2ca89c302fe0dfa0bec2b31252231c9a7897c81ff05f42c1826101fe243c4a3891f037a25ba2c1c9c312021d3c2ca897f1392265c20bc33306e62034417848c86ff0acc4bf40ff86fe03fc20b437f82fa270c1c1837906fe09842c1893d0316052c47f858923ea1ffc4a0890c8b13062c28480b71b8e3454acf8817127e26ba07fc17b0b0a15fc2c485770bba270c159897f07060de41bf87c301fe237a0bec8df02fa16242bb85850afe1774133838306f20dfc07f87c399f633f48fa417d8f86099c0a7801500460e0c1bc837f02fa47d405788d51266028467147c38f86241c0bc894c920f05e446346b7920e1adc30f8f229387007446f49c186ce0d324dec18b12a926e669b8c6a936f14cc3a049b58e864c524d9c1af109d26c6398896c8c0b0f74302438983ae279a075c38903ae03aa4d6c5a10066471414781d7279522a607388a885af1b6413d82d69357140427f908d28d2567a4d4c71500161c6a4d3c5a70b4a1ce22c9c0350b2526961f38e20934748ac21d49a186c6228a4a5c32d129521c639288708437000410d499f829e550a208c3e108210f6e1f383da93370c54451444591de11124ccc0012aad10e629484389167063c45949318a6224c209fc549027d264e1a188ba93230d7492148538a524f4217cc34905f115862d3856081a30a4c06846af862e1aba211c42310a52626314941c930b1c8c7c747f18e461fc22c6c3630b19252e1a88af0928b0cdc61247e786c61f9a497c31f2acd244e18a95c292230884ade48e9867a5412357c3250d5d20ee13d86768fc30d4c27384e908a21f8441d82fd23052396a65885c869b1c8c867432b8a4a457214cc9450701099616e826f053103fe06180c111d100761958723002a00744a5834b069a47d40a7947f128a0e0c488826104ba34ec13280ff122623940518984869b24bc1bc837d069a2622497c34f12960d2c0c6818b125e08cc318897f173226824bdc3312bf524be497836712960d2c1958f450a6618c44a1897b2aa609a24c7c32d1fad25ee39f87410e1e1d424bac35112dd252e4a5832b137925ce0f880fb2b992536a1b8928929750dc49d49419a2635541468dc4925f0cac0c0491ba3ca217c703491186560e0c2ca48f1866e34da477c91b129a0b8c4a5479183163ba477881cb1ded105e0c792c6865705fc4788991069a105c78e899111e205fc20b834d06563c0a20bc0a1014624a469d8974865723c40bf8991131614b42c2857f0aee244447785f708aa25d420080a30a4a0cac92786150c6e105c12d883112821e44a41432b8a4a028c195834b1a6e24a43d48621263d23be478898b02fe25ec4c8834d0a5a23bc927834b12520284791862112ea11544c9897291df2444478898b02fe25ec4c8834d13320d2c69d825b125e263c4a0814f06b623ba4ccc5850afe15dc00e86371252115421380a112e61dac2f08f1107b23c2a497c8f102fe264439191f5069e263c69d892904ce02841b3892e931f263c4ba491191e2262c0bf897b13220d342bf85770bf2244413585e31a7625d40518f1e932f0d4c4a340ed87ce03b24cad52b2a3d23c60bd88f09327178478f49918e8e24060bd897f11e323c41988373100a468c480498f973225fa4c6c3551731262e0d18026931306340c5834504560e024c2c8d9017e48ca4c1c51911a51ede83b80c9234620141b982fd0f6d2576198852502b924d615989b8921f0d0c1c183791afe35f48fa48ff831e062c1a382aa91fb14e42a648cf831e35ca452c33106a2569c4678c348d0719e44524659a846156a159c9350566249432c89c311fa1a0a32cc935124a0acc0bd865911e21a0a32cc33112ba23fc46d82eb0cb11a0e29385770b121ae419883731d22201c34191e5121d25e6293833106e6233c74849778a42466a47ec35502f623f24a7c347129d25ae1aa89658a8253c437d496386aa4ff24a8d4e310b5233e33c8807119e0ac2159c2b3126b009c492c9c902f623c447bc52727fa253c1a3893a90b303ec9124685939225bc49d88df06a256bc9b742b3856616242bf86e51392271434289c5031e062c17582d5124a257a342c527031a062c342893b11ee47948d58d4d2902216404b8615126a257a47bc331100e516447b46858a4e227c46f42b38662063c0c589c912de27144a883510c92)) (q (ReplayFast.packedGroup 6 0x6140e18009007e1bc414e8099203a075c74040998946044c2f486f101320b7c31d847708fe03a484940998bd616e43c88815212648ac04c8e1c82273e9c7ca81d11c95026610e94088013070c0c2803f0f6e17a42f585cf0b721bc404c800902263e247d48e4300c607347bf922b10d603a41408fa508ee077a089c1131f2e07447264113822638fc02c81d71ef64f3411d411380c6128c33182c10245002604c8185007e1c3c3db85cf0de2044c48b8f9700123e2a089c063022611f40c58fa91c864bd4972839c8317018c0e8823b1c99044e72281d11f3d02660e18185007e1c3c3db85e90de2120404c837b039607440c58291022612645f682b1070630c413182e30f21044e0e181850e1e17a42f585cf022639b21bdc03f0132018c37884810bd2173c1bd94550b3d1a5682b874e8b3f173c0c281c30f6e205c410437b80c61204a2a91010b3e463c2a5845f222d026601f86f10132173c84284a309021d842dc946b1ce5026601f86f10902070c0c287b70b9e17340c58291217a191c38785e90bd6173c2e6809906d60b8c3c8837b04c717a42f58263043a5024915849917d9098e2f585790ade4b0c3fa82628133026424c83831861026634a8e1d01d2081404c469585620e0c5f04099ab9a1a54158856923a2387443590570a5e026234acb9717c200945ae41c3830a00fc38785cf0de2070c839907120ca062c7c341c38f6e173c34a81c321a51a5601f81850e1e1bc434a80631f32434424094548d2b00fc378829d85820a722b5c273234d0a7603184a325ea208c42a86d083171204148863a830b00fc38787b70b721bc40c2818b00c60a742b581d105821c84749412382464bd22b5c29d007e20340c5429d831606143db85cf21a6173c0e1c1d11d29062e0c285cf20e6061401f870f0f6e17a42b786f120ca062c73840098b3e00220c5c0590f7e41c411d847708fa03a48334185807e1c3c3db85e90b9e17442b785b90de20e0c2b5818506f6062c8418e7309461fc20c5c82f0f7e3974740828f0946198c2d087130da639d444c804b111e1f0c34a41858b9a173c2f487b70e1e00fc2b581c3070602dc2f585d10ade0614a59818b053a0a8c10a879104d2222c4178d79065211241238f4091173574194824708923cca417c2e3029613042518c328387420485e90bb038639fc02c823b08ee11f407490908ad700fc38787b70b721bc42b581cb03a220bc16087910316018c3908e6a83170e0c2f585790ade061414e818b04d120be3db856b03a2072c2f48383016e17ac2e7856f1cda0614a59829d04d2267c79e8ec48ad717a41c1803f016e1c3c3db85eb0b9e17342b785b90de215ac0c294b3053a0a8c10a882f1b82448c1948269048e11247aa482f807e203603186f125ea128c41188550da200fc37885b90b9e17ac2f487b70e1e15ac0c28063058a052c08894551fe203a423e8fec8ad7018c41092f50946208c42a86cf2076198c2b5814b1019208675181cd20791b3e0e68ea10cc61b3a406cfc3039a3a8c1628e528fe3198c943882310aa1b3a3e1c47708fa4c9473a47bf80b2075ca2a901d08ee11f4808804b26490dee741901f210a26b486041c3a10239fc0eb901a830b01243cb403f8ba21edc0c281c3007e052c3e141c3838617443db8185007e17a405b85eb03a207346d6903500921e5c9bf829d05460854882832906f63cac2ac899f0301070e2e887b7030a00fc2f480b70bd6173c6528e991cee3ae40e582c11cc61e44024879726fe399479541858f7e3a2a01fc70f0f6e17a42f585cf0ba21bc401f90791cee427c8508f8d03ae070c8099089022715a44064099822610f201fc70f0f6e173c2e886f1007e072c0e88eb71d72391c73181c3102e3a9a01fc5d10b9a173c2f487b70fe2061438785b91d3244248858fa1039a198c2409035102e126487d89870b3e026401f48178ad21c3c2f485eb101b4744074886b0a5e573421e855903e11fd6139818a8fe3441c0e88eb48fdf07e412c47e7862a47da3e1c5d10b9e428483c8fd305b20b0c3c847bfa18e074483447b78bd217ac59347918bd2305a3b7c3550f6d1c8625192f125e919fe7f784a31fe5163614985768aff198c37a8eea8aef54940d0450d8b9e1c342fb44678b5a18240134015802a22520cdc01503350e6e00a876e8077005401d407f802a01fa00bc015002d0e0600a9472857300543fa413d802a04f2159c0150fe10a6600a87ee844700543f341db802a1efa0c7c0150cfd063600a8984831700542c640ff802a1432057c01508cd017e00a888a805700541cd4027802a0ae2011c0150055007602f92fe802b03fc0ed8015137a0634185802706d603fc0ed818b12d2088c0c782ef05d223bc4ac895a802b0a6400e818d004e0dac0ed80ff002a063c0c58023068e24940578791030202846b98939124e0b8c4524299804e0dac0c7829911b60acc49288f703020d4446242b3804e03fc0ed88c305d226f214cc18d0446009c0ed80ff002a062c011873506920d2c46180af117e0ba4866418d844603fc0ed818b12d206341c0870f0566007414c88c28567088c013838105660dac3a74381831603fc0ed89690afe07242bb85f88533076c07f818b137a25841478952831b03fc0ed818b12d2088c0e4857f0aee063c79082ac804f03fc00a80230702) (q (ReplayFast.packedGroup 6 0x3af476086571d7d27960f5935f07f1275e50f84d5143921f65148a2d10fa283a4e6ca5709aa291a4e5c4f72711272650a887d1485271e52a868d1429271630980269387275c26a89d885930c7416449bf8c5e18a4013495992b2008a4dec79724560fe24d7c1f904b608aa494c9290d9d26763539056932f030c5d6498b80ce13024c3c3bb26be16a42d793a087eb0f142f683f488f3194423c9176930b0004ab249818bd217bc013497f97a22f046b58bd28da70d9c369497d88de12fa4bcd22b2716124a4bac3c707ea1c34260495383ea254c7df49738dae24fa4b7c2890a21258e61f82fd177125867638f6d01ba3c724afd44b1311256e23482b9118a0ebca14495987c64afa4a9c62d0c4e23124a7cecf241925362378676926704e449949498c5a1af24a3c2790699250e28a851715712506234852f1b0924ce097802291b3019c01147938a9600a40c78d3b03321e4c12e94648f7b0cdc90047938e8e152c014818f1a7611743de474782f20662014c18f03321d1c63c8029033229340bc95dd286a2e2a014c18f03321d1c52683830f2605e463c8029068a577428d88d90c6247cc04b854d0a36217c8f2815f066e2ffa46cc51b2bba153446c8c648f2706640c78747149a05e463c95dd0a362b342a6885d23461e4a46cc85f23ca23c45ff47fb8ee64f9415847bd949a24cc06b8f6c8f2723645e3476384c21e4a23dc0c12481071e67885130c4a03fa0cccc47149a066419881c6833305ec0cc441789aa2e0219ac3310f790bfe8f2951e8333066463c420b8faa0cb41a981f304160cd20ccc18f149a066417f943717150bfe1a584170a6634ec31887511f7e57c45ff851b2bee0bfa20bc51b082e319217fc66f18e106660c78a4d287e146ca1a854d16de217c1a591e5033230ec69d863120ae1d447df86a7188219bc5f14199949a0bfc0c74197832e06643b142ff8a360ddc42e885f23ca20ac29d851b014634dc4789487288642a420082ff17c618543fd95b908f63102338c67101ea11d249fc62d0c4e009a49ec51b106524ee29d80c30c8e4f6a49cc33702bd063e0c78c7c882f57dca8f418f831e05fc20b49178e2a0e5438d490f92124a0a483c6152a2123e690393b690a30ec424c4417831e311c1998a4d02f6071e4838373100a468c48b418f831e0dac0e3418f98f2311ca3f8851149a063c9a78b8a831f14640c7841706ee243c63d885f0ff2533c5ff418f8a32105c1bb890f10be219c0c7880f17fe2bfc1ba485190a2149c526806d17fa071c5e18353025241bc7488bf711a6318c403867918da18548f28d4d296e025c4b94851838e146419988f8838f071c6238c79149a24e40bc85192bba153442f91e526de2e2a3b1c76310a124e628c834304ba05e4aee89379892575a48fc91f0a99071e6238179038e293249acf431eae074471e493381824bda494c1dd2b55249e10a821d065124960d281eb0e1e0ac248fc85f23ca5402419c53d106623620e3cc79038e2b3248bd45b1599243e1a88c22921b1c94794490786aa2b32481c34723850e2e46f9324801b0e2c006468787161a1a3b3c38b0ecd1d561c5875490a30e2c4284901871646da3b1c38b0ec523fe27f83b88a9f150c060854e8e5f147c346872e91f32f1c29d809885fb191c17e48f790be219c57f951291df025c0f848e1867219920e3cc7d038e2f1a46fc01308e9236e1a381a504e6252246ac1f92372365431f80bb27b5233e69d82f720ad232661e885e912b201c4464037a3ca46ac01b42cd86b6032416645238a4e258a01bc38b067e149ca5b815f0a46039c01b93908ccf199c70347b784ba00a22cfc3a728750e2e3db853b07162604198851b0b3e0c147eb459f8f6e146c29d859e87170e2c44a459f8b3e575a463c5b30765162e353858a87171edc28d838b11c1231636d86d7004d1ede3db89be91870cc4a7a48bf86aa4572170c609249d0a6e13782e1053522a631687408fc31a94678955b0e21113631891f2871f1d3c071438d817e037a1c5c38f07160e343f080c10a860c1422648a5858a410244cc405004d22560bc89028d0746ac8f294b70d0646fa447c545259d222e057802307621252443c6b320ad21ee02391bc905f02dc28848218e8634ea40bd2b3152e15bc00783b6902b0edc429480d8bae0ad2401c3b50766003c9c347fd9006221a3fcd1e905d6538a3dbc7b702f6240a3fad1e527e9110e139899c853b0e8c14e8679294a505c30a844321191fc617287d08f6f1edc1aa88e10fc3150c1c5838d018221eca2d47c38c3a234a3dfc52b11911ede0bf89808f2305ac3b0d1a3100a1bea226c44d0ff91c862a493de8e270d0493a4227858a089a17ec0c306a614ec3f08fd706ee0bf4a0c885c8da7076c0bb46cfa23a3b2c0e890b48c7731cc6408bf71809162e139858a8b73491c478459f871a0e3c3fc437b867e1d5a14ec52f29d246fc07d88b7276a4b2a148c625004d098e03391c083bf14b43a041c3ab8a51f20c5c25b1b290616213900e824714f456441138a9a14f456b84d5159102661a98fd680c7129c2518fee807f48ac35680e88013061401f870f0f6e17a42e785b90de2002408980992106449c03184a325ea208c42a81230d9e40ea091c06328aa11dc23f80e921fd0266004870f0f6e173c04c90c103a23b5204cc7b70e1e) (ReplayFast.packedGroup 6 0x9f408a492582a2483a32ac00b02f2035c2a5800b08c20984ac28909142a1c3405b86552432130232ac00b04c20df4ac2890902f2146c1a181170276052c097892503ca08fc10c832904fe195494d84c515292856005899d84c207b224dd2150935261e2da88c492c70e0c00545b1846216c4115472ba47a2a6a388c45f2b09127648689be828f051c24e469583f24a0c11582310b6218cc3039052898b03047c94491918a1f3ca8441b19456286c514829b141d02e61f583e51d51002e2a5818100161cac0d884910172002c2a58413030102e62a5800b017219444c481810d2a285205cc1b1145e002c35d80b912c6110e353875f088613dc27a86db098a1c441e283cb2431258e0d889630252313a472c549026a1b4a05cc54b0ea2002c3a786a70e4602e479a854906ce53ac09a94e70da5124662284d518991006472837681ab14c424840b9836228bc2a587510016152c9c08181026a1524a3f86bb0e561d3c4ce86a7144a100422e86db0e1a24fc4c380b92b160352512c00b0a961d3c4ce81810e562a9250ec34723b5274e27b93a28283051c0a08958939b0444ad0490388124132221c93f1add06c62a5818103620d9c00581f9068e04d49c085490da606bc48180ad28fe522c11989bf0c5e18a431889d30886287446289cc943b002c09a93810a921b4c007854b09821d3c1e292190e3228da0d8c443120606c42a5800b13a619444c489cd0d2b1a5446286ab010e1c6a0d8c54b0016274c0c0813500164e041a3854b14ba13042378a150ca2262451b83c52a2e26fc01381b1074a4a3c5589510942b29742378135098226743a787150e321aac2e8802712ff19444c449039206152c4bf81809263175c2e783fa920724c422189cc81ab03541a395c909ee12f41e3928f07c6261448149878e1257149af83fc9263152c0058181026a4e042a4893106ce1b4c05c810d2a7124c62a5845d0886194450e893122ee25d63238a0c9263152c00581810d7604d49c0947f068e1d3c39186a729ce285405c958b130e25d41f1832908021b6c49f89308803272c2004a1d948e134c51c4a158a961d3c3538a470d7657149af84d314720ff4547870d1395284623484bb00d24b3a4e9c52f08d206040a7854912be11a4088813514ba210c1dc803b0e41110e2a58181088625fe005872b82221caa498c2c91205110e2a58443030120ae1a88aa68887110c209800a8887110c198851b06ee219c407864f10be4794a8f91ab0a961d445dc8d3b12fd110e28d837710ce203c198800b0886579c1b947eb8ba21302209c367270204d405c81db021a0532200ca8f0e2d0b8629980168017002c170851b0fd6283c5088a2906ee217c8f2882b235657a407d95a1144e10044988a2b23d228b41a5853128920e64209861513a6493a498ca27141e03ec514853b066e24c43328a2c942357dc337494581f65682170c00b128a0b843f5851b06ee217c8f295e901f6568456d49d38a961d424a2c7eb0a3614ec2a6885f23ca2522170c7eb17d10636170818c90fb5644a0795a08fd7152c0c0851b06ee217c8f2919501f61cae09a814c8017152c005851b0fd6283c29d854d10be28948f2866f145257a407d91ab066e2ae451689450e560db433c852f093211648e8807c8fd7152c7c1800b0fd621f44e984d913b121f6508800b0fd6152c2a4887d069604d451b84690a621c8496789530bae0514a9487510e7921f628d853b0a9a217c433887d101e11a44758953028a288a508c00b0fd6285426c8a108fd7002c50c851b0a9614ec2a6885f10ce203c0c088eb23ca19bc50e84690fd6288a50ec4f114392ae6234853106961a944988fbf20ae4baa005c54b00160602558c0ad12b107d60fa895b8db6256a4a4cc450cde2fa209fcc090cde31da005c54b08be002c09a813f03ea1c8423485d712a62ae405c87510ae60d9c76385f708f20fac8b6413f8a96002c09f87511a762524568836712a602e24a4c34b09ee11bc39e8949249d254e09a854914ba203425e48018b5617da09fcabd1001002e2a5845f027e11a44a9813514ba1c8436d800b056a543c23c413f95ee2ac469d813f154927060fc89c095632bdc2a5845f026a04fc55290570c6214cc34a82132ada10f405691bc827f04d42a4814f03f20d9c05c834d027e2bc499894fb097904fe27882b50af61b6c09f827e954b2a945584af78a96117c3a7813515ee152457d84c126f612f436d89bf09ee141c2388437087a02b436991bd135211e257dc54b0e9e04d457d8afda57a053257bc54b08be1d3c57b83670172033c57d885710012bee3b592190af615bc36d86bf0e212bde2a5874f08f22a962698aa495e305b42604a25945613645124ae1808a4a2a56dcc3f11e22fa2568cabd1561271e93889c6959f31145f48bf7189d27265678a468017002c8b683eb1d8d254e09a874f0696254a4e3c9c7148521f68f291ab10fa2724522866f142d1f8e097813912660f8c3f14acf94322fdc52c45998b32288a55ec4d909a631d255cc1450dcd22a60a8957a8d2b1c2434a46a386961a8c4544ab198722ecca9d8c50954b3184622953b17812a3e1a585e90e1e295649f874092b32564055802294a30cb404c428386aa0a0a4e4c9c924e25382527c56f0775292e29e8aa493ef3c6c76280dd1ed527a60f5826893cf)))) (q (q (ReplayFast.packedGroup 6 0x10c0b2800b0a96112422e817901ae0e0c3a4906d0a66415c31883f107e64cd4a8b92d1098210fc0978ab083cf181c0f34479878a173c2604461843e1e12224c043001611160bc865483cf002c1c1849b00160e0c10c804302ca43240bc851b03ce1bf438290e3088a17e492f83c50b9e45d48ab84491ed511162d385a908890f8e1fd83f70b52497a166c46f08610a1e2b986008433152c22f800b12c6010c0b281790936146c10c84d903cd08a628d81e70bc22bbc53282cd16490866577883314c9079e579883314d9010e005956b0085056e37182d8828311bc37340e583f60252021c15b001609840b2854b008603943a490570c620a1c0a082d90dc625fc01540e582b6010c00581650a9611a41be826106860394ac28a3108be56441d1959f01de54243a4802b078a17b41fc40e584c202b40558933029a02bc03583c708f1010e0ad800b02ca152c072837d04c2079c3a4845d0a6209841a195850276010c94486510b7a053408480b107c60234486821912620f142f685d8843314c449f87410c2600aa0f3c13b08f2130437181e6808711a40238043092903960ad800b02ca152c10c880106fa09841a1845d2b0a4a243a487230a62194423080e503ca00840fd81a504520ca49e4874088c314c42348497092a1cc423083fb0bda00aca9481fd25a2184a230d30303d90866005826102ca152c23082192b09056e0ad8623001609840b2854b0f321d243288631050e26240a082d90dc21b8c01385f30e6d04fe089885f23ca353409f415b8c46056c005826102ca1e643fd814d01f620ec82b85330c6219444c4885724d617b400b4857979613041f881ec9077002c0bc81650a360ddc42e885f2346479428d815d296e0beca2d8ac69003098460d47fb84c204e409781e5034e25623ccc15b0a96117a39dc6e1004d0ae623782b88c47188c0ad473783521e6211cc1a50ff5086605b837d04c2079c2bd84790e6e173c11c8c1b03ca23ec3a480b104320d34010827e8e6f0df4130834316fa1e6493592890162086401093b68b7b0f1c035415b80160984ac2809702f2146c1bb885d10be468c8f2815f02b60bec19b80fb029a045c47d8a9f0a7a05a223cc1e70ba207b215cc6e11075079e0f6880103c906e60f681e50b56492a0b2c00b0686059445d81b883b3157c570822c8373002c0f381651a7607641a18385062e152c22e865108f20ae42f481b885734e7c0cd84f905721a6439b89c48b0b03040618a9483cf002c0ec854b02f219440f3858516e2195483685e90b7a1cea0f3c00b03b205941a1817901ae19441c28317062a16140f3865510ae262448885ef1302231435d894d1f76126c21781be92231f944b448578a961cee22e849a8b0b152c22f81d902ca43b224dd5872191079e2fa926b03cd111687490d71e9641ac746805d1349079e38d849b0b6a079a15cc73b12e61c520ecc58500161944262826102ca152c32a84451312076415c845f0bd216f215cc00b02ca131413086550ca211144c481d90b0a256c38a869b057226040dcc5d103711f9638c89870e351f8e03e86cf1d36073483d46cf83ae57e22c2c51b00161944262826102ca0d0c2a58655088a26240ec85db0b0a117c1f8898126f61b5c27a85010a6e13042a6886123f2197c30a8061043e02b43f1458580160594328898903b209842c289810d761624110821f1345161648890af28e244620ecc7190e3623142da81d8888b002c13084c50caa05942a5845d223242bc0e88ec687271b6c1c941d9888a16140e981d9204119de36789291d4a075484345bdab22262415c45858b0a416a23cd39f0e32485436d88c5127e066c0fe85bc84fb4ecc25d41b990ae11e20b2c00b0686059413e81f90f6e09741af84c50e0219dca4d8a1504a24a0c902806700ca06e426087e50459285612e81f906864fac2af467784ba2dc213ec27d0c0f035c262c179001509f6005865112c6181c0b28343098a26240bc865520da176c387870d1302545c237867704fa146c18e8959015a561411883f10c2a4dec29b854d10c247e432f44c5801619444b187450a96146c22e9585012e05e450a929b144a2a5407d94d50989285629e894f95821f3e0948ad88c0f0594005826116e10f6e2b7904882cb13c4005860707b6059412e802526ea41b20b2c00b016e181c1ed834304ba0d7c38080bb02f21edc0fc87450a36578c2a6885f24ce253c0b283290f9e4f2413f87170ae615ec2fd416582a6142c2828a31097a146c08b89331f2601140b28a6e87b7002cab583da91574e6c260478583ae01f21edc54b08be002c303817912c60f6c50a870d0caa56143c280ad015622ac2d58933270217ec26083cb12b12856005860702f2258c1ed958520da025c05680ab2bc6146c4998711aac228921edc7110caa1e14ac291d10b56242483385fb24320f6c0044711a0da195628d8a7110662bd2303c0b70016098432a835f0e02181c38880ad015624cc4a784c1133b1c340f64711868605e41af81f904c228c419492670f6e13c4319c27f240e0092303c2610e8a181c60d928a8c0f07e413083430abe16c4319860700491956005956b0caa002c130854b133a1c3c38685f10bd61c4404b80ad015624cc0a689cb0426117c07d8933142a4b3c29b8a378a362896aa7854c942b4c9421b89bf0d76) (q (ReplayFast.packedGroup 6 0x26604c84c4841b011417e8a0d1432146c353834906a60cc44bd837301f6201c15891e50faa0644adb8a010c6607cc52088fb04190bf617e83c1a86e2d62092c1f3078101160928045098a02645ce4045824a25cc4fa8a1714060bc48e3804492e7049417e8b9b269e2d32092c12512e60ccc28c84c50a720dac3ab854d0c2a217c8f291ab298e465448e826912ff03ec33c857492e7049426283970a7202645d183510f5d026629c809890fb50dc5ab481386a61656198859481330cc428d8098824b0dac133812517a62d649a78a0c824b0cc42a5836b0e9e0d4c1b9880723ca258c28c93fd024a204c5bf897b09023f6c8768b8710fa06624b1cb95287229621cbc347029e0d9413983972a0e542407f44ef8db213ba4adc6ad036657cc38d871504ee4dc243ec87d08bd1d7e299875e911714bc445494d8c2a53ba15ec32d0e3e0dcc40382bd100a468c4a8854302d205ac01bc0c500b600da416c82d06e5226621d8d67075e22624a3c013001e052241ec947107a074c0ee8e7c907b42c40e88ec8817302e441e4947a2363a7c0ea907e92533af41ef8eb09223012c1db47218dd254a42eb87208ecb0c343b2427984f204249f7490d84e655fc2fc85cf132123ee30a89b691f350ec03483f691c71b7416c486f85ce238a275c0e70055082e1a495f110dd071e5d581c682b34794af2815909d6082a479d1a502d122ee2a1816885c318ac17043358a4a0cd22dac5b50bfd1bae19886ea908322ec3d8426590824a52081c10304c9238e2f193ce8d13041c086802284cb1a2413241898bc6062432e86430c821a1a46bc52727f9110e35d8442814b029401148d58cf20622461c2e50c0d06262538706830f061c0c486d4917b06bc01148bb88ca23ca448c529092d215e19f88bc8dd719bc17486ea814f149431080a729464512428c34b0c5a169c3a0483da2660f9c75e483b83f20d8c4a34483882a120a073c3fd0ba20fda006c0e700191e161a387848b1b16842c64005800a20f2415c2fb1a6d20068a289f88ff708543b9479983fe1c023c9c32f065a2d8209ec27306ca053c1a681fb068e542409e42af863a0c3c1574785834a26ba39bc25b11a904f6353950718be03fc09e93928e5b1b24553471386aa2b02388c7450ebd0846310821086073f441bb4211865e479c18182108adb0b6416a81170ada266a380c36324e91a5605389ce8423451405382108c5f18bc20546658c3a188454246558d4e1c52319c0a3014e2802317c6110651188e29d8e0681931614064460786b2230a1c9c3930bfd1806151898485930d1c16445d9821e21422dec35d0e2516c62d2920a81d700cc075456386aa20aa262c00b0f25062e0fc818a89231c2c471444586c6490a21fc5b311210db619f836c87d30d54a79425586ce09521e0c33b11ad0de60eb83c083cf0d4c1aa8a9483b30d4c5064147a28a2dd2092c61d130501161a9957880871024598402587d2158a005c00b06860de412e835f070a002c1bc854b004a04ec28d80430a7613c42e3855f012e1c42021c3790016009409d815b04ba1edc1af81f90686152c0f3890d00861d2449f855f03b208b4128818b008a2a02021c25d02f20d7c1a18745028e1b7c34a8700804b0de4012800b0a96049422287b702f20d7c12e81f906861d242e387010e464d64933839b04a210fc09c92070a0a010a222c7b702f21d14380949b139211a422281530a0a485c230c93300ce12f2222c1790e02499c3db835f04ba07e41a1843f0c5e1244128920719ae09fc87384ba887f0d7c12e81f906861cb447c8250824b002c1bc87b702f20d7c12e81f90a9604943a4870124ce243caef8633069904963db817906be09740fc83430e8a1c040ec9267121e577c2d881250455079e03c81e72bbd032650680c913b910be2e884ba844f089c5064379801605e401281658a3628344ee80c902c908a619f866482cb27740b2835b1419089e83b89dc82cb292c4ee413f8b92089a092c43f0435009600580251326131406b84c5024a00942ec8d3b02ca152c0df90ed012e02b4055893308be16f44ac9381027e0424ad041258452002c092802502ca05e406b842f088a0de41a186770b123d1c0008221042a087c2d595630bf20ca42bd84790b9e04ec09c812f25a2112413f442f888a25847638461223108a6005854b08be059409285ff004a176469d916d02f2035c7b682290bc617940618bae824b00942ec8165001618040bc80d7068609841c28317024a05e469d81bf21da025c055842f12662a8c0a681a9034a04fcac880af253a545a300c00b04c20094300413f8a3604fa300c54b1df11766005802502f2035c2a5845d0bb105060a084c08bb316147b645b588f217e224dc1fd29a512561ae890c889302544d98232809f052c027893281670a3c059404383f247f413f84bf0a160ca2012c00b008600942a5800b02ca010c22487010f6e05e412e81f906861d242e3905726b2157c11685b5024a025c0558933240e4a0c35e806708d212f4a56853701f628da224c00b00860d7c12e81f902ca0d0c2a58219092a04ec486815b0892076449f8748892b002c021844904ba08643db817906be07e40b2854b0e920d3493386328893010c380800a887f491413f41d984ba07e41a181d8843301e451881e78c2a5232021c1e70432) (ReplayFast.packedGroup 6 0x1c6c38a807727ae4c6422f917722f63b1c8ac85c3098e4dac4d6900100fa05b40f1825283f70334067817902e6104c2a581fb054a530415881070e9e27441358254854b06dc9bf81ff8f561c5a0fdc17302f204344f983672a7209ac12741ab83560d9c0a78001054a20e415481fe82e7033406786ad0a3619e40bc84130332131c1bb885f235646fc63b41478a9605e4066874e82174e0447240cf828e033429d80cf0a3607ec085853302e61532299c29928a105ce45a809702e507ee066851b022214ec1d89545012e15340b9c51b10be47944d18996828f05e4066853b028e152c3a6826b19ed051e28d85330a99033e2099570819b4cb40b986a7019a54cc1a480cf016a07ec2a580cf02e6033422e81470d4e54cc0bc841303321cf426684c714651cf62fa92370e2e1eac1dd4147819e02d40b986a7019a54cc0bc841303320d24263814703f754346c881110366042c36995cd063a07ea0a3c5390a36153442f91e5028e547c63040cf819e05cc35380cd2a660d244db873d02f2104c0cc873f898e291a067c1730d4e0334a998349136e033c39ed50d1b220e4408586d3086a22d414c40cf82f2104c0cc84c70a7250d45c340cd82e605e420980cd019e467428d81990a72153442f91e5098e200451d40cf819a05cc8ce81790826066426385390a36153442f886723ca203c39e8b391b32051a066c17902e60d9c5dd826b1146033406786892a71051e0a38c3e8e7b3064a8f8c0a8a67219c407885f23ca27c4a1c85328d4307440ee90a48a672b7c56e864915d105ce0bc854b0ea2104c0cc81730a660b062a5845d058114ce1a485330e7a1cfc436854b0d420b020ffc32903fe0a640a642c18dd245f48579119058227fa350c6a10c4a14cc391845f083617b40b781eb05520532161d001094e45f20b9c17904d6152c3a8946502f2152c3a883490a661cf4350873f08260664374886d029e22dc06680cf02e605b434488df08364464800917d058627fa46fc3490e4624bc28888df2b2d22de0bc854b0ea209ac209819906ce22dc37486b694072884a1a8b6893ff133c5b39437143d1c064ee942d150d120e202898085c315bc2b882e0882b18942f6441184e61c0400082ac881b120c20a84110819042e08581da93fb17ac0f6471d8d3a0a9438e49f989ee4fea4fac253049e173435749f3863a0c3c62f49d1a6321c5238ec8390e39273e33b937f0b11273619d851b02b91ade35b90f88bdb17b42f98026916f22dc129416f829e05ba4d9d1e50a36265a4d1c85f23ca146ca168d4d1729266e6f089ef23ca50e46f08aea932f3534af289fe930f2cdc1bf8ae4930b4d2c1294141828212f24bdc341110522de1279207240a175435748b583fe4afa3d5c5730ade1bba32dc5f503dd049602283970faa196c092851b106629323a9c33b03e60d6c38f885b115a22d445b86d50fae1eac13688e9267e0572092c341149a063c01484c514fe1d4c09295811575196e32d8045001625ea4c1c9dd269e2a1a4bdca8712e750dc4ee496790ae217a490d0c90706446248ec9f909aa27f2483ca8309aa29f23eec7b523461f7440282428cb70e5c221c51b08010e5e5ce813d827a01143ea8443072e2a5429e8519098a153442e865b23464ebc5d24443872e2f4c3a293d508862f042638bc6872f241c1cb8a9485eb14f417a43978e5214f41cb4907952a14f4483853d286a2d62483ca0b13e618643338a0490270cc41aa8fd48013002438b413d8faa204c022813d15220d0448e8b55098a14f428c89070a9924763b88a08920f217442f91a31bc24ebc1398ba0827b04f402288130faa241c29e83410a32247423b837f12420cfc2a6885d10be468c8f28de104e62d3c1ac8217001a05aa48ec2f509aa2d42483c9d1269e04f45394895a3ca2252006c05b001a0572409c0451026241c5e7853d099e136426a8bc517622efc4e68bb70cce13145ab490797a214f4267890701aa00a44364907899e13542628a07286a2d42409ca911526133c26a8a8d01aa2a2a3eac0451e6919d609d815a8cb71f5442f439796b20bd45e94045872e01140bc8bac8c3314cc3884397872e011433a8619072e011426281790cb6133c5f3465b8a721bc432d41c18382090232dc51b0a9a21848fc878d10ba1e943ec80c30c8e520c15082410cba196c229809f0b2207560ea90548c330e5c02286190ceb05e45074619872e01140bc861884ff19d413f46198c322d6a11cc86d02220d1c40982388feb14641bd854d0c2a217c3fa9510885b3534a408097120d0e5e022839702f210b247dc6c9144510b6517854b0ea2313409e826716ea43b4050934f024a18847818c4f0c2a30fc2169250872f05e40228a2f0de223ec5ba800b072e50fc608851b0a9a21848fc878d10ba1e943ec89972906191c12082a108a6027c32e865b037a259a47dd34f024a1d4c6278615187e0d2435389b690fb24c437748138d6656e41108b82821705b408547d5868253121e0c34712b50bf62998631041507ee04a8298813307ec95f404590262e744098a0d1026011404c83c1098a133c1e084c50a360ddc42f91e52a3e2ed482b86b3098e2ef2106d4312a3d0266409804517a2026409ec4cf0989026643e848d10be219c40791ab123a1c0c1ba4045841a13140228099173a14e409e95e70f5d))) (q (ReplayFast.packedGroup 6 0x572157c51b001228bc3c98a010a9a0dfc42f8a5923ca1a940ae80fb077109d6087814c842f175c99141ab83562daa107c1790a72033c107851b286a1534433880f11d62dd2107c0cf0a3614e42a68867101e23ac51741f39ffe12948ab41bb8a360c0a075c3511fad033606680eb019a291a075d437170d033628a80092bee0332067c009143250dc5b040cd8cde28646db8b6081070f3c9504009850200240928045019a033c07584cd0106152c3a781730d5a4674a5c8ab682e7131c56440cf850200240668045019e042e4c18ad8819b146c14080090faa0a040048125098e0d0408580eb010604f40b98b9f0366064413681f306b6033438f833d0daa1f4c47440cd819a29620b9c3410ea631da085c281001204f44198a0081d70a0400487d5019f0a040418009024a127c38884fd0c321d143cd86a70e461c5438d8087079e18dc2c0860b0b7a1bba041c28100120114041812505820a040418009024a011408540838502020c004813d06b60444092853929aa05a48d1885d0a360a0400488fd0249033622b93e281070a040048125093e011456181bb093e152c2678771149100262a580830012033c107919d055e063c29c851b019a05ca067c0cf01d603340418217031e09d4160c539099e50d44ec427581d6085c0c780cd0106042a10bc51b01d60334004808310da00a429c81738f1e217c8f287008217133c54140eb8012035406680830a96085c085400d900a201c8f291a30e3e05ac0c3800c819b14f43c780830a961fcc42f91ab001203343568173022209d42dd80eb16e909d60b9854b001203348ce82af031e21748d193af10be14f413a8b6a855f04444a089050bea3f8c0a684b908ba0fea13ad1ab10b6280a066c1730106152c3a480cd0301085e3a480cc841f4f540c041738a7a1e3c0b9800901aa21b401482f90a7a21748d193af035750d451141738012035443680290a7a05cc42e878e82e7002417c91a3275e2daa085ca7706fe2aca075c2f1189d0026004808301d62a1a004c0eb00122e1c2638b8a8013146c13a810b0a7a03ac0b98b7510262e1c26980091c0e2dfa0b9c53d0a9a21848fc82e0821703ac08581bb082e085a085c27506921c8c08581fb28f1042e28d80eb03560d64085891c82470cc412a40eb81060abc28d8275067605cc20980eb0ac6048c10795dd0826158c19d8fd6841f00241088ac08247134c0918fd681d705cc04182af04ea03ac30c82c1155d03ae157808301d650ac3338aaa81d709d40b986a701060abc28d879b0e8a02d430a865513521c6c03b8459014250b479387a90fae083c0c882b102963b9c0758e3688b32754aec8666858318641608aad09a62aa20b9c2af010605ca209c3490e4607ec2c542af896e0aba170c6a70f361d1433d42af855e14f4a1a8a4685831aec353834905c226dc31288c513021c5a157c275055e14f433394350581002635d86a706921d7c17089b70c4a009c46280088583290430c8a2e855f14f4a1a84d514ad0a961b1959484eb09d4500827506fe2962066c97b019909d613a851b286e2e5429e854d10be47948d594b7237e12045c34275810650dc54342558ac60dca10bcb890377131c2678b8483572d8c26a8b66819f0dac06741478146028453d411386620fa2085c0c1149503360858113021a273c2a58083022606040668723112607ec0a5810b0706051c83685ff08f217e42b986b10b4a1b9c4e595c8828f044c08895708227053408b810b019a152c04188930302044c0a3886d054a24d40b9851b042e03044eb41738a76241ca1a89c2828f152c04181810106152c449810b070641b41c195a3130a497c13a4113921a41b41c1867682170334391854b0106224c0a3811103f6146c089885d2346042a0a3c0cd029a020c0a3817301aa045c0d5851b042e2c2a0d5ca6909aa29b20b9c54b0106224c0dd826b070621b4ab84147829a152c449827325260be49aa813b1c3a060448682550fda175c4c840cd8a961d240668147021a273a0a3c0cd0a961d240b98083029a06ac0a3846929ae1ad42c4867728ee17e499a84f50ba2413a0d5c947139d051e2a58083019a033c1af8749054a162433b85ab269617e40a38258819b033408881aa819b020caf1851b03560334a6b833f0a9a19e45624275a936244cacb41bb928e565c18a827503750a96a4d89ce82e7152c0418893019e1d244868173022207ec4cc81aa82e7152c3a4890d04e6020c0a6813b2bba19dc0b9425587f22c7a0fdc273252605b434441ab930e13540d541bb928e0524acb94ad114506ae29d89ed286a2ba20b9c51b1336575a0b7d57f0bf905b60a98798828f5374157410b94e22c2cac689f0819f152c0418180819b2baca1b89ee81074cb40b681c9019e152c0419533021603340a3871529724f5c48284592b1245648bd913d1d8e01644d240cd82f205b4a99810b0332033c066854b0e9a0b02041c16d019e03340bc854b02e6104c355869d0d5a066429a81bb035607ac2fa92cd0bd6009c041845902960b0a041c54b2a720534438816f27661174306808283771ab43558367029e06ec38789fd03de000438e4173819a033c0bc854b0e9a104c0b9416d82f2033c0a3816c82e70b040cc416d8a96117413590ec819f033c066817902e607ec20981990de2152c65094b91352) (q (ReplayFast.packedGroup 6 0x27c26384cf0a7208a419b851b008a020411c812504fe03dc11585310d4a125c07d9226845714e40b2822b188908e628d8c2b189a08ae1a8898e813f14e428d822b0102027c22584b70279027e04f8c44845314cc11c8539098e08a428d8081024a04cc170412593ba2b24225854d248e0492114c4cf093e55c452b80810452030c0518c68847314f40408533098e12dc09e80c3188908ae25b8c4c8437313c4758c2c83ab01142af825d068607e41b1822b2bbe086c4d080bb1326152c56c8a591372059c24e85c7022e238a0b9c549190505962638c1e824356849b39590813f0d5429c898e808b14cc090817902ca048429c809f008a2eb4506854901022f4c28d83770186217c17f8bb882cb027c2638bc08187152c467409f824205e4090804502ca027c1a980c2813f05940908045010213142678c4d0e52027a0b2c16502420114040817306a6131429c851b131d05ce090817302f20752114c51b2bee24e20eac0810a96233c627417382e6020426a84c482cb0484022851b0102131429c8a5102c905ce0bc812082cb02042628539024201140bc813d9596146ca188938824314cc29c8165027a04840b98a9f0012221c56c851b0a9a217c8d591bf0cf24e3c2668ab682e7048429c8165027a152c28d854d10be47948d595e9127203ec04b817315b246fc6fc948082e7048409e81650102112c2678ad682cb14cc0908172827b04f42bb95dd02ca048456081d51c0e218443391f9101e1f3c04082f9047256e45538a710c2a36649f48ab527aa2b5a0eaca9f05e22b0209ec12102ca250c2bb95dd0a9a217442f91e503aa04f43d2893b1581075654f812591e22b02090c1d5027a24f41208111024a14f40908a590452133c2668a5728a628e2114c2291481048600482f9110e288c52081210bb909065238515080204f20eac533054207541dc8bc104822f4c1cb85190a7a153419c885f23ca0aec30a852f0a9635342d088568483146c15083b9178209049ea84cf17a10ee61cb853d0a2a23242a642a1927a110c50641d583aa24f41cb853d05e22ee2120c3970a7a0cf44c78bac83ab14f40ea8a4111c228620eaca0d03aa15dc5268a5914ae090451793d50e7d0906520853d0a2e294450c41d58aee133c526416d868e05b40fd827326aa4a4c45e40c38772123204fc3370a361bc40618081098a14e42a5809f0a5e1d5c2dc854c813f0204262853911c2163404f8ba68187020426285390b16104c04fc48d0186191c3ab885d10c21ecc150861b0fb21e948fc809f0482114c0ea865c8b73217c30a91e510ae24e42d0c50711dd163651688e1144d162e2638a288aef002c04045498a3214ee47b854c8a6b23dc246449d83f209741a1855f2bbe1272299c4c501011366ac6951b182113562638c4489a7511c0a6445d91f6295a22cc0ff0e31115e060844981be39540b3442da32e24e2212cf6b09463d7a20bcc4d0d923042209c39717ee2ea21e7cc4f045230fa1dcc33710be2d0c433437f86b20d54607426584ca14fa095c12b11150d062f48340831b14040c6436d8002249a19ec35506790c0e0a8883a84ff053c4e041258502049207bc0f704fd02660558098827b0a0409e42f5863a11220c6c4f903190ace2d08576819b00f42c6408181020bd4066853d06050206066808105ea002453a8a7b066e188c42f91e51a6e55220d5c3a3056503360d5836d019a0bd45bb83a30a360ddc297885f23ca46ac2098b94856715343fa896683570db4066808105ea00240d58b61056614f428d8b770a9a217c8f28b8b128a57a2159c51b001229d453f8a79066e0ddc1dc95a083570bd406682b327aa06aa1b6c2f506da13645c9436d819a0acc9ea851b0a5e0bd4266818f0a76153442f836d17290bd617a837f0a3614f4a1a854d10be479410795e485eb105c1e780cd07460dfc28d82f50a7a0024a1a854d10be47944d989cd012e03ec0fa88af1f8d105e20b837f0a7a50d41598345079e03341d1851b084a0ddc506885f10c247948fc89cd2bca03ec04b8fc703ea185439893e9110627c220bc37f0a7a50d417a8a56882710b442b42f586fe033415993d505ea50dc52c43cf879e50dc51c43cf879e0bd41bf43cf879e0dfc26c853d286a295a1e7c0cd05664f541bf851b0a7a153442f91e512c50ee642c885e86ff02044b9435b8c8e2a521a0c6db0e310cf61ad8bac84f304b413c42f1923623c2159c0811e6904ae0a9812a855f04540a88878847b129c7f341f5aa22210a0ddc52f092e1264236813587621b4a095c52f0a22101c44540cf88d2152409a84bd259e175c0a7872324ba101401595912852254c2188c43061626da040c081037650dc29d8302810305e406680cf03ea14bc00481990a9204d423484bd259e02040a2827912a6019c1d1959f2b22222c11e82b3253a101c0954081819a033c0cc8549026a4b3c23484bd03ea14bc0dd814f0e420204ac883b9285241344a9810f021210cc20c95850da6099a0fac7470a5e053c2a4813508d212f496781f50e4e101482641bb940206ec29d82f0837703340678a4d02f228bc0048a19055e295c17581ba855f14ec23482ae8607146c0048a0116fe2d842dc854c85e350d428d875d1481083e3198a408357133c5c940cf8a72083c0d5851b0266033c170c54d066e217c8f282c1aac2) (ReplayFast.packedGroup 6 0x25c14291ae8597038c0ed429b8de2076c1bb8179018f082c17f842d03b60114150829b05fa0b2c178826f066e1bc4063836f0a8605ac90087b1234607dc8ef880502421924106845f124110b606081da85930cc4a7094810cf218542ba918901f64efc16443858cde480c397432980ce4c32163c33706620b1a0acc0a902b20752049c09306510cb60ed80bf0151056619680a102b108a61fc8228841f0814050820e86c30d4c40a435f8b8a4d221a9c8530096521215dced10cae3b4a156c3b3201e21a214cc697035e180a148c62b052109fe3ad814c84f717e407385fe84cb0d1c13b869d0559097e03e95d10fbe39e212ec92907d60f848a7406380c6442a128c30b2a4d093e296885084830da41b6423fa8020ed48de89b684771d0c1b0422d882e311a115c455027906ae13f81930575053e02281da82871c1418140db962e2be45fb8b1080c3199453d861f157d01460bf805108be018490b40c381b608fc032c323062201e430a822d2911018618f929300ce01442878323062213f40a780bb06be018448795d513261edc12e920d02fe01e431f820b0c2a10dc11685b7245607b428680c303820bfc132802880c30c7c949800f00c2019412e842d02fe053c115824104f6050c1274065946232640bf88110455018612f81ed03ca05fc03c8a312bbe32642d58615035652741db947480a3143c27e844300f218540bf80510abe28c464c8299102208ac0f680610c4252741a9405186be0c8c221815302a20c44495802304a2019c1c280790c2a57543db822d08c252444de815302a224ac011806700ca014403c83d703922dc4a56844d257a00a48e98477091a08ec6528dc90b36164a11dc23b197234ac4588d78891b36b42518dc088c3110c03c861502a6054449580232baa1edc0a7890f0a1e518c26194ac889b0544282850b02a6118401144439256097412f817f082608ac216c7ff26fe19a2209c38301c510060518525085908a620681ed20da08a21e7c3db25710ee613b8cec860f2254a5b40d189020344917833a80130024183438f80120e3a1cbc0090c750dee00487cc86ef00242c340e38012038a1b7c00926e50d9e004869286a7002451e43458012137219dc00909bd0ce600484e2863b002426d43038012139217fc009184d0bf60048c7285e3002463c42e180122d7a163c00917c90aee0048c00854300246024299801227ea145c009171d09fe0048b8c84f70024573424f801229aa120c009160908e60048b44845700244f5422980122c8210dc009168108360048c4a8417002456941f78012319a0fac009190107c60048c7e83b7002452941d580122e420e0c00918b106ae0048a34830f0cec41241738fa2150c00641698e2e1d2a0b2c82b28b504f629687430ab504d63928727004d040605080a315c501b6296806c81fb03fc58940c780121e9a054c0091799021629383330e3e55548ae8e3906de201440386810d16185c30e87d9030e4794a5b80fd02020a2c36a808501521e043aa81f71202031c32281c0806f00dc0b44131a5664f5c2e88718801b0d5429383312aaa00341f4412585de201caaa40f78746518c398849281d710a49b040c38272262a040c51f27f901ee1b1929329fa0c7413d881f04a101b63a1819a808b0024036400b87ae01ea004c5330a72049428c8131066603ac092854b0102002402287b70e521d3c09885190016030c1b380f70a6614e41a3854d10be219c624880f04b60dd458582ef1856256c0b24131824a14643948081001201140fc80c306ce14cc29c87b7068e152c1e7837b0a9a185442f8a1d23ca353404b8233000253ac0ed809905321b4c28084c703e23112092c12502620d442ca4131824a146c0408009008a030c1b380f70a6614e43db854b185a288c17e820d1839049628d8081001201140fc80c306ce14cc29c87b7068e152c6278a2f0e4609fc17e94eb187e153442f91e5290e03ec09286a729ce15d415881db029a04c4127821f01b20bd427c820a824b020400480450f6e002c2a587a12ae103de099947c8187020400480450f6e3cd204fc723060605b2040c5330a72027c022808104ba0d0c0618519126d027e29985390186146407b809f008a152c50c8be9123e0dec25b87af17f2153430a8a9f06a2217c5ef91e5235609e409994b71a9a46fc07d80970cf207c4ad885010269030e04f80c301ee3024299809f27aa133c60340c38a6614e4040851b01ee027ca188a1918122fa4a8f80c317f103de04f8bfb098e14ca04fc51b0a6614e40408045013e08ac04f813d0a3614cc26680f7024a08a461c41258a5e146c2998539035503de04f8533098e14e42a48c44813f04f419b851b0a6613342638539008a02040fc8125013e31dc62e83a30a9a217442f88672346479440789392bd2025c07d8fc72b3e07d4aae86a90d36142c314898102e60d7c1a181790652075407b41738a961d3c22c821a827b0cdc28d85330a72020404f804502e614d409e822b84ba0d0c49b42298a6614e429d417394b250c44dc4125824a027c022808104ba0d0c29984cf0a3614e40408045126e320a092c533099e14e404f81731899027e04f8345008a0d7c040825d058e14cc2678539013e0114040825d068a011452b851b066e153442f91e5127234dc04b844d18d1027e29984cf098e))))) (q (q (q (ReplayFast.packedGroup 6 0x40942e886c080ab132400189191cbe0f0c09380552056173c00186f11cbe0fbc81289a5205a169c966952909720b82093c1c91cbe0f0c02a902b000607a472f83ef204a049c816839d08fa206441f8344824f015499a902a80ab086c001c4b71f82408c00182bf2019000e72f9023096a40ac0ee83eb096e3f0402a800300161ddc329930b2019000e72f84b520560fac25b8fc100aa000c01a9025024e12942404127824e0ce225ad0231cbe12dc7e084b5205e4b642618339108a194c37b900c8987397c25a902f06f6409c0e0902503ca233225ad0231cbe255c72f83c3096e3f040f283951cbe01541f79025006a131c005902d0ef620fc25a44b79cbe0f0c72f84c3204a070425b902b07e201f2264ce5f00ae4032261c4b72056397c2618e5f096e40ac1f783c38786409a261c3e12766409a25bce5f096e4094012900c896f397c1f583c30903409c1f6807c83d31bc40f441ef8a8a49720f4c91903d2127c8118703259a40b20f4c1e92056086c8158e5f07d6408c0f7817f03ba27b458a817b066229b41aa807d08aa480459541e9a05607a410dc705204507a60f4896904350f0e1f083c3201a074481143c387863f0481188b120190f0e1e1814b00b23df4018800b0ef620fc261902d090212da261c4c91262130c81283bd047216a438581e50bf112d619c849f25990f0e261902507e60f0c2ac9030888306f424743c3878612947e084c92056408c0f7870503ba086c80684b510ee0b6c220814b1ef912d6453902d0e1240c21e1c4c90986409402c902307860fcc815870509990f0e81883bd047216a438683c3104620fc19c83450e0611dc25a902c87870f0c2e5900c899b16fc19c931d078512d633584b48987130c264d02f122a0dea263c47d073a13169188302898707941de839907f24cd4816847d073a206441f84b786061c0c81144b5829e1af21b1c01d058a212a031c67f094a018a114c3630451124e15c829087cf123432f40f7874603dc249840509d5017e2e9805e87af12d424689ec838b14a40e24231868e08c21a2c3d706890ce61eb8338873f0f5c1cf431d87ae0c72181c3d706050f0e1eb83c283830f9c0e044b58bca07021f2c3e5038101ce03981c080e301c40e0449d89ae070224bc4d10381125626481c087c30f840e043df87be07021eec3dd03810f661ec81c087d70fac0e0448d8bc2070222bc54308ad083e319820e85330d1c14c414387d6050a0c6c50f03190bb629882ec86bf01741af401785be005a235c4b10ce1068e16f95c8832f068c0a741838306065a230c52710ad1176007859e85eb0c3417a4381826a0e02229c5a91221113e22984ed089d09f6967846904f9110e257814c886f4ecc0a6442da49e18d439c418f80520664a12818e825711a450892cf025e04aa206c6d712f9100625284a31fd10efe2e787a2873711540ed43979fca129c86f438d8c5e14421bec3d504710dbe1fc823908aa34021aec53f03810d0e20e925c865b1014325430193f2501421e84bf080a1cea17fc4af096a10c2107c20f16fd0bc63238bd085db1a7c235427b84f602e2170c1e510360b6205cc0b907fa070216fc52d029d0396283847101ca008a145c00123a203a420c925c806f00dc44641738bce0d54172817284f30efc0e0425d88ba293211cc3fb04ba07020d5c40d0381064e04888d8808b01140c9805105c209e411c419384720a040c982ed051a0a3c02881ab0e8a53a4145427983260a820afc52f0a4e0cfc8f291ab10ae057ca4085071299070613c81c118710a5e05194f6838305fc0e0403786aa235c4028807234600da142c70521a909e613c8ab7239e28e201bc54306aa00dc9ee427982f60702136c26d230a1be48c8426d8dfe1bd48c342618e2a1cac38c4229a9d605b20dec4f7231906e62a28658834f14b44da924f0d320c3c4e24147828e1a544ea40c7876e1a3c1da407ba37a16cc02f8f3b080a0eda035c36316a50146165817926b601ac14d817900a207240a781db05960d0c03d81f906de082c9ac842c80f701ac17f80a900a2053c0de906505be0a82035c35d02f201440e4814f03b60b2c9ad806b03f20a8403d81f526b208640fb834d080202ec4d0407b82f2082c03582cb26b6076c1a18c490f160c04165814f0e520e5c0ed806b02f24d6c1ae82f103f201440e48a15093a17641d88a89296208a2035c17904160b2c0bc935b065a54b4054814f054201440ed82cb05da07c43a284f103ea00a457f953e80a308e40288179029e076c150820b015201ac0fb80a311e21ea43c6838c80d7053c150833700a202a40bc820b04c2076c165834300d6031c17f81f10e8a0a140fa406b80a202a40bc820b029e0a84165837d01ae026483b87b123ca19bc17e82790a5e01ac01180af034e02b414b406b84c204dc0f282d905a607b40358001035219cc18f870d0b9e22cc37289890c1a4132028c2cb03b60df41308179029e0d0c21b91b90c7e4814150820b066e150c2a781f700a207d462487490f6226742b64051866e07e41a182611b2a014424a91b903c21c8c3b1834d04da415c3188679223e54742af839b0322025c03d81b910c6568221bc2cb03b605e4063836f086e1e540f8443782f2076c130820b068610b617f94ab03e90dbe0f8874505e307dc09481f4850b149cabb86472bd6) (q (ReplayFast.packedGroup 6 0x11607e81810242053c09281db011e04ec028845f124209d412b807d03ca0112092c121011e13c431e85df287a1cc422f93770c964392090c08f0706047607e8180811f0b2c278813b0a8a04742948439259e4f7c0bf86e10dc620340a681110eca048435c9421200e07ac73080b708b6481409282d3252e0c640474125863e1f9c047c34304d206fc0474121a49e0a4422d411d89e204ec0a6817f278604740d580b90aaa0b6437086e3101a1dac95e82a7055251f499381eb062e0c6418d904d031a119c2558571068a08cc13390ef037e0f5a08ec11d024216c426041218b4e17442fb411d8a8a047490c82d9257a494c248411d8b4e130425e86e1092213dc2164119814e2802082c35511e502167fe84a722c90036198800d010a20b450c40858662076c0bd89dd010a28041a394c50a9902160ed817b0a462772006c33303b60dc471c800d100e1a3450c94c502f60d1c4ee8523140100360ed8a4706660dc44038683149a0414102817b13ba1504042800c820b2544500410383b6040c52c81051446047408c410586aa0ccc0ed81050fe2201c3418a46823b149c2f38a19068e09cc46d8de1024a27c208cca5903b628040bd89dd0232288c09d852713ba179c50c827306aa14748d19297044d04662938172820705ec4ee40c583b605ec500817703b6277451182e506a2548452088dd0e461924404876d101647e440391df100a1fa42a2832f02f22864081826f148e0484095848d0d8619742a1864110ca1c1c32187830232047433e8687018a060c3b3829482f3076c4ee8a2305ca0d44a908a410a5a192440591f9100e479406a8a470a424574ae5809701f605e430a81a30a8614bc08b8559007710f44fc843b0426101401d848e82f3197c2ed848d0736053484d84b9047105de50081db14460b941a885452a4205dc0bd8a4103b61924404876d101647e417283510f7e123432e865f13ba190c32086150a864c54929852f0f0619e450c8119023a0314383894b0d8a060a0bbc35111ae2962047c08f13c105162cb819c81fb05e407e837703b503f60bc80fc826723fc0dd40fd828a076c165838f05ee08340a284ef0a6203f409981d5042207dc16c8d730dba0c34148874082b3056415040fd8d460d2c3a0862701f905161b2813307a205dc29b82cb028a00a40ed8179029e0ddc16b874f058e083416c86dd0e120bf415084650cde47943d6880706e60c142798d7303ee0c3414889b687a30b2c05d81db02f20ddc3a78133041a0b644ca870905fa07dc2909057206e07521cbc3bb01710e3624592b08713024c1c6435f88020e5a10dc4190096414491f41a187121eec302419f8a56209a0b0c3d121f901562bb9138808316ac02a807d0b5216942d385f30ade07240b09111226a45bc853804127321ee4329819f056a3d9490281a0833f015410d4161a40a16ac02a807d0b52169c2f9856f0b1e072410d82b50ed64ecc28c8161033e0a1c0d08f511ece10ac7964287838239e20d0c35f03823b020cfd08b226e0d7c7ac41618f8e48b40d081610f8e48b492682050342067c14383d183823a6a143c28f2baa3c6210dc5a90be60f620b0c16121f901562f9845f0ab217cc2d484c300aa17c42f9845f0b4a169c98a85ab0b5257bc9d988530b1a01c44e395c528fa086c0e0847d1d4a1c0c521421ba12a440c38182bf143d01c62c98ed680ab16a42f980550b163a140e0909480ab17cc22f85590ade17cc02a82b50be247542d385ab0b5207240388ed71d4a3b4c7578e6f1d7601049cc89230f7101c6038821b22960f748b1421b80ae086c881904522624e643dc865324fa4a8c8a682b7050d086e02b83dd22c2443482585c504364e6202ac5f10be647542d481c900aa38f40e08f5c80ab16ac2d485a707a201c42c985ab0b5207048819045229201549cc43d19d4a3b4c76b8eaf1cde0d7c02083d08b2707048a5458d9ff2070472d44c389860f840e091308b1717cc9b143638b920d8a1ecc3d91d520f8489643d983820f647584587a09a4f5a2bbc1c11d8515d648890510adb15bc2afc4fd00321daa2a7c54b09751536403950a8a971c3411c4549872a09f2149cfad0526455229fc29d187d14f6a0a87fd0cbd14ee1aa852e8a730f5416a45358e8633c2299c369124914be198851ba9e20952049c0930a21146603e935700823aa228bd0391e0913f62b883af081513b627e84ec8a2b1b7c09d89ca89fb13dc294827f030113b67bc82dfa27a0704763427f92a605120b7c4f7027613d40a784bf0dbe14ac294827f0cea0b7c2aa80b9092205bc0a7852902761554295827f05c105be09d82732b2a070c18581e302dd13ae36f89ca89cb03ec1c344df8472156425ac4b507c2137a271c66b1bcd137e75d83eb22b5137674b83e121c1136e18586ec89af3fac25290e089ab4a6400544d19e76432a267d369052d07ce0f984a709463fea266c28d1f61132671a83eb1e29130e75783d91d7512de76583e51d5d12d676583df1d75120624086fd0dea3d4a240cf770e063d5220ed4852b8222421a2c08d06890f0e0239364822b180408a41938a5211a49ef81930a210e7675d84a31db10d1620e840a85c33a340e090d684371ee432993b083d33a341f090da824f56140ed4055a3760d7a001ce5f00061bc402a83eb07c20704815807d204e) (ReplayFast.packedGroup 6 0xb341568723020608e405c812528020bfc97942cd855a1c8c08195a9047202e41668291078e0e9c8b482fe855b040c0bf827f03b608cc200874a852f076c0a991f0836b09fc08181db046610040bf927e8207040c0bf8c3f02fe040c517804f032718540b2c297105220c48d187ad02c9061e0c9922a8207040c8e7804e8207100452b8103148208445008331009e061c0da814d01f625748f28807050628620dac1170276150c1f482e51445061e316827f03e208cc398840101aa539c1dd827b0c5a035413f81f104661cc4a7383bb0c4e1cd42009189034a09dc158802702960fd415641038802040c52b404f82f62774027817b02fe185455a8ac1099e547a027c17b02fe2ad40bd89dd0822076c1c2840102fe09fc20185a50826061c1e283c726064cec20e84bf009e14441a983190646485c061939519ae0962027c14b02f6101c21186cb1266013cac29545036910762008403070a10442d2841326060f1c0c381db02f6185413f83d5029a1074288840708461b2c3448dd3153e0bac56b441d8ace495a209c1db04fe12ec1fb8931083e10d41d3813508261442201c27f03b608cc200817b02fe100a209c44d19a1104613f8385080202dc1d08125086202e2201c74b0e6210421d0c27f01fa023c2174385880205ec0bf861504fe141c284850b08d211bc5648403082601141c2863108390e165648385093a2b521c2cac925fa0e841c2809701f60d4c07484d10562127454e440382f611a456484010c2a09fc20189dd1582104429080a30bb614f2209c1bd080205ec0bf8413027610ac318874a885711a4564841d93ba2ad4543856312ed104e0de846f080205fc1ee82910e9510468878ad6880726c44b681f1046510060bd827f027a100c56c8403080209fc09e817f239e313a201c403080205fc30a83a1290203ec45691a328f21362201c17b02fe185455a852711a613c42b1440184fe04f40bd817f0c2a296419fc33f290222e44078a2f2a1627721fcc46906cd0b3611c80b90e4609fc1ee83a7078e0a448b482cc87cb3d8c1f58e3a87bb11e4ad443d79f361a147f343d182322902156c1f1055a02e41cdc0fd011e1faa048c27f1e750026048800882df05bc004403b807600220cfc19f0011093e1278008871f14d40044377a45200221b8c44100110dbe2478008838b07140044367a61200220f7c1ef00110d9620e800886c30dbc00443538d8e00221a8d2fb00110d16448800886874fdc00443278f7e00220dec1bd0011031e0638008864b0d8400441a7834e002218fc8ed001108ee11d8008862f501c004430d90420022115c22b001104f609e800880db01b400442fd8d0600220efc1df00110bde447800885af26d400442d388720022165c8f500110b1e25480088573214c00442a9a90a0022153d2e100110a863b48008853738640044295a51a0022149d2ab001109fe2a2800884eb14a4004426f8a8e00220bfc17f001105ee0bd800884af1154004423f8e860022119c55b0011088e2ac8008841b155c004420b8aaa00220fbc553001107d62a8800883e314b400441db8a5600220eac0090ab204820e1c3eb07ca3a220ddc0090a5225e20dcc55d001106ae543934f15b1067690d92d08327096c0f6418d87f206aa0c3c5a500fd060e936954c82b307e49f591f2829f137c0044133801215140c940098012076a07ec5ff008217da071c0870b4e1c5206fc1d70005033e00189550396075c73840bfa38202a600792d680d745941f08ed880a30fac86e400981c603f41058009019e150c071813300a203040ea80a1206e037c22b84e90f12045c3d284510c7e01aa004c0a90266038c07e8237017e035c00441338826033a071c133019e038c3a2829b03e104ce06780510265002632880091e9904ce0fa934f03a9033e10680e306d61d3c0a7836b058e1fcc07e80e30ea20d9c1b98b99100e47940fb82a10cde0bf406782f7089600a40ea8159030e03ec0c181330932117c93482791c2a0a4c03e418385ee3f1a0c0c0b90b4a09ea0bcc0670d9505de3dd800a81230244044840282eb1c9c19283270626088c2084049809205320b7c34b27ee493c49f866b12f9056e1f58e8c824f054c0a88022823b4abc2494045823a117c0228559023901160ad811d08be0474022813b111e48a442986e30ed605d400c8127083202dc0f7412790a652141a98545016e049a0adc11d08be04ec0b7815b09be130c0b9d2f3247d056e0ad876a82df047402284f1027651e495e816f02421da40e1416f811e0b62090c4b707d607048a0411d827604840b9811d0a8a10e40dc84410ab61b8c295816f0ed613b400792bd018e02e208ec11d02e704840bf82ca824313c409d81210982023c11c412182760b6437184b3095a0ad43b581730241049e3ad83b709fa4142090c125017202dc090843312110486090958503da41b44f8412189e209fc090855702fe02e43718045057204ec3a5812706962952093c26b04ce07ac9938e14824304840c08383024d05ce278808e8243060402895d4811f17fc020920a808b04ec04780b7008a15142ac8121111e4f7c371876b001e4ddc03dc0b900f604966fa83eb1951048609d82d9011e048439980450ab21b8c9bb81250ed602e4007823e824b023c02286e326ee156411c4121811e01140bf84f10e95))) (q (ReplayFast.packedGroup 6 0xb8c50f42b594560b9c50d41018202277a0d6ca4f0fd9046e0d6811a855b4c2c15f82f2853f075405c4289880a101c01383cb0045086e13f8548839f09fc11940cd84d61fbc134409181220f8406640918122032c8a840cd9d7e032e04880cb044603320e6d4ad06c903361f0915e8197088c76840c78436114a048c07f0122070475f4091844601fc0e08ed080ff031c048807f019a07340e7883d2162076c065916708320acc04e828924d2063c253900285131724065849f04fe14442579003058a00743e492ad10aa24b42bf8fb7278645fa0e7c1cd018e024403f80cb0ba257bc90c93b3001e48fc0f7808726050736048913f0ba24ecc7fb95ef093e033484780c703b601fc06580fd0de2021c826809d039a17ec0e483630cc6450c3879146839b16ac70f90430cc607341b1408784fe10342028213010e009a063c09100fe032c063845b2269031e40b827f053e031c008800f0ed60a242b783b31e760c9203fce091baa16a403f41a7934e069a066c0911d5a3b242d485d1019a32b41db40cd8b5232cc06595ef2432003c99281ef08323afa048c0cb0bb60fac7568cb31d7e033476693c31c9202440ed84190566027473e82ad093e09fc1458511039e12bc4528e58812316cc46383b70022003c40b82890121033675f8cb30196033404e803980720acc2eb93d7053e1dac00780c68567076c20c8586819b3afc65985db0196198c06681db083239f4156849f04fe0a2c28881cf095e0aac72c42ad831e49a42538e58819b1bfc65985db01964744734880308ee073c0668e49102e09fc14f42ab8de6079214fc5750eb50a6676383e122b10a1e196843c83cb198c1b140b3850e422a028c0b307c20142059ce8b07be3a3a054c1f1249d020e111804f0152053c11180b323aa020c8a983e11d81020e11180a9029e02cc1ec80fd07b640542ff808323a21cd44d78029092e0bc2059c0a904460f64904802d201e11dc97491d1029e169428686f1047e1c3c1e781c900fa05340bd8947056e02cc8aa83e11d8502ce0598fd90566198c88b40a9844602a403d80b88153088c02795ee80f701ec054921880f7079440b80b708d209fc13a81250a2215b41db8911001e01ea0f2cf7907660ed42b78cad0471077e1af8198836b17fc186826a80d706d411185cf00d507160bf8198836b173c8ab83e11d8906c613f893309620a5a02ec05d0f3d06b605984cc834738749af80ab033d05062ff839301c622aa099cac90182284a020c04123620e5a020c1ad008207aa086c08b0207174407e408b8206568c081808b270200ac027827f0266173c3e29529011e05040d1810c826705ec081808b270200ac027827f098212ec9688117027206f4237813303621fec0de874b03461ccc28581b506d209a432880d7069a4c1c17a85ed10f60f620dac7fb04b617fc1f1827b036a0c5412382ab053225649af41b583460d3412c829f2506180a0d8c74b03461ccc133826b03c61dcc1558315036206d42ed941f038906d644481b5101e048c5ba41c58c2609642f6949b247e0f620dac87f1102468c8f284d91b6e2b220d8ca01020a2772099c2811d1a4324835897121d504768638e8b20d225c486f410d82720fdc084c27f09621244158935f052e4262081c08b04fe052c26085cf0281022e9c0802b009e09fc022813b0cea09cc1b78371098213dc283850b28f204341fb85a907020eec18085b50e964a5c0d1878703ca022c32893a8800b14840028484815f512c021407b84ea0714092801112dd00ae234827504fe040c08e814b021e4b3c1bb85d7005602dc1d0812500f6413405c855f064900ae08e814b06ee09fc96785d7021e0424088810305a609d402783c7015e054c01580b91a020ea409a8133209a1d2c204808d0e52077c013864b10920d2c33083d11ba6279c887807d147e0de478c402b82a6175c13a93bd05721584391890300550476081846905520d9c08e83ab03624ef416383770b9e04eca9441b1847206c425c814c83630aa423483670b66047411c83c5026a0eac169827f05ee24cc0a98f3b081200ac3a5411d88d20d9c154810304fe02dc1d081c504720494008800f05123cea081c46904fe040cad082a906ce02dc1d083b1025608e42eb807a82070b4c234827504fe052c08892cf020656441d180f70ac202e2081c14b06ee09fc96785d7021e0b4c234804f016e0e8403d8125056a02e40f783af080a009c903874b03be0c2c187884904b227a4872404f84fe100408181b5009e11a4ac89429016e0e840928430809f09fc08181db0466013c200817f055a1c8c31886250c560b3417f83231402041408b85b508f217b40a6811d028211bc1e382970d1206c40628a5686470bfc1668103055a18ac31286310e4609fc0ed8233009e10040bd817f064616d423c85ed029a04740a0846f09b20f1c14b87b123461a248f2880502462522191c04f0a86030417f82cd02060ab40da840102f605fc08b813902760c8c1bf84810a7631321bfc2ff02060ab431584b107aa104a191c62b0c4a18c439181db04fe1b2ca4d844d0a2211bc2f6826b036e033c29d8b1885ff0b3408182ad0c6206d4027840102f605fc022839b011e4ecc08b82ff0646030424083d929365002191ca01020b150c0828a2e85ff295c1bf85430a7611ec0508b72859b) (q (ReplayFast.packedGroup 6 0x3874037823902fe21ac4df804f0c62173449885e9033248348da86b6807f018c000806f0392033c03f922b1c3a05ec93380d702da053c074922b02f604442ff803f039a053203fc07f00a1033e03780cf00a2033c031806f039248ac0748e1d110e03e40e4922b1c3a0d1c074817f0e9606cc18a823926ea03340f440f981d2072491581db046636442ff8238819f018c03781c9019e48ac0748e1d0446053c2ff821b0781033e037807f8446130a035ce8b09463a52031c7e300fe05fc037806300d606640e48257028217fa035c07f04ae01bc031849f0645018e0e48257072a05fc2d485fb019e13040cc827100c601ac25384a303963f4a067c2570392109c20c84290bfe05fc0ed87ff019e06d4135822303ea052c98089170c060c4c21f407f80de08e412b814e80df05fc03780f9039209ac067406f80fe095c0ed814500de17444df91931302009c127825706120a9a037c14500de01fa0a2c0f900fe0fbc73040fd83b6009c4df847281f3072403f80f904ae076c2e883ef0b56009c202919309420d4a07cc17f000201fc12b81db039202e41d183a5074e48ac70e866920da4db406c8347042a27e44139405087a257c1ff80270baa175c1e283c90332426440e884f069e09a44cf8e65048e03e408b80fd0456047c55a8541189e4e744208c44823f0cc41b98805100e468c9ce8de115b103f60e4819901fa041e6e98a63273a468c40289f70df608b207ec2b52225030e110821f052502ae0138989036d01fe00a829f002a57bc2e8807f028203f203fc0150392055c1808102802b072446681c900fe02ac2ea92a52052005400780c3020e1d6408f92052649047e13f83af113211a409a8432820f16dc074936d1131030e952827f1cc219a414540ab9cc202ac20c807f0392000415085b7009a48ac0db8989004e175c061827f03de284446840c382fe22740e48269019a1f9c18c81f5039210648288f3b20f902ae03f81c903b602ac12f85b7009a48ac0db80e926da221c4fc940504660e0c6c2874a815707244358e6080ff01fc21380aa80ff030c872839900fe088c77f40c3818616dc4b440c3a052003c00d92a504fe2cec99282892166497200ac5af002902ae0ad90e280cb04d41d280b680a30fdc1ec403d961e0c1c53340338de2176c01e80650156014406180b901b6000c4b485970066051483540dba456013470e85b726be4d441a3829502220b2c6c2846d28120dfc0a640c3844600f405583ed00a21bc483a802521b101e630a93d908ce01e42884051807a02ac06185db00a202e2061c3ed1d1902ae032845b02b5019603280ab07d63262055c065023e056c2138091007a10a42ed80ab193638cc15980c3007e1c5a061c003045e25a41048aec81570fac032c11f03b600f42ed8257074e0e94032819701b609fc1e283c7009e13c435d9381026a030c144802320da4134288843d01561c5c25786790efa278c58494e515b9036e2ed803d023e0e940328257193a041c2eb88370036506c6c680db03ee43b206dc13503b6036c28892070385041e0cb828104ae327437887190e2e1a7410281f7020e36046d08c990fee3562083c257074a036c1e485d50386041a102cc9b1b46356c3fb8d82820f076c08388a10299070e20f90e481b7076c09a87ed004e006c202956e80cb047c1d283a70bb600f4836825702fe32740e1823f01b6019427881770e2e0b6435f80690af61fb20e1c257193a076c38c81cf02ef0f5457e8836828b170402b84d52a99047e2ed81c300df095c05c4053894e0aaa028c2231d2d00f62ed80510472095c0c6803d009a48ac111805326a21c6a029c0530bb608e4111817b00a2095c142837080a7176c836403d8bb625a400185db00a2063411c82b7040a00f4745803300de1f0416d94570016001c0298efb07863d2201ec5970bb601440bb82f5028a01bc01e8e4106c2047c74342f58b7e48b4439954d0e0a3a1a0bbc03300b205dc03742b78bb6014411c8257016a0404143c2231e0508f611e90ea82b3297c53088eb100e4794a8f866f14ce0e8c564406582b2013c8728159009e08340bd82390baa0bd40328d49050d01960ac82f50472175410681f7047e02e491582b700ca108490281352422413438b42f5817248141dd42b7817248acac2896913e1056610681f702f608fc05c8239056e481419481590baa48ac1dd82870652175498686510c96575426d849a82b316bc55088cb2426136c0ac42b78ac6439430a82f502fe0cfc15b42f58c2a01e405c85af0776107c9088aa1245608e46c7958521d225a400182f5055e019c1eb80f502910dfe034817b02910d361e9801b283506c61a6810f04fe06c21bcc17f18990dc60bf8a6d162a27b44c68b2a86df1c4c1b9414786aa051a1b3c9f1028f2e6459741078d7e041c3448475052d018631c814700c23c5a1b2c5732b590d3613f83f9076206c60d8812a865b2cbc05189f0864b028c560407b817201ec11c432384460484187d5ef098505060e4830f039207543878141063b4ecc261430f8446245a180c35107b21744af793b3010d0a6e0f8829b10a209aa053cb75014e30fa17fc7130c3a2b6217ac43107750bce2a18ad885e30c74918839e85cf3c3c1f08e34859b01a48e042b992122a5a015c17f00550ade52289ef0dd6285a15ac2b505de) (ReplayFast.packedGroup 6 0x45f437e911880db09bca4d827f0a0a140c73281990996311437884ff23a646e458c81bb0b11016613f81990a060164517806d06f248845ba80cf0452105c37481f703ea45f2067c27f145e516c3d891e503322fa44a483370f7a30fc06c849680db0164036827f145e516c3d891e5033213d427f8be912920cdc3de8461187e313c06c823f04f2033c0fa915880db28bca2d87b11b22065c622857d189d016613f8199020e016407c8a410a4a045452b806d14464ebc348860705c61ec408e8a1880db09fc0cc84f5001a296411f86a3062e01b4523857908b217a424a4115820e03e4520805904fe066429b850309fe230c51182291432132c14182eb148e2014403880902260cac3d291e50eda1cdc4ae832d01f6178c46a834481f30164083833104fe066429b8503022a048452b88c3144608a450c828305d6201c08991e501f1048613f819909ea13fc2258d8514b2286400686911445045613f81990a0a140c5238521022a399451184cb275e181c1718a570f6204764f8819723ca46ac1648a58822b291c4e484cb061a295a02cc107066209bc50081052af2084408b88071482479407480d900b214841604107866214dc7c840f9822e03ae06c80e983ee001206cc257135503465d681f52535033e13f8130810b009425280848127054c04940cb82ea08a2063d22b00a1023e3658510810f313c29f8c44806700cc87740758066438a038c1d500bb0c7400240599592472452340538efe4712025c57b007d00e62e082bf03064aea00ec4a51ec10016002801585320b7c06c916d07d63b1a002c005002a12d400e8121016e00e200eccbd07d6384200ac0050242009402584a7038a09fc26084bf259e11bc150818501d6032c00a91bd001e40a400e82bb1d9500761f5905b1e3e42d42ce8209027d005602584a7024209b400a801c80973b641f59186803b00741f58ed71cde393c0be80d0803b461482d8f1f1f72082406840158eb6005400e83eb216a07948c2401d9d963b5c0298e84800b00141de84c3004a12940e2837702e500160128005003a130c025804d1f5e412c02e817f03320214047805907290176012839b09820e4c02cc70b03921a148b1401d800a003c90d400580b200140e0830f04fe127c26193b91c7a040c2e880b7004a00742d3870b0bf64b3c10989cb03923a1476c8ea50de201742e48281079a0abc727401d83820c3c13f84c30206103424f8cbd0de2174405b802500e211f419d88450ca6116c0ed8087007e3a14826801d1db101662d492d7084e0a5402c81030736023c042818e80b348fc23b85a9052a4b5c21380b7004a1bc402c8df106ee063c04283950e1601dc0e4916321c2078c0fa90a32096031c3ce819480b34b5c91f8419278a02dc9dc95ef04fe09f40f780770dbe558c6be82bf1445001622d84c302061bc49dc8f5d004a3abc2e88ddd016e076caf79095093e09fc043904d081a14448a6803f08c6007416283630f921f2c33192ad107e0b6c223833b00ea0012012cd311a5e4004012825700b240140678ffd0ba2486c08195ef001e396c13f808724ba070491f8ff8819f4004012825707c2396a02cd001004a095c1f58e5a804b396c0a68059200a40040128ffd031a340480486ff019e342c7e540cf80b240148008025031a34048048ffd01d2033c45340e980b240148008025031a0a8423b8875107e050c7fa40599cb6400422d8feb20020fcc7fc83f102fe016407493352012131c3818ff481d303a47fe4059a0020fcc7fc803507e23ff402c81c903c6002c7ef8ff51f961de44dd85a3245a08dc6b1924c81d3402c26084a30331036690c95ef001e0b4c91f40259fbe396c1f58e5b07da3fe401287051fe9033e0ee8ff48157413441b40999d8a395c1628e7880ff48f42d985111e760e2a037c06f007e07241b28e6080df00fc2b981c904f60e9c2c0857b1c3a48ac03f826901b24db410a8017280a01bc8da832680ff00fc0e4836520d901be2b981db01864db4435821d245610f4287948a80d73b142518eb080c70b1c0dc90c513f100fe037803f04ae014401f825700de08e401f80630b6e072470e807f24560134000806b045202aa035c06f02fe018c2db81c91c3a00fc03f809904ae03f491585e90116173c2e6806b019a27d4ac2897504ba43d2035c06f02fe00fc12b81db02f6018c2db81c91c3a01fc04c80fd245617a404581990b9e0d3c1b4806b10d6501411991b520ae4eb40a68117020e0ad412e9116813301fc01f80630392387402685b702f605fc074809906d202ae12b8651015624c416c812d026e256204cc03f04ae072403185b701d248ac0268651013202ac139893105a9026607481c9007e095c03780630b6e4db40bf82391c3a01fc04c922b050201340ed80cf0ca224cc05581991262047425190ea81d3018c0e485b726da00fc12b806f047201ae0318001039248ac70e822900fe0264140804d0b6e076c01f825702fe01bc067893304a606641f193190de20474035837b21a6074483940cf819e066443e835e819f073c1df84c080ff00fc1d1806303923874915804d0b6e095c0bd817f00de499c06b81f9047201fc0d180d323d6033c2b480e9049a02ac498847903bd03a60a688c10229033e0fc81db087a08c428782470c0252b203fc03f04ae05ec06b80630392)))) (q (q (ReplayFast.packedGroup 6 0x4fc86c406da6fe1e5c1a380cb281209a438586b68037003402c836b0332045c22d85e90bde04d42fa85630292103c010835701e603d40df851104d6416452d8107019a0c2c128811f0f2d003e006836b0332045c22d85e90bde04d42fa80190036003c48494ad026e06fcab1856304d209ac08383670b1208743cb811f07720c5423a806c815b473c00640a786d609ac1438efc810f147ca70403f82fe0de402c803f156a021c11f80a7001a001408b8b750142115a053c22b014d021e18680f9047e03ac30a8165001900fe55a8c4f001a04a407c934f010e00fc1bc40a9805606c41118104807f00345ba803f159e050c17e80450f62136201fc00d0d7600fc58c88db09b21ec48f291ab296e25fc8df4087801a04a407c934f013e021c00684d90f62057c2be8c44810f0164006812901f2076c9a7809f04660664054808706f2152c0f9408780b2003409480f903b64d3c04f823306f2030416c821727ae1c2438686d91ea23ce47b48f2d010e3d8c01f868d055902a60068059025203e40ed934f013e08cc0cc814b026e04b405487ed24d220dc2bd856f0ba205040a1847502b6008c43882968153045c11c837900b2003409480f903b608cc2a0934f0e1a2dd4060842502ce035c3d880cb23ca057c4a4409f8332088c12b810524d200345ba80c104f23aec7b0807301ae2c6412d90e080b7253c0064037973200360be800d148e00dc02d83170159016e02d8a56801b016c52b8059001a00dc11f813d032e116c04f80a9068616b433c80ad020e189c2f484590b322862056c00d07a1027e01b800d14820d2c08c403782f600341b58a410a4a00dc4ed861d019e234a04dc60d0c95016e0bd80d906d6033c0068a4104222804089805b05ca0bac511809f1431016e1b5800d1482277406280cf0422280408980d900b6286404f8785144627c4303819901aa02b202dc6f106d6003452089dd0df6201c8f2895d01f620243b6880b23f220148d180cf066a026c1088a0101b223743378a470a8622ec3c1811700b602ec3b3811d149a230c511818b031227c208ec05900560fe49ef83ed08b5044e0068a410a4a1f0c52c40d9866205b2062c00d012e290419a836b02f6033a056c01f101647e42f182ef06960dac0068a41247202a4980935f0446145a044c257028202b4027843a8103008c4ac8089033d00360bd817d06d6031450c89dd0a86033c040800d01b2295c1758113022e04140be8a570506202c8fc8081023a03dc1118a570056125c52640f783b6095c1d189d301ed047604086150c5618941f382570746039c1768026820b0164193800481b301640ed823b071e1a9406c823f027a0c44312871b083604742e78380801b296415e82dd001a288a062c9dd02fa00dc0be89dd06d602043b78a0d032e221c52b8a01020a045c9938a23118603540cc408182f6291c0c1817d06d6033c0c28a01010229640c38a572af203144038175027647943378180830f01640be819704562864022866f144647945e4418593ba05f41b580cf148e060c29081850e460c3469d90570c620d2c52b876f141a1d8445d8117044600ec04b88bf05ca0bac0a68a2303f628620c2c9dd02fa00de52c88dd006d060e02c818304ae05f41b5817b019e29344ee8a470ede28343b093af1176288c08b93271392132c09e8a568307291c24a8a4c83034c9c50c417d82fe28ba006c00d14b105b60ec816c82eb2804197836b02f6033c0b6c373100a468c113416b80b2011c21980b082d3058c28d415b82fe05a20abc1871c2905160f881a68077076c01d414384ae0a7201cc1d30071022e0bf808a821b05fc086411b8322046a0a0c25708b904fe0eb81a08263095c64e4121898e070208ec23f0a250456256834c817f0fbc05f410783e2066a07cc17f187d03ae0f8864c81d319b41c640d9847e2eaa068c2751e7d033e4ee8355145d01b602c83890a22296c3f3405982fe016413789dd019e09bc02c806d15ae0344560953b132a2e64108951f152a02ec2b18a8723ca062c403801f14e10346036826f00b22b5c13f81990a02125c26582571592518c14e83a315b20bb40c084150171033e1378059156901b602c826f13ba01641378ab5019e0164137850300da2a7c0cb8ad903560d1c11494c506b62a542c287db100e090a036c26f00b2033c198827f03320344403883506ea193c1b982e9152a0c14538806d0356062c8dc825b017618fc5b8835c80db0a04137805904fe066429b80d91592119433787ad09e62b04186806d0929036611f84f509fe1a941c781c729724bba068c0cf0662016413784f509fe479469b866f15822b242308ad9047e071a067c33100b209fc0cc826f09ea13fc2b182551732201c40591e523f22a9c56080cf153e19bc16e8ac908c2036456c80e904f208fc3f083d52219033e02c826f066209544038d91032e2b242be8ad880b309bc02c833d0a6e03240b580cf145e25d43ee8a0c819f0164067826f067a14dc0648790819f09bc32880d701a101b613f850109ea095c22e94a12ab1016602c82fb06aa28bc060806d16ea029c0509037048a115c290878b022e31148f280ea80db01641aa8a2f01820d6460885050a0639945f4806d189a07dc0fa80cf189e04a45fb80870029033e51784f5061a19340c98c3e80db07dc0fa8f6d00da) (q (ReplayFast.packedGroup 6 0x20dc10b8019257a055c70a83a30192087c1988edd2a62061200cc00106d60694151833104ce07ec12a88052346047c085401587fa0fec0a680131cc2036c9d681310e2e0fec24f836b00ea09a413583fd1262085c0bb93270dde4c6413284e1044204fc4f386a1002729c405383312a6100160018013000a00541fe803f06d6000c0098015000a01e427c85db0bea43b489e826b00320664275817500da260200cc2c31d8e1c2c090917a802b001403c80150bde4bcc14a401580f2076c0b692f32bb61c6a009c00300f213ec0ed81bd02da04f401f814b002a004c9af8019003614540978139004a17d41f781b90b1204240a38158804b0fec25c87188037005400d83fb0e32175c9a3401b80f2076c0b6935f002a0dac2fa85ef052a43b488c8ec71f6a01f4023826b03ae0a343018b00803301e40b680d11542526c0c44013800600541fb8069029650ec7638fb5227a127c200803108fe45cc2cd82f0800700fc111800304ae0414009805d0446095c1b5810500264ecc26e80e3029602dc1058429084e106400c801d00361c542e780ef13124ea4100826680371064213842904ae038c08393250542526c00d85eb04d60944066401b81c6051400d401d8446054c99780e08037031408c80270ee64ea200cc105276613742ed863f27c2038c05b81050496038400c871500fe01140914019811e03d42e6870b096211ac07785d90c1e4afc01181372631004e111814f1a8e1c62001c223007e116c00183f30032004c125801b0cee00b200dc3f307da52e4911805f0e4e1834aac89e5009a041c94480e080270fcc1f68223041604a401980132972196c02f935f090e033a00cc45b00060fcc111809308b6000c1f98223007e006433b802d003602d41078f1f1e46195c792401b84b6035c0648f751ee6195c7b740198446116c1f983ed06d6006413382690442556200cc6770e3600b412d955913ca18e43598e148007000c0c6803f06d6088c00180530126116c00d8077041620dc1ea82170bae2424070801d04d2006438d814d01d2009452d8885011d00963f3929304690076111801d01c2009410594b92ab248540a680eb000206a411080e9004e023c30682bb02fa195c2c88039217d024e0f68032801b4884006405980b2024a0c5d519001906264b0800c830f01644174185864a003203fc05900fd051e0a3800c82b30564006418380b20a5a057c059015d04f602c813c830301642a7417da93e00320bac059081905be02c832682570164095407380e600320b6c059063d05962c1800c82bf13640064143889200320a0c9f7001904fe6e9800c8267016445441298432003208fd51b00190476122800c8233016421f4113913e0032087c0590865041e02c8f3a8203547c00640ff80b24c42079c059125d03be02c838081d72dec00640e5aa7a0032070d5630019037e6db800c81bb34dc00640d980b210c2069ccd10019033e02c944a8197016445040c580b248f2003c0070019030602c84be8157038400640a181420032053c0c10019028e051800c81370374006408f80b21442042d037001901e602c823280ef003405a8077037e085c0c6407784d652e40c683d509a607aa029c03f0006006c22d822304160dac0c683d500a652e40a68077288e556203bc00d00b252e41e384ad07aa0d040b780770432369c03c80ab01363c0203bc14d121652e4077825b06d2556402487e502aa0db2029c03f0006088c48585630cee0d9a00ec00d1d963dbc06e8f1e8037088c38c400388b6088c01f836b07e2000c00d84c1010a066200dc0590006116c2f485ef026a0fc42fa85db0446082c01f836b0e1601dc029814d003614441c0801d266201b405a826b014e52cc74b80df020101b61988255101647e432e865f0c7e1854983401d829a03c42fa85e906d60664a0d84d7021e044413589bd0189006e02c814d004a0dac2839417097a066426b826904d6041c03680ff0196102495e801b01a60072036c56306ce0b8c01b8c1c8037016c17484a5026644c423e916280070164006845b0bd217bc09a83f10bea088c105803f06d6052c001813b02720fe49bd85631302006c38580770962014c28884090c1224cc16b836719ee162417482e304d606bc5eb812917b9014e65e8ddd024238b201ac059242e023a00dc05908b60fc49bd89810bd217bc2fa8223041600fc1b5819d0976142c009826b020e0d9c130858903fa06bc9b6822101ca092c30940139d2e43841bd90f8800700fc1b5814b08b617bc1f885f50446082c0cc801b000611dc1c884990e16004ca4d89bd0b1200b61b3835514e1004e006803f06d6066435b826b073a004c7b0913101ba0c0c01a8f13108e0894366800f22bd004e01f836b0332004c18184a3109a014c8314013801a00fc1b5826b04d208dc3cb936d044200b4a4f84c5001e26ec84a400f8b360e7a001c00d08b60fc41b581990036003c0018219197a344c6ee92171be204fcab185691aa9000e02c836b08b617a42f7813507e217d400180110026526c4a3806d283603fc168851128961844066825901923d3a036c059033204d438a86b7114209a4135840b0196041ca13401b80ee4434251912a8007003c1b5819908b617a41f885f5003601b4001826b018b041c2c4805b86ce0d5402d4003a1aa3a5c7ce800321c2) (ReplayFast.packedGroup 6 0xd6c1ba802b100e2b248f28521022604043379403150e2b0454f809700de1e145384019800200140bf86fd0df2548c55a40118002006400d801080330004002817b002712745644011892e0712006c00500021cb4566400986ea2b04003c80723ca0402002c0ad002a05fc0b180130032001407c81db0e96002400e81c5008a30440af83590f6200348f28b750c62088c0158007129227e40868011029d007624b80008013000400a817f00321d2c00980f9014e095c00e80091eb233cc01081c5099600a46224021802a029c2a1804f005601441a88c45077a0ffc290889a803b005400980f904ae05fc00c874b000a029c1d183a7188a14840428b750c62415c00e81c50046049c0408021025e11c40b5803a80470054a8b83c709c6022c11c401d89960002004c25702c6499ca4d80090046019c028401982fe004c00c80f88027028c08e80e50f160bec0094019805e05bc05b81db00f2009c20c81050852007404780a70a86045c0b387b50f1a058c0a180ab014201cc5ba809f0032096c25784dc805f058c06b8651040e2eb2016c01526760a6c2fc402982de095c1d180f701ce0bb41484027844601c200dc0150055001e00a82230036001c1ec401b8002005482b887b0152125c0144019817a2c6200ac6f10001004e8f280dc800305ec01f80ad00022b5a003c10301710016391874a800705945384001807e0dac001800500021c3438780070026127c2008015025e04e400c85f52b8e09ac04083a70111006618093b300c5005620084c101820bdc4e983ef02e5004e01f8003000a0004386800706d6066400a81f3047a57bc2fa83ef04d6030c3f18012802b00fc1b58003000a0834000870f000e1c340a5801503320b34035807303d2004c0f1807d02360f848ab91050fee425a00ac13d0bea23e41d383ef002a031c03e811b1812062c54f40159f8e17bc2fa907d04ee120c0794007807e000c00280010032006c00383ef00d2005409d943a802b00fc00180050002006400d800700d20fbc386870f0bde17a409a85f5041a50ec01f856300d2127c25795c706ce00d43f18569027e05041718339108a225c3684007807e000c00280010032006c0a5870f0bea0144003818108d24d7c3f1807d0562046c5804007807e000c00280010e1e00641b5801b029617d40cc800712120d5c05a81490ad6031c03e811b0fc62c02003c003000a0004386803f0e1e006403580510036052c2ed813d004e02ec003935f00fa0ac408d8c09066646b400a4007805a001c0178477060621343bf800b00660dec88b81d1215900ce88281d1212d00b6787837b1e35009e03584250282026c2518f0e80371c3c386836b003600960f984c10331006e1b5801b004a545c033802d033100961f7814d0bea04f4a1d849f080205d40608213130203c401280490fc6016a012c0230406010cae381710129006e2f485f512121fb40a680fb027a127cae382d90ad2158c3f180268033001404180010e1e1c34001803f06d6024400c80510036052c01281990572098c016c141094e395c796809b1dc9009601f8003000a000400d814b01f61c3438780830122006402885d102c20b8409e80450ac600942fd85ab00fa1b3c013c36b006e00f4596402580aa05840e481e30a3201f41478fd90132070405987f72275006e386870f0106024400c843700a1006609e836b23a216a47bc845300fa574c15489050236066405f8c0900d60b9c199861d01360056a988a98800300140018001016e01ec106814f024a02e400880150e2e04546a384890299005628393c3088601fa008c0b9024a061c06c810f080a05e426483e501361dd44f34001800a0834001813d007e0dac00a811702960fec03480190332004400d8131004a009c000818300460f54096815b0ac619e41988255100a201c8d191ab273a2b640438ac880030004aac402786d606643f6804b0025009607a8024803708340a5801100320fec03483fd027a006c1ab80b5251202c40468149004e023c01284870e2e0b4416792e703da01d2013c321063614e200dc36b041a052c008801903320fec1fe8117004e0dfc0a880f500360eecaed81fe804f08340a5801100320fec03483fd027a04b40118153004e141c2848025020e0df438b402787f601a4096802302a60dac0cc83fd022e06b400dc13d068a03fc33c801a802300641fd806907fa04f400883ab008e0e9c1d687ed0af2175c205949b02b6034c43880ca804b11ac23a866d02b5006e00d896b006e028c17f8f1680370cc41b78713100e25948d591bf157d00661fd806907fa04f420084af2b5212e40ad85b3026a00d400c801b0b021a6c1dd8011008e102c06980c4803716cc09a80190cf204ec2b18117004e006c1d58047009a1afc301833100c205a42738e9105e5006e4998155015d00661d381831265005601f836b00060ff497983fb029a00141068015033210040ba83c707ba006403a826b0036009468087170dbe158c7308366804b0e94032808101fa1084099401b81b613842db80fc803306641ee83fb078e05d420083fd25e605340f6955909e216dc2b2802702aa00640ab86af28a201043008249275100661208266802b00fc0018005002a0fec1fe81ed029a04f41b59559000200640ad82d9288e1e1c84e825b042a14ca00cc1ed093e))) (q (ReplayFast.packedGroup 4 0xa00fc00505fa035456c401d800a00540008019001e2b3440391e50ff219bc56c8ac90e4602a200dc015000a00dc5608019100e47940078acd0276011412b802b264e0034564400b801600665b280118002001400f834f05f6158c0f38a7106ea07841758a9f04e61114993929300322b2423580110f5a22e46b58ad903e21c8c1a480590149006600280188017001440391e500360bec06e800a8037001401b800b80162b0200cc11105f20e1c0854011800a148406f815d09ca2a1a007c01502fe0014000849702de1d2c01484cb159100363378a9e80170004002880b23f2201c8f288050f4a19742ed85e3091a29c412b813104722b241de94030cde037c2278097153e2a1c3c280c88013000484d817f002a00140008019099605ec564801104ea01e43a580290012002c0064009800205fc00286fd00122ad2005c015000205fc00280110996052c7d991171d8a00c4381917924fe0274856805703a2002c3bc87770d9a194c007913b2606455c95182e515690036002817f002a000400c84cb02f62b2424f827500f21d2c01285d1260608f401681c903c60b6403e800d22763ffc0768ec4803305ec0e280190036035c0648f6a8037445c0bf8001000a2ad417282eb154e0a9454f4019800205fc00a8005038a004437e8019156a) (q (ReplayFast.packedGroup 2 0x1b0c0044003800a05fc55a800500160d6c0bf8015000a002c31f800305f6158c008880723ca0374560800f159a04ec022810504ae1d2c015804f07ba239c56480170019000e00280010032201c4048037066247943b68ac100362a9c172800f159a007454f801f15921484a0180df02ba025c543878510de) (ReplayFast.packedGroup 1 0x5ec004800104ae05fc0028ab51582001c00c400182fe0004004845b0006125c0cc40038002001405b80030d8604ac00940098006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38914 : (runProg 6 (evenMask 217) (s38914,get4 s38914 0) p38914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h40 h44 h56 h63 h64 h68 h72 h76 h80 h83 h92 h103 h108 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s38914 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R (R Z7376 u40 40) u64 64),(R u1 Z3 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z4812 u63 63) u72 72) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5644,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2680 u120 120),(R Z6624 u40 40),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z194,Z3827,(R (R Z7584 u83 83) u92 92),Z194⟩,⟨Z1307,Z5217,Z1307,Z1307⟩,⟨(R u44 Z2152 44),(R (R Z5868 u63 63) u127 127),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2953,(R (R Z6815 u68 68) u83 83),Z2953,Z2953⟩⟩,⟨⟨(R u14 Z476 14),(R (R Z4250 u63 63) u127 127),(R Z7695 u92 92),(R u14 Z476 14)⟩,⟨(R u29 Z1473 29),(R (R Z5351 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),(R Z6186 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3067,(R Z6979 u24 24),Z3067,Z3067⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R Z4551 u63 63) u127 127),Z7835,(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u80 Z1648 80),Z5488,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2515 113),(R (R Z6450 u24 24) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3372,Z7205,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,(R (R Z7500 u64 64) u83 83),(R u65 Z28 65)⟩,⟨Z1134,(R Z4847 u72 72),Z1134,Z1134⟩,⟨Z1957,Z5695,Z1957,Z1957⟩,⟨(R u56 Z2750 56),Z6684,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u14 Z261 14),Z3857,(R Z7603 u83 83),(R u14 Z261 14)⟩,⟨Z1343,Z5247,Z1343,Z1343⟩,⟨(R u44 Z2191 44),(R Z5990 u68 68),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2979,(R (R Z6836 u68 68) u92 92),Z2979,Z2979⟩⟩,⟨⟨Z531,Z4313,(R (R Z7726 u64 64) u92 92),Z531⟩,⟨(R u93 Z1495 93),Z5377,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6260,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7029,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z907,(R (R Z4618 u63 63) u127 127),Z907,Z907⟩,⟨Z1737,Z5529,Z1737,Z1737⟩,⟨(R u49 Z2531 49),(R Z6486 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3430,(R Z7239 u92 92),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R Z7523 u40 40),(R u1 Z45 1)⟩,⟨(R Z1171 u24 24),(R (R (R Z4875 u63 63) u72 72) u127 127),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1976,Z5732,Z1976,Z1976⟩,⟨(R u56 (R u39 Z2790 39) 56),(R (R Z6752 u24 24) u68 68),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u39 Z309 39),(R Z3994 u72 72),(R Z7630 u83 83),(R u39 Z309 39)⟩,⟨Z1369,(R (R Z5284 u63 63) u127 127),Z1369,Z1369⟩,⟨(R Z2239 u108 108),(R (R Z6028 u64 64) u68 68),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2998,(R (R Z6859 u40 40) u68 68),Z2998,Z2998⟩⟩,⟨⟨Z554,Z4378,(R Z7758 u64 64),Z554⟩,⟨(R u93 Z1527 93),Z5409,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),Z6364,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3209,(R Z7105 u83 83),Z3209,Z3209⟩⟩,⟨⟨Z955,(R (R Z4708 u63 63) u127 127),Z955,Z955⟩,⟨(R u39 Z1784 39),(R (R Z5571 u63 63) u127 127),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u49 Z2579 49),(R Z6526 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3495,(R Z7308 u24 24),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3761,(R Z7565 u64 64),(R u1 Z103 1)⟩,⟨Z1238,Z5196,Z1238,Z1238⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5801 u63 63) u127 127),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2893,(R (R Z6795 u68 68) u92 92),Z2893,Z2893⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z4047 u63 63) u72 72) u127 127),(R (R Z7659 u24 24) u64 64),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1417,Z5317,Z1417,Z1417⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z6098 u64 64),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3041,(R Z6909 u40 40),Z3041,Z3041⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4470,(R Z7793 u64 64),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1582 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2493 49),(R Z6412 u83 83),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3324,(R Z7144 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R Z1015 u24 24),(R Z4785 u72 72),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u44 Z1827 44),Z5598,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u56 Z2645 56),(R Z6570 u40 40),(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3543,(R (R Z7332 u24 24) u92 92),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3616,(R Z7396 u64 64),(R u1 Z11 1)⟩,⟨Z1114,(R Z4823 u72 72),Z1114,Z1114⟩,⟨(R u109 Z1917 109),(R (R Z5652 u63 63) u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2713 113),Z6656,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3832,(R Z7588 u83 83),(R u65 Z221 65)⟩,⟨Z1316,Z5224,Z1316,Z1316⟩,⟨Z2171,(R Z5960 u68 68),Z2171,Z2171⟩,⟨Z2962,(R (R Z6819 u24 24) u68 68),Z2962,Z2962⟩⟩,⟨⟨(R u76 Z489 76),Z4258,(R Z7702 u92 92),(R u76 Z489 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5361,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2323 109),Z6212,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3079,(R (R Z6991 u64 64) u92 92),Z3079,Z3079⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4564,Z7844,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5496,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6458 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3392,(R (R Z7216 u83 83) u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R (R Z7504 u24 24) u40 40),(R u65 Z32 65)⟩,⟨Z1140,(R Z4852 u72 72),Z1140,Z1140⟩,⟨Z1963,Z5705,Z1963,Z1963⟩,⟨Z2770,(R Z6700 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z270,Z3866,(R (R Z7608 u40 40) u83 83),Z270⟩,⟨Z1353,Z5258,Z1353,Z1353⟩,⟨Z2209,(R (R Z5998 u40 40) u68 68),Z2209,Z2209⟩,⟨Z2986,(R (R Z6840 u40 40) u68 68),Z2986,Z2986⟩⟩,⟨⟨(R Z537 u12 12),Z4326,(R (R Z7731 u64 64) u92 92),(R Z537 u12 12)⟩,⟨(R u93 Z1499 93),Z5383,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2356 109),Z6284,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3158,(R Z7040 u83 83),Z3158,Z3158⟩⟩,⟨⟨Z922,Z4662,Z922,Z922⟩,⟨Z1752,Z5535,Z1752,Z1752⟩,⟨(R u113 Z2551 113),(R Z6494 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3455,(R Z7246 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3729,Z7537,(R u65 Z69 65)⟩,⟨Z1183,(R Z4891 u72 72),Z1183,Z1183⟩,⟨(R u39 Z1996 39),Z5745,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u39 Z2803 39),(R Z6759 u68 68),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4009 u72 72),(R (R (R Z7635 u24 24) u40 40) u92 92),(R u39 Z320 39)⟩,⟨Z1382,(R (R Z5297 u63 63) u127 127),Z1382,Z1382⟩,⟨(R u44 Z2244 44),(R Z6052 u83 83),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3009,(R Z6869 u68 68),Z3009,Z3009⟩⟩,⟨⟨Z564,(R (R Z4420 u63 63) u127 127),(R Z7765 u64 64),Z564⟩,⟨(R u93 Z1533 93),(R (R Z5416 u63 63) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2421 109),(R Z6372 u40 40),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R Z3311 u120 120) u127 127),(R Z7109 u24 24),(R (R Z3311 u120 120) u127 127),(R (R Z3311 u120 120) u127 127)⟩⟩,⟨⟨Z989,(R (R Z4730 u63 63) u127 127),Z989,Z989⟩,⟨Z1801,Z5578,Z1801,Z1801⟩,⟨(R u49 Z2590 49),Z6534,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3503,Z7318,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R (R Z7569 u24 24) u83 83),(R u65 Z129 65)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5201,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u109 Z2110 109),(R (R Z5815 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2916,(R Z6801 u68 68),Z2916,Z2916⟩⟩,⟨⟨(R u1 Z420 1),Z4198,(R (R Z7664 u24 24) u40 40),(R u1 Z420 1)⟩,⟨Z1424,Z5324,Z1424,Z1424⟩,⟨(R u45 Z2299 45),(R Z6118 u83 83),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3048 u127 127),(R Z6947 u24 24),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4496,(R Z7805 u40 40),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1604 u127 127),Z5452,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2499 49),(R (R Z6420 u40 40) u83 83),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3328,(R Z7149 u40 40),Z3328,Z3328⟩⟩,⟨⟨(R (R Z1038 u68 68) u83 83),(R Z4792 u72 72),(R (R Z1038 u68 68) u83 83),(R (R Z1038 u68 68) u83 83)⟩,⟨Z1834,(R (R Z5607 u63 63) u127 127),Z1834,Z1834⟩,⟨Z2662,Z6584,Z2662,Z2662⟩,⟨Z3572,(R Z7341 u24 24),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R Z7491 u83 83),(R u65 Z20 65)⟩,⟨(R Z1119 u24 24),(R Z4828 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1943,(R (R Z5662 u63 63) u127 127),Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R Z6670 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3847,(R Z7593 u83 83),(R u65 Z233 65)⟩,⟨Z1323,Z5232,Z1323,Z1323⟩,⟨Z2182,(R Z5974 u68 68),Z2182,Z2182⟩,⟨Z2968,(R (R Z6825 u24 24) u68 68),Z2968,Z2968⟩⟩,⟨⟨(R u76 Z501 76),Z4270,(R (R Z7707 u40 40) u92 92),(R u76 Z501 76)⟩,⟨(R u93 Z1487 93),Z5366,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),Z6228,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3099 u108 108),Z7003,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z883,(R (R Z4585 u63 63) u127 127),(R Z7852 u64 64),Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5502 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6470 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3399,(R Z7221 u83 83),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3679,(R (R Z7511 u24 24) u64 64),(R u1 Z37 1)⟩,⟨Z1145,(R Z4859 u72 72),Z1145,Z1145⟩,⟨Z1967,Z5710,Z1967,Z1967⟩,⟨Z2780,(R Z6712 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3875,(R Z7618 u83 83),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1357 u92 92),Z5265,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2231,(R Z6010 u68 68),Z2231,Z2231⟩,⟨Z2990,(R (R Z6848 u40 40) u68 68),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z543 76),Z4344,(R Z7740 u64 64),(R u76 Z543 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5397,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2361 109),(R Z6292 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3195,(R (R Z7095 u24 24) u83 83),Z3195,Z3195⟩⟩,⟨⟨Z927,(R (R Z4672 u63 63) u127 127),Z927,Z927⟩,⟨Z1756,Z5549,Z1756,Z1756⟩,⟨(R u113 Z2555 113),(R (R Z6504 u40 40) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3462,(R Z7269 u40 40),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R Z7542 u40 40),Z88⟩,⟨(R Z1196 u83 83),(R Z4896 u72 72),(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨(R (R u39 Z2001 39) u40 40),(R (R Z5760 u63 63) u127 127),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z6766 u68 68) u83 83),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4016 u72 72),(R (R Z7640 u24 24) u92 92),(R Z347 u72 72)⟩,⟨Z1405,Z5305,Z1405,Z1405⟩,⟨(R u44 Z2250 44),(R Z6070 u40 40),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z3022 u63 63),(R (R Z6877 u64 64) u68 68),(R Z3022 u63 63),(R Z3022 u63 63)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4434,(R Z7771 u40 40),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),Z5424,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2470 80),Z6392,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7120 u40 40) u92 92),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z997,(R Z4770 u72 72),Z997,Z997⟩,⟨(R Z1814 u103 103),(R (R Z5585 u63 63) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2604 113),Z6548,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3517,(R Z7322 u83 83),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z154,Z3793,(R (R Z7575 u24 24) u83 83),Z154⟩,⟨(R u29 Z1266 29),(R (R Z5207 u63 63) u127 127),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2122 109),(R (R Z5842 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),(R (R (R Z6806 u24 24) u68 68) u83 83),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4214,(R Z7680 u24 24),(R u65 Z441 65)⟩,⟨(R Z1434 u12 12),Z5335,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2306 45),(R Z6138 u40 40),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3052,(R (R Z6959 u24 24) u83 83),Z3052,Z3052⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4512 u63 63) u127 127),(R Z7810 u40 40),(R u80 Z758 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5459,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6432 u83 83),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3337,Z7165,Z3337,Z3337⟩⟩,⟨⟨Z1042,(R (R (R Z4798 u63 63) u72 72) u127 127),Z1042,Z1042⟩,⟨Z1850,Z5615,Z1850,Z1850⟩,⟨Z2669,(R Z6598 u64 64),Z2669,Z2669⟩,⟨Z3582,(R Z7350 u92 92),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R Z7496 u83 83),(R u65 Z24 65)⟩,⟨Z1127,(R (R (R Z4837 u63 63) u72 72) u127 127),Z1127,Z1127⟩,⟨Z1951,Z5673,Z1951,Z1951⟩,⟨Z2743,Z6678,Z2743,Z2743⟩⟩,⟨⟨(R u14 Z249 14),Z3852,(R Z7599 u83 83),(R u14 Z249 14)⟩,⟨Z1330,Z5238,Z1330,Z1330⟩,⟨(R Z2186 u108 108),(R (R Z5982 u24 24) u68 68),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2973,(R (R Z6830 u68 68) u92 92),Z2973,Z2973⟩⟩,⟨⟨Z524,Z4288,(R (R (R Z7711 u40 40) u64 64) u92 92),Z524⟩,⟨(R u93 Z1491 93),(R (R Z5372 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),(R Z6246 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z7013 u40 40),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z901,Z4600,Z901,Z901⟩,⟨Z1712,Z5516,Z1712,Z1712⟩,⟨(R u49 Z2527 49),(R Z6478 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3413,(R (R Z7227 u24 24) u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3684,(R Z7516 u92 92),(R u1 Z41 1)⟩,⟨Z1160,(R (R (R Z4867 u63 63) u72 72) u127 127),Z1160,Z1160⟩,⟨Z1972,(R (R Z5716 u63 63) u127 127),Z1972,Z1972⟩,⟨(R Z2784 u120 120),(R (R Z6736 u24 24) u68 68),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3879,(R (R Z7626 u64 64) u83 83),(R (R Z299 u72 72) u78 78)⟩,⟨Z1362,Z5278,Z1362,Z1362⟩,⟨Z2235,(R Z6022 u68 68),Z2235,Z2235⟩,⟨Z2994,(R Z6854 u68 68),Z2994,Z2994⟩⟩,⟨⟨(R u76 Z547 76),Z4362,(R Z7745 u40 40),(R u76 Z547 76)⟩,⟨(R u29 Z1507 29),(R (R Z5402 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),(R Z6356 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3205,(R (R Z7099 u40 40) u83 83),Z3205,Z3205⟩⟩,⟨⟨Z933,Z4702,Z933,Z933⟩,⟨Z1762,(R (R Z5558 u63 63) u127 127),Z1762,Z1762⟩,⟨Z2575,(R Z6516 u92 92),Z2575,Z2575⟩,⟨Z3488,(R Z7282 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3741,Z7552,(R u1 Z92 1)⟩,⟨(R Z1200 u83 83),(R (R (R Z4903 u63 63) u72 72) u127 127),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5782 u63 63) u127 127),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z6774 u68 68),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4040 u72 72),(R (R Z7651 u24 24) u64 64),(R (R Z351 u72 72) u103 103)⟩,⟨(R (R Z1410 u83 83) u92 92),(R (R Z5312 u63 63) u127 127),(R (R Z1410 u83 83) u92 92),(R (R Z1410 u83 83) u92 92)⟩,⟨(R u44 Z2259 44),Z6084,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3029,(R (R Z6883 u64 64) u68 68),Z3029,Z3029⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4452,(R (R Z7775 u40 40) u64 64),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2481 80),(R (R Z6402 u24 24) u83 83),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3319,(R Z7129 u40 40),Z3319,Z3319⟩⟩,⟨⟨Z1004,(R Z4781 u72 72),Z1004,Z1004⟩,⟨(R u44 Z1820 44),Z5593,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2626 u83 83),Z6560,(R Z2626 u83 83),(R Z2626 u83 83)⟩,⟨Z3536,(R Z7327 u83 83),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z164,Z3800,(R (R Z7579 u83 83) u92 92),Z164⟩,⟨(R u93 Z1292 93),Z5212,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2138 44),(R (R Z5856 u63 63) u127 127),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2946,(R (R (R Z6810 u40 40) u68 68) u83 83),Z2946,Z2946⟩⟩,⟨⟨Z455,Z4230,(R (R Z7687 u24 24) u64 64),Z455⟩,⟨(R Z1439 u12 12),Z5341,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2315 109),Z6164,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u44 Z3060 44),(R Z6972 u24 24),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4528,(R Z7815 u40 40),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u80 Z1640 80),Z5474,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2511 113),(R Z6442 u83 83),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3352,(R Z7175 u83 83),Z3352,Z3352⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4806 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5624 u63 63) u127 127),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R Z2676 u120 120),(R Z6610 u40 40),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3591,(R Z7361 u64 64),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,Z7383,(R u1 Z5 1)⟩,⟨(R u93 Z1088 93),(R Z4813 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5645,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2681,(R (R Z6626 u40 40) u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z195 1),Z3829,(R (R Z7585 u83 83) u92 92),(R u1 Z195 1)⟩,⟨Z1309,Z5219,Z1309,Z1309⟩,⟨Z2156,(R (R Z5872 u63 63) u127 127),Z2156,Z2156⟩,⟨Z2958,(R (R Z6816 u68 68) u83 83),Z2958,Z2958⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4251 u63 63) u127 127),(R (R Z7696 u64 64) u92 92),(R u14 Z478 14)⟩,⟨(R u29 Z1474 29),Z5353,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),(R Z6188 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u44 Z3068 44),(R (R Z6981 u24 24) u64 64),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4552 u63 63) u127 127),(R Z7836 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1652 80),Z5489,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u113 Z2516 113),(R (R Z6452 u24 24) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3373,(R Z7207 u40 40),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,(R (R Z7501 u24 24) u92 92),(R u65 Z29 65)⟩,⟨Z1135,(R (R (R Z4848 u63 63) u72 72) u127 127),Z1135,Z1135⟩,⟨Z1960,(R (R Z5697 u63 63) u127 127),Z1960,Z1960⟩,⟨Z2759,(R Z6688 u64 64),Z2759,Z2759⟩⟩,⟨⟨(R u14 Z262 14),Z3858,(R (R Z7604 u64 64) u83 83),(R u14 Z262 14)⟩,⟨Z1350,Z5253,Z1350,Z1350⟩,⟨(R u44 Z2197 44),(R Z5992 u68 68),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2983,(R (R Z6837 u68 68) u92 92),Z2983,Z2983⟩⟩,⟨⟨(R Z534 u12 12),Z4314,(R Z7728 u92 92),(R Z534 u12 12)⟩,⟨(R u93 Z1496 93),Z5379,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),Z6272,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7030 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z908,(R (R Z4620 u63 63) u127 127),Z908,Z908⟩,⟨Z1749,Z5530,Z1749,Z1749⟩,⟨(R u49 Z2532 49),(R Z6488 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3451,(R (R Z7240 u40 40) u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,Z7526,(R u65 Z66 65)⟩,⟨(R Z1172 u24 24),(R Z4886 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1989 39),Z5733,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R (R Z6753 u68 68) u92 92),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R u39 Z310 39),(R Z3998 u72 72),(R (R Z7631 u64 64) u83 83),(R u39 Z310 39)⟩,⟨Z1370,Z5292,Z1370,Z1370⟩,⟨(R Z2240 u108 108),Z6034,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2999,(R (R Z6860 u40 40) u68 68),Z2999,Z2999⟩⟩,⟨⟨Z555,Z4396,Z7760,Z555⟩,⟨(R u93 Z1528 93),Z5410,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6366,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3302,(R (R Z7106 u64 64) u83 83),Z3302,Z3302⟩⟩,⟨⟨Z957,Z4722,Z957,Z957⟩,⟨Z1789,Z5572,Z1789,Z1789⟩,⟨(R u49 Z2587 49),(R Z6528 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3496,(R Z7309 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R Z7566 u64 64),(R u1 Z104 1)⟩,⟨(R Z1249 u120 120),Z5197,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2083,Z5802,Z2083,Z2083⟩,⟨(R u49 Z2895 49),(R Z6797 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z4048 u63 63) u72 72) u127 127),(R (R Z7661 u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1418,Z5318,Z1418,Z1418⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z6100 u64 64),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3045,Z6911,Z3045,Z3045⟩⟩,⟨⟨Z724,Z4474,(R Z7795 u64 64),Z724⟩,⟨(R u93 Z1590 93),Z5447,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2494 49),(R Z6414 u83 83),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3325,(R Z7146 u40 40),Z3325,Z3325⟩⟩,⟨⟨Z1028,(R Z4787 u72 72),Z1028,Z1028⟩,⟨Z1828,Z5602,Z1828,Z1828⟩,⟨(R u56 Z2646 56),(R Z6572 u40 40),(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3563,(R Z7333 u24 24),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3617,(R Z7397 u64 64),(R u1 Z12 1)⟩,⟨(R Z1116 u24 24),(R Z4824 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1920 u103 103),Z5656,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2714 113),Z6660,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3833,(R (R Z7589 u40 40) u83 83),(R u65 Z226 65)⟩,⟨Z1317,Z5228,Z1317,Z1317⟩,⟨Z2172,(R Z5962 u68 68),Z2172,Z2172⟩,⟨Z2964,(R (R Z6820 u24 24) u68 68),Z2964,Z2964⟩⟩,⟨⟨Z495,Z4260,(R Z7703 u92 92),Z495⟩,⟨(R u93 Z1484 93),(R (R Z5362 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z6214,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3080,Z6995,Z3080,Z3080⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4568,Z7846,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5498 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2520 113),(R Z6460 u24 24),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3393,(R Z7217 u83 83),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,(R Z7506 u24 24),(R u65 Z34 65)⟩,⟨Z1142,(R Z4856 u72 72),Z1142,Z1142⟩,⟨Z1964,(R (R Z5706 u63 63) u127 127),Z1964,Z1964⟩,⟨Z2777,Z6704,Z2777,Z2777⟩⟩,⟨⟨Z283,Z3868,(R (R Z7609 u40 40) u83 83),Z283⟩,⟨(R Z1354 u92 92),Z5259,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2215,(R (R Z6000 u40 40) u68 68),Z2215,Z2215⟩,⟨Z2987,(R Z6842 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z539 76),Z4330,(R (R Z7732 u64 64) u92 92),(R u76 Z539 76)⟩,⟨Z1500,Z5387,Z1500,Z1500⟩,⟨(R u109 Z2357 109),Z6286,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3181 u64 64),(R Z7055 u83 83),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z923,Z4664,Z923,Z923⟩,⟨Z1753,Z5537,Z1753,Z1753⟩,⟨(R u113 Z2552 113),(R Z6496 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3456,(R (R Z7247 u64 64) u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3730,(R Z7538 u64 64),(R u65 Z70 65)⟩,⟨Z1184,(R Z4892 u72 72),Z1184,Z1184⟩,⟨(R (R u39 Z1998 39) u40 40),(R (R Z5746 u63 63) u127 127),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6761 u68 68),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z321,(R Z4010 u72 72),(R (R Z7637 u24 24) u92 92),Z321⟩,⟨Z1383,Z5300,Z1383,Z1383⟩,⟨(R u44 Z2245 44),(R Z6054 u24 24),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3015,(R (R Z6873 u64 64) u68 68),Z3015,Z3015⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4422,(R Z7767 u64 64),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1535 93),(R (R Z5417 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2435,Z6378,Z2435,Z2435⟩,⟨(R (R Z3312 u120 120) u127 127),(R (R Z7110 u24 24) u40 40),(R (R Z3312 u120 120) u127 127),(R (R Z3312 u120 120) u127 127)⟩⟩,⟨⟨Z991,(R (R Z4732 u63 63) u127 127),Z991,Z991⟩,⟨Z1811,Z5579,Z1811,Z1811⟩,⟨(R u49 Z2591 49),Z6536,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3505,(R Z7319 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3767,(R (R (R Z7570 u24 24) u40 40) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5203,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u109 Z2115 109),(R (R Z5816 u63 63) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),(R Z6803 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z429 u13 13),Z4202,(R (R Z7665 u24 24) u40 40),(R Z429 u13 13)⟩,⟨Z1426,Z5325,Z1426,Z1426⟩,⟨(R u45 Z2300 45),(R Z6120 u83 83),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3049,(R Z6951 u40 40),Z3049,Z3049⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4502,(R Z7806 u40 40),(R (R Z748 u13 13) u16 16)⟩,⟨Z1606,(R (R Z5453 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u49 Z2502 49),(R Z6426 u83 83),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3331,(R Z7150 u40 40),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u83 83) u92 92),(R Z4794 u72 72),(R (R (R Z1039 u68 68) u83 83) u92 92),(R (R (R Z1039 u68 68) u83 83) u92 92)⟩,⟨(R u44 Z1838 44),Z5608,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2663,Z6588,Z2663,Z2663⟩,⟨Z3575,(R (R Z7342 u24 24) u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R Z7492 u83 83),(R u65 Z21 65)⟩,⟨(R Z1121 u24 24),(R Z4831 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1945 u40 40),Z5666,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2731,(R Z6672 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z239 65),Z3848,(R Z7594 u83 83),(R u65 Z239 65)⟩,⟨Z1327,Z5233,Z1327,Z1327⟩,⟨(R Z2183 u108 108),(R Z5976 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2969,(R (R Z6826 u24 24) u68 68),Z2969,Z2969⟩⟩,⟨⟨Z505,Z4278,(R (R Z7708 u40 40) u92 92),Z505⟩,⟨(R u93 Z1488 93),Z5368,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,(R Z6230 u64 64),Z2329,Z2329⟩,⟨(R Z3100 u92 92),(R Z7008 u64 64),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z894,(R (R Z4587 u63 63) u127 127),Z894,Z894⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5507 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6472 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3401,(R Z7223 u83 83),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,(R Z7512 u92 92),(R u1 Z38 1)⟩,⟨Z1146,(R Z4861 u72 72),Z1146,Z1146⟩,⟨Z1968,Z5711,Z1968,Z1968⟩,⟨(R Z2781 u120 120),(R (R Z6719 u24 24) u68 68),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z296 u72 72),Z3876,(R Z7621 u83 83),(R Z296 u72 72)⟩,⟨Z1358,Z5266,Z1358,Z1358⟩,⟨Z2232,(R Z6012 u68 68),Z2232,Z2232⟩,⟨Z2991,(R Z6850 u68 68),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z544 76),Z4350,(R Z7742 u40 40),(R u76 Z544 76)⟩,⟨(R u29 Z1504 29),Z5398,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2363 109),(R Z6350 u83 83),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3197,(R (R Z7096 u83 83) u92 92),Z3197,Z3197⟩⟩,⟨⟨Z930,Z4688,Z930,Z930⟩,⟨Z1759,(R (R Z5550 u63 63) u127 127),Z1759,Z1759⟩,⟨(R u113 Z2556 113),(R Z6510 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3463,(R Z7270 u40 40),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3737,(R Z7543 u40 40),(R u1 Z89 1)⟩,⟨(R Z1197 u83 83),(R (R (R Z4897 u63 63) u72 72) u127 127),(R Z1197 u83 83),(R Z1197 u83 83)⟩,⟨(R (R u39 Z2002 39) u40 40),Z5768,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z6768 u68 68) u92 92),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4024 u72 72),(R (R Z7641 u24 24) u92 92),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1407 u83 83) u92 92),(R (R Z5306 u63 63) u127 127),(R (R Z1407 u83 83) u92 92),(R (R Z1407 u83 83) u92 92)⟩,⟨(R u44 Z2253 44),(R Z6072 u40 40),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3023,(R (R Z6880 u64 64) u68 68),Z3023,Z3023⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4442,(R Z7772 u40 40),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),Z5426,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2471 80),Z6396,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3316 u120 120),(R Z7125 u92 92),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z998,(R Z4774 u72 72),Z998,Z998⟩,⟨Z1815,(R (R Z5586 u63 63) u127 127),Z1815,Z1815⟩,⟨(R u113 Z2612 113),Z6550,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3527,(R Z7323 u83 83),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z160,Z3794,(R (R Z7576 u24 24) u83 83),Z160⟩,⟨(R u93 Z1281 93),Z5208,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2128 109),(R (R Z5846 u63 63) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),(R (R (R Z6807 u68 68) u83 83) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4216,(R (R Z7681 u24 24) u64 64),(R u65 Z446 65)⟩,⟨Z1435,Z5337,Z1435,Z1435⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6139 u40 40),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3054,(R (R Z6963 u40 40) u83 83),Z3054,Z3054⟩⟩,⟨⟨(R u80 Z759 80),Z4514,(R (R Z7811 u40 40) u64 64),(R u80 Z759 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5461,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R Z6434 u83 83),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3339,(R Z7166 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4799 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1856,(R (R Z5616 u63 63) u127 127),Z1856,Z1856⟩,⟨Z2670,(R Z6600 u64 64),Z2670,Z2670⟩,⟨Z3585,(R Z7351 u92 92),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R Z7497 u83 83),(R u65 Z25 65)⟩,⟨Z1128,(R Z4838 u72 72),Z1128,Z1128⟩,⟨Z1953,Z5675,Z1953,Z1953⟩,⟨(R u56 Z2745 56),Z6680,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u14 Z256 14),Z3854,(R Z7600 u83 83),(R u14 Z256 14)⟩,⟨Z1332,Z5242,Z1332,Z1332⟩,⟨Z2187,(R (R Z5984 u24 24) u68 68),Z2187,Z2187⟩,⟨Z2975,(R (R (R Z6831 u40 40) u68 68) u92 92),Z2975,Z2975⟩⟩,⟨⟨Z525,Z4302,(R Z7718 u92 92),Z525⟩,⟨(R u93 Z1492 93),Z5373,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6248 u24 24),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z7014 u40 40),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨Z904,Z4602,Z904,Z904⟩,⟨Z1734,Z5519,Z1734,Z1734⟩,⟨(R u49 Z2528 49),(R Z6480 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3417,(R (R Z7230 u24 24) u40 40),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3688,(R Z7519 u92 92),(R u1 Z42 1)⟩,⟨Z1165,(R Z4869 u72 72),Z1165,Z1165⟩,⟨Z1973,Z5719,Z1973,Z1973⟩,⟨Z2785,(R (R Z6740 u40 40) u68 68),Z2785,Z2785⟩⟩,⟨⟨Z300,Z3881,(R Z7627 u83 83),Z300⟩,⟨Z1365,Z5279,Z1365,Z1365⟩,⟨(R Z2236 u108 108),(R Z6024 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2995,(R (R Z6855 u64 64) u68 68),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4366 u63 63) u127 127),(R Z7746 u40 40),(R u76 Z548 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5403,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6358 u92 92),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3206,(R Z7101 u83 83),Z3206,Z3206⟩⟩,⟨⟨Z934,(R (R Z4705 u63 63) u127 127),Z934,Z934⟩,⟨Z1763,Z5567,Z1763,Z1763⟩,⟨(R u49 Z2576 49),(R Z6518 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3489,Z7285,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3756,(R Z7556 u64 64),(R u1 Z99 1)⟩,⟨Z1228,Z5193,Z1228,Z1228⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z5787 u63 63) u127 127),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R Z6778 u64 64) u68 68),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4042 u72 72),(R (R Z7652 u24 24) u40 40),(R Z352 u103 103)⟩,⟨(R (R Z1411 u83 83) u92 92),Z5314,(R (R Z1411 u83 83) u92 92),(R (R Z1411 u83 83) u92 92)⟩,⟨(R u44 Z2263 44),Z6088,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3033,(R Z6890 u92 92),Z3033,Z3033⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4458,(R Z7786 u64 64),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1567 29),Z5432,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2482 u108 108),(R (R Z6404 u24 24) u83 83),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3320,Z7133,Z3320,Z3320⟩⟩,⟨⟨Z1005,(R Z4782 u72 72),Z1005,Z1005⟩,⟨Z1821,Z5595,Z1821,Z1821⟩,⟨Z2628,Z6564,Z2628,Z2628⟩,⟨Z3538,(R Z7328 u83 83),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3813,(R (R (R Z7580 u40 40) u83 83) u92 92),(R Z165 u12 12)⟩,⟨(R u93 Z1293 93),Z5213,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2145,(R (R Z5861 u63 63) u127 127),Z2145,Z2145⟩,⟨Z2947,(R (R Z6812 u68 68) u83 83),Z2947,Z2947⟩⟩,⟨⟨Z459,Z4236,(R Z7688 u92 92),Z459⟩,⟨(R u29 Z1468 29),Z5342,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2316 109),(R Z6166 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3061,(R Z6973 u24 24),Z3061,Z3061⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4542,(R (R Z7816 u40 40) u64 64),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1641,Z5476,Z1641,Z1641⟩,⟨(R u113 Z2512 113),(R Z6444 u83 83),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3355,(R Z7202 u83 83),Z3355,Z3355⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4808 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z5637 u63 63) u127 127),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R Z2677 u120 120),(R Z6612 u40 40),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3593,(R Z7362 u40 40),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R Z7387 u64 64),(R u1 Z9 1)⟩,⟨Z1095,(R Z4817 u72 72),Z1095,Z1095⟩,⟨(R u109 Z1905 109),(R (R Z5646 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),(R (R Z6628 u40 40) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3830,(R (R Z7586 u83 83) u92 92),(R u1 Z200 1)⟩,⟨Z1310,Z5220,Z1310,Z1310⟩,⟨Z2161,Z5935,Z2161,Z2161⟩,⟨Z2959,(R (R (R Z6817 u64 64) u68 68) u83 83),Z2959,Z2959⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4252 u63 63) u127 127),(R (R Z7697 u40 40) u92 92),(R Z483 u12 12)⟩,⟨(R u29 Z1476 29),Z5358,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2321 109),(R Z6192 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u44 Z3072 44),(R (R Z6984 u40 40) u92 92),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4556,(R Z7841 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1654 u92 92),Z5491,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2517 113),(R Z6454 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3375,Z7210,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R Z7502 u24 24),(R u65 Z30 65)⟩,⟨Z1137,(R Z4849 u72 72),Z1137,Z1137⟩,⟨Z1961,Z5700,Z1961,Z1961⟩,⟨Z2768,Z6692,Z2768,Z2768⟩⟩,⟨⟨Z263,Z3860,(R (R Z7606 u40 40) u83 83),Z263⟩,⟨Z1351,Z5255,Z1351,Z1351⟩,⟨(R u44 Z2198 44),(R Z5994 u68 68),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2984,(R (R (R Z6838 u64 64) u68 68) u92 92),Z2984,Z2984⟩⟩,⟨⟨(R Z535 u12 12),Z4318,(R (R Z7729 u64 64) u92 92),(R Z535 u12 12)⟩,⟨(R u93 Z1497 93),Z5380,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6274,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7033 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z920,Z4652,Z920,Z920⟩,⟨Z1750,(R (R Z5531 u63 63) u127 127),Z1750,Z1750⟩,⟨(R u113 Z2549 113),(R (R Z6490 u24 24) u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3452,(R Z7243 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3725,(R Z7530 u64 64),(R u65 Z67 65)⟩,⟨(R Z1173 u24 24),(R Z4887 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z1990 39),(R (R Z5737 u63 63) u127 127),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u56 Z2794 56),(R Z6754 u68 68),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u39 Z315 39),(R Z4002 u72 72),(R (R Z7633 u24 24) u92 92),(R u39 Z315 39)⟩,⟨Z1380,Z5295,Z1380,Z1380⟩,⟨Z2241,Z6036,Z2241,Z2241⟩,⟨Z3003,(R (R Z6861 u40 40) u68 68),Z3003,Z3003⟩⟩,⟨⟨Z557,Z4412,Z7761,Z557⟩,⟨(R u93 Z1530 93),(R (R Z5411 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),Z6368,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3303,(R (R Z7107 u24 24) u92 92),Z3303,Z3303⟩⟩,⟨⟨Z959,(R (R Z4726 u63 63) u127 127),Z959,Z959⟩,⟨Z1799,Z5575,Z1799,Z1799⟩,⟨(R u49 Z2588 49),(R (R Z6530 u64 64) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3498,Z7311,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R (R (R Z7567 u24 24) u83 83) u92 92),(R u65 Z125 65)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5198,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u45 Z2084 45),(R (R Z5806 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2901 49),(R (R Z6798 u40 40) u68 68),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z406,Z4190,(R (R Z7662 u24 24) u40 40),Z406⟩,⟨Z1420,Z5320,Z1420,Z1420⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6104,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R Z3046 u127 127),(R Z6924 u40 40),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4488,(R Z7796 u64 64),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1591 93),Z5449,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2496 49),(R Z6416 u83 83),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3326,(R Z7147 u40 40),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u83 83) u92 92),(R Z4789 u72 72),(R (R (R Z1036 u68 68) u83 83) u92 92),(R (R (R Z1036 u68 68) u83 83) u92 92)⟩,⟨(R u44 Z1832 44),Z5603,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 Z2647 56),Z6580,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3564,(R Z7334 u24 24),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R (R Z7489 u24 24) u83 83),(R u1 Z18 1)⟩,⟨(R Z1117 u24 24),(R (R (R Z4825 u63 63) u72 72) u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1924,Z5658,Z1924,Z1924⟩,⟨(R u113 Z2719 113),Z6664,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3837,(R Z7591 u83 83),(R u65 Z227 65)⟩,⟨Z1321,Z5229,Z1321,Z1321⟩,⟨Z2179,(R Z5964 u68 68),Z2179,Z2179⟩,⟨Z2965,(R (R (R Z6821 u24 24) u40 40) u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z499 76),Z4262,(R (R Z7704 u64 64) u92 92),(R u76 Z499 76)⟩,⟨(R u93 Z1485 93),Z5363,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z6216,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3083,(R Z7000 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4572,(R Z7847 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5500,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z6462 u24 24) u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3395,(R Z7218 u83 83),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3675,(R Z7509 u24 24),Z35⟩,⟨Z1143,(R Z4857 u72 72),Z1143,Z1143⟩,⟨Z1965,(R (R Z5707 u63 63) u127 127),Z1965,Z1965⟩,⟨Z2778,(R Z6706 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z292,Z3873,(R (R Z7610 u40 40) u83 83),Z292⟩,⟨(R Z1355 u92 92),Z5261,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2229,(R Z6006 u68 68),Z2229,Z2229⟩,⟨Z2988,(R Z6843 u68 68),Z2988,Z2988⟩⟩,⟨⟨(R u76 Z541 76),Z4334,(R Z7733 u40 40),(R u76 Z541 76)⟩,⟨(R u29 Z1501 29),Z5388,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2358 109),Z6288,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3182 u64 64),(R Z7060 u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z924,Z4666,Z924,Z924⟩,⟨Z1754,(R (R Z5541 u63 63) u127 127),Z1754,Z1754⟩,⟨(R u113 Z2553 113),(R Z6498 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3458,(R Z7257 u40 40),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3732,(R Z7540 u40 40),(R u65 Z71 65)⟩,⟨Z1194,(R (R (R Z4893 u63 63) u72 72) u127 127),Z1194,Z1194⟩,⟨(R (R u39 Z1999 39) u40 40),(R (R Z5751 u63 63) u127 127),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6762 u68 68),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z340,(R Z4011 u72 72),(R (R Z7638 u24 24) u92 92),Z340⟩,⟨Z1384,(R (R Z5302 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u44 Z2247 44),(R Z6056 u24 24),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3019,(R Z6875 u68 68),Z3019,Z3019⟩⟩,⟨⟨(R (R (R u76 (R Z615 u68 68) 76) u92 92) u108 108),Z4426,(R Z7768 u64 64),(R (R (R u76 (R Z615 u68 68) 76) u92 92) u108 108)⟩,⟨(R Z1552 u78 78),Z5418,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6382,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R Z3313 u127 127),(R Z7114 u24 24),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩,⟨⟨Z992,(R Z4768 u72 72),Z992,Z992⟩,⟨(R Z1812 u103 103),(R (R Z5580 u63 63) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2602 113),(R Z6538 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3506,(R (R Z7320 u24 24) u83 83),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z147,Z3773,(R (R Z7572 u24 24) u83 83),Z147⟩,⟨Z1254,Z5205,Z1254,Z1254⟩,⟨(R u109 Z2116 109),Z5838,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),(R Z6804 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4206,(R (R (R Z7666 u24 24) u40 40) u64 64),(R u65 Z434 65)⟩,⟨Z1428,(R (R Z5326 u63 63) u127 127),Z1428,Z1428⟩,⟨(R u45 Z2303 45),(R Z6122 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3050 u127 127),Z6954,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u80 Z755 80),Z4503,(R (R Z7807 u40 40) u64 64),(R u80 Z755 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5454,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2505 49),(R Z6428 u83 83),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3333,(R (R Z7151 u40 40) u64 64),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u83 83) u92 92),(R Z4796 u72 72),(R (R (R Z1040 u68 68) u83 83) u92 92),(R (R (R Z1040 u68 68) u83 83) u92 92)⟩,⟨Z1845,Z5610,Z1845,Z1845⟩,⟨Z2664,Z6592,Z2664,Z2664⟩,⟨Z3578,(R Z7343 u92 92),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R (R Z7493 u40 40) u83 83),(R u65 Z22 65)⟩,⟨Z1122,(R Z4835 u72 72),Z1122,Z1122⟩,⟨(R Z1946 u40 40),Z5669,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2734,Z6674,Z2734,Z2734⟩⟩,⟨⟨Z244,Z3849,(R (R Z7596 u64 64) u83 83),Z244⟩,⟨Z1328,(R (R Z5234 u63 63) u127 127),Z1328,Z1328⟩,⟨(R Z2184 u108 108),(R (R Z5978 u68 68) u83 83),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2970,(R (R Z6827 u24 24) u68 68),Z2970,Z2970⟩⟩,⟨⟨(R Z510 u78 78),Z4280,(R (R Z7709 u40 40) u92 92),(R Z510 u78 78)⟩,⟨(R u93 Z1489 93),Z5370,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),(R Z6232 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z7010 u40 40),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z897,(R (R Z4588 u63 63) u127 127),Z897,Z897⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5508 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6474 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3405,(R Z7224 u83 83),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3682,(R Z7513 u92 92),(R u1 Z39 1)⟩,⟨Z1147,(R Z4863 u72 72),Z1147,Z1147⟩,⟨Z1969,Z5712,Z1969,Z1969⟩,⟨(R Z2782 u120 120),(R (R Z6723 u40 40) u68 68),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3877,(R (R Z7622 u64 64) u83 83),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1359 u92 92),(R (R Z5267 u63 63) u127 127),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2233,(R Z6016 u68 68),Z2233,Z2233⟩,⟨Z2992,(R Z6852 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z545 76),Z4358,(R Z7743 u40 40),(R u76 Z545 76)⟩,⟨(R u29 Z1505 29),Z5400,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2381 u78 78),(R Z6352 u83 83),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3199,(R Z7097 u83 83),Z3199,Z3199⟩⟩,⟨⟨Z931,(R (R Z4692 u63 63) u127 127),Z931,Z931⟩,⟨Z1760,Z5556,Z1760,Z1760⟩,⟨(R u113 Z2557 113),(R Z6512 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3464,(R (R Z7271 u40 40) u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3738,(R Z7544 u40 40),(R u1 Z90 1)⟩,⟨Z1198,(R Z4901 u72 72),Z1198,Z1198⟩,⟨Z2067,(R (R Z5773 u63 63) u127 127),Z2067,Z2067⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6770 u68 68),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4030 u72 72),(R (R (R Z7642 u24 24) u64 64) u92 92),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1408 u83 83) u92 92),Z5310,(R (R Z1408 u83 83) u92 92),(R (R Z1408 u83 83) u92 92)⟩,⟨(R u44 Z2254 44),Z6080,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3024 u63 63),(R Z6881 u68 68),(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩,⟨⟨(R u14 Z688 14),Z4444,(R Z7773 u40 40),(R u14 Z688 14)⟩,⟨(R u29 Z1556 29),Z5428,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2476 80),(R Z6398 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3317,(R Z7126 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z999,(R Z4775 u72 72),Z999,Z999⟩,⟨(R Z1817 u103 103),Z5588,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),Z6552,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3528,(R (R Z7324 u40 40) u83 83),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3797,(R (R (R Z7577 u24 24) u64 64) u83 83),(R Z162 u12 12)⟩,⟨(R u93 Z1286 93),Z5209,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2133,(R (R Z5851 u63 63) u127 127),Z2133,Z2133⟩,⟨(R u113 Z2939 113),(R (R Z6808 u68 68) u83 83),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4220,(R Z7683 u24 24),(R u65 Z447 65)⟩,⟨(R Z1437 u12 12),(R (R Z5339 u63 63) u127 127),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2313 109),Z6148,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u44 Z3055 44),(R (R Z6970 u64 64) u83 83),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z768,Z4518,(R Z7813 u40 40),Z768⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5463 u63 63) u127 127),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2509 113),(R Z6436 u83 83),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3341,(R Z7169 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4800 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1865 u108 108),Z5618,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2674,(R Z6606 u40 40),Z2674,Z2674⟩,⟨Z3586,(R (R Z7352 u64 64) u92 92),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R Z7498 u83 83),(R u65 Z26 65)⟩,⟨Z1132,(R Z4842 u72 72),Z1132,Z1132⟩,⟨Z1954,(R (R Z5679 u63 63) u127 127),Z1954,Z1954⟩,⟨(R u56 Z2748 56),Z6682,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z257,Z3855,(R Z7601 u83 83),Z257⟩,⟨Z1341,Z5244,Z1341,Z1341⟩,⟨(R Z2188 u108 108),(R (R Z5986 u68 68) u92 92),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2976,(R (R Z6833 u68 68) u92 92),Z2976,Z2976⟩⟩,⟨⟨Z529,Z4306,(R (R Z7722 u64 64) u92 92),Z529⟩,⟨(R u93 Z1493 93),Z5375,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),(R Z6252 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3105,(R (R Z7015 u40 40) u64 64),Z3105,Z3105⟩⟩,⟨⟨Z905,Z4604,Z905,Z905⟩,⟨Z1735,(R (R Z5520 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u49 Z2529 49),(R Z6482 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3422,(R (R Z7237 u24 24) u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R Z7520 u92 92),(R u1 Z43 1)⟩,⟨Z1167,(R Z4871 u72 72),Z1167,Z1167⟩,⟨Z1974,Z5720,Z1974,Z1974⟩,⟨(R Z2786 u120 120),(R (R Z6747 u64 64) u68 68),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u39 Z307 39),Z3946,(R Z7628 u83 83),(R u39 Z307 39)⟩,⟨Z1367,Z5280,Z1367,Z1367⟩,⟨(R Z2237 u108 108),(R (R Z6026 u64 64) u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2996,(R (R Z6857 u40 40) u68 68),Z2996,Z2996⟩⟩,⟨⟨Z550,(R (R Z4368 u63 63) u127 127),(R (R Z7747 u40 40) u64 64),Z550⟩,⟨(R u29 Z1509 29),Z5405,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2386 45),(R Z6360 u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3207,(R Z7102 u83 83),Z3207,Z3207⟩⟩,⟨⟨Z941,(R (R Z4706 u63 63) u127 127),Z941,Z941⟩,⟨Z1765,Z5569,Z1765,Z1765⟩,⟨(R u49 Z2577 49),(R Z6520 u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3491,(R Z7291 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,Z7559,(R u1 Z100 1)⟩,⟨Z1229,Z5194,Z1229,Z1229⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z5788 u63 63) u127 127),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R Z6793 u68 68) u83 83),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z354,(R (R (R Z4045 u63 63) u72 72) u127 127),(R Z7654 u24 24),Z354⟩,⟨Z1414,Z5315,Z1414,Z1414⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6092,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3034,(R Z6893 u40 40),Z3034,Z3034⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4462,Z7789,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1580 93),Z5433,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),(R (R Z6406 u83 83) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3322,(R Z7136 u64 64),Z3322,Z3322⟩⟩,⟨⟨Z1009,(R (R (R Z4783 u63 63) u72 72) u127 127),Z1009,Z1009⟩,⟨Z1822,Z5596,Z1822,Z1822⟩,⟨(R u56 Z2633 56),(R Z6566 u64 64),(R u56 Z2633 56),(R u56 Z2633 56)⟩,⟨Z3540,(R Z7329 u83 83),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3823,(R (R Z7582 u83 83) u92 92),(R Z166 u12 12)⟩,⟨(R u93 Z1299 93),Z5215,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2150 44),(R (R Z5862 u63 63) u127 127),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2950,(R (R Z6813 u68 68) u83 83),Z2950,Z2950⟩⟩,⟨⟨(R u14 Z465 14),Z4242,(R (R Z7689 u40 40) u92 92),(R u14 Z465 14)⟩,⟨(R u29 Z1470 29),Z5346,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),(R Z6168 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u44 Z3062 44),(R (R Z6974 u24 24) u40 40),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u80 Z813 80),Z4546,(R (R Z7817 u40 40) u64 64),(R u80 Z813 80)⟩,⟨(R u80 Z1642 80),Z5478,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2513 113),(R (R Z6446 u64 64) u83 83),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3357,(R Z7203 u24 24),Z3357,Z3357⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4810 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1870 u68 68) u108 108),Z5638,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2678,(R Z6616 u40 40),Z2678,Z2678⟩,⟨Z3594,(R Z7369 u64 64),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3615,Z7390,(R u1 Z10 1)⟩,⟨Z1112,(R Z4819 u72 72),Z1112,Z1112⟩,⟨(R u109 Z1906 109),(R (R Z5651 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),Z6654,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3831,(R (R (R Z7587 u64 64) u83 83) u92 92),(R u1 Z206 1)⟩,⟨Z1315,(R (R Z5221 u63 63) u127 127),Z1315,Z1315⟩,⟨Z2170,(R Z5956 u68 68),Z2170,Z2170⟩,⟨Z2961,(R (R (R Z6818 u24 24) u68 68) u92 92),Z2961,Z2961⟩⟩,⟨⟨(R u76 Z488 76),Z4254,(R Z7701 u92 92),(R u76 Z488 76)⟩,⟨(R u29 Z1477 29),Z5360,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),(R Z6204 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3074 u64 64),(R Z6987 u92 92),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4563,(R Z7842 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1659,(R (R Z5493 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u113 Z2518 113),(R Z6456 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3382,(R (R Z7215 u24 24) u83 83),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R Z7503 u24 24),(R u65 Z31 65)⟩,⟨Z1139,(R Z4850 u72 72),Z1139,Z1139⟩,⟨Z1962,(R (R Z5701 u63 63) u127 127),Z1962,Z1962⟩,⟨Z2769,Z6696,Z2769,Z2769⟩⟩,⟨⟨(R u14 Z267 14),Z3861,(R (R Z7607 u40 40) u83 83),(R u14 Z267 14)⟩,⟨Z1352,(R (R Z5257 u63 63) u127 127),Z1352,Z1352⟩,⟨(R u44 Z2199 44),(R Z5996 u68 68),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2985,(R Z6839 u68 68),Z2985,Z2985⟩⟩,⟨⟨(R Z536 u12 12),Z4322,(R Z7730 u92 92),(R Z536 u12 12)⟩,⟨(R u93 Z1498 93),(R (R Z5381 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6280,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7035 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z921,Z4656,Z921,Z921⟩,⟨Z1751,Z5533,Z1751,Z1751⟩,⟨(R u113 Z2550 113),(R (R Z6492 u24 24) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3454,(R Z7245 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3726,(R Z7531 u40 40),(R u65 Z68 65)⟩,⟨Z1182,(R (R (R Z4888 u63 63) u72 72) u127 127),Z1182,Z1182⟩,⟨(R u39 Z1994 39),(R (R Z5742 u63 63) u127 127),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z6755 u68 68),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z317,(R Z4006 u72 72),(R (R Z7634 u24 24) u92 92),Z317⟩,⟨Z1381,Z5296,Z1381,Z1381⟩,⟨(R u44 Z2243 44),Z6046,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3008,(R (R (R Z6862 u40 40) u64 64) u68 68),Z3008,Z3008⟩⟩,⟨⟨Z558,(R (R Z4418 u63 63) u127 127),(R Z7762 u64 64),Z558⟩,⟨(R u93 Z1531 93),Z5415,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),(R Z6370 u40 40),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3306,(R Z7108 u24 24),Z3306,Z3306⟩⟩,⟨⟨Z960,(R (R Z4728 u63 63) u127 127),Z960,Z960⟩,⟨Z1800,(R (R Z5576 u63 63) u127 127),Z1800,Z1800⟩,⟨(R u49 Z2589 49),(R (R Z6532 u64 64) u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3500,(R Z7312 u40 40),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R (R Z7568 u24 24) u83 83),(R u65 Z127 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5199,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u45 Z2095 45),(R (R Z5810 u63 63) u127 127),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u49 Z2902 49),(R Z6800 u68 68),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4194,(R (R Z7663 u24 24) u40 40),(R u1 Z408 1)⟩,⟨Z1422,Z5322,Z1422,Z1422⟩,⟨(R u45 Z2297 45),Z6116,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3047 u127 127),(R Z6931 u64 64),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4492,(R Z7803 u40 40),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),Z5451,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2497 49),(R (R Z6418 u40 40) u83 83),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3327,(R Z7148 u40 40),Z3327,Z3327⟩⟩,⟨⟨(R (R Z1037 u83 83) u92 92),(R Z4790 u72 72),(R (R Z1037 u83 83) u92 92),(R (R Z1037 u83 83) u92 92)⟩,⟨(R u44 Z1833 44),Z5605,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2652,Z6582,Z2652,Z2652⟩,⟨Z3566,(R (R Z7335 u24 24) u40 40),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R (R Z7490 u83 83) u92 92),(R u65 Z19 65)⟩,⟨(R Z1118 u24 24),(R Z4827 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1931,Z5660,Z1931,Z1931⟩,⟨(R u113 Z2720 113),Z6668,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3843,(R Z7592 u83 83),(R u65 Z232 65)⟩,⟨Z1322,Z5230,Z1322,Z1322⟩,⟨Z2180,(R Z5968 u68 68),Z2180,Z2180⟩,⟨Z2967,(R (R Z6823 u24 24) u68 68),Z2967,Z2967⟩⟩,⟨⟨(R u76 Z500 76),Z4266,(R (R Z7706 u40 40) u92 92),(R u76 Z500 76)⟩,⟨(R u93 Z1486 93),Z5364,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z6220,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3089,(R Z7001 u40 40),Z3089,Z3089⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4582,(R Z7848 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5501,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,(R (R Z6464 u24 24) u40 40),Z2522,Z2522⟩,⟨Z3397,(R (R Z7219 u40 40) u83 83),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3677,(R Z7510 u24 24),(R u1 Z36 1)⟩,⟨Z1144,(R (R (R Z4858 u63 63) u72 72) u127 127),Z1144,Z1144⟩,⟨Z1966,Z5708,Z1966,Z1966⟩,⟨Z2779,(R Z6708 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3874,(R (R (R Z7611 u40 40) u64 64) u83 83),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1356 u92 92),Z5262,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2230,(R Z6008 u68 68),Z2230,Z2230⟩,⟨Z2989,(R (R Z6847 u64 64) u68 68),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z542 76),Z4336,Z7735,(R u76 Z542 76)⟩,⟨(R u29 Z1502 29),(R (R Z5389 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),(R Z6290 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3183,(R Z7087 u40 40),Z3183,Z3183⟩⟩,⟨⟨Z926,(R (R Z4670 u63 63) u127 127),Z926,Z926⟩,⟨Z1755,Z5548,Z1755,Z1755⟩,⟨(R u113 Z2554 113),(R Z6500 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3460,(R Z7264 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3733,(R Z7541 u40 40),(R Z87 u68 68)⟩,⟨(R Z1195 u83 83),(R Z4895 u72 72),(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨(R (R u39 Z2000 39) u40 40),(R (R Z5752 u63 63) u127 127),(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6763 u64 64) u68 68),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z343,(R Z4012 u72 72),(R (R Z7639 u24 24) u92 92),Z343⟩,⟨Z1402,Z5304,Z1402,Z1402⟩,⟨(R u44 Z2248 44),Z6068,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3020 u63 63),(R Z6876 u68 68),(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4430,(R Z7770 u40 40),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,Z5419,Z1553,Z1553⟩,⟨Z2469,Z6388,Z2469,Z2469⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z7117 u24 24) u64 64),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z993,(R Z4769 u72 72),Z993,Z993⟩,⟨(R Z1813 u103 103),Z5584,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2603 113),(R Z6540 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3512,(R (R Z7321 u83 83) u92 92),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z148,Z3774,(R (R Z7574 u24 24) u83 83),Z148⟩,⟨(R u29 Z1255 29),Z5206,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),Z5840,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),(R (R Z6805 u64 64) u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4210,(R (R Z7677 u24 24) u64 64),(R u65 Z440 65)⟩,⟨Z1431,Z5330,Z1431,Z1431⟩,⟨(R u45 Z2304 45),Z6132,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3051 u127 127),(R Z6958 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4510 u63 63) u127 127),(R Z7809 u40 40),(R u80 Z757 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5458,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2506 113),(R Z6430 u83 83),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3335,(R Z7162 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R (R Z1041 u68 68) u92 92),(R Z4797 u72 72),(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨Z1847,Z5614,Z1847,Z1847⟩,⟨Z2668,Z6596,Z2668,Z2668⟩,⟨Z3581,(R Z7344 u92 92),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R Z7495 u83 83),(R u65 Z23 65)⟩,⟨Z1124,(R Z4836 u72 72),Z1124,Z1124⟩,⟨(R Z1948 u40 40),(R (R Z5671 u63 63) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u56 Z2736 56),Z6676,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z247,Z3850,(R (R Z7597 u40 40) u83 83),Z247⟩,⟨Z1329,Z5236,Z1329,Z1329⟩,⟨(R Z2185 u108 108),(R (R Z5980 u68 68) u83 83),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2972,(R (R (R Z6828 u24 24) u64 64) u68 68),Z2972,Z2972⟩⟩,⟨⟨Z512,Z4286,(R (R Z7710 u40 40) u92 92),Z512⟩,⟨(R u93 Z1490 93),Z5371,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),(R Z6244 u83 83),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z7011 u40 40),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z900,Z4596,Z900,Z900⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5511,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6476 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3410,(R Z7225 u83 83),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3683,(R (R Z7514 u40 40) u92 92),(R u1 Z40 1)⟩,⟨Z1148,(R Z4865 u72 72),Z1148,Z1148⟩,⟨Z1971,Z5715,Z1971,Z1971⟩,⟨(R Z2783 u120 120),(R (R Z6730 u64 64) u68 68),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z298 u78 78),Z3878,(R Z7625 u83 83),(R Z298 u78 78)⟩,⟨Z1360,(R (R Z5276 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2234,(R Z6020 u68 68),Z2234,Z2234⟩,⟨Z2993,(R Z6853 u68 68),Z2993,Z2993⟩⟩,⟨⟨(R u76 Z546 76),Z4360,(R Z7744 u40 40),(R u76 Z546 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5401,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2382,(R Z6354 u24 24),Z2382,Z2382⟩,⟨Z3201,(R Z7098 u83 83),Z3201,Z3201⟩⟩,⟨⟨Z932,Z4700,Z932,Z932⟩,⟨Z1761,Z5557,Z1761,Z1761⟩,⟨(R u113 Z2558 113),(R Z6514 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3465,Z7278,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R (R Z7545 u40 40) u64 64),(R u1 Z91 1)⟩,⟨(R Z1199 u83 83),(R (R (R Z4902 u63 63) u72 72) u127 127),(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5778 u63 63) u127 127),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u56 Z2841 56),(R (R Z6771 u40 40) u68 68),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4032 u72 72),(R (R Z7644 u24 24) u40 40),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1409 u92 92),(R (R Z5311 u63 63) u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u44 Z2256 44),Z6082,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3028,(R (R Z6882 u64 64) u68 68),Z3028,Z3028⟩⟩,⟨⟨(R u14 Z689 14),Z4446,(R Z7774 u40 40),(R u14 Z689 14)⟩,⟨(R u29 Z1564 29),Z5429,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2477 80),(R Z6400 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3318,(R (R Z7127 u64 64) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z1003,(R Z4777 u72 72),Z1003,Z1003⟩,⟨Z1818,Z5589,Z1818,Z1818⟩,⟨(R u113 Z2615 113),Z6556,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3531,(R Z7326 u83 83),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3799,(R (R Z7578 u83 83) u92 92),(R Z163 u12 12)⟩,⟨(R u93 Z1287 93),Z5211,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2136,(R (R Z5852 u63 63) u127 127),Z2136,Z2136⟩,⟨Z2942,(R (R Z6809 u68 68) u83 83),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z452 65),Z4226,(R (R Z7684 u24 24) u64 64),(R u65 Z452 65)⟩,⟨(R Z1438 u12 12),Z5340,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2314 109),Z6150,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3056,(R (R Z6971 u24 24) u92 92),Z3056,Z3056⟩⟩,⟨⟨Z776,Z4526,(R (R Z7814 u40 40) u64 64),Z776⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5472 u63 63) u127 127),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2510 113),(R Z6440 u83 83),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3351,Z7170,Z3351,Z3351⟩⟩,⟨⟨Z1065,(R Z4803 u72 72),Z1065,Z1065⟩,⟨(R (R Z1866 u68 68) u108 108),Z5620,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R Z2675 u120 120),(R Z6608 u40 40),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3589,Z7357,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,(R Z7499 u83 83),(R u65 Z27 65)⟩,⟨Z1133,(R Z4846 u72 72),Z1133,Z1133⟩,⟨Z1956,(R (R Z5692 u63 63) u127 127),Z1956,Z1956⟩,⟨(R u56 Z2749 56),Z6683,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u14 Z258 14),Z3856,(R Z7602 u83 83),(R u14 Z258 14)⟩,⟨Z1342,(R (R Z5246 u63 63) u127 127),Z1342,Z1342⟩,⟨Z2189,(R (R Z5988 u68 68) u92 92),Z2189,Z2189⟩,⟨Z2978,(R (R Z6834 u68 68) u92 92),Z2978,Z2978⟩⟩,⟨⟨Z530,(R (R Z4310 u63 63) u127 127),(R Z7725 u92 92),Z530⟩,⟨(R u93 Z1494 93),Z5376,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2335 45),Z6256,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7026 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z906,Z4612,Z906,Z906⟩,⟨Z1736,Z5527,Z1736,Z1736⟩,⟨(R u49 Z2530 49),(R Z6484 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3427,(R Z7238 u92 92),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R (R Z7521 u64 64) u92 92),(R u1 Z44 1)⟩,⟨(R Z1169 u24 24),(R Z4873 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1975,(R (R Z5724 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2787,(R (R Z6751 u68 68) u83 83),Z2787,Z2787⟩⟩,⟨⟨Z308,(R Z3990 u72 72),(R (R Z7629 u64 64) u83 83),Z308⟩,⟨Z1368,Z5283,Z1368,Z1368⟩,⟨(R Z2238 u108 108),(R (R Z6027 u64 64) u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2997,(R (R Z6858 u40 40) u68 68),Z2997,Z2997⟩⟩,⟨⟨Z551,Z4374,Z7754,Z551⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5407 u63 63) u127 127),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6362,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3208,(R Z7103 u83 83),Z3208,Z3208⟩⟩,⟨⟨Z945,(R (R Z4707 u63 63) u127 127),Z945,Z945⟩,⟨(R u39 Z1770 39),Z5570,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2578 49),(R Z6524 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3493,(R Z7307 u83 83),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,(R Z7560 u64 64),(R u1 Z102 1)⟩,⟨Z1232,Z5195,Z1232,Z1232⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5797,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R Z6794 u24 24) u68 68),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z4046 u63 63) u72 72) u127 127),(R Z7658 u24 24),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1415,Z5316,Z1415,Z1415⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6096,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3035,(R Z6905 u24 24),Z3035,Z3035⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4466 u63 63) u127 127),(R Z7790 u64 64),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1581 93),Z5438,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2492 49),(R (R Z6408 u83 83) u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3323,(R Z7137 u40 40),Z3323,Z3323⟩⟩,⟨⟨(R Z1010 u24 24),(R Z4784 u72 72),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u44 Z1826 44),(R (R Z5597 u63 63) u127 127),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 Z2639 56),(R Z6568 u64 64),(R u56 Z2639 56),(R u56 Z2639 56)⟩,⟨Z3542,(R (R Z7331 u64 64) u83 83),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3826,(R (R Z7583 u83 83) u92 92),(R Z167 u12 12)⟩,⟨Z1304,Z5216,Z1304,Z1304⟩,⟨(R u44 Z2151 44),(R (R Z5867 u63 63) u127 127),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2952,(R (R Z6814 u68 68) u83 83),Z2952,Z2952⟩⟩,⟨⟨(R u14 Z466 14),Z4246,(R Z7694 u92 92),(R u14 Z466 14)⟩,⟨(R u29 Z1472 29),Z5347,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2318 109),(R Z6184 u83 83),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u44 Z3066 44),(R Z6977 u24 24),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4550 u63 63) u127 127),Z7834,(R u80 (R u76 Z822 76) 80)⟩,⟨(R u80 Z1646 80),(R (R Z5480 u63 63) u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2514 113),(R (R Z6448 u64 64) u83 83),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3359,(R Z7204 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4811 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,(R (R Z5642 u63 63) u127 127),Z1871,Z1871⟩,⟨(R Z2679 u120 120),(R Z6620 u40 40),(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3595,(R Z7375 u40 40),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38914 ok38914)
