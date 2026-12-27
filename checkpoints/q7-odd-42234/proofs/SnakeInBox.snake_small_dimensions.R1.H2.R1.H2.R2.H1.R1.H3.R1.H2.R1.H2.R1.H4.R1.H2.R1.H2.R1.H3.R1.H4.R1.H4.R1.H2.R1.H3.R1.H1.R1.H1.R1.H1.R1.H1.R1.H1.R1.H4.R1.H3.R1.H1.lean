import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s2155660 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141304358953183) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 1785863) (lf 125905424130211) (lf 125905424130211)) (lf 9445602264933595480224) (lf 140202699579599)) (node (node (lf 1695879) (lf 3227927) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 102265856147496) (lf 102816082649251) (lf 102816082649251)) (lf 8486466157489704943750) (lf 196819494158374)) (node (node (lf 118208171548823) (lf 3342661) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170915) (lf 128657088397396) (lf 12148170915) (lf 12148170915)) (lf 16040730831) (lf 62129722712109)) (node (node (lf 2080595991) (lf 3416479) (lf 2080595991) (lf 2080595991)) (lf 35738221977645) (lf 9076798002144061571222) (lf 13577312605488510795824))) (node (node (node (lf 172037) (lf 141304358969585) (lf 172037) (lf 172037)) (node (lf 3154452519) (lf 10200743953) (lf 3154452519) (lf 3154452519)) (lf 1613893) (lf 1585320401323032608)) (node (node (lf 1812127763) (lf 3227943) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 116560312827956) (lf 11879686315) (lf 11879686315)) (lf 128107132035269) (lf 9076843046387410583718)) (node (node (lf 101715094462601) (lf 3490133) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916265447589) (lf 16107913328) (lf 103916265447589) (lf 103916265447589)) (lf 101553901283135817486237712) (lf 16175177933)) (node (node (lf 1318945) (lf 11275378728) (lf 1318945) (lf 1318945)) (lf 12685058205) (lf 123709622493337) (lf 9445818464107209818288))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 1785873) (lf 1384489) (lf 1384489)) (lf 117111747322053) (lf 15369789603)) (node (node (lf 29139004497941) (lf 3424565) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 125356808634426) (lf 4228243499) (lf 4228243499)) (lf 120410282221763) (lf 136904835899593)) (node (node (lf 1270046982769180699) (lf 3514795) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 136901614280873) (lf 16644882534) (lf 136901614280873) (lf 136901614280873)) (lf 14430134419) (lf 61030076833839)) (node (node (lf 8264866511433774596240) (lf 15033475168) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 8523341855) (lf 120410684874907) (lf 1144050661371723990))) (node (node (node (lf 1286277) (lf 3178765) (lf 1286277) (lf 1286277)) (node (lf 128104984289417) (lf 92369177608216) (lf 128104984289417) (lf 128104984289417)) (lf 56630687883331) (lf 130307497681093)) (node (node (lf 6641530511650192507012) (lf 3309885) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 139650862661696) (lf 1450033) (lf 1450033)) (lf 13758980293) (lf 131407546245291)) (node (node (lf 4093911069) (lf 3441003) (lf 4093911069) (lf 4093911069)) (lf 103916399648939) (lf 117112082825364) (lf 140203773485231)) (node (node (lf 12013887651) (lf 10200743943) (lf 12013887651) (lf 12013887651)) (lf 35738356260897) (lf 69825364418639) (lf 1153058409375531192)))) (node (node (node (node (lf 1204357) (lf 141304358756543) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 15301640199) (lf 99517413531813) (lf 99517413531813)) (lf 5033730115) (lf 9371954918371161194654)) (node (node (lf 927837191354318982) (lf 3473689) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 117659019165736) (lf 837765199746654370) (lf 837765199746654370)) (lf 12101424440460528091144) (lf 128108608643239)) (node (node (lf 963857191877664902) (lf 3424585) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 837768498751226002) (lf 14631485526) (lf 837768498751226002) (lf 837768498751226002)) (lf 14966972615) (lf 62129722662957)) (node (node (lf 6375858207) (lf 3473791) (lf 6375858207) (lf 6375858207)) (lf 106115557187765) (lf 123709622509781) (lf 132507192107241))) (node (node (node (lf 1220741) (lf 141304358772929) (lf 1220741) (lf 1220741)) (node (lf 56628003266595) (lf 12080021521) (lf 56628003266595) (lf 56628003266595)) (lf 46734412161093) (lf 123710025113761)) (node (node (lf 12013707411) (lf 3424553) (lf 12013707411) (lf 12013707411)) (node (lf 11879686309) (lf 125356405981236) (lf 11879686309) (lf 11879686309)) (lf 128107668971721) (lf 136904835916005)) (node (node (lf 101715094446217) (lf 3424599) (lf 101715094446217) (lf 101715094446217)) (node (lf 846777897163571348) (lf 126458870415456) (lf 846777897163571348) (lf 846777897163571348)) (lf 123709085556937) (lf 8855504637150434525356)) (node (node (lf 35736342732825) (lf 12483338298) (lf 35736342732825) (lf 35736342732825)) (lf 35738356244527) (lf 136904298930377) (lf 2023635))) (node (node (node (lf 79791760605864921497911300) (lf 3293443) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1333091880732508196) (lf 15301640209) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 7822338331541218279556) (lf 15772442819)) (node (node (lf 83417800140907063963435012) (lf 3359031) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91277957943850287122169894) (lf 16644522042) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 129207314768067) (lf 136905372803241)) (node (node (lf 120409073885339) (lf 3424613) (lf 120409073885339) (lf 120409073885339)) (node (lf 136902151184537) (lf 139653681234026) (lf 136902151184537) (lf 136902151184537)) (lf 51132995510293) (lf 140203907735787)) (node (node (lf 1335331) (lf 15436128358) (lf 1335331) (lf 1335331)) (lf 140200686117039) (lf 120410617757850) (lf 136905775456473))) (node (node (node (lf 1679517) (lf 3293453) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 109961363914776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118210990497987) (lf 128108474179749)) (node (node (lf 7822230220957885309060) (lf 3440961) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737416605737) (lf 123158724870216) (lf 35737416605737) (lf 35737416605737)) (lf 15906480325) (lf 131407411962059)) (node (node (lf 6241624093) (lf 3375473) (lf 6241624093) (lf 6241624093)) (lf 105015911211163) (lf 188022797295686) (lf 9372026984762366017710)) (node (node (lf 29139809902627) (lf 12080021511) (lf 29139809902627) (lf 29139809902627)) (lf 1441187619047702576) (lf 140202833862875) (lf 207816154234938)))) (node (node (node (node (lf 1335431) (lf 1153061708850118846) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 15704342535) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14161584323) (lf 1843297)) (node (node (lf 401425) (lf 3277083) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 126455112319016) (lf 1417261) (lf 1417261)) (lf 119310502125765) (lf 135805324288167)) (node (node (lf 18143619751945) (lf 3162443) (lf 18143619751945) (lf 18143619751945)) (node (lf 169328817643540) (lf 128657222615126) (lf 169328817643540) (lf 169328817643540)) (lf 1712209) (lf 132507057873101)) (node (node (lf 14966595743) (lf 1089543) (lf 14966595743) (lf 14966595743)) (lf 103916399665309) (lf 123709622509769) (lf 141303419363561))) (node (node (node (lf 73735) (lf 17248952545) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 12885426193) (lf 96218610196643) (lf 96218610196643)) (lf 97926681079912863791333380) (lf 1013431976446263456)) (node (node (lf 14161207443) (lf 3162411) (lf 14161207443) (lf 14161207443)) (node (lf 15906218149) (lf 16644472884) (lf 15906218149) (lf 15906218149)) (lf 8560226109437932765320) (lf 132506789404873)) (node (node (lf 6789122479188201341064) (lf 3178845) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228177943) (lf 139653010145376) (lf 4228177943) (lf 4228177943)) (lf 8855446076609906966672) (lf 62129856929871)) (node (node (lf 87045020344130017658339344) (lf 13422862408) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 4362592287) (lf 9150593986187843240136) (lf 1728691))) (node (node (node (lf 7379454313395251101828) (lf 3482023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168335525) (lf 15704342545) (lf 101716168335525) (lf 101716168335525)) (lf 8412670172896167501956) (lf 59930162274341)) (node (node (lf 117108257235091) (lf 3506487) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 117660629778496) (lf 16040468655) (lf 16040468655)) (lf 5167996997) (lf 9150666052579048063144)) (node (node (lf 120409073868947) (lf 3359079) (lf 120409073868947) (lf 120409073868947)) (lf 1116998273120764056) (lf 1531274456545656852) (lf 132507192058063)) (node (node (lf 1306066984232058915) (lf 16107217008) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 864796144299262110) (lf 1567305453124812828) (lf 141303956185273))) (node (node (node (lf 385041) (lf 3244303) (lf 385041) (lf 385041)) (node (lf 58826892337187) (lf 123155503644696) (lf 58826892337187) (lf 58826892337187)) (lf 127008023060679) (lf 1044961022799544484)) (node (node (lf 2080579607) (lf 3547567) (lf 2080579607) (lf 2080579607)) (node (lf 91880723694654925561987088) (lf 131954818023496) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 5302214727) (lf 1071986469458690250)) (node (node (lf 10805813397) (lf 3482023) (lf 10805813397) (lf 10805813397)) (lf 855787295844155546) (lf 122610110882003) (lf 9372022478413690945710)) (node (node (lf 29140078370853) (lf 12885426183) (lf 29140078370853) (lf 29140078370853)) (lf 106115691421881) (lf 123710025162911) (lf 2097340)))) (node (node (node (node (lf 1597603) (lf 17249067257) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855876) (lf 2031623) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 15235342531) (lf 53332555735073)) (node (node (lf 1450129) (lf 3522851) (lf 1450129) (lf 1450129)) (node (lf 7315267629) (lf 139649252048936) (lf 7315267629) (lf 7315267629)) (lf 128107132035271) (lf 131407143297191)) (node (node (lf 1261025489527668744) (lf 3375445) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 103916265447603) (lf 15034171488) (lf 103916265447603) (lf 103916265447603)) (lf 62127843418185) (lf 130307900350637)) (node (node (lf 12819095703) (lf 1187973) (lf 12819095703) (lf 12819095703)) (lf 12953559221) (lf 119311441666201) (lf 141303419347153))) (node (node (node (lf 1122439) (lf 141303956250817) (lf 1122439) (lf 1122439)) (node (lf 783718705347707014) (lf 14227767313) (lf 783718705347707014) (lf 783718705347707014)) (lf 125907571876035) (lf 1153045214162190496)) (node (node (lf 1220629) (lf 3211569) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 116560715481146) (lf 3288719399) (lf 3288719399)) (lf 1663051) (lf 128108608430249)) (node (node (lf 7969822190145161576584) (lf 3408225) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 170428463366166) (lf 16644866148) (lf 170428463366166) (lf 170428463366166)) (lf 14295916739) (lf 62129856897071)) (node (node (lf 106113677893785) (lf 14362386518) (lf 106113677893785) (lf 106113677893785)) (lf 4228341807) (lf 9150593986187708924056) (lf 16712130775))) (node (node (node (lf 9887797121271134814212) (lf 3178761) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289445) (lf 2031633) (lf 128104984289445) (lf 128104984289445)) (lf 47834058006599) (lf 1603340847750348836)) (node (node (lf 99516339658901) (lf 3473723) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 126456722931776) (lf 12819226791) (lf 12819226791)) (lf 6241755205) (lf 1925227)) (node (node (lf 981886983952621714) (lf 3506535) (lf 981886983952621714) (lf 981886983952621714)) (lf 11584834534455803985946) (lf 118761551708356) (lf 140203773485287)) (node (node (lf 15235063971) (lf 17046741118) (lf 15235063971) (lf 15235063971)) (lf 1144019871287591070) (lf 69825498701911) (lf 1153058410315186360))) (node (node (node (lf 1433745) (lf 3424531) (lf 1433745) (lf 1433745)) (node (lf 129204361732267) (lf 131951596797976) (lf 129204361732267) (lf 129204361732267)) (lf 7896134315035445444742) (lf 61029808136231)) (node (node (lf 5838659603) (lf 3490115) (lf 5838659603) (lf 5838659603)) (node (lf 7084346957107568115856) (lf 14631469140) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7449862223) (lf 1071985919098699946)) (node (node (lf 1302559) (lf 3449251) (lf 1302559) (lf 1302559)) (lf 35738222026805) (lf 122609976631495) (lf 62129856716849)) (node (node (lf 88253503491431971867082756) (lf 14227767303) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 141300197744825) (lf 140202699612375) (lf 2089087))))) (node (node (node (node (node (lf 548883) (lf 141304358953151) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 1785991) (lf 99517413499043) (lf 99517413499043)) (lf 9445602264933327044768) (lf 140202699579551)) (node (node (lf 1433759) (lf 3375385) (lf 1433759) (lf 1433759)) (node (lf 129204361715875) (lf 105564391079976) (lf 129204361715875) (lf 129204361715875)) (lf 1646665) (lf 1612349146650951718)) (node (node (lf 118208171532435) (lf 3342663) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148170899) (lf 131955623329876) (lf 12148170899) (lf 12148170899)) (lf 13893198023) (lf 59930565189709)) (node (node (lf 4228112411) (lf 3359103) (lf 4228112411) (lf 4228112411)) (lf 35738221977629) (lf 9076770979996205891734) (lf 13577312605488510795824))) (node (node (node (lf 303109) (lf 141304358969569) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 10201735192) (lf 56628003282983) (lf 56628003282983)) (lf 55530236715075) (lf 141302345490649)) (node (node (lf 1234000593027235859) (lf 3309863) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 11611234469) (lf 117659824472116) (lf 11611234469) (lf 11611234469)) (lf 128107668906181) (lf 9076870068535266164902)) (node (node (lf 119307280507017) (lf 3539285) (lf 119307280507017) (lf 119307280507017)) (node (lf 103916265447573) (lf 2031834) (lf 103916265447573) (lf 103916265447573)) (lf 114912858317001) (lf 16175177901)) (node (node (lf 35736342749209) (lf 12080021509) (lf 35736342749209) (lf 35736342749209)) (lf 7084401006900703232156) (lf 136903762026697) (lf 9445818464106941382832))) (node (node (node (lf 40134926082057) (lf 3195139) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 1786001) (lf 26940786663461) (lf 26940786663461)) (lf 125907840344261) (lf 15772475619)) (node (node (lf 46731190542357) (lf 3473717) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 126456320278586) (lf 4228243495) (lf 4228243495)) (lf 129207314784459) (lf 136904835899561)) (node (node (lf 120407194837147) (lf 3539297) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614280857) (lf 139653412798566) (lf 136901614280857) (lf 136901614280857)) (lf 14698569923) (lf 69826438291535)) (node (node (lf 8265006124671624773776) (lf 15301640197) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691405487) (lf 122060489244874) (lf 141303956300009))) (node (node (node (lf 1417349) (lf 3195149) (lf 1417349) (lf 1417349)) (node (lf 6789194545579406164104) (lf 98966247473176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687948871) (lf 125909316706469)) (node (node (lf 7822122132367603810436) (lf 3350935) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416622121) (lf 116561655005256) (lf 35737416622121) (lf 35737416622121)) (lf 15906480331) (lf 130307900334283)) (node (node (lf 6241394717) (lf 3506539) (lf 6241394717) (lf 6241394717)) (lf 103916399648923) (lf 118761551593620) (lf 140203773452495)) (node (node (lf 15235113123) (lf 10201653272) (lf 15235113123) (lf 15235113123)) (lf 35738356162593) (lf 69825364418591) (lf 1040491)))) (node (node (node (node (lf 1335429) (lf 140204310388959) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 15301927012) (lf 125905692598437) (lf 125905692598437)) (lf 1450199766641705027) (lf 9371954918371161129118)) (node (node (lf 1187857) (lf 3490073) (lf 1187857) (lf 1187857)) (node (lf 1053937981860438178) (lf 14631108648) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1477220814650114056) (lf 135805726957799)) (node (node (lf 963857191810515078) (lf 3457353) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1482805) (lf 123159664394326) (lf 1482805) (lf 1482805)) (lf 16040714439) (lf 13429734148749316948012)) (node (node (lf 10805829787) (lf 3506559) (lf 10805829787) (lf 10805829787)) (lf 106115557187741) (lf 119311441764553) (lf 141303419363565))) (node (node (node (lf 1351813) (lf 17249018097) (lf 1351813) (lf 1351813)) (node (lf 6912532515) (lf 12080783412) (lf 6912532515) (lf 6912532515)) (lf 55530505183301) (lf 141302345490593)) (node (node (lf 14161191059) (lf 3457321) (lf 14161191059) (lf 14161191059)) (node (lf 12685025453) (lf 126455917625396) (lf 12685025453) (lf 12685025453)) (lf 128107132035209) (lf 128108608659657)) (node (node (lf 119307280490633) (lf 3473751) (lf 119307280490633) (lf 119307280490633)) (node (lf 828761849185206420) (lf 128657893703776) (lf 828761849185206420) (lf 828761849185206420)) (lf 132506252353737) (lf 1957999)) (node (node (lf 53328528777241) (lf 12885426181) (lf 53328528777241) (lf 53328528777241)) (lf 35738356244511) (lf 123709622395033) (lf 2023603))) (node (node (node (lf 110512261243017) (lf 3326211) (lf 110512261243017) (lf 110512261243017)) (node (lf 1333088032240467976) (lf 15302008932) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 8412634141899923931268) (lf 15772442787)) (node (node (lf 83418980732527781374738436) (lf 3408183) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 139650460008506) (lf 11879702699) (lf 11879702699)) (lf 981897982156300482) (lf 132506789159081)) (node (node (lf 102815008776339) (lf 3457381) (lf 102815008776339) (lf 102815008776339)) (node (lf 136901614182553) (lf 16644964464) (lf 136901614182553) (lf 136901614182553)) (lf 186923151433796) (lf 132507192090831)) (node (node (lf 2617548835) (lf 15704342533) (lf 2617548835) (lf 2617548835)) (lf 140200686117023) (lf 999919527894007962) (lf 136905775456441))) (node (node (node (lf 1679533) (lf 3326221) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 116558433779736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007083520195) (lf 130307497435301)) (node (node (lf 1237015) (lf 3473729) (lf 1237015) (lf 1237015)) (node (lf 62125695672361) (lf 125357748158536) (lf 62125695672361) (lf 62125695672361)) (lf 1062963875027697860) (lf 131407411962027)) (node (node (lf 10805813403) (lf 3408241) (lf 10805813403) (lf 10805813403)) (lf 102816351084699) (lf 188022797295638) (lf 8855513644349823500462)) (node (node (lf 55528088969251) (lf 12080701492) (lf 55528088969251) (lf 55528088969251)) (lf 1441187619047702560) (lf 123710025195679) (lf 17248919741)))) (node (node (node (node (lf 1597575) (lf 1153061708849987774) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 15704580202) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15235326147) (lf 53332690051153)) (node (node (lf 663569) (lf 3178785) (lf 663569) (lf 663569)) (node (lf 3020251173) (lf 128654135607336) (lf 3020251173) (lf 3020251173)) (lf 128106595147973) (lf 128108608413863)) (node (node (lf 1261025489527685140) (lf 3195211) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 169328347742228) (lf 131955757547606) (lf 169328347742228) (lf 169328347742228)) (lf 53331750412361) (lf 132507057873069)) (node (node (lf 10671579287) (lf 1106053) (lf 10671579287) (lf 10671579287)) (lf 12685107381) (lf 136904298930391) (lf 132507192074449))) (node (node (node (lf 188423) (lf 17248952513) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 12886089792) (lf 127004935774371) (lf 127004935774371)) (lf 97926681115943859833552900) (lf 1153045214564909216)) (node (node (lf 12013756563) (lf 3195179) (lf 12013756563) (lf 12013756563)) (node (lf 15906349229) (lf 139650057355316) (lf 15906349229) (lf 15906349229)) (lf 8560262138234951729288) (lf 132506789404841)) (node (node (lf 7969714099905612644488) (lf 3277149) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 20804255782) (lf 126459138850916) (lf 20804255782) (lf 20804255782)) (lf 8855446076609906933904) (lf 62129856929839)) (node (node (lf 87046200935750735069642768) (lf 14227767301) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8523358271) (lf 8265118743802991411352) (lf 135255098540210))) (node (node (node (lf 237585) (lf 3514795) (lf 237585) (lf 237585)) (node (lf 128104447402149) (lf 15704662122) (lf 128104447402149) (lf 128104447402149)) (lf 1630279) (lf 195720318328900)) (node (node (lf 99516339626131) (lf 3522871) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 14631305280) (lf 11745452199) (lf 11745452199)) (lf 5436448837) (lf 8855486620552901755048)) (node (node (lf 837756402579759250) (lf 3408231) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116998273120665752) (lf 119311307530437) (lf 132507192058031)) (node (node (lf 11208532131) (lf 2031621) (lf 11208532131) (lf 11208532131)) (lf 1144019871287689390) (lf 1567303803253391388) (lf 141303956054201))) (node (node (node (lf 647185) (lf 3260687) (lf 647185) (lf 647185)) (node (lf 10994520702001000833058) (lf 125354526933016) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007486173379) (lf 1062975421309026468)) (node (node (lf 47830836387863) (lf 3391811) (lf 47830836387863) (lf 47830836387863)) (node (lf 91882494582086001678942224) (lf 16644636744) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6375989323) (lf 1071986469458690218)) (node (node (lf 12684894365) (lf 3506545) (lf 12684894365) (lf 12684894365)) (lf 846779546229620890) (lf 119311441748167) (lf 1974385)) (node (node (lf 55528357437477) (lf 12886007872) (lf 55528357437477) (lf 55528357437477)) (lf 106115691421857) (lf 140202833862863) (lf 17181802684)))) (node (node (node (node (lf 873787397950718084) (lf 17249067249) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 2031751) (lf 1368103) (lf 1368103)) (lf 14161633475) (lf 1585320401457348688)) (node (node (lf 1712273) (lf 3227941) (lf 1712273) (lf 1712273)) (node (lf 4094009381) (lf 102266661453876) (lf 4094009381) (lf 4094009381)) (lf 128107668906183) (lf 9076870068535266394310)) (node (node (lf 101715094462613) (lf 3391829) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716973740197) (lf 15302606948) (lf 101716973740197) (lf 101716973740197)) (lf 62128917192781) (lf 15906726093)) (node (node (lf 14966579351) (lf 10200743941) (lf 14966579351) (lf 14966579351)) (lf 12953559213) (lf 136903762043033) (lf 141303419314385))) (node (node (node (lf 1237127) (lf 141303956119745) (lf 1237127) (lf 1237127)) (node (lf 1035920284480454790) (lf 14228267092) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 117111747289283) (lf 15504023779)) (node (node (lf 29138736029715) (lf 3309873) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 117660227125306) (lf 4228259887) (lf 4228259887)) (lf 1486230763086635074) (lf 136905372803301)) (node (node (lf 7969822190145161560200) (lf 3440993) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115288703145) (lf 139653278580836) (lf 106115288703145) (lf 106115288703145)) (lf 14295916691) (lf 69826572574799)) (node (node (lf 123705863938201) (lf 1785861) (lf 123705863938201) (lf 123705863938201)) (lf 4228341791) (lf 122610245066955) (lf 17114783975))) (node (node (node (lf 1286289) (lf 3211529) (lf 1286289) (lf 1286289)) (node (lf 128105521160357) (lf 2031761) (lf 128105521160357) (lf 128105521160357)) (lf 56630151028807) (lf 1603340847750348836)) (node (node (lf 117108525703317) (lf 3178813) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 128655746220096) (lf 16040452263) (lf 16040452263)) (lf 7315497029) (lf 13355938164705535279146)) (node (node (lf 1286173) (lf 3539303) (lf 1286173) (lf 1286173)) (lf 105016045559987) (lf 972894631594852500) (lf 131407411994831)) (node (node (lf 11476983971) (lf 1187847) (lf 11476983971) (lf 11476983971)) (lf 1144019321196232862) (lf 53332690001951) (lf 1153058410315055288))) (node (node (node (lf 1695889) (lf 3522835) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 16644243480) (lf 102815948431523) (lf 102815948431523)) (lf 8486430125394151096454) (lf 196819964190790)) (node (node (lf 5838725143) (lf 3178821) (lf 5838725143) (lf 5838725143)) (node (lf 8855301943827497320592) (lf 123159530176596) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14027448523) (lf 1941613)) (node (node (lf 2214846487) (lf 3187075) (lf 2214846487) (lf 2214846487)) (lf 35738222026797) (lf 122609976533143) (lf 62129722499121)) (node (node (lf 88255274378863047984037892) (lf 14228185172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557171361) (lf 122610245099679) (lf 69826438225983))))) (node (node (node (node (node (lf 548899) (lf 141304358887647) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 15033171975) (lf 125905692565667) (lf 125905692565667)) (lf 9445602263833815416992) (lf 9371954918371161194702)) (node (node (lf 1695903) (lf 3408153) (lf 1695903) (lf 1695903)) (node (lf 129205167055019) (lf 109962437656616) (lf 129205167055019) (lf 129205167055019)) (lf 40136939708425) (lf 131407277777123)) (node (node (lf 711652314142883974) (lf 3375433) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12550824099) (lf 16644735060) (lf 12550824099) (lf 12550824099)) (lf 14966972619) (lf 59930565189677)) (node (node (lf 4228112407) (lf 3383707) (lf 4228112407) (lf 4228112407)) (lf 11658630518499585654812) (lf 9076798002144061472918) (lf 1657386792661942320))) (node (node (node (lf 565253) (lf 141304358969537) (lf 565253) (lf 565253)) (node (lf 6912548903) (lf 11274616849) (lf 6912548903) (lf 6912548903)) (lf 46734412128323) (lf 123710025179297)) (node (node (lf 10134659219) (lf 3375401) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 14631206964) (lf 12684992683) (lf 12684992683)) (lf 119310502109321) (lf 9076870067985174806694)) (node (node (lf 119309428007063) (lf 3359063) (lf 119309428007063) (lf 119309428007063)) (node (lf 103915996881045) (lf 17047437438) (lf 103915996881045) (lf 103915996881045)) (lf 123709085573321) (lf 15906676941)) (node (node (lf 53328528793625) (lf 12080685108) (lf 53328528793625) (lf 53328528793625)) (lf 1564735) (lf 119311307448473) (lf 9445818463007429755056))) (node (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 15033171985) (lf 22542605918217) (lf 22542605918217)) (lf 125908377215173) (lf 15504007363)) (node (node (lf 46732801155093) (lf 3506485) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 128655343566906) (lf 7449468967) (lf 7449468967)) (lf 120410416439491) (lf 128108474212521)) (node (node (lf 102814874558611) (lf 3375461) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288604825) (lf 131957099724906) (lf 106115288604825) (lf 106115288604825)) (lf 14698569875) (lf 69826438291503)) (node (node (lf 8265006124671624741008) (lf 15301910628) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115691405471) (lf 122060489244826) (lf 141303956299993))) (node (node (node (lf 1679493) (lf 3244301) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123428) (lf 102264782405656) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 98531217821735768159698950) (lf 130307766132933)) (node (node (lf 7822230218758660702340) (lf 3375425) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62125695688745) (lf 117661166649416) (lf 62125695688745) (lf 62125695688745)) (lf 14027432133) (lf 130307900334251)) (node (node (lf 4093878293) (lf 3342701) (lf 4093878293) (lf 4093878293)) (lf 103916399583387) (lf 1761367) (lf 140203773452463)) (node (node (lf 8338730055520019054755) (lf 11274616839) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738221944865) (lf 123710025195735) (lf 1040443)))) (node (node (node (node (lf 1597573) (lf 140203773386943) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 15435874311) (lf 125906229469349) (lf 125906229469349)) (lf 13356277955) (lf 9371954918370892693662)) (node (node (lf 139273) (lf 3522841) (lf 139273) (lf 139273)) (node (lf 1053944579064430763) (lf 123156577386536) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1477224663142154248) (lf 131407277777095)) (node (node (lf 1253401) (lf 3490121) (lf 1253401) (lf 1253401)) (node (lf 33538661720085) (lf 125358687682646) (lf 33538661720085) (lf 33538661720085)) (lf 16040845519) (lf 132507057873125)) (node (node (lf 10805829783) (lf 3539327) (lf 10805829783) (lf 10805829783)) (lf 12953559227) (lf 136903762043093) (lf 132507192107217))) (node (node (node (lf 1613957) (lf 17249018081) (lf 1613957) (lf 1613957)) (node (lf 6912598055) (lf 12482723857) (lf 6912598055) (lf 6912598055)) (lf 55531042054213) (lf 141302345441441)) (node (node (lf 10403111059) (lf 3506473) (lf 10403111059) (lf 10403111059)) (node (lf 15906250925) (lf 128654940913716) (lf 15906250925) (lf 15906250925)) (lf 8560262142083443769540) (lf 128108608659625)) (node (node (lf 119309428007061) (lf 3490135) (lf 119309428007061) (lf 119309428007061)) (node (lf 846776247694688404) (lf 131956428636256) (lf 846776247694688404) (lf 846776247694688404)) (lf 8265082710607389065360) (lf 62129856929895)) (node (node (lf 53330676293661) (lf 12885991488) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956091) (lf 136904298930329) (lf 1859795))) (node (node (node (lf 6198790635083801870468) (lf 3416479) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1333091880732508168) (lf 15435874321) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 8412670170696942895236) (lf 8634112179769926238370)) (node (node (lf 86321931657363) (lf 3424567) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 109964048269376) (lf 11879702695) (lf 11879702695)) (lf 1053955576194228418) (lf 136904835670185)) (node (node (lf 120407194820755) (lf 3506533) (lf 120407194820755) (lf 120407194820755)) (node (lf 864792845361676440) (lf 139654083887216) (lf 864792845361676440) (lf 864792845361676440)) (lf 186923151433748) (lf 132507192090799)) (node (node (lf 2885984291) (lf 15704563818) (lf 2885984291) (lf 2885984291)) (lf 140200551866543) (lf 53332555767885) (lf 136905775325369))) (node (node (node (lf 918828892453732484) (lf 3162383) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 117657945423896) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 118211393167559) (lf 1062977070778040516)) (node (node (lf 1677910035) (lf 3506497) (lf 1677910035) (lf 1677910035)) (node (lf 62126769446957) (lf 126457259802696) (lf 62126769446957) (lf 62126769446957)) (lf 1695823) (lf 131407411765419)) (node (node (lf 10537361557) (lf 3441009) (lf 10537361557) (lf 10537361557)) (lf 855787295844221098) (lf 188022327394326) (lf 9372026984762365821102)) (node (node (lf 29140078338083) (lf 12482723847) (lf 29140078338083) (lf 29140078338083)) (lf 1441187619047604256) (lf 123710025162959) (lf 2097388)))) (node (node (node (node (lf 1335443) (lf 1153061708313116862) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 16107044871) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 13624729795) (lf 53332690051105)) (node (node (lf 1187977) (lf 3211553) (lf 1187977) (lf 1187977)) (node (lf 3288703013) (lf 131952670539816) (lf 3288703013) (lf 3288703013)) (lf 110514274869385) (lf 131407143526599)) (node (node (lf 1261021641035644936) (lf 3342667) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1387141674136010772) (lf 16644751446) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 62128917192783) (lf 15906726117)) (node (node (lf 12819095707) (lf 1187845) (lf 12819095707) (lf 12819095707)) (lf 12685107373) (lf 123709622509721) (lf 141303419347177))) (node (node (node (lf 319495) (lf 17248821441) (lf 319495) (lf 319495)) (node (lf 127005338443943) (lf 13422362641) (lf 127005338443943) (lf 127005338443943)) (lf 112713432342723) (lf 1153045214564843680)) (node (node (lf 14161240211) (lf 3309867) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488486564) (lf 105565599039546) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262142083443769480) (lf 136904835915977)) (node (node (lf 7969822190145161576596) (lf 3318163) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 20804255766) (lf 128658162139236) (lf 20804255766) (lf 20804255766)) (lf 14430150867) (lf 69826572574823)) (node (node (lf 123705863954585) (lf 14228168788) (lf 123705863954585) (lf 123705863954585)) (lf 69823350956079) (lf 9150593986187843240088) (lf 17114800375))) (node (node (node (lf 368657) (lf 3547567) (lf 368657) (lf 368657)) (node (lf 101716168335497) (lf 16107044881) (lf 101716168335497) (lf 101716168335497)) (lf 47833655337027) (lf 195720318328868)) (node (node (lf 117108525670547) (lf 3359035) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 123158187999296) (lf 12819226795) (lf 12819226795)) (lf 6241787981) (lf 9150666052579047833768)) (node (node (lf 981871590655615122) (lf 3424615) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 119311307530389) (lf 140203907735759)) (node (node (lf 11476967587) (lf 2031749) (lf 11476967587) (lf 11476967587)) (lf 1144019871287689374) (lf 1826911) (lf 136904835801273))) (node (node (node (lf 9961593105864873607174) (lf 3293455) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736874783114616866) (lf 126454038577176) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023044291) (lf 1062977070777794724)) (node (node (lf 5838675991) (lf 3424579) (lf 5838675991) (lf 5838675991)) (node (lf 97318524526761) (lf 139651399532616) (lf 97318524526761) (lf 97318524526761)) (lf 6375989319) (lf 1071986469458493610)) (node (node (lf 12684861589) (lf 3539313) (lf 12684861589) (lf 12684861589)) (lf 855786745484361882) (lf 122610110881991) (lf 62129856946257)) (node (node (lf 55528894308389) (lf 13422362631) (lf 55528894308389) (lf 55528894308389)) (lf 141300197744829) (lf 140202833862815) (lf 1933500)))) (node (node (node (node (lf 1089541) (lf 17249067233) (lf 1089541) (lf 1089541)) (node (lf 2751782947) (lf 17046683655) (lf 2751782947) (lf 2751782947)) (lf 15235375299) (lf 1585320401457348640)) (node (node (lf 1204243) (lf 3326245) (lf 1204243) (lf 1204243)) (node (lf 7315234853) (lf 105565196386356) (lf 7315234853) (lf 7315234853)) (lf 119310502125705) (lf 9076870068535266394278)) (node (node (lf 119307280507029) (lf 3424597) (lf 119307280507029) (lf 119307280507029)) (node (lf 103915996995733) (lf 15436824678) (lf 103915996995733) (lf 103915996995733)) (lf 62128917192777) (lf 15906726061)) (node (node (lf 14966841503) (lf 10201636888) (lf 14966841503) (lf 14966841503)) (lf 12953559197) (lf 123709622493385) (lf 9445818464107210014896))) (node (node (node (lf 1368199) (lf 9482770504547611443392) (lf 1368199) (lf 1368199)) (node (lf 1035923583082487942) (lf 14362001425) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 125907840311491) (lf 15772459235)) (node (node (lf 46730922074131) (lf 3375413) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449485359) (lf 14631256122) (lf 7449485359) (lf 7449485359)) (lf 1486246156383649867) (lf 132506789388489)) (node (node (lf 1269787) (lf 3473761) (lf 1269787) (lf 1269787)) (node (lf 136902151184565) (lf 128658296356966) (lf 136902151184565) (lf 136902151184565)) (lf 14698602707) (lf 69826572574767)) (node (node (lf 123708011454617) (lf 1785989) (lf 123708011454617) (lf 123708011454617)) (lf 8523341883) (lf 122610245066907) (lf 17114783959))) (node (node (node (lf 1417361) (lf 3227913) (lf 1417361) (lf 1417361)) (node (lf 128104447385737) (lf 17046683665) (lf 128104447385737) (lf 128104447385737)) (lf 56630687899719) (lf 130307766132963)) (node (node (lf 117110136316053) (lf 3195197) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 131954281152576) (lf 16040583343) (lf 16040583343)) (lf 7315628109) (lf 131407546245347)) (node (node (lf 2214830107) (lf 3359083) (lf 2214830107) (lf 2214830107)) (lf 105016045559979) (lf 118761551708308) (lf 131407411994799)) (node (node (lf 12013854883) (lf 1105937) (lf 12013854883) (lf 12013854883)) (lf 1581121) (lf 69825498701903) (lf 1121531562716496056))) (node (node (node (lf 1302663) (lf 3195157) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 139648178307096) (lf 129204227498147) (lf 129204227498147)) (lf 8486466154191170060422) (lf 196819964190758)) (node (node (lf 84023517438318590189256710) (lf 3195205) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8855301943827363070096) (lf 125358553464916) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 14027448519) (lf 62129722712165)) (node (node (lf 4228128799) (lf 3219847) (lf 4228128799) (lf 4228128799)) (lf 35738222026781) (lf 9076798002144061571270) (lf 1657386792662171728)) (node (node (lf 95119098552483) (lf 14362001415) (lf 95119098552483) (lf 95119098552483)) (lf 9445602264933595545776) (lf 140202699612367) (lf 1720444884026638398))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141304358887615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 15033491552) (lf 125906229436579) (lf 125906229436579)) (lf 4765294659) (lf 8265145767599913156766)) (node (node (lf 1695919) (lf 3424537) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 116559507521576) (lf 129205167022243) (lf 129205167022243)) (lf 1477224663142154308) (lf 128108608643271)) (node (node (lf 963853893275631750) (lf 3408201) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12550824083) (lf 139652204838996) (lf 12550824083) (lf 12550824083)) (lf 16040714443) (lf 62129722662989)) (node (node (lf 6375596055) (lf 3441023) (lf 6375596055) (lf 6375596055)) (lf 11658617006051033448476) (lf 9076798001593970114710) (lf 1657386792527724592))) (node (node (node (lf 1122437) (lf 141304358904001) (lf 1122437) (lf 1122437)) (node (lf 3154436131) (lf 11275477032) (lf 3154436131) (lf 3154436131)) (lf 55531042021443) (lf 141302345490641)) (node (node (lf 10403094675) (lf 3408169) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 123157382692916) (lf 15906218155) (lf 15906218155)) (lf 128106595131529) (lf 132506789404901)) (node (node (lf 101715631349909) (lf 3408215) (lf 101715631349909) (lf 101715631349909)) (node (lf 846777897163571364) (lf 125359358771296) (lf 846777897163571364) (lf 846777897163571364)) (lf 132506252353743) (lf 15906676909)) (node (node (lf 53330676293663) (lf 12482723845) (lf 53330676293663) (lf 53330676293663)) (lf 4362592315) (lf 136903762026649) (lf 2023651))) (node (node (node (lf 79791760533807327459983364) (lf 3227907) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663433) (lf 15033573472) (lf 26940786663433) (lf 26940786663433)) (lf 125908377247941) (lf 15504007331)) (node (node (lf 46732801187861) (lf 3522869) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 131953878499386) (lf 7449600047) (lf 7449600047)) (lf 129207314800843) (lf 136905372803273)) (node (node (lf 120407060603027) (lf 3391845) (lf 120407060603027) (lf 120407060603027)) (node (lf 136902151184553) (lf 16644915306) (lf 136902151184553) (lf 136902151184553)) (lf 1744981) (lf 132507192090855)) (node (node (lf 8265006124671490523280) (lf 15435874309) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200686117051) (lf 122060489179290) (lf 141303956299961))) (node (node (node (lf 1417373) (lf 3260685) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 105563317338136) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 113812943986883) (lf 130307766132901)) (node (node (lf 7822230220957683957892) (lf 3408193) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446959) (lf 14631370824) (lf 62126769446959) (lf 62126769446959)) (lf 15906513101) (lf 130307900137643)) (node (node (lf 6241361941) (lf 3285391) (lf 6241361941) (lf 6241361941)) (lf 105015911276699) (lf 52232641372183) (lf 9372026984762366017742)) (node (node (lf 1351717) (lf 11275395112) (lf 1351717) (lf 1351717)) (lf 11806208975238779502624) (lf 123710025195727) (lf 876603)))) (node (node (node (node (lf 1204359) (lf 1153061708850118878) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 15436144742) (lf 125906229502117) (lf 125906229502117)) (lf 13624713411) (lf 9371950412022486253726)) (node (node (lf 270353) (lf 3162395) (lf 270353) (lf 270353)) (node (lf 1053944578930204834) (lf 125355600674856) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1477224663142137864) (lf 131407277777063)) (node (node (lf 13745439023113) (lf 3539273) (lf 13745439023113) (lf 13745439023113)) (node (lf 169328817643556) (lf 126458199326806) (lf 169328817643556) (lf 169328817643556)) (lf 8781650092566125297862) (lf 16175177963)) (node (node (lf 12819112095) (lf 1105925) (lf 12819112095) (lf 12819112095)) (lf 103916399665325) (lf 119311441764505) (lf 132507192107185))) (node (node (node (lf 1105927) (lf 17249018049) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 12483436602) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 55531042086981) (lf 1153045214564909264)) (node (node (lf 12013723795) (lf 3522857) (lf 12013723795) (lf 12013723795)) (node (lf 12684992677) (lf 131953475846196) (lf 12684992677) (lf 12684992677)) (lf 7969930299079227113608) (lf 136905372803303)) (node (node (lf 101715631349897) (lf 3539287) (lf 101715631349897) (lf 101715631349897)) (node (lf 846777897163456660) (lf 16644833376) (lf 846777897163456660) (lf 846777897163456660)) (lf 8855378520966094717072) (lf 69826572574827)) (node (node (lf 53330676293657) (lf 13422362629) (lf 53330676293657) (lf 53330676293657)) (lf 4362592303) (lf 136903761928345) (lf 1859763))) (node (node (node (lf 7379382255801213173892) (lf 3449251) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1333091880732491784) (lf 15436226662) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 8412670172895966150788) (lf 1876069)) (node (node (lf 99516071190675) (lf 3473719) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 116561118134336) (lf 12819243183) (lf 12819243183)) (lf 1679437) (lf 9150666052579048063176)) (node (node (lf 120409073901723) (lf 3539301) (lf 120409073901723) (lf 120409073901723)) (node (lf 1116998273120764072) (lf 17047683198) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 186922681532436) (lf 140203907735783)) (node (node (lf 2886000675) (lf 16107044869) (lf 2886000675) (lf 2886000675)) (lf 140200551866527) (lf 53332555767837) (lf 141303956185305))) (node (node (node (lf 253969) (lf 3211535) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 14630977560) (lf 1400875) (lf 1400875)) (lf 127007486189767) (lf 1062977070778040484)) (node (node (lf 47830433718291) (lf 3522881) (lf 47830433718291) (lf 47830433718291)) (node (lf 62126769446953) (lf 128656283091016) (lf 62126769446953) (lf 62126769446953)) (lf 5436465223) (lf 129207851638955)) (node (node (lf 12684861595) (lf 3457393) (lf 12684861595) (lf 12684861595)) (lf 855787295844221082) (lf 1540282755446259734) (lf 9372026984762097385646)) (node (node (lf 55528894275619) (lf 12483354682) (lf 55528894275619) (lf 55528894275619)) (lf 1441187618913386528) (lf 140202833862871) (lf 17181802684)))) (node (node (node (node (lf 1597587) (lf 1148553160883421374) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 16107233392) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14161600707) (lf 53332689952801)) (node (node (lf 1319057) (lf 3391779) (lf 1319057) (lf 1319057)) (node (lf 4094042157) (lf 16644374568) (lf 4094042157) (lf 4094042157)) (lf 119311039013063) (lf 127008828350631)) (node (node (lf 1261025489527685128) (lf 3342673) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1387141674136010772) (lf 139652339056726) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 53331750395977) (lf 130307900350669)) (node (node (lf 14966579355) (lf 1089553) (lf 14966579355) (lf 14966579355)) (lf 12685107357) (lf 136903762043081) (lf 132507057856721))) (node (node (node (lf 581639) (lf 141303956250849) (lf 581639) (lf 581639)) (node (lf 127005338427555) (lf 13422960712) (lf 127005338427555) (lf 127005338427555)) (lf 117111478853827) (lf 9445746397715736690848)) (node (node (lf 7748434236364146507923) (lf 3457327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 109963645616186) (lf 1433647) (lf 1433647)) (lf 8560262142083443753096) (lf 136904835915945)) (node (node (lf 7969822186296669536392) (lf 3375457) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 20804059158) (lf 131956697071716) (lf 20804059158) (lf 20804059158)) (lf 14698586323) (lf 62129856897103)) (node (node (lf 123708011454623) (lf 14362001413) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956063) (lf 9150593986187843141784) (lf 16712130791))) (node (node (node (lf 630801) (lf 3383707) (lf 630801) (lf 630801)) (node (lf 128105521160359) (lf 16107315312) (lf 128105521160359) (lf 128105521160359)) (lf 56629748359235) (lf 195719848296484)) (node (node (lf 117110136283283) (lf 3440955) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 125357211287616) (lf 16040452267) (lf 16040452267)) (lf 7315529805) (lf 9150666052578913616040)) (node (node (lf 981886983818403986) (lf 3457383) (lf 981886983818403986) (lf 981886983818403986)) (lf 4094124075) (lf 119311307415701) (lf 140203907735727)) (node (node (lf 12013838499) (lf 17046683653) (lf 12013838499) (lf 12013838499)) (lf 9371810785588751483038) (lf 53332690001999) (lf 1153058410315186392))) (node (node (node (lf 1302673) (lf 3391763) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 128653061865496) (lf 102816082665643) (lf 102816082665643)) (lf 127008023109831) (lf 1892455)) (node (node (lf 47830836371475) (lf 3457347) (lf 47830836371475) (lf 47830836371475)) (node (lf 132504104607913) (lf 117661971955796) (lf 132504104607913) (lf 132504104607913)) (lf 7449731143) (lf 1062978719843958954)) (node (node (lf 846764701413228692) (lf 3252619) (lf 846764701413228692) (lf 846764701413228692)) (lf 1548349) (lf 122610110881943) (lf 62129856946225)) (node (node (lf 55528894341157) (lf 13422878792) (lf 55528894341157) (lf 55528894341157)) (lf 106115691389089) (lf 122610245099727) (lf 17181802684)))) (node (node (node (node (lf 73733) (lf 17249067201) (lf 73733) (lf 73733)) (node (lf 56627600613411) (lf 17046757502) (lf 56627600613411) (lf 56627600613411)) (lf 8338874188302428700867) (lf 1585320401457250336)) (node (node (lf 1543675923) (lf 3211559) (lf 1543675923) (lf 1543675923)) (node (lf 7315365933) (lf 109963242962996) (lf 7315365933) (lf 7315365933)) (lf 128106595147913) (lf 8781695141208057757862)) (node (node (lf 101715631349911) (lf 3473749) (lf 101715631349911) (lf 101715631349911)) (node (lf 99517816152213) (lf 15705260138) (lf 99517816152213) (lf 99517816152213)) (lf 101553310987325458780586000) (lf 16175177957)) (node (node (lf 8191210140627843104918) (lf 11274616837) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12685058221) (lf 136904298930389) (lf 8892402629997261095088))) (node (node (node (lf 1630343) (lf 3162371) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 14362484822) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 125908377182403) (lf 15369789635)) (node (node (lf 46732801122323) (lf 3391797) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 123157785346106) (lf 3154468903) (lf 3154468903)) (lf 120410416455883) (lf 132506789388457)) (node (node (lf 1270031589472165906) (lf 3490145) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 101716973658265) (lf 131956831289446) (lf 101716973658265) (lf 101716973658265)) (lf 14430134467) (lf 69826438324327)) (node (node (lf 7084274890716363292816) (lf 15033171973) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8523341871) (lf 122610245001371) (lf 16577781975))) (node (node (node (lf 1679505) (lf 3326217) (lf 1679505) (lf 1679505)) (node (lf 128105521225897) (lf 17046839422) (lf 128105521225897) (lf 128105521225897)) (lf 47834057990211) (lf 128108474425541)) (node (node (lf 117110136348821) (lf 3277117) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 16644571200) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027432139) (lf 131407546245323)) (node (node (lf 2214830101) (lf 3391851) (lf 2214830101) (lf 2214830101)) (lf 105016045559963) (lf 972894631594852500) (lf 140203773485263)) (node (node (lf 15235080355) (lf 1187975) (lf 15235080355) (lf 15235080355)) (lf 35738356260913) (lf 69825498701855) (lf 9445854497302006923448))) (node (node (node (lf 1433735) (lf 3227925) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 98967321215016) (lf 129205167038635) (lf 129205167038635)) (lf 8486466157489772093574) (lf 1612349146650951718)) (node (node (lf 118207768879251) (lf 3227973) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550840499) (lf 126458065109076) (lf 12550840499) (lf 12550840499)) (lf 14966989007) (lf 62129722712141)) (node (node (lf 6375612447) (lf 3309947) (lf 6375612447) (lf 6375612447)) (lf 33539064504349) (lf 8191327264458147414166) (lf 1657386792662171696)) (node (node (lf 99517145063587) (lf 14362402902) (lf 99517145063587) (lf 99517145063587)) (lf 9445602264933595545760) (lf 140202699612319) (lf 141304358953199))))))
set_option maxRecDepth 524288 in
private def p2155660 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x329622e86809947313c4d94ca18e6a19f264fcc79114d32763008c9b8ec6203a64cc4710d35325e6008936992b008c010801f02320c5c649cc831109307e4088c1f1025324616c8088991f24743108c8d909e24ea645c6af0fad3226229867a990f320c47348db91b60e1261fc023003e1b3461f4c85867a1f6a641c981117d32061cc8c4297f7008c0108bfa98cb009400f8c65091e31fe28e89ce98fb17942c04bf1804600845f887da98c71ee42cb8c6298f7241c63cc981128d31de391806c911725044454c758f722f32639cbd5126d31c62f7881298df1b1c3eb4c6d88821562635c8c918d326144724c638fae086c5ed8c6298cf0f6416a8372911f25ec4474c658d5e1b24630cc61138d318e4e386cd18c308944cf4c5f8d9a301a62ec3770fe1316e17f836e98b3008c00f8225049e271c17786af139d315e36489ce98ab13242e44c5387260dba628c3250ce5313e01280210a9d31365c8867c9897153c4d94c499186092c623c851115531162fb84c70b95310e40f87f098831c9c0364c3f8496267a61ec6b718770d1c3ec4c398e9e204261bc7b90b2620ec3eb4c35980222f2619c58d0fb5309e4648857184d30c619e87d8985f14d42c14c2d80460084189833318572ddc45e4c298baa1602613c8a5049530962fd858698471cac34e4c218a6e1712463c855118d307e3018757011130761cd806c9837214c4904c19905e1f6a60bc82d0fb530562a78c13929630464b8891e981f0c4c4908c0d92822312605c9071813260448d4c0786821f72602c65718072e9c4614c01930a260a5ffc97912d92ff62fc8586914325dc4504bfb97e21f6246ac85711a92fe640f87ec97ef008c010831297eb11c45f24bf3888a12da5f8c33d0626268a5f7c6a90fad2436429890c97db168c3eb4beb88c615a427c867a97d324a44bc898697cf11c43504be58a6a162c2c14be38d561a825f0c74f0f452f7e1cc840497bb20dc3eb4bdb8f7e11c435a85970d421eb42c14bd9844a0c4c3408bd7917a2f564c2895097a71ea42ae4bd1885a195a5e7c7b5104616b43ed4bcd8a6a16342c04bcb8ce219bc2748448973f142c5cf4bc98eca142c0444bc7850e1be25dfc2330d6e1a825d8c7b70f6525764c2895c973f0b740444b7d8f6a20844074b698c8e006a5b3c4e3054e01b2405cb7d16561f8c5988b6916ce202c5be8b2b0fc62cc458c8a47140e27041cb839500da2e7c2e285c70f5212fc5dc8816973f2df45958b6710161f8c598835f173e205a5b3cb7d16562c643f18b31140e291c5ce83cd10162d9c4088b9f8f6a2cba5b3cb7d16561f8c5b38b3096df0a041ba480b96fa2cac3f18b311632291c4e08b6f100a1fc41cb839500da1fb4271880b0f620d8c2e4480b96fa2cac3f18b31140e291c58c8b6f173a1d945948757165a201440682d70fe20e5c4e0839500da1fb43928b2709d21bec1c98aa7071a2b541bb85f91616202c2ea872b06ea16f45978bc5151a2ec442b892516d62efc5cf4bb1917a251418886530172158457d854917612f16177822503ea19f41248951130a22925dfc6cd0fae16bc2b580f514e12dbe5be8b2b0fc62cc458c8a47140e2dbc4038bb90a0e171c5dec35f0fe12dbe5be8b2b0fc62cc458c8a4713822ef45b7839700da2efc3d487ff0b862f0e27187ec97831ec41b185c4977f2df459587e316622d9c4094bbd872a2dbe5be8b6f16552eee13b837097730f3c1e68088976f19043d94bb58eaa206c4074bb381f603e45c44bb192322514329842d15d21b343eb87d90b5e0d042a68a71018a2a9a5d7c3330cfa2eb64678b9192e2255a5c4c22b045a2d765ae8006970b1ef41e78603102d2df65be8b85050a0a1c5238a0713822e2458c84c9098e2e4400d808902a20c1c5d5c36f033a17125d4c1510b892df65c28287140e27045be8b9116312e9e428894a974b03d419a4ba3885a152a5cbc22506652df65c28285148e281c4e08b971632053c0a8814901122df45b28ba18de214342e14b9f88ba2ba25cec5ff0bfa02225cdc84d117e0c425ccc7bb0c861eca5cac6730cda1b0c1084b79800e07dc5bc4b918a8a150c00d4b85970a2e443d68b95172f172458c4b95970a2e443d78b8906e52e4e1cb8b6497232e145238a0713822c645c884c917120dcc182830700352e261cb8b8897231bdc5b2839706e62e1e3d885c8970b291c4e08b8502de2e245b28b86971f1bcc37c82b309c601b25c2cb851382281c5c7830500362c6452389c102922d945bf4b8f9382281c5be8a4706da06545c786f30df2138c5c8801b16320524263806d01120ac416c81e49723132458c4b8f832a291c50389c105ba02242838b87163205245b24b8d8f6a2e2e40c88129713291c4e08b19072a130c0364b87940e270437b86490c96006c5c2c151163121be437886380b22116422886297071cb433e4b81907e001a5bfc64909921bda5bec6490c96006a5bdc00716f3016441f897b10c12dde4c288c896eb1ed440c880e96e71ed45b8c81910212dbe3f18b6916612db642b845d16d7254433d4b698fe22d9e40c8b2e96cb1c7438d806c96c7131c2fe85c296c311c42be446788ce2d7e262841e96bb01d4421897d10dd2d6e437807496b3104c20786f096af08cc3504b5581ba157a5a9c153001201b25a8c029014e05b40a9807700d9) (q (ReplayFast.packedGroup 6 0x1f5419e8a3301ea06bc08b888310ae232419b8335044a0ecc5278be114bd35665298d539a9e354a6abc6af17c1355641587ec9a9319fc513842d1476169c51180430b3e291c6a28a3f0ca207d451581e714a614746a78d491aa70c9c6a8c3931a99352619e8d49035e28ca6a7c2ff1a9b1f9c5174d4b90321fb26a4c33d146603d417781170f0e2ffe5ff88868cff079c3278099012a017c02e867f149e296c35b826d0fa634dc6a3c7290fd935162cb858d146e10b451d4d438dfa194a6a0c56d090a045269fc1a90182044a421c97d108534f60d783ee90df21bc03a4d3b86ee1fd269cc0f50ad934de5298be11a5d348614d829507dd19fe529867f14ae1bf43968d209a6b31f42434d21928e079c3298a5b084219dc6908a37085a28ec2c6859f147e291c699c45d0a3a34c63be896916d726145b54d218136026404a807b00f2277c2cb86cd04ce34842584d2b876203ec19a467f94a634ac33f4d2f8fc6297a695c7e31a5534b60d383b107d934ae40d8a5e9a530d04136467f8cfe349e37d87ec9a4703142a7467f928e194c0f384211a4628dc2168a3b0cfe296a692c37907d519fe04d8099012a16342d386c9147e288c3d1826708ba1cac10d867f12ae03d442888cf066d348e33b809b0132025403d807913be1b2c13384b114b6165c690c23f0032120268fc379061d2f8604d809910362f8268ec6fd1a15346e2fc8a429a33218402c4d178baa18d268ac1f517a1344e6858a369a1317546844d1180321332687c3c708013436062854c9a1710b43294d098b86290a683cc150ca52e064208b809a0b11742b44d038f4a295a680c0c50621311629e8c4499ff300c32a491192f6244267ec40f09c2113a391c8330e4530761ce8c1c99f7139c272866c99f308dc34e4cf599ea33de39287ec99eb31043f64cf3901e204c1e58b9e8ea311dc3a84cf199e22ba42c98ae499e3165c2d48b0a99df1d4c3d14ced807600fc2c389fe99d31fb4392872719d133ae31d86708e471fb4391872119d301b4673c39d0fe1338e021811899c32c5c2c68b0699b314f42e14cd588de1a6a617c58f185d3046358869c9217242c608854e997f25c448547518ea21a6a651c6fb0cd931fe22986a498b3086c1994c2d857a0fb24c7c38d0fe122fe4e988ab1336008c010898f117e1ee43db87b5136e271c4eb87e5134e30fc4d18313117a230c462885710a2214c4a8894b1242328c61687e119aa32fc4e789af18af1cd46674c2d86920d2c4d58c2d133d30fe1c987f0917f008c0108c3f18fe312c4d18313117e21343ed88a706920d2c4d58c59133d312e1a187da987f0094011802117a6268c18988c510a61f5c4908ce697a70d0c3ec498f93a622ac4cd80250046008441789ab105a26fc4c787b90f6e1ed43e289b7138e275c1d985d91056273c39a87fd1306215c45e89190626268c5e98c4a931f274c41789ab004a008c0108ce1131e268c18988bf19b2230a4c7c9d3105e26ac6708ce30fa21f3c41689bf1156266c0758995131e0094010801d187e153c4d980dd026e315c0284ce3804a008c48d891f19b3213442888a71296335432b89cf13861b0c66c899e99c333846714ce78b4e312a671c9d3105e26ac455899b004a00843ee85a70b5e16b42cd89b3135e26fc4db854f1232215c492898319c6275c1d987e30bb2272c2b487fd08a6117439589c719cb190c34d4ce39032274a670c9d3105e26ac455899b0046008400f83430696268c4cf8313117e2134453882b19ae273a63fc025003e169c2d785ad136626bc4df8c7f189d337e42b89250ad132fe3608cbe98ff246c48f884d10a2241c4a58c7f091d30b611283b31859328e2d38ca298b3008c00f8c588f071bec3c14c7f99aa31fa66ecc03062d336e4c2894497d32fa42b4492992f224a2646c9851249318628e891d191a186a62bc6c318be270c4d78cab18f2315a61fcc5f0d6a318461f4c5998b2092a66cc023003e335a5e9c0dd17a5335e177824e996b2f544a24c3f8d8232d461f4cd58d7632fa669c59b01ba334629a855c996b32d44e148dd92fa2372663c3a1073e331a667c45d0cf5333629b87b2999718f43d948ab9156274a664c38d0fe9331e390806c998b0bfc1c4832686630cc41f648ab81ea22aa661c7fd07da1de430f4cc18a3a187a63ec951130a2412455c0eb115626da5fdc1510b9522ae3dc88ab137e164c4dd8bf18a7a31f2455ccc1004a008400f88ab0b1a165c4d989af0a9e246c4268885023206bc5fd89aa915733043dc8021003e330c08c81af13562fc446188c510a2214c45589211945330e0128021110a22244268851123622ac6254cc1905e26ac660882d137d33063dc898f004a008c010801f003a06bc08c8885109a22fc48d89470626153c4d189b30a6a16342c185590aba103406b801b06021ecc3208cbf9956270a647cc8f0aa1319648d898112712fee627891b1242213442988c50f722fec62bc907114e0094011801f18ca092c247899f0a3a315a631c619091d22ae3dc87d70a6a160c2298025003e22ac485848b135e318c61f4cbd881a11ea65dc6970f6532e62ea861e996f0e4c3fa4cb5993e32aa659c15106e932c61cc87f0915f215445748a992f222a2657cc1517a132b62ee87fc995700940118656995311143364c778e4231da653c7350cf5) (ReplayFast.packedGroup 6 0x23aa645c7b71915359604c80971ac938a651386cd096936c63958db09c4f0bbc37e8d669c4b0894021824a9c470ecc19a4e218d521a725f9c6c1013602545f94e1f93121e1470ec97112dd386e41686369c33117470bc51d090d385603c807b0c7a18ec3b54e138f7a15f2708c3030f65383e38f809b013220ac35d87a49c1b14d42be4c0d8c76083435686709243248460683109c171ef44074e0994a619fc6f94e0781ea36441d98da906692f7e04c8097067a2f7a702c33517660cca438c87100e9380e07a845d0ad938063dd880e9bff03d451f4dfd8e561e826fdc621127f250449f4df980ee277c06e80d7020937de29a8b609b03005c0a88d809beb12bc51b484f909e02e446083109be71bf432a4df18f6213245bf836b0b9537be04b80950686169c6f24ded88ba15a4428c92b10a2255c3404d71869235c419a4deb92ae2144467833298671ee4619411b80ee277c08d80a50209260e4c18de9930a25a26f3c76f0de1379606e813a9bc722bc1274de18d6e289a6efca531bbb1cb433d4dd5817237526ecc3a51bb21dfa464c8c912a20ccc33e8ddb874a376639588109baf035c1964dd58842157a6e9cda70f6537460fa865499b7336c4644dcf8b36288a42bc8571306372a6e6c59b1895372e1d987fc9b93026c04c882b0d5e1e8a6e3c6fb0ca5371604d80951b8711c435a8597096937062cb87dc9b7f03141894dbd8d9a35bc5134dbb8a3a186a6dcc987119b25e44664db7930e36d64bc89549b6707d41878c0317a136c639a872f149e294c32186f09b5f08ac33e4dad88ba14742b4892510ae24dc30d4dab80ba26640eb82109b5324b44a088d09b4f005400b864c9b4b026c04a807b13be017c4cc8481089e12c25b4c9df133219145b4438987120f6a6d1c1f5062d368635486bb149e295c1128d9f85de09326cec0f5035e15ac4928857126e18726ccc0c51b321532429c8d110a624b42b54d9b80b6266405580e69b33364c48c4d9790ae24942b54d8f9b0e0c426c6c39307a1353e04d80990e922f8638787a0907f294c33f883f1b1a19544a2885712a2360c3da87710c9e026c04c809500be26644108be10f46293c395867b08a6117451b85a30b5e12c451d8a23089e104406284131456353c3d94d8d8dfa363452b4d4785de1dfa41fca531a5e1f3c33f883f1a4e195241fc94510ae20fc36386af146e363c527483f8f9e193c02f805d1a8d1dc6327805f00ba1dc441f87cf0d8e351a41fcd831032360c3b885a3147619fc529864f0136026404a805f00ba20fc32a89451296215c4288951123e153c21084b108a61fb43948be10f46293c395867a9b0f323445e47718ee228da657c36302a51dc6529867f195e28ec327805f00ba1dc43948d4b1a5d1dc62cf8a470b4e288c33f8d8714be17643b886551b2b25146c9c857124a364607a856a8ee3294c04d809900f601e437d8d8d0f9e1abc3b887a09b0f361c33f87b510421f643578a4f1b1e215c4a286550df635f26c7c45d10421ed449289510ad219ec2ea872b101d361e33f8a53013602643e987d5107e1e8c32a872b128a215c4a887e314be2f846c34d8d905620fa6bcc67f017235e45118d8d1476296c2d78a37195f10b46574d8d8b4e296a6c5c3410fb136260d2861e9b0f333c5274d799af2360c52d8d8590321fc26c1cd2f14a5360626685ca9aff206c3f74bfd8f7a2ff26bec81b0fd935ee685842d182935e60868d7891df26341f5885590aa23ba6bcca5300f6017c02d89990fce28bc521839301d203842aa8017014e35de26685c89adb260c42b89450ca9354e3b887a29a3708945134cc58e7e19ea426c84f1292195233fca5303ce19fc426895314b633146b68a2703ea354c5154cc5998a28cc52d867f109a241c47388cb110a079c3ea87cd1a3628ac1a08343144e288c6bb8a2f074e0cd419980f50436090c1228225147e293c2c985971a8a291c51b848b035e114c1f381190d420ddc05c87af065935de52d867f109a232c6628a331a3628ac1a18a230682289c44281e705fe35e451f80f51aee04540898043035e28dc2d48a469af319fc42688cb14b633145198d1b14560bfc1a18a230682289c44281e70b26165c5238a37035e010c08c8d77817235d61c9832c9a371f343ea87d303ce026404a81f5144e0d2c1338a2304360cdc19980f5074a0ecc51f8a5f1a36204a662ca5b198a0d1c19e8a2703ea28aa662ca5303ce19fc426895314b635b451381f5145633146a64d738132025c03c80770fb2100c3da83da9ae303d45114d6f844a19f26b6c099012a098c136821b0d921adc52b8b83149d35ae5238d698a3a1df26b3c51d0f0d35961d283bd08020e345174d638e7e19f26b0c0f51abf0e9c19a467f8cfe296a6aec4210ac1356e3298d598df61fd26a8c2250d013526180830300351c0e3818841885e194a33fc9470cfe2102681c6af10561f6248dc335022e218646489851105210652986530df61bf46aa8a56907f026c04c86fb0dfa340a33fc67f144e07d451581eb03e6246c0f38a5313b62654045805b1332352451b85a30b5216bc51d8a47144610bc2138d590a9a173c02c8861108220fc003809d01c6353c6a8832c9ab3276c4ca808b017a030c5bd4d499a8a28fc33f8a2703ea28ac0f3842d1476167c2d38a471446010c6a48a571ab2))) (q (ReplayFast.packedGroup 6 0x24f2770c82f131d3b7e07a83371b5215ba45cc7b90b361f6a422c0eb066d210e421800685e30bc402c8845117123fe4bb88fe91fb25f447e4edd8d9a16bc3f04edb871a1fca76cc6cd0fb13b5e053816d01cd3b560ea82169da7012c0984ed18a22114c25a4ecf83ba076c1b64ecd8e56114c34d4ecb809616bc09c4ec981ea29aa763c759102d3b163f18b008fbf1ee436685970fbd3b0e3d4857e9d8311a42c14ebf85fe0db275ec4210cad37063dc8dc09d771ee43ee4eb988d215f275bc53d15f13ad62fc88169d6714f43d94ea38f723a8a758c6c90fb13a9e36187d89bd31df44a8cde912a13a8e3668dc09d1b1b343ee4e258bb215aa5c7c37506da05bc5c74dd380ea21b442c4d8d816a374a676c2430ca9331e03480670e5131a629b87f118422f362e182b302de2f0c03643d5833206745e643d387aa020c1e94925835e36441f58c69124913be2eb861f09de15a2648c06900d60e8a60fc32b064e05d40714bcb97962ee60168670930b139c296478f99da280c3c7494787323632464c3a706651e3e3dc8ea3128e208460f87b91d4620845a9894717721d5c1678e0b0bde3a9c3648ced19222c74410894716a61ee47518ced17721d5c1678e0b0bde3a9c7588a8b044a2ee416787571042251c70585ef0f723a8c5a98ea71c4a1e8437d8ced0f1e15944648985128a331c74686529d631aec58d4d7f840219ba5dcc7b9104233b43c78bb90d921f641a08aa497731ee475189470112180c648819910422d4c5dc853f08f616142cd83cb1afd2ebe1128bae9aff1ee44a3882119da3a8c04486031afe203a718c7e7156d35fe4108d7d0fe21e243ec834d074226f463b4bb990421ee4301880f0e5606645e689471d462ee41d28ced19222d4c71885810b0e166c229847b08321ecc7598d7f06321f643648b1d1d622a2a759c72b0df61c7c3c487d906823acc5458eb115fe2bb453a842d0086194c63d848a9d672ccc5478eb1844a37aa676c7b91d46251c41085650bf214f4409880f19da1d5c0448eaf832a17123c7cc910f723a8c4108b53128e1594185878f0bf214f4409880f19da2ee43ab8089033238c2756c71f0fd932463dc8ea3128e20843a78e0119161abc40886030aea1a8c5cec03d19211e3e3dc8ea31042251c3c78b9d1d571d5c754c3cd10212e765018b9c8f1f20845a9878f0fe13a8e3008bb49d1b10b45734c6f805200b42af4b538f72165c637494b940602223c7c7b91042251c4a58d7d05661c7c39087890fae166c3c785f90a7a204c2e2819502de2d4a3c7ce8d16361d3c3c78b1c9297251c41087b91c1620442f786010c06252c75187d70b2e0f441678ea78f3a1e8c390852c9d4b324c1884ea39042251c3dc88111c161804301894b0bf21aec3648e2506ee0f4416787a10df62c6c74c8a8a9d4336cc5764e9f8a6a16342ae4e258f2e1fb24a5c3c9073a02244c98c770fd9251e41087b90132026c7078d4f1afa1fc452586fb06ee3a7c4a388110f461b24513894b1d3228aa4a5c07900ee2f7c1e849478df620843dc874f0f12293c3ec87d70b36165c6a2867f144628dc32c8947129626044b888a711860c3c51583411c4a289a74fc8210fe20ddc6be86fb1c1e292c6a787b9072628ac74f87890fae16342cd8d450cfe28ec5118659018a253c46383109d3f383c525809b013220843d186c91d3b3a645134b9d81122ee430188128f1f206c6be87890f1e1bec1bb8b9d085a36cc3298945129626144b888c306220c3c06281e713c62674530804f04ce086c4644b9d9afa1c843ab87550e9226c44fb8c7702de2e745734e9b8fce2c4274cc1f51d12374274bca1b01113a563da87bd162938c671885869d27005c748c0191c5d3a363a487570eaa3a344fd89b51afa1c8463b816f15f22e765ce841b8b8a171c20d84cc9d1b1d243aa8e8d1afa39f439085370ac200b47428c771d1f05bc2e44e8d8e923a346be4c9f993e092a746c9bd18ee0e5c745cb1f0fce2af2436c97b10d93a26601830e9d0f117473f4e85881e1332741cb230b462b9a73fc67b196a194a73ec02902ea31da663cd7d0fe239f466385351cfe31dc740c029005a158273fc53502ea0e842ae858d1561331e4dc8cc7154539f655089b5198d07c60f88381061d39ee2a58c130cad37ae6f586829cf310b42438c0b9816152a73bc5d91b9539d639a8dca9ce71ed441087d69ce31b1c7194e6f8df639b617787869beb026c04a845308ba37d2735c2250d0539a66d587b29ccf1ed452f495792ae25c44958d389cbf397c5174d499332277c6a44bf38b462fca48ec979123939963ac880e929325e44a44e63903234ba730cc7b0ca5397e3f28a5e910f25e44434e5d8fc6294a5ecc1f517b1396e41287da9cb30fac63583349caf1bbc2e5490992f224226fbc58b1bed395639f8d6e9ca7233419a4e518fca28ba469c8f111a5393e37783749c9b1cd43978a4f0c86294a725c07700b6392605981529be31c546f84e478f7e005c23a81050b0d391621685509c8726644ef8d490f6539066538a4e9c7f0e9419a4e3d8e5a294a71dc51d035e18826fbc7bf1bed38e60fa83129c03206c3a78e009c6f15a433d8e35972224aa719c09b012a277c03d84b5096e10dc2404e3188f6005c00c84191c5f0c243d94e2d81360264395873f0f421c3c5294e2b9c3a) (q (ReplayFast.packedGroup 6 0xde44efc2ef13bd001e218800712013d861a487da9ebf1ed44094f5d8fca2c927adc7ed0fe20e745b24881910221c27accbc3083e13a43f64903800e240a7abc5cd085e152a7aac37913ed3d4e3f28abc9ea32c9458c85d916113d3e13c86f49e9b13fc28484b49e973ccc20c8582971f0a1c5c74f498a3614544374f4781ea15ba7a2c19702a93d0e0c881c09e83111c3394f3f85ae0b6c0f24f3d846e1a92388c2870e221bca79dc0870a0a3ce637c89e705113cde2848505083d3cd603e80810c0d3cce01f803b0b0504260cd81089e6313fc2994f2f832e054a796c07b00ee1832795cd7914953ca632988f6977300ac5dc4f278a3a010c2464f25953235445a146058c0a1434305808303361dbc34685829e4714343b78f218106183278fc64b0c130c043d946058c1202143024f1d810201f43064f1b8f221e543784f198a7219243d94f178ad63c566d483369e2710dc2574f118336042a787c6450d353b5618087b303b20c9a723c329065e0c041094051812a014267ac9d514b601b25a8c5370c7a10fc26485610de2279c2e4871716a12efe004800b0611287e07a8a6e94371924325801a941700541818a0a942f01a40a94a13805600a41974a0f807e00f435249e383aa278a505c0d7140f0cac19482af0425280e225855893ff168c4fdc6b50fb927de0fa830e93e70e9c1f449ef8992107a4f5c6c10fb9279e37882a70df1278e151821093bf0e9c11289dd866626f663583e8933308941268d91008d264e41a8cf4930314fc723401b93a2006a4bec9b912f925ee4da897a92f326b44bc4977938225da4b8c9d512e1259e4ec8966928327344a04935936224d2496c9a51259244e4ce891291f3272447c48f7938a23da47ac9a111e923ce4d488f291e326f4478497f8f6e2efa044c9990111238e4cc88e2916f265c45b4039804e00e2017c991005d0b2e0158ed485430b2c1504051804e0142026c0270099013e013804e808f02340234045811a0112024c08d0091011e0188046808b00c4022404980620122044c9930111004e009808880230044044400f801e022200dca17003525f64ff801a92f727ec00d497993e6006a4bbca07003525c650d801a92cf287c00d49419426006a49ac9f7003524b64f5801a9227278c00d48f9941e006a47bca0b003523d64f3801a91e727bc00d48f19406006a471c9df003522de4ee801a80ff01fc00d407d80fa006a01fc03f003500f601e801a807300e400d402f805e006a040c081003500ee01d801a80b3238c02c400791c6001a44ec8e31139217e471885e80eb24d403a4849926a2122433c96710cd212e4b3884a908f25dc423489b92ee226a440c977110121fe4bb887e90bb25dc42e48b392fa244a458c97d116521f64be887c913325ec458487992f221e2439c97910e521ee4c0887a83a326040e840a39302028a43ac8f110e921ae478886a911b23c44464877928221da44bc9411259102e4b8840a859325c416447e992fe1fa2205c8f7081521ee479840a90f323d4205487791f2102a164c8b70591074644b81d090eb22640e840a390ee028a439c879014521ae43d80a280eb21d403a486790e601d202cc86b00b1219643280589097219c02c40079096001a424c849000d211e4238006978f192c5e34bb380662eca5c4c035171136360598d8c9c8f004c7234d818a8a3602679c03f19e53ba631e8ee89ce3168c7384f0d8e5a333a76ec34b1db930e63dd8c3898771b0c61d4ecb86963b2a629c2ff18a52f2601f8bc881fb00cc07e42f381220bca0d8c08f036106ce04781b28197008406541f9804607e20fdc02303f508be01a822e88cb00dc2324431804a10c228fc0930a3d2efe3238bbe808f007c0234045803e0112290c0930a41012600f8048819300840644dc18d82370276ac2a31da90f563dc83d49db720bc76d42a181320a825efc82f17bd261604d8984997b00fc65e4d4f9036353a5fac7bf17e914ce04d8532890300fc2404479807e11e223ec03f08f911fe01f847e88f700fc23d444d805a1132028c03900a114b604d852c8a63026c298452f813614ba070c02901c1039601480e481c700a407140e78052039a17cc09905f10bf604c82fc837f025c0df41c5812e0712026c0390099071e04b81c6809f00e402741c1812e07025cfc03f173d041601d8104821300ec08441078076041a11ec03d047908e601e8238821700ec0854449805a1122074c02901d10bee04c82fa843300ac10c41c3812e070a11dc03d047508fe01e823e889f00b4227444b805a112a228c02d08a1085e0158216842700ac109421580560852108c02b04213b5e0148ed69d0b13847424cfd805a33f2785c6c30fb93c260ff820905150a8615082fa9e0f06bc1f54f05898e170a781c4c70bee170a780c83b131d3bfe1f887f09dfb131c321875b0de13bee38a87f49df310343504ef7809604ea77ac21b1de7114c35047518f7e1d4264cc7bf19313bc637385c8918325e44604eef8f7e1eca776c30706dd257e4c0895e87ff05ac1ff4c3d8f6e30f2775c7b510213ba638b86f109c219b2389c19706dd1c46388871300d93b9e13f836c8fe72d943f9486d90da01d2772c2a7051531c63de8c7088671234247840708653b8e16382c5066521a602c893510d1255622e897912aa19ea4b7c96f12e2) (ReplayFast.packedGroup 6 0x320c86fcc5d0621437619a8b9b9736232a86dc6711675436657083a71595435e45e88c5191a222c2b6811521ab114c22e804109662bd2869c36f054a0dd2868c0b9018a157c58342bf831618c20e7c2bf039e09ca867cc5b06e60b5477250cd841a19ba804c7ad2012194a865c72f0ca643266a390c798f225aa862c335216e0ec443650ab8fda1fc415990ab00da139c317863907f6430e0c881bea15705cc0ba90aaa183202c55f50bf948e0044007897696f307bc5bc4fa38c863e8a0c4c03710c6062285ec9510efd42ee0c98104a17319143238940831313d40c48b5aa16f0cd41618336a16b02ec18850b38d8a012c2594f398f5e3ce2858c011002600ea857c5830a1232f2805c50b197940262108558980b30141894bf781260234805429390621fc20e6c1cd052609d2010c021003e22fc5fb9009133542b6446892e8143223c05050ab905a158c2ae86390c661ea427f84e50fae128429750a985660e8a853c493081a112a5f7c7b717dd429637884150a0611e26f9c1f51be5264e41d85a9212a1b043eb87a71772339c4c950a38be217b47d750a19c3a1df284fc031006a282484ec1f50495417e049905ea137025c04d863498831c9462050999fae07d452444298852121a84bc029005a158c4da5095812e026c31c5093806e00cc2b6509190da2164023508f8bca18ca846c42f0e0e3e92810c63b20412d862c88b609fbf3f7c7ff508b8e0e1e1a844c1af07d9421e384877e843f087c33e503d8c861c54355903d0de54216207908389c2112a83fc5c5202b408c2b04fe38d5640527efc7e515323f8c83b882f10562b845a6837905de420c54c882f15c220ac5a682ef06f241fc54c882f15c20de418781e70fce2d2438a863d1fbe19ba841cb3b20fe3d52840c85d10c941fe64188e713e541f642a8942a0f7147422e856920f3416c24350778fca2d3a83ac51b09b61df2839c7e7169141c622a8568a0df14d42c58558a0db408c2e2506b8a6e1572834c8c10621419e2d789eaa0cb13842e450638cde19cc3608448a0c314d429b8f50a0bf02443c2505d81263d2282dcc8d120941662b7892b197e3da282bc59b1d7541561a489fb8f6e16bc4fd50538a3a1e12828c59716c127fe3db89fea09f0eb4826c3791ef9412e27e8530a0933cbc2e4504786ee0c42822c5a3200d409e81385c2a0871c3433650418ce640fe4f186f6a07b278c337503b8b9e40e6063854ca06f1a9c31d871f0cdd40d61bc8f06a06714746dd81630c3d40c63978b2ca05f146437f877ca05b192c3d9502b86ee3562814d0230b91409e0cb85c8a04b187c26a861ca04705b405380e088cb010c2468465091d3da601b80311ed227d2810c6ab1931407e7d08b5aa03b114c246501b8e2a19ca80cc2470d05405e515800f0026004449650158c7632a20c0c5350abd02860c080a1027d404e2898459091140460c485d716b5403e00888f4912b00444b841b1912a2d6c0d8900d8a26187a455c021003e22ac08a500b891e28d2804c8c511160452803c4450ab1401621f8558a00702fc18a5001817e1532212c86d084a2d6a7f1cfe31fff1f945594e8f8fda1fc429b8e8f17993ff63db86a49ff710bc4374ff9955e1cd45554ff7955a1cbc5574ff5818604627f9c453090d109668c842510853fc63f28b309fdf2cb43978b2a9fdb3e846864c63918a222c60d88c3197e0314021842d1746318c6714feb8c7a19ba7f4c86d16b621c44238d191f4210927f3c1db051130a60758c289fcb229c1244fe38fca1f9c5a48a9913b2297c7ad8ae106f23e0c59d8d271d313f861bc8fbc9fbf1aec3548b4d13be2d0a7e2c5af1f893f76490854c9fb7166423885829fb310b42a74fd7811a02441274881857a0b14124455190da2d6c68c8fa1085e1542212c4250a9503f619a8ee3110203f27eac0bf0a9d3f4e216865a9fa3165c7b24fcf8e6a2b627e6c9c50e2a1c7c4e6872f13a13f2e59b872f16693f2656d872f15b93f1e0628e449f8b1b043eb4fc39372267445cc34911713f062d78f649f7f165c25b4fbd818a3c1c7ddcc8706213ee6325827d0de53ede1bc8fb5834e0faa7d9c37f1f63031c1884faf8026003c01e4fad8c7a1c643394fab8086123a7d4c7070a361df27d2c1f50cb53a3e1ce8c1d178613a42e48fa50ac12f363f887ed179a1712634c7f10fda0acc29b8e8118d23a3c38a872500da05bc0ba85c90ac23e9e2828e849d1f1fc43f682b30a6e3a046348e8f02ea01b45e185c91f4b029c7974e8f856614dc740855d0ac2168c274844b00da103c7474fa38e8e1a6a7d0c5cf0b9a218a7cfccbf111130ae6158f549f3b300c1894c0f818a303c6864f918b9a3e424b2c6fb1acd1c2e385805912c9119620384649f3716343dc87d69f332934506886e9f2f07d46ea4f958d8e2d327c9c1af022d375663c8c830cae37541894f918a2e186a7c7c6710cda0ac41084f8d85de34f27c5cb450a3a2bba7c4cc650a953e1e49f861a9f0b10840f38cea9f071c543f64f8188ba38da7bfc6bb0cdd3df617783e89ef70ef419a4f7988ba2b9a7bbc50b08f13dd631d86a90f6e1a6a7b9caf505de359a7b8c71f0cd93dbe38088629edb18ec3364f6b8d5e1f627b2c7b71ec93d862d38f609ed314742464f67874e2b827b2c6b50fad290e049808f0c3d252e521894a9ec7)))) (q (q (ReplayFast.packedGroup 6 0x20b44e08cd121ee26d441789ad035e031440c89d91056006c3d78065005610b428e89c51852418c4b986fb1f9a1df26adc00900160034794882d1382334487b89b5105e26b40d780c510322764415801b0f5e00b4032802b1f8626c428e8d5b138a418c33886fb1f9a1f3c3be8c2912e5356e66890f7136a0024005800d1e5220ac416882f018a3f0c4d889c11ab61f4c3e790fb11ea318e0fa8c63062543ee031802700564286134826d059a0bea6adccd121ee26d4004800b001a3ca441689c1018a20bc4d681af1056006c7e189b10a3a30a44a688c506220ddc6ad4c298f561ec4445893f022630a430f4fc3801a002c004859720961b0436689c511ea30160fa8c049e5333443d58fc30fae164c4e0800d0012002c2cd89130fb243dc4da87af177227142cb80c51362449488789a1068e26b418583091e52006c850872b0fe20ddc1ad8fbd10220ecc4ec4f298f563f0c3ec8cd121ee26d43d78bb9138a1f5c2cb800d0012002c2cd8913018a26c42169125221e26841a389ad0b2627043c789d907663ef41bb87ef0df63ca2850c51d0fda1fc437d90a09f87003400580091f86271436188f50d76006c87f89ad19a21aa447c87af0056019487b90630e2a273439686fb217b0bbc11290bd0cf942861bb83112142230a7e1cfc31362334487b89b5085a0024005800d21f6448c48980c5224a449e6938652a24b253c46390dea2471eac890c59b223f0d2c3ed50fb9f8626c466890f7136a0024005800d11ea07d468a894f118e31741874fc38012002c00686c10d9a1ad436389c511ea23e400d81f51f86253c6e886fb0fde0ddc18790fb118608944d68c47223b0bbc1244fc399a243dc4da8565115e231c18980c51f8626b488dc2ef2233089412451179f3a196a88ac1f51d123e92889c8110c0618041e48088a21f34544d84e819c3a359a72cc6350f9e18c24f9c2ef13e5334666889b90f5600340058009105a443c3ed85ad12261fc474089a505fe26a472c910d8fca2762740c3770f623a044da800d001600241858d8f06121754886510f801a002c004910f11e1363e0628d8f1b21443e88785d519a220b43f8800900160c64184836321f626b43d8800d125a26e41bb87ed0df601942f485c90bce276426683b30e1e1c5400d89c5222226841a58e07122544460fa82ef109a23a41f4510f8012002c668882d0fe20c64184800d221b2f04478504b805a009c03284b3209612da885c5ff11e1442635a8478a20f0bbc47a4cd199a220bc87fd0fb0fe1334687f89d9001a002c004910719a224b2883c2ff220b1f944d44cd1a1fe27644dc89c10f623a044da85d9135a381c4ce80610052009c006800b001223c48829107026204cc3e987ed0fe21bec1bb8cd0a20f1ec4788810b03261712882c7b10386062c87885c4a2073e0447c4f398eb63ce2880c5050b9143fe40c87f106ee1fb437d89b913821ec474089b50f560184006800b001243ec4d69101177e0bfc1ad892d10263c448788cd1122603d40d78d9121fe24ba668c7af0052009c006800b001204cc09887d50b5e0d2c5dc89b111ea27140fa842d061e300c32d4bbfa1f61eac030800d001600245df831919a23964489510190321fc487d87ab0f62003400580090baa2dd440988f106b60b742e2819507a143fe006800b001222344698113066a03141d389a521fb0bfc47950fb8016002487cc399071a0c2287bc7b10b1a31ba72ccbbf13520034005800914260e644d683a71cb2175442990f712f9214e07a8853066943de006800b001217e4478507da0fa0faa72ccbbf14260e644d689a9074e0ddc3d588190fb21f6c3d8800d001600245ba881305ba43dc1e889c1010a066472c897d0b2e161c346847a9cb306bc07a8e58a1ef164c2d489b9136203d419a88d1112e34e422e89c90eb21f9c4e650f5838e06fc31290f3831e204a668c8190fb600a40138009179e33442cd8f11026243c60c881c299a32dd440982dd07a206640c781308b13162466850ef83ee195238cc7190e2e01b2876c34321d70374194485190a215b263ecc7d091943a611280f508ba010c69c892b125e311c44688d3049a045c1f18338a1cf11740218d3920b61232872c41709fa120286bc46108c62d727b3c39f074201b2792c7b70f722c5c3e38a5f13b23d9c21090d714fa0d2c7928b3b1f062d243f68c410fe21f9c1cb8acaa1af3d9c3dc8b170f8e435c57080f50842439458380c521a2153c48c892316ee223419a83e10225439652f89d9164a438e63487f121b71fb41ca839709d201b286bc7b9162e3d9c21087b70f8e297c4ec83471e4a33a459d50d582921722868c0c51242153a848c40d090114ae29586389e4b2d0c52e8a1d153208940fa8657128a253c5ea8b77115e3c9433e8337049611742318ee301f603d48484f678f6e2d0c3dc8b170f961f1c3e687a721a22a6486b90db159643547b387f0a1c303d453e4f678df6089452f89d906ee0c3c74c88bd16762ddc6208333073a3d9a86aca9921ae2d0c11287ef06ee0c3c4618c471722092c86a8f24a1b71f1c3f690d11532297c4ec86fb21b60ddc1cb8e9918822cea86dc7c70fe143463db8b430f722c5c3e587c70f9a1ea41a3834b21a22b8286bc1e703ea436a868ca7d01ea4344870888511960cd486b811307c20c42870ca7d21a2) (q (ReplayFast.packedGroup 6 0x17bc40e916112e200340058009179e0d2c70d88f49f9b10944ce8dfd001a002c00485650b5a43ec1a588f51f9a412c4ec516190a626b407e8061001a002c00483a5074e204c40888f30be617d42f49160a097208c3da904b10260e9470d5169850a0f341ba4e1b8b5a208c3da8065101e204c39582dd175e272464587631eca022429781b51c353f366fe882d10a626b41d9800d00160024212899d0aca16b487d834b11ea456c3f686fb1f9a0ccc11289c917de322c4e2911100353f3641687ed0df6456c006800b0012232c4678c831c3a0c3c0fa89c51f9a1c7c6a3801a9f630e0c7d851658bc211642b44d25874e34928abc81d0fe124ce1b788f28ba3212c49985d0a1f700a40138009026e04ec6a0c18d0215325e35b87dc884b0024006800b084a25c24d4c5d720191096004800d001635044be84250b2e26c48b189a91382452c4da80c510a626b40d78fbd06ee1fc44d6800d0016002441587cf0fa6006c87d88f505de338c1f6888b11d9109642989ad13522704004800d001635044be914b136a458c8b28fbd07060e0440c89d91056006c06287b9035e455c07580f101da325c212861d0baa459e8aa8580884b214c4d689971322007449d89371286247446088cd180221541898333195a0fb40e582e70849325e4cb8991001a002c00e80091f4223c429e85830b0214242ea85fb01120adc7a48b5b0c3e325c6565165801200340058d4112fa458c4d489c1229626d442989ad18ba3ef28b1c7b910a626b407e8061001a002c00483a5074e0ecc47989d91032204440985f90c02180c8b0cf4501120b5c1ba515793522704004800d001635044be914b136a031442989ad035e044c442888319062ddc188833506ee0ecc6c289d8a29716344e64d4193522704006800b0012452c07a8853135a06bc4cb801d018a044c44288831812320c5bb8c8d1a1a0c4419a90b70ad615b42e685cf070206224d4c00d001600248ab89b901ea20b44d480c522b6363c1888d410baa231449a888b0b52044c0d086329a8303148688311117a2314646888b1a81457e364834c924303144908d0ca2af164c4e689b5018a1ee408688530616456c1889157138a20b48aec7db0fae1b0c1a6515b86ee456641687f0a2af164c4e689b50f720c2c4618ba7021a214c41687db0fae0d3436689b1085a449a8aac53d11e1214e429838d13aa454e41787f098c703146315151822a218419b514f8ce21e9c3eb514d84721a921e0c3c101e20cd28a3c00d001600248a3514b92f6451e4789113805a00a484bc5370ac13c0e1c288df9096237a5dcc53d1e05115622a8b5c939b14d463749a9801a002c004897b0b3e425a429c8531771102620484ba90a726a48a3911300123c44006800b12e2444c4dc881f0baa1ed440883a510a626744e683f30fe1444e40f87bd2225452635189c8a28f26a4006800b00122dd44b851458f52203a8a1cd0511f14506231867aa27f03ec2b5513d96ee0cda89dc5ff0b8544e640f8812a26f14dc4784dfd801a002c0048970935326a4006800b001225c41e5800d001600243da88251bf927360148027069204c24d4c9cd05ae1d844d449cd80c6002c044875f051626a64e680fd135244d61e39133871a0db2898c5c311e126a63f389a89f6f0eac7db4cf3903e33ca656c73b195944be1f6816107d1135640e880e89a7134c26a854a82bf44bc1f5816302be1532897c16902ca1532896c5990b0144ae1b08288a2530b9c771877ea24b17a440951238eca022288cc8350fe1443e2ca910d97e223c2885c88f028143fe3738370a1ef0b1414e886ea1e70a14379504b801a002c00485e911e13f0e10d8f2987660cca1adc35b074537f6885881299a31f8c4e640fd801a002c00480fd12e12efe87890f30385284e3ab875501111d4641d8c8481fb03f44d2875114260bfc5df8bb9a20a27623a8c0fd134a0bfc4d48cd121ee26d43d7800d001600241a18341067a244c47a89ad074e3ca42cb85930faa26c44e08bb9138a10b43a8801b05de14748448fab121a23b23a8ccd11e52165c4d890f7136a1ebc3ea8bb9138a10b4006800b001203f44d2834111ea0d0c48980430b261f4c17f89a9067a26b41d387ab00c601946fe89c90ea214b47e187a30d3a0b3417c4fc38e9e44327cec6a10ea608e26fec2250666232c4678c79188e32fc5c88653049a123c33e86fb05c214446fe4f299e521f4407e89a506321fc2794c7ab0fae20b466890f7136a1ebc5dc89c50f561f5c07e89a505fe26a419e89ad074e00340058009068223d41a1891310562704006800b0012006c82582ef1362422428e8043085a23a4614c909091d03f66688f29105620bc4168c29133a166c6ad87d1209603f44d84d5b80c200a4013813b026e04040e140fd99a243dc4da800900160034794882d138220ac00d851d090630a44ce859b1032276441789ad0aca1eac3d7899713222ee43ee89c5069623d417783b31ab602fc68a8945129e31e45bb885512d60cd41f6878502f61cec07e4d5b83ea3e748874c299e52334487b89b50f5e356c61485970f9e26c45dc842d138930a6004800b001a3ca4416882b185224d48258cd121ee26d4062800900160034794882f135a20ac00d86c10d9a1ad44e288f511f207d417783131186311c88c4c299ab60024005800d1e52) (ReplayFast.packedGroup 6 0x2754032832b065a27041a183771e0e244a032c027134a214c4d680fd00520034005800900560cac196834106ee23d41f4822505de27244e88061906e322a013c853135a02244ec83b305f20184013898d10aa45ba013c2f9084a267401380291ab626e442989ad011227641d98061066a03ac09981a11a5643ec2ca89c10bb2265c4c8800d0016007400487fd1dc645bc47888e911da444c4608929127e26d44ea84ef0c3a0d2c5ad88f503e23e82030c2f900ca356c4dc8595138202244ec85d910a626b41d98425133a0184014802711a2233444b88e90ad603ac4d0813285f3356c4dc8595138202244ec85d910a626b41d98425133a265c4c88029004e007417c89d50b4e16bc4da89b108aa232c46888cd1812320c44b893f11d2261c0af856b22ca3e448b987fd01d603ec431813116b6068461644558b2a10944ce8853135a0be404489d900ca0ecc0308029004e0cd407581310342070c0c58455131a2154499445590a6165403082f9005210944ce80271ab626e44d6808913b20ecc19a80eb0262070c0c581a101f20ccc69589c113aa16bc4d880650bb203f44cb8991001a002c00e80090fca1ff44798ee306de24cc1bb88e9118224a418791650ad2072c22a49a1834245b40e142f9801a002c004897105f2356c4dc8595138202244ec85d910a626b41d98425133a00b4006800b001200ac3e685a70b5e0d2c3ea89b5136223d44d08333044a272467589c5085a07d45c5872b0ffa261c5dfc9490cad2e2e34e864319a1268646888cd112e261c68285690ffa2724229872b0d450be66ad89b90b2a270404489d90bb2214c4d683b3084a2674006800b0012086c19988d1119a225c4c387fd0fc61cac4ea856912821f341a587d508a6339411d4065884a26740148027001a002c0048bbf010606640c7813100ca268411c4065977e063c212899d004e00a40cc81310106214c031800d0016002403282f913430d2c4b84065977e063c212899d004e00a40cc8133026205e40428853135a16546ad89b9011227641d989c10bb2265c4c8800d0016007400489a113622e2c2d3834b0fa626d447a80650e561ff44c3898b11822334494893f03e23ec419991651f2208844374bbf90a616546ad8089084a26740308029004e00240e1810b07b2412c0998131010e0b3c16c89a117161f4c032c9a113622e2c3e680649717356c2ca8bbe934310944ce800d001600242d7897080cb356c2ca8425133a0034032848308f214b45c589a106962efe8a385b09717214c4d6808913b20ecc6ad89b906160034005800904820d3c3ea86a30f4623e400d845d044a1cd46f540899ab626e42ca89c1084a267442989ad0052009c006800b0012458c4798dfd0f6a2efc5c588cf11a2387444b8fcd079a0f3c044810b026604c42d7834b0fa61f544d888f50472441c40785d50a1234148a45107801a002c004872b1426006c881c2ef20a53f367e688530b2a0024006800b22c623cc6fe8bbf084a26740148027220e04cc8818130a20f37f43da80091ab63c448838812a2071ed43e98eeb22ee204a7e6cb8b11a2225c4298595001200340058dfd177e1ed46ad89b9084a26740148027021604cc09885af0fa626c477588131f9a17548a14b8b90a616546fe8bbf084a26740148027171604cc09887d30fe2214c2ca8009001a002c8b188f31bfa2efc0148425133a009c5c58131026616bc1a588f51362169c4da87d50fa6356c4dc802d00560ddc88183a522460cca881c7b5001a002c0048eeb10261cac2ea91771f9a440a8bbc0fd00c6002c041819706ea1fb4370828a971737f43da80091ab6042c788819917152efe3da806110322efa8b7c595084a267442980610052009c19a80eb22de04ca8bac3cd06d945ce1c0830f22e30a541f4486b817e21aa8b7c1a10386063c8b6c18b1265459e2d38970a2c7214c185806300c20d541d19162a24708944e48ceb1b6627126adc425133a003400580092246356a8aac53d0b89441e006800b0012386e40c89709267214c4d680fd001a002c00483eb1a4a0ddc4994d5b90a610944ce85951ab60404004800d001601840138029026643c48b3800d0016002470d41818b1e06026adc425133a003400580091ab645544bd4d5b90a626b488389d90766165403081c3084a267407e8029004e003400580090fc623c44a0853d1bfa1ee42cd87b31996356c0998643138a0d2c07588f911ea0cd40fa88cb175e31e439a8bd113a224d44158b52a2d715ec2575107a20e0ddc8b1cd8513a945868408044a2ab163c4e6510790a6165403081c3001a002c004910722c625c2883c595084a26744298029004e00340058009220e0cd407581332247166c4b85107935a00340058009119a23a41f48971135a003400580090b361e3c6ad801b0696441a7e6c76322451656004800d00163f344be85950bca23c22cac009001a002c2ca910f905a25c22cac009001a002c7e6897d0b2a386e3dc89708b2b214c4d68e1b13b20ecc212899d001200340058fcd12fa165488780eb066a233c5c891550afa114c8b088f912e2003400580090fb60d2c6a888f4a2c303f44ea87d70d0e1eca8aac009001a002c7e6915512f9443e212899d001200340058fcd221e25f2450c8a1045d412e16e83d89c3710944ce8009001a002c7e6897d0f7a))) (q (q (ReplayFast.packedGroup 6 0x37f603a87e899eb022c4ca8c73818a06bc42981191fda216c0244c35882a184403b805d00b601ec02f87b108ea181c2e48e4b06c61fc440c8cf497c71eac3d78be28f331e6461a85a312e130d6004803d007e1eac3d78dfd0d4223e43cc8935186a1fc44b88d5b0b4e167c415882f103225f44898977003625e44b3845d0a3a06bc2ec8ca718e6187a61ac7b1186a3bac70d85610f3205d418e916701c137f63cc8eeb186a1ec44b885a30b4e1f3c70d87f10ac205d46fe4e1b89d2112a3ccc0091dd630d43d8803f0072238c2ae855909d2112c79a8c7716ca386c3f88799096a25c4004807d007600e44178819105a1f440e1896702721f9487e80e09e6b002461a87b10ab213a4775844b0842157447b86fb007e00e406d817512261fc43cc84b50f2a006c329894f10aa25c44178819105a1b344bc896712ee23d417783b321111e660048c3501021e6488785309dd7002461a87b101021c5439284cd1e6a3bac898501b8e5a3e0279ac0090f6225c482289351ab625f461a871512821c7c00d88e318821c9c3d587af007a00fc03f80390b3e25dc28e8f350ac2108433286a111f23f3622e8d351bb93cd63d7855701be05d43f8882f0fa61f3c17d826b1f1d3bae0048081186a1c5439284cd11c631043d587b100fa3ccc2ae816d02ea17243f88f35103a183a771c4e309993a062d280e09c370acc3d88729198e11042ac85610b4a37f618e80e09ab700243d587b11ab530d661a88f09bb713842654d17854a44aa672c2ab05f530d600487ed0fea43e44bc8d1700361eac3d7807d19ca17546ed89c90c46259c8358b8b076637f461a87fc9bb7002403e87f519ca1fb487c8d171c36376a6fec37701720c74188892c9bb700243d587b100fa020441e860d1ab716347994d178fda20ac4b84ce58f6217145e08cd182de054a637c2a305112e2e0048b8a987332c440f896707321fd44ea89d993b225c2616c6430f761a925c5c72b0e6a283c47c49d98012238c5b283a11b0a27625bcc329065a0d0410949d98012238c5b283a10e1e1c6c38e87150df601f403f896716f20f644bc83b3171630b4194816d18a62762616c0090742006c01f803901020d0c1a0891311ea084c177832d01be113c3f8882d0fa625dc29884af211224d474088ea982b17647034b8b92ce0bfc4ec4b798742454c4b84a138f7e1a924dcc009137127663f288f293ab1f8c4a049d18bc60edc3fe49cd8bb2186a4e4c81d0fd92716217842716f127062b684f50ad5220611188810cf926f6079856b02fe044a22ac56b08aa044a4dcc8351eb526d607a811291db1b1c47649b18b523d92499c0c5126526b636487e0934b190c3ae90f293431d64408499d85de351c6ed83e8932f206c4084991a26e1eca3c6c78d0c6924ce2168c151a2923b62d487d690a70e040fb83168ef717ec2c0459588f6161a212c3a510250ce6211865685f306bc08942e986ee3c1a07ec59f10461f6a044c82f0fb101963af85fd102d018e40b8791102500b64a88784805716ec265400d8586003200ec1cb061d003615c83e8801718f480d4009801a002c004801d12e100a631080278ef60fba00ec027134a214c4d6800d0016002400e83a700ca23ca00ec00d00160024016801b004e269407e802900560cac1a18913068223d41968377003a214c4d6806312fa452c2c98597136a27044d881af008614741f588e911da221c484893f02321094247406390a626b4006800b0012009c4d280fd005200ac195834111ea00b400d82ef0686244c196837701ea26f419a402d805a276401389a501fa00a4015832d07264412016c01d01fa00a40158027134a0cac3e987cd10a626b4031800d0016002401683a5074e23cc7758eab1026284c3a4828b032e0dd2016c00d0012002c016878f12f900b60068009001600b447c8027134a03f4014802b06560d0c489834111ea007442989ad011227042d490e9136102260068009001600b447c8027134a03f4014802b06560d0447a82250686244c07a8339119a0ba2016c00d0012002c01389a501fa00a4015832b0686244c1a088f5003a1f543e987cd005a33ac3a789c50f1e26e407a808905f227042cf85a9136a26c421685950672086c35184790be6203a2cac043119e234465f888b112e3eac08b856b0a2211560d08d1685f3007407e80290056009c4d2832b0f1e26e4006800900160d0c48980f50fa6022472982e991d20cb41bb88531e0e26b2044c3a518710076006800b0012007442989ad074e23cc01389a500cb03f4014802b1ae9007601389a510a626b407e8029001a002c004802b0112232c46788cd18f230245c888e913aa0cac196834106860ddc47a891307d60fa417182ef05d2068c0d781a913a227040328837191623e422a89c50d02007417c897a803b265c4c8801d0d0219f427b8b5b10c610bc32984dd0a951156016802b0d76453a17cc00d0012002c64588f9229631bc4dc87a908ba1f5c363893481130034005800912e20224199821b066a03ac01389a510a626b407e8029001a002c004802b06560d041a188f51226089407a89c912fa1edc5ed89cd136226d4886804311da24fc4748909110e00340058009138206bc08c82f9003614747d584258a92188217cc82b191502261998027134a214c4d680fd0052003400580090056) (ReplayFast.packedGroup 6 0x28dc2cb85af0b5228fc5118a471a1a03142e7854f0ee2190c325864911c6369404e87cf138a1fc41bb83169a13017c34b864f11de2da451d894d121a1dcc02e842d1a12288c2cd85ad147e291c28e848708ba293c714c6431b06368e3948d4a9a13017c34b864f11de2da451d842d129a306c6914b698f5a168c8d6856091df25344868c1b128a2f54185864f0d2e017402d8f2b0c86192c527821711de28dc5b4858d0b4e167c51f8a23148e117428e8681091a086c02190fb144d2da602d830b11de28dc05c8fd9147523be2d785a301d11a5e3d6809b0132025403c807700ba01ec02f88ef147615642ae84130172470452b91af1496112c68486430c8e2da435a8a5301ae12d480b82170d2e46841338a271be607d466e4d0980be1eb44778a3b0ab2104c8d7844b1496470452b855d0842368c04d809500f201dc03d8a4f1cc6192c47180d7202e206452f8d092326261c4a48db50cae329c0fa8e289cc7368c7318a529c53114c71451c19056368a720c60b0b0123be6d188ef1056295a477d1af1496368c4778e41146e470452391b51c9a46f28e0cda3235e292c4778e41146e10b432989451802026c04b8631104617548c98a5ea37f46fc4168a46a37f46d439a91bc9c83017c2a391af2376368c72091bd9032297a720cd091c822e444c49192a377104c2274e418136025425b84af0d0e114c72051939c9a1f8c52987e51bea28ba684c7ad0f4e01e403b807b00be17548c98a3f0afa16046848419129613342e2864b015a238a477d1af1496151c6d187ad00f201dc03d805f0df61bf4529882f105a20643fa86430c9619245198a4714be0ddc52788e3089e39344778ca7172226243f28a2f1bea17545d4894a9beb192c32488e30f5e1eb403c807700f61ff41d2894b02a2393c2e448ef8f5a1e9c2298df5147e15f42c185d501fe288c1d981af11de1ff2684c7ad1a1146e60a885c8a36f08fc13351af9b46206452f91a98c7a39728d1c2ef0a3a1e14804c96d1b6a35ba6d1c7a70fae368c32e87ec9b47468c52f87a70fb61f5c3d6807900ee017403d805f149646bc52b8e4d0fe21fb41bb86fb0e52190c32491a9202e46dc51d85590aba402422580b9129e1b344638da3144d46de525807b00f201dc3d387d70fb646bc52b87ed0df6468c52f8e4d00ba017c39486432352405c5278649212a291c04d80950a8e113c8da8a370d9a12bc51384531ba232d465351b58a3a10b48d9c77d2363431c32951afa346297c3f6870f1cb9468e3d387d70f5a017c8d18a5719161aec3638a4f149628dc8d68559147610b43f6878f0df61e2451f8653101e25142ea9194a35b104c2254d0f8132025c68751a9949e1dcc19e83411466289c3698d4712a236f28d1c7730f4e1f5c03c807700ba017c3f887ed0cba1ca436e8811128e1fc43d387db0fda01743b9805f0fae197439486dd10220fc451983a514961bec1bb9095148e1eb403c807700f6405c8888a2706961b3451191a51f7a468a84dc59f0b52426c51d8a3708ba46a28d5c78f147e383c41f8a4aa35310b42b48653234f31e449351a58826386a8d1c5591475426e51f85ef2135468602e86470c76190c03c828b0f5e0ddc03b805f0fe21fd43948833103628cc1bc8a2f07b20db28cfcecf047102c6058810aa33b025c04a8077232d45966469164a3370d943fa51998a724012351c7a70d45465e09c813b014a042a8cacc8d1a09464e2ec8a47012e175404d8630a323170c4a5518f81ba15728c6c23304cd462e25a9091096d420e1ce8b6499ff07d467f8f549d7f0e4c75f49a18f7626825accb59210539565658e551589462614386f6a3070cac19381752305461e17f832707230e3c1c8806ca30b0c04320832b064e19bc338817509d2460e159806ca3031adc603517f86820d0c026438b871645f60a48176a2f314d48bc517b8a8a17ec0a685c4a2f316342ac517785fe43aa8b7c7f10fda0e5c63b516d96ca0e843f851678ac219ac19651638d66453e11a869ca2970f2c4095149903e1d941e48810a28f209461e51439bee2fd489bc19b020944c606b80df02a9440629b910118413196063911318ca1532895ca230022004c0078912a247146c2e689cca22706b42e7861ca1cb12dc87284b2a21f05d4070510d8e5a2ab26b5cd6b06660cd411280f514e9441e53f8aab155e2a744ef8a9a9ad72e5c587402b84361b0c52586b7149e1b3451b86c914ae1f543e48d6b0d92017402f86c30e521adc3e4807900f62dd411f801903ba192c0ed86f900561eca882c7ad0dc643f62e4894a9ad71bec395867d12a636d463c896d0ca610b451d80fd1ad543ee04c809504ce1f5413150f985da21ba879c4070ad1438e03c807700f642c286dc0b90ac242c629b894aa1571fd41bb83ee8013002487150a38012436a7b3c0091ecd3fb600490a29f5f00248584c418012310238cc0090e311fce00487f29eb700248554bcd80122f327a5c0091f5d3a3e0048e8e9e6b00247ad471180121c425c7c009171d01fe004807e9e3b002478e407d801201f201dc009007502060048080807b002401e4f3380123cca01fc009007d283e0048a0e9dd700247a54c1f8012307a63bc00918ed33a60048ce8983b002460e472380121c8a5b3c00916cd2e560048b9480db00240364b6580122d925c9c0091725)) (q (ReplayFast.packedGroup 6 0x188428e8f49146e0e0c8824cf58a7a183c523810d00ee242467a851d085a121c22985871a6e041267ac8c1110e24743078a47048228dc67a91058d9a165c6038a2a8783183c52381af0766470c4c3898b131a233449f88552226187c1f6851b0a2a0f0488251c387661a5c03c807700f61ff43f2872b0e6a28bc4a58a4f0a7a1adc34e87b30d3608cc183847511c5330e1d9892f1252215449d8987198546763078a47147e17648ce8e071445467632791af147628fc12083b3021a0d2c8ce85af146e10b48e291c2a38f3e8442d51c58c1e291c2ec8697180232343fe8d050ad21cac52784530d6e1a6a8e1c60f148e14742ec89db0116246449b896911ca24140af861f2246123c24381a7008a116442c910510da1cf43c251af8c1e291c8d78a370a3a37e451f91c31446169c1a5919ca38717641d981af1bea470649b861e9bf3026404a807900ba017c8bc85350b1a3a7c2258019081a160c08d8df90fba085c3cfc6b70f3d46be1d9860f148e1a5c04d809500b6168c62f86cd096a1f74229834b144646bc51f85351d3e03848dfc0a90f6546be2ec8ba51b523d1a8d4c2ff0f650b161628b5aa3431ee48ce5193812e025402d813b02720294073510593b6022c4ca90f985ce43e266fc45d19be241284dc3d903b60dd284ac5430f6536c634b805f0e561cbc5298db10de613244f190628bc703cc2f1856a975315145d44cd78086335a651c4211945392e34b85c50f660bfc7254e6383ce092a72fc30511c539363d8854101c60cb2307c60f105a296a714c4c90b85183e3078a5a9bb337641f44ddf85de0fba307c7ed0df6026c04b86350baa42542c9859f0b5216b451f8a371446183c3f88e29149e34144958b911bbe426c5254ddf88ba383c38a8ddf14ad38a61bb87b50d2e38a47268a4b0d520c643ec4e4d9aae01e403b805d00be193c3948947134138a651d8a370df601e403b807b202e03147148d7b149538a651d807b00f201dc80b86970d5238a4338842121a138a651d807b00f201dc80b80c5147e079c18b8d9311790c6619083190ce22f2c20887b29c2b1a5c35b90fb0d36086c2298ede8c1f42542cf8a3b0b2628fc2d68a230b5228dc3f686fb0136025c31a85d500ee01ec30787f11c2a292c6cac42d1b2a194a70aca5f146e28fc34b807900f6383c38a8a570eda294c3978e151f02293c7ba87b70d3a11e43ec8543081a1ecc338831904a236aa70ac6a91f02293a704c3b3174937d65bb8ba49b9f3acc4a54da5804e187a0d2c1a50c39354e20c847a9a9b1b8c2e14d37815a1712684c29907d132e61d98a5e97c31bec3bb87f506ee0fa25ecc3a51e0d1a5e34b8a5a96d3087c5c048ef82a20dca3cfc23f04c51b7606885b68d2f1eb403b807b00be1a5c36e8a4b0c7a18fc3208a53099a238c3cf8a370b2e16a447786070b9205446a648ef8dba292c31e863f00f61eb402f84cd00f201dc8c8479f80be01ec36e8a4b0c7a18fc26687ad00f201dc3cf87a58baa46423cfc8ef14be1e9452b879f148e147436e8a4b0c76293c31e8a530e5a385434b87a710321fb440887f10df619743be87d912da25cc1f88db5127e28cc786861f147e06bc6e748ef8dba46a4525479f8dba292c31d8a4f0c7a294c3d28a570e5a017c03d863f099a1a5c3d6807900ee1e7c31191908f4b1b747078a4a8dbb1a5c03c807700f6017c32788ef14ae342452786dd0b1a168c5b48a3f146e02e4795845d0c96192447180d7202e2f843d286c917b2289a5f0c07b00f201dc36e805f0d2e193c5b48f2b0c96192447180a722091e9604d80991aa51b7668488ef14ae193c34b809b012a017c8dd86dd146e165c3638cb88dbb23bc52b86970dba20fc51f8a5311de295c3c78d2e8dbb23bc52b86dd0d2e1f3c04d809917c223bc52b86dd0d2e1f3c3c487ec8f3f026c04b85930c6a28fc2ea8f808dbb342452788ef14ae1a5c04d80991a6e28fc41f845d0f3e1cac3a486dd1c6e297c3d285d9106e291a3cfc09b01321e7a69bc8ef14ae026c04c8d371b4a1e7e387879e9b4b23bc52b809b01321b746a9c82b0f4934de68488ef14ae026c04c807900f620ac3c78d529a1323bc52b86430d5e34da65ccda5083212c2477c8ef14561dcc32787a700f201dc02e805f17be32e43f687f10e521b741c98d0914be0f444084d0991de28ac65c87f10726394265cccb9147e3424527864f0d2e026c04a805f0f9e20b440c8a4714be39342ec9193130e36d46538ccf08a628dc2d191bb096134263b9864f00ba017c7144cb98ee6193c34b805d00be165c2c68593146e28ec5238cb9149e190c52987290dfa46d47268d4b14bd32e634b8597146e164c523851d0b1a28ec2cd8a2311de28ac6fa894d127e34248df91b50e561cd46588a5f1466382c0d78cb89beb1a5c6a288ef1456194c684c6fb0fda1fd440c83931cbd23be32786970132025402e830b11de3824321864b1a12085c6a286530cae1bec0fa8a270fda1f4c3e7826c9a1328fc52788ef0616193c02f86491a1228dc8d6845d1cc6017402d87ed0fea20b440c882f148e297c1d18e4d194e17646db8df49cc70c2c34b87ad00f201dc03d86fb0dc6194c2168a3b0b4e158481190fc9a13193c34b85a31b4a1b343e78a271a4e3742477c64f0d2e276c045899500be25344a78c1b118e23bc5b48a3b1a12) (ReplayFast.packedGroup 6 0xcdc6d48e328ee3310c51d80c5031228dc52d864f0136025402f8dc50d6a28fc3b891d3096d310e52d81891a3628da163c5591e5615820c4ca5b186a355c52b8c431466062451386b70c9e046c52f87bb0d2e017402f88190fae1f643f687290eb2203c34e869b0baa15d41288e15147d06263078a47035e1474045899500860bbc8e8824d115a311c454888b121a23ac4b681191f56123469e90890f0e1e140b2842b053e0b1c0c44c438236297c52d8c3500f201dc03d8bdf228e405c513804303ea31246214d578236297c6ab8a5a9bc3181c8a24c358236297c10d87bb0d2e37e434e8c350d5e296a6d1c9db0116265407880ed16b930d661a8a5a99db072c32a4c3594ae37844b6860f148e368c51b851d04361a5c08d8a5f0f7637e435284530d3a1adc5138043091a241c63c8ced186a39c608d8a5f1acb1bec6a54c358236297c10d87bb0d2e1a7435b8a270c1e291c51b851d0d4a193c03d87871cda090c5198fd3104a28ec6b2880f08f230d478c4ced8c1e291c52b851d008612344838c7914a61bf467687869bc3183c5238da3146e147410d86970236297c3dd8df90d4a114c34e8909091a010c6f08a5a9bf3046c52f8da3146e086c32787bb0c1e291c34b807b0e561d3c3ac8a5714a6147437e877d12da25247388d1d144e28ec52d86b71bf21a848e1801908f139c6021860f148e147403c807700f6252444389091a3a3eac51d842114b645e451f80f521b60452621c1f50236297c1878377188538ce22984710ada28fa6d1c21b17ae296a6b8c6fd0efd2f5e34b811b14be2f5c32787bb00ba017c35a869d0eb2368a68dc11b14be1eec2d18c118d6a20643eb4bd78f761d3c6084b5383ae085a1c4c5d91b21046e08d8a5a86c331e4329411b82362f5c51d83611466193c02d805f07121edc68d8a031b7a2d4c6b84dbd8ac6157429c844a9a370d845198bdf17ae28ec2c68a3f0b4e288c1c487b7023628dc1b08a330d2e026404b807900ee01ec80b8d1b08a62d4c61e8a2703ea010c07a8c2704361a843ea8403080a0e941bb8df5117a0c3a613cc27066d346e1b08a33105e2f5c51d858d147e183c52385d90b4e288c1c4811b146e0d8451987f9187a289c0218d831a36295c28e848d20b63d1a68dc09b01321abc3a387a28713046c51b8bd714760d84519864f0c1e291c34b805f149e2d4c6b28a3f0bb211746de85a7144638cc1c480170a76112c8df856087130e248718d1a87131fe404c809700f201dc19e84030712101268dc5a71aca293c51f860f148e176451b845d1446017402d805f01c215842258019042e293c03c823f1dbe43ec68d4e338132025c3e684031e8e0e9449788d3174936f608d864f06c228cc5eb8a3b16a6359430787f900f601dc306807900b6017c5018dbd089614e420791909b7b158c2ac87a91ae33d8464280e09407005c29d8a029acb016c02f87b91d3e16348bc88b9190a112c00b80e096a70d844178a3282372f5c51d83611466168c6b88a4f16a6295c39a882f1aca36f43dc8f9b1d3e45e43ed811b09262f926deca4f0b46183c5238a3f1c6617646de8e519b6e1ff25a9c83916a639c26b8cbd71476168c1b08a33105e3d925ebcbd7149e0d84519882f187a289c03d807900ee2f7c80b8d650132025c72881f50c1e291c1a48a2318c636fc51b88bd1b8a2ddc6b88a3e97af0d84519807900ee01ec7168bdf202e47541a38349144e288c11281f517ad47561b08a33105e026404b8e51880a0e347284bd79b7e2f5c33e51d3896a103422751d1808606bc177851d0c3e24ec49e88a9121238741278fab0ca2359a8e7c299053e0fba8e6c4dd09ae1882806c5dd2019472642d804691bb08640f243c18a7a252a1b0c3c1144e0d846e48a4f11ba296a72ec7091a313726112867d12b6234c79448dd9b92237452b4dc99b921d1c72e48dd86c20f0451383b30c1e291c17788dd11d6239470e8c010f0a1ff428e85d9146e371451f48dd8782289c17783610766183c52389db011644bc1f683e9034e0ddc3fa86fb0efe25b44b487e51292233460086551e5232b40f981f504420e1c46e8b5a9c5b1cd452b882b1c590d868e48a4f00ee01e403d894b0e561fe41ee83d90d2e296c3db8dc914ae1cbc52983610fca28bc75f82ff050e47421b0cdc914ae1edc1e08a27076601e43fc807707ba0f6434b807b202e1f940fa8a2f239a473c37987f5050e0d848e8d1c50f65473e5138dc914ae0bbc3db860f148e1a5c03c86fb0fd619548cf8c790d3a25ac35a8d67146d47363f687f10df60ddc88851cb8e1e1fd28e4c73514ae38b44158a5aa38b15142a188e2a387026404a805d04ce09ac1a08216a35f026404a826d03a609aa8cec41508f544162a087b28783296c1e08a570fc6294c7a4c82b19eb1c3c3f643c18766183c523809b013202541e08cf514b61ee43db8a3f149e17643fe89871b6a333c6538ca1146e114c10d86cd096a1f341354cf58e6a293c3db8a5a8783296c3b9860f148e1fe432786970132025c04a807900ba01ec8d78a3b233a0f04511834b0b3604ec8c98c0718be1adc51b8a4f0ede1cd48da86fb0dfa294c37987f5064a0e4c7f382628783467432791af14760ecc3078a4713b6022c03c8077132a01ec0d783c10baa17742ef894b19ea23a449d83eb07da0a5c1738b5b1f42))))) (q (q (q (ReplayFast.packedGroup 6 0x296a38fc02b0e3e292a0f4c02b1496183c523869700ba147452d86c30d5245e45138a4f03d223a449d896d108a2d4c51982ef1cda1e1437d872b0e5a2e543398a5303aa1bca5a9ca4f044a183c523851d0056292c5a986fb0e2a294c396877c96a701ec03c8077202e28ec0158a4b0d2e01745ca8673002a079c6248b53144531260218c491b7d21165278a270c1e291c8bc8a3b0a3a21145118d9b0c1e291c4ed808b132a0bbc0d78e6d0f0a34b431091cf0e6e1ce480f48458f7200ac5258697012e02541a1859b02762f7c5198e6d0df619cc103831f1bc107a652d802b14961b0c354917903d22334454802b14961b0c51388451446010c6d08d9b97be28ca422c02b14961b0c51386a9149e089404b80950686166c422813883d323345278a270f72120c04b809500f201dc02d807b202e08940f48337144603ac2cd81331b36039c2c1801708f537be41e87ec9a1f207c1c68d0e9bc319643d94b538692016c0738097012a01dc5a94da380b634a40738097012a01dc1a58b53a3262d4c0984d7b84d646bc11f4d798056292c04c8095040207741334d298056292c3618099012a34a26abc02b14961ab404c8095040246326a7c3071cbd34a61068d289a8b00ac525807b1a8a158421f88e308f225fa6a2c02b1496016c6a285a70aae30340704d458f6e00ac52586ad00b61554603834b01c1346e74f80a518e9344e3dd87b29847077411c499d847220fe0ee87b28f4b074c11c479f8436308a2aac6a90f6e1f720f4c2250c1e291c28e804311522334484824d04960cdc7d5848d05ca07a4203845b1b4506268cf869c823746843ee40b18f6a20947b0402b8236297c52d88190236297c52d87b50312288c0158d4f016246ac62540b194b6046c52f802b0f1e28fc6a7879f0f6a1a5c3d981891446025c04a80770aaa20fc05881328aab296c08d8a5f00561e3c6a787ed0f3e1ed434b87b30c1e01dc03d8d791b361f5c29b87891bc100ae52d811b14be1fc41bb879f0f6a1a5c3d987a50312288c307807900ee01ec52b802b202e26746cd85550a6e14d47b087db0c0e28cc1a58813144e0e94888499d80f601e403b8a570056405c52d811b14be1fc41bb87a50f6a06245118d1b144e07d46898349109a28cc474896d1339344e08d8a5f14b61e7c3da86970f6606245118097012a01dc6894d1b8236297c52d879f0f6a1a5c3d981891446025c04a80770696344e3ed81310b3602c2015c79f0236297c52d87b50f4a0624511860f148e022c4ca83431bde312c6408a3b0b5e28cc51b842d0a3a00ac19581e71fa6253463c8c1b121a25ac2a5848f1cda359c2e685cf008a0bb4840402b8c1e291c52d81891446046c52f87b5189616bc51b851d1bde28ec2168c8114660d0c3f687f10f4a02e4192854f0056247c5138e1d1cd91e9637d87a50fd91e7e3cf8d13063a35643cf811b14be296c3da81891446346c40c8c4a9a371e7c68980b90312288c52d8def147616bc6bd8a369a2706245118a5b0f3e0d0c1818097012a01dc098813b16a7166c085479f8236297c52d87b50312288c327807900ee017403d901710321fb43f886fb06ee1e7c5198f61069228ec8c985af146e10b488a8a2716a600aa3cfca5b0236297c40c87f106ee1fb437d807b00f201dc80b864f00ba016c1ee83a3060a085c74e8a5b0312288c04c809500f20d2c3cf826c8aab15546cd48df83aa084a1c3c8df070d322664484ae9887374c0224c358b4a15725fec2870de52f5e29e8bfc945730242a547e990d21fa2501d1c512951dc60d382c787620faa0c4c7a5058e253c42a860f148e296c3f88377140628cc0d783eb03120e4c3b841898f4a046c52f860f148e0b1c52d87b5129e21545018a33035e1fc41bb83eb074a204c2ea83ef0576231c03c807700f6405c18782c7129e231c85a8945191a062452789db011626540f783b1062202e40628a3b1d3e28fc86b8f469407046c52f87a50fda1fc41bb86fb058e253c463807900ee01ec1cc9017061e3a640f38a27068e00aa3d2c11b14be206452d42c794061e9452b811b14be193c03c807700f6353c40d87ed0df6194c21090b1058d280e51d87a514ae296c08d8a5f1a9e35548d586fb1ce61b1c68947df8132025403c86cd236d1e9608d8a5f14b620643f687df19021e9451947df8df6043408d8a5f00f201dc03d90171ba219543298a2703ce00ac3ef864f0132025402d805f04ce43ec3668a37085a28ec6de8a0301c11f7e210811b14be1ed40c48a4f0136025403c807b043608fc12b80190fae351451f848101ea12c4428845d146d00ae3da8099012a1f643ed802b04c51e963078a47035e046c52f88190fda1fc41bb86fb0f6a01e403b8393145e251c1d3881107d61cac47488eb119a38745d28d470efa28fc513851d06821f7c51b4771874e28ba33fc45300f201dc03d8a3f090215a420b84150f4906260c48a5a8cb3150429f88e28313046c52f8d570eb239c40c48a371b8a28fc35a8771145630d43dd809b012a2f5c62f8d1b0cfe12c407a8421066e336c32c4bd79aae062451b86b51886193c04d809500f2017c5eb8699047212c400c844e9aaf062451b86b50236297c3dd86970d36346e0c48a371b8a28fc61a8d1a8ee3062451b8c350236297c3dd86970ee21d6452d8dc50d6a28fc34d8d1b81ea) (q (ReplayFast.packedGroup 6 0x165c6c78a3e880b296c8a98a32864300ac525805d146e296c3608a330132025c4178d73071a1012172ca5b14660d1c172882f18790b960158a4b00ba28dc3628099012a01e46bd411b9fbe016e02d8a3317be296a02dc11b130e155c494802b1496017451b869700b6296c5f9832109b610e46a482e50f7237042cb87b306861f5c32c82070cde1fac72642e594b60c840158a4b00ba28dc08d89870aae24a43078a470136025451f867f096a16bc7078a2314ae0b940f48e6689b7017451b809b012a12dc25885970cfd0c860158a4b00ba28dc6e287b7147e136c190455780ba28dc0158a4b0aa71b0452d411b94b600ac525805d146e046c51f84db0aa60c8683383208aa7183c52387b50f6e297c52785d9076638b43fe44db947e00ac525805d146e1b0404d809500f6136c3db87cd2315136e1a1832194460b960158a4b0c1e291c03c80771c1e295c0f48a5f10321fc41bb8393128e28bc40983a70baa24920f4c0f5035e17646618e24823700ac525805d146e1b0434b809b012a01e403b807b0f72165c25b84391a92373a058c6fb108a38f43bf408b802a081c60f405d8056292c02e8e0f14b5017e2088535089101760158a4b0116017c21f82e5023602c4241860f0d2e017402d87f50fda20f419087b70d5219bc0f487b31c86075c1d1830711c507a629a81e88643017c1728a5f0c1e291c52b851d011610845278735064214d41ad8a3e8643295c1728a5f149e1cd403d8483011632f430780b10056292c08d805f0fda20f43fa843f148e1474210835b147e16341908e9e86b711742438b6b12090c8634b805d00b61ee42c187b31c86029472f83a286330c143d9405f8116017c2418449081e104400b860f05ca046c34b807900ee01ec4a587f506321ecc19087b91e5a170a190c2e50236183c0588dee863301dc02d8caf170d0b9608d8d4b14b5046e52d82e51032046a172c05d0056292c045866501621a5c02d811b0f6a1f5c3ec87f105ca10fc2a987b31c86353c1d142e5811601ec4228e850056292c33280b109061a5c03c807700ba016c02f8449063210441d187b306c643f2058c0b10236296c0d8c82f0fd9046e4228d828163296c04586970f6a02c400b801908221ecc6408d0f061102c652d87b50056292c4128c3b144e022c241807900be11240588a230362046c6118dab05ca19945fc42e58c1e291c045805f090611240158a4b0d2e01ec7cd866f147e11e438f86a114ae293c28e90e68237022c02f84830892296c41287b50d2e046c3eb85530f65046e52d808b00be120c22487b50056292c4128c3b144e02c4511860f148e108434b86bb0d52295c527851d044a3eac4828b77066e046c6ff41b1904a1ed40158a4b067a32146a487d90aae19a4195411b8f7a14d43d9408b94b61a5c0158a4b011619b438f884514a619c40d88a3f00f201ec08d876b05ca34bc3dc869710322dd43eb87f10fb215c41908e6885cb28fc3dc802b14961a5c02e805b1a52080432c8d2f10321ecc3f88c3b06b6204208dc1b1147e1ee434b802b1496022c336871f108a19c403c807b02360b946ab84db0cb211d4471866714be1db434e82510fba01e403b807b00be15d43f28a2f1b02252a333c69700ba016c40c91470f661fc418383a285cb1ee434b802b149619b438f88450ce201e403d8f8f1b56074c350869d0eda20643d982478ae61f5a08dc6970056292c045866d0e3e295c37d867103ce06c451f860f148e30345ef8a2714660bbc6b3896d1152091c511859b0686046a123c043049d06c604584830056292c30786970aca06c4527866d108a294c52d87b705ca34bc40c82470fae2f4c2d942e58906022c2b281b1149e1a5c0158a4b0ce2296c3db82e50cda1c7c42281e700f201dc03d90171f1e136c2298479002e105c6a28a3b1b46288c0628d391b0e0c4a26dc7b70056292c34b807900f61a847ba82510eda0c7e40c8ea685cb1a5c03d801903a611e435042478d2e00ac52588190fe21edc33881e90ab215842d387b301520c7c88741e98d2e01ec29d853908f2238c0e986a08363022c0158a4b0c1e291c34b866d0df61c7c4228a5714a605f628e872d1bd23c32045c02b14961a5c0f48a3f14b61aec36186a914ae289c527845d0116297c3da81b1048e19cc10382e50ad200ac525808b14be1ed403c807700ba01ec4958c8d17223c340be8a5305120bfc5018cca85cb01e403b807b0baa252c8e28e4a848f183c5238a570a3a1bec4228a531e1a2f7c6da8a3312da39b20d8ca5b03d228fc0158a4b0d76295c3618a270d52293c0458a5f08ba1a5c03c807b036219cc4228a530ed61cb45ba85d51c6d06c60158a4b0d76295c3618a270d52293c22e86970cce278c0d88bd51e1a294c379872b1cd506c63078a470056292c3548a4f08ba1aec52b86c3144e022c52f87b500f601e403b8dab0cce0174108801513c6147434b8097012a016c482848d0086288c0be8959112e15b4075894b0f6614dc07381310faa04ca0bec60f148e117428e8905091a25a434b8f0d14a61bcc39590190f09022e22e860f148e14744ed808b132a176439a8b6b126e25a448290330c3e1e143be848d090e0b9417782eb09b6010c12388630d0606c45c8817d13121ff2422c02b0e2a292a0f4c1e910892d4e00a80e0908b00ac5258a570d76) (ReplayFast.packedGroup 6 0x14dc584500f86e606540aa4fed8f62037c1964fe78d5601e27edc7f51f5f0e5c7ccc39500d93d9e3f887ed1eb70e5c6204f418f5a01b46208f409e97206c7574f4790623aba684c7a90f5a1d8c40b85090d490a7e14f8d089e7b0a6c8b84157843a3ca205ac5a50aba02d406d8a9b02ae3cbc5e68ab110323ffa79dc39504f60db279acaad0fc62aca05ac0b51e5b034461a402b8056420a795c02b22fd3c9601591829dd700ac8c34eaf805645ba74ec02b230933ce0158cf2937300ac4dc40098056002274bc02b21453a3e0158f669cfb00ac7f64c418056310238cc02b0e311fce01587f29ce300ac7ad4bcd80562f32634c02b18d139ae0158e8e9cd300ac79a471180561c425c7c02b171d00460158010801f00ac00740138056004a733c02b1cf931de0158c7699d300ac6744c1d80563072391c02b0e452f260158bc896cf00ac5b3404d80560132027c02b009d2e7e0158b9e80db00ac0364b6580562d925c9c02b1725397e015805b001e004c008803f0d3d396e06e817321d61ec42ae4e518c8e19144b84e4d8c7e19044b84e4b85620cb244ac02b00262252721c02b0bfa17fc74b4e3d83e2218a71ac02b041a433433884e9230538ce5a683b315b938b63d490069c2f37745d683349c2b17bc6388e0b05ba0f44525818f0b0a126431b4e0f805617bc6388e0b079e2e7c70985851bff1504082439180560e426fcc6450c8e23d26f4c02b0d6a12c425685af009937860158b650de5373e2be85870b3204126e2c02b0a8601b426085c28f1b00ac1cb839506be01b426185c68f171e2c3c64db78056004c8074c9f814a0412389c19d0e25236e64f86568a27116c289848c87bf08940fa8657128a253c5ea8b77115e231c33e868106660cdc4408249061e0c4c27b8185052e0f7c0b2886d11b536c63d587af0d423c3c6d5c2db0471368e3fe8db70cf9368639a8e511941366e015800f002627626c1c6f70de20b5c1444d8185da421a6bdc02b0022003c00988f29af31bc437a864b05aa0a226b9c02b22da1fb26abc02b105e3cd264bc7b7192d353e4ac88970bb234126a4c7b51cb526b61a388391359351622e8f0d1c6a15ba69cc66d0cea12dc320804b042134be2818415099534a63db86b70d392f9e35c8be69a2f0c1c182892c9a1f1d9440b4a478326291a66ac5df16b5330e0ce8eae997305241b94caf88da15f264ecbeb1c0916d602585b498df1d544074c2d87960f2480b4c0d923a152a5f9c0f514c52f7e297862e973b3f7c54d4b9b834e41725c3c59703112dae119826894bf164c2be4a5b8e7e372252bc4c908f1294e2168e86949f2b040fa8a80949706641e84a47815a054a3efc02b10261f7c4074a3f885a385a51dc02b001e3eba51bcaaf221a2aaa26fc4fb09be14c217cc0c505f128ce0e181c502e2012c09b4a2f8c02289e3af880e94471d844084a0388ba10b428e89dba0f234124e2c2dd0ed5265607a80c5035e2e94430811288ab03d40628ba511a2222c44b8454928f2e6c5d248e3896612d4272844e908b0b3c13547df83322e7a3b4c42109651d9e025826a8ea70b6c02dc02b00b51c7e37e90ca8e0b1c1487746598f4e1962351c02b02da01b234fc6a30d3d1a5e3b380870ed1008e01189c48cff00dc86b4667938e3e62330c50d1e7519663d68eea8c1f1ef464e45578ea6458a2a9c7bf1fb5136e3238f3c880b192c8c440fd8f6a03f21f8c75918590c863da8f2485cb0b4c7f341898a06467208dc661234902c60f08d16813707546374099815a42ea04bc643217102560158011001e004c47c407b80560044007801312f101e666a80778056003c0098011141d01760158b9c80b700447a5402b80ba28dc0158a4b0aa6296c08d805b00ba28dc0158a4b0d2e026c04a8bf31c1e295c04b81e70cde21145298099144616bc8c984b50696114c51382ef00ee293c05889511bb901de04c8a2300b600ac525805d146e2fcc2d7919306961a5c04b81e70cde211408d8e0f00f601e403b83dd0f6e2fbc40c87eb07b23f7c3b68189145d026634b802b1496025c0f38671084201ec03c807700b6405c02e8a3717e628ec08d860f148e03140d780990b2e28fc07a854f03d3044c446892281331a5c0158a4b012e079c3388e0f14ae017451b811b00f6183c523809b012a12d404c8a3f212207a48de8bee8133043434b802b1496025c0f3866f0c1e291c08d807b00f201dc02d901700ba28dc5f98a3b07ba026404a87b91b8237148ae834d0fbe20643f582671af2076c52f83d906da0ecc7f08a2e812f183c523811b0056292c03d807900ee016c80b805d146e2fcc51d86970136025404b88e912960b9451180c5035e36fc69288c5145e222c08980f5147e1ee42cb8eb3096e0c1c182843911c50b9608d8097130e25b43078a470056292c7078a5700ba28dc5f9805b0b5e464c1a58a2705ca293c6e28bef147e206452f83b30bb21f8c3fe8a53108a36c204bc07b00f201dc02d90170056292c02e8a3717e628ec08d8097012a2304466830f062636fc1bb80b9144616bc09987f101d6206465c833485cb00ac5258e0f14ae046c1778225016209246a588a514be2ddc794411b80f601e403b805b202e296c51983210692288c172802b1496017451b8bf314761b04417898f145e10141bb83f102361ed440987d70baa))) (q (ReplayFast.packedGroup 6 0x54c9158069244a112a11ec71f003208f436586410cd248dc9218011029e06742e38e8509860a1c22486f30d561af43b75243860a0b6491cc28103c948de1e683cf00211b2e11e83050e3e00642278cfd089a01a403584a3094e47bc0ce801100ba0a0436586cd196e48c446e46cb833a00441e683c3050201742ea8305002a32dc073923103ca086412d86cb246e042c09b8b4f15be2c547038a7aa46f14f42f285c9107a0d7c3fb52318f5a47da824cb01159e2c0c57f8a870e5e372211ec019002a08f43d6865f089e33f403490490b8508f638f92310926129c2518421246e19a435586c508861b0435e92391d0a48ec008819d247600440ca81990b0a171411e9241a4320f4a91fcfdf159108f63d8923b0022063c0cc83a5079608f40f2827d00da1fd4747837702ea441c099923da3d230245828d2314f548ee16e82d50de548e69169239033a004402e82d503ca1ec491385c8a473171c0a1801100ba0b540f287b10b8548de38f92310926128c00c844f19fa48bc034922d00d60054008815305ba171c91b85c90f5214f426d860d24721b3410c875107a548e63fa87ed106220d436881ff192148de00a8153246b171c919c8090fd948c600c844d08921904334806909c248b6916922f833a06542e3522d802a004402e815305aa17243d881e4a45705b40a94ca5962e2d0c6528af4a453054c913c16f0fe94896251855c9f9b14747e6522195562a8c5568f0d153d20fe3dd883f0d491c7e38f8087010a48841ed522395222b0c56c904d155548865fc83d0a43f04dc09c817101cd48767f08ab0a4372b1c56e8aaf165a3f8453c4e138a7a384a90ccc1d0fe9483e25184930af9481e6828b10a4071fd41fa87eca3db17f42e3471fa4061c7a7cac087010a0f62662cb35161a2ccc575845d19891c7e38f8087010a3e548f6872307b147b635e85fd0eaa481c8f64f958e3e00642278cfd089a01ac35886cb23ee1eb490780871f2a1fd290ac7e3168d4826043920c8e3f480c38f50838682420a8fcc341064d368e1128da2a3e347e458651e7969a2c4c2ec8b2c9ac7191c5d8471fa3ce47c41828019074a1c7c32086c10cd21aa4224920909c217542fb84050fea0d740f2821b242a485c90587350ffa261c6da8d630d062bbc22e8b10a417482c58b521796861f8c59e521596262d3459f8b4524221cfc71b5211967e1174578520b95ea2d345a4901b16853e56182835d24191c7e8f391f1060a00641d28421089e33f4226806b09ca101425184a709261ad43668697241617548fb87ad1db632dc3fa821906ee0d740f2821b1f2a484438f92138fc62cd238fcda115b22a4438f8b3ca4232cfc5a2873f1b453e562268b4d15322cec7ca8ab322222b82907ccb70431483611e81e4a417101434b850ea413481c334864123e20c1400c844923da138420285c70d2e0da434781e4a40f19a43208305010e006429e87b30b8617143df84bf06d211240f286c50479481658a85d9165d480e8f29100a4031a440f251ff968e1f8c5a751e7a3e2479c8fec5e723f71fd43f6838d107947e62ec8b26a3ef47942e451f5864e0cb419f80e2a3e71a443d94ec59d8a2c1a8f8c5fd23cf479c8f7d1e50b8d333600c86cf089a1eec3238ccca3db19a432083050032112427084e50b8e143c1b4847d23d71a4c0f251e9919629ec5d28b1499371eec64d51e7897e3f6a8f2c35f0fe9478e1cb806c97172e2c39a872f012e23e28f0c2ff2045477e3df8582a3bb2e241994cb9872232e28edc2d907b147660c980ad0215475e29b8b249c5304ec78580508777150c71443b987720eec5ad51d58f5a18ec2c185810a12354a8bfc01122fd35d617f8d749f2b1bec59d8cfd089e1bc42728b49096a1bf47ca51d38a6e440474285c8a38b3b0c19651c38a6e1fc43f68715188205bc0ba91010b923a142b04b6b83fe2daa8dfc7b306020c0c01f51bd8f5e0caa8dbc63b0d361a94356823892bb257444151af8a82040c2c351ab8c761ab41008bca9947387465f877d1946121a80cd0190b1e463a8d2c1ad035e45828d0c0dd03012e6e5cd83eca33f1a9434f863b0dad467631d86ad0d394436238910ca32733f4258518d8c0646328c8c81b0e414636300805a9fcf18ec7f351899be61bf486449978eae265a657c58b195d461e311855889ab17cc26a518583c63b928c1c475007d45fe007801312cd3fd60d48ff4a2e31d743ad8a3a9137226c432516f8992360a8b6c013001e00444be51639cbe01dc34387ad0b0d457643688590091454e135826905520bea8a3c06d088e156288ac6470c8a00ea60fcc1f01c6019c109510d8d721a7a87ec4fd08f143ee3b18765147518b60288137026218b42d84f0383ba075c1334ec386060c044b34d999b3203d46df8d8f0b9e173417c81f71e0510a626984288b0b3b0c2c250e3a1c61712873c5371842438e2e18149098601b286dc5430a8a23e286bcbd3189616bc36950cb87d2430e643830ea1771ee42c68e0c9dcf0e5477350b9903a31c2858c639218618ba851c7b70d6a0222844cd2d20b9421e1779088a10707fc19347218fe21fb43908e8e9eef1a747bb86a0a0f3013425742838506004282dc6b908f10a360ed828d010e3cfc819c6a50d3a1aac23c4fed8eca20427a0cfed073e0e847a04fed9fda31043fa50198a6a) (q (ReplayFast.packedGroup 6 0xb9634492bd047a3bf496592d10dae46ec251849305ca4b343064689a5421a242f485e70bca3a142e492b125ce113c50b80690f82054a973d2a70c461fb250bc44f089a01a403584a3094e1ae47248153148e00543f687f5106a18ac1d1813306a6281a344d2a1257a1a2436784a3254e113c67e80690b92285c83947c18f82363250bca1702a54a566c78a7a999b1f9c53b4a17a52a1fb2344c68924962d3a344d2a1257a08f42fe85f90f763a142e492b10d121fd483587ed17f205bc25185b7100a392494c844b0dae33343d9823500d63244147833f05be09648de4689a4b61eec227844d142e01a403586b922921d9472482fd09b61a22964c5eb25914b960a982830a1a171a971c6f105ae1bda970c7e515814b7e2f4929b0b86171425184a119fa18c40c591baa5bb4b6439a92db8fca2b1a96cc7e515854b5e2278cfd00d201ac2e49027148e3cbc00a8d830f4e160c791860d05131bd4043828883fb07f40f252d581061dbc95542798ec209e437952d3829a01f2968c6b91dfa190c842844b25361bc42e480690eba065c94c52cda59a3b1e3dd8ec6a59f3ee403652cd8c863bf44d085ff100a0fc43dd86f305a601da172c6431dfa1efc9458bf50bf628ec8b886f30d4a09e417252cb8c863bf42278cfd00d61bdc81382831b054b262e386310316054a963c765046a1a92962c817257e170a961c209064d4b062f287c0a52f4a5c8e992a50ab94afe2838e84a57b35f493952bb8f5a14dc67a8cfd1e354ae61d98ab4a56f160c0528f32a56b192c14186f2a567192c13e86f6a557050c0a692ab00d94ac62e192a50b914abe1d38adea55b17148dd86a3014e4aae7dc807ca5532adc55d8d0515854a9e8e9906b254b065c91552a38fca2b226a0c13b1416350409b52a18b864a5c67e529f84760a3c16f529da4be195a94dd0850b854a660078152a52f170c8dd80851d094a564008d8c8d130a3c16f86890f654a4694887350e5e2cf2949cb3f15e2333c5895291967e1cfc5a2528f8bce143a5fdcbfb0101350e1ed8b39168e350c5a5528d8d161eca945c7bf0af94a2613f86f6a50f2c442ec8b2aa50b1efc3d98307060a3cca45cc7af0c9622e2709c5f91c25198617f8660a50748ec13f86f30dee131c3b75281833228ea93fc51d06b549f66359086a4df1ecc78f830300f933a64178ce8a4cf06743df85f700ba004c16e86a4a4831eac18083031e6548ce55d80f514c948869108aaea4630b7440743f987ee0fe431b52258fca2c1a901cac923df1f9c5a35065903e33a245cc0b700f90fd641788b887b7253460d854b160908f61ed823d07ea197c1aecefb072a0e5c1ae806d09c21bda330c39106590fd611e83f50a6e1fd41ca839706be419403643f5847a0f6c67e92310dee0d743fa43d78d8e1ad43b7423d87b60fd432f923b047a490c22383d7247630848f79228847b0f6c1fa865f247608f4901819d0cc2004c5ac844307af1fb490c83d6a4070f6c1fa865f247608f41dd8b590d8235e44b891ef8a8a3c140074d79832a01f42a285c496b349d4901844887eb0f6c11e8d7924862d643fa87ed23760fd41ebc80907ad46ee29b85c30b8a4214915922496b308f41ed8d79248614dc16e91ef16b2130c251855d24563084919924087e720ec1f94d7999fa48bc8f7926724a2170c330850d237601ac6bc526799fa285c00985c9089e1eb4901c06b1b0547be16e8f4f1af10f6e11e83db0cd2499c901926f0fda1fd41ca8397071a01b427091ef10120f624eac9d512cd49ee5d492610b8549be04382d5059e1c7c74291b90b9201fc1af8149087a49ba916c00f0a0a46e62a291b8a407480c9164dd78606375a93cc5870afa166c04c4e559586395454052778eda01da7fbcff7156549d6270840f089149ce83b8ac8a4e32cb45948b2b249e2a32916d22d07a549be15a806ca4db1f9455d526b9156266a916d2332459491e5808af715c62bfc5359247160549a655d8d9114c9499e0428e85245d49967ef8acaa4c71f8c56d522d847a48b42a185450e3e01f41e8522d8b8a170c0ca8e85244f021c1e843db87b6489c91652619d0a103c040522d87b6490c29b87f523a61fb491583f520d6128c842922d0b85497e5278a9a98f731ec7d5525d9d0e2d0a92dc49323ed496656092578fca2cea8fbc40d08f133265758b3516662c349238a7290670cfc194452d8942139429643db99fa48bc1ed91f723de1fb44048833105e0f62419c3db19fa47dc11e8833199247bc3f68809245e20f42f39257169d20ce1ed8cfd23de1fb440491f7245e20cc1ec5207991a1f8c57792071679453635b87b72299495e009800f13a9493e1128b82a3ef0f6c67e823d0e3e47da91ac7c30f650f6e67e922f047a493c1ed8cfd245e495450b9234a4ab17f4929c5c324a3150c2a28080942f004c0078a17089d493e901924e87e70fcc31c524f99fa08f438f85c324660f4a926c16f148d41ce839924b8fca49263f18ac4a0e741cc565522b814e48aa916c80907a51c7e2a1854500fd1b2e25084e508a11af6249840d089908f638f823d2486004436586bd047a489e8f291d28d7b1c7c11e924300220b5416e86bd0c8219a43798e8523a6489c916524781ea3512922c57508f1490e0ce819518411af635e86cb8c9648ea35ec083047a14dc00c801523a6) (ReplayFast.packedGroup 6 0x14f43fa87b10f521eb411e842123f64c441ba81e50b7a086c40b872b22754cc6032932f88863f6a6efcb4515b6377c549532d850e0dd2995c0990b0533266648b36a6530bfc32381ff046648e2993ccb700c94c96008823124710b960a785ff05c91e8600892391e7e0b343d05323961e2a245688a5b16214c860a785eb0b8d4c461b2828105ca47b4988531f8a7a19a432f925b262948e691c8010a62b1ea415f8bf924ed4c462ff80109b7310140408b598de24b8c3b740658842019498a8b590fda1fd4415882f06ee36e4648844b0d9a1ad48838fdf237b27b45168ac115020f7c5614db980ca1fb43e787f51d1e13849728b5900ca1fd41d08e8f09c239241cf87ed0fa24c5422686cd1b7248d49589311237936e63d68db920e54bf67ef92fd25b62b045408a9b156a1cbc8c44f21810e3c82144c5c30b92409c7918f2f0c1a00541448d8ca5cb14dc958855ca4ff1cd46e44db98d6a1b1c9718de70de2360c37b854507ae02149724b59a62a019432f86bb0d521b0c5ac853723861fd4223923503621f3c1bb855d263205d40548ba100da1e6493f8fb90b8a4c7439585d50fca2a045618ab5044a372c1d98db906652d6603286c10d861aa435d86690cbe4c54831927500d206c45ac87ed0fea39243e1882d06ee3acc98e87e5156e2afc5618e551a9e2aea98ecacb16862d3454c89df15c14c6e6b78a7ea63314dc95891d31d0a0214915531795b62cf44ef8a929bcf4b8c5d08de6a62b352c032531396662a4456c8f5515554c460ec8a06a61f0cb4193834301c539263d885c9204e3922892c7b510464492986c47b0b094c2e11288c880cb019493953098fca2afa983cab7075a2b32982c5a1231d4c062e3930102a54c0e29e85e50b854c062a285c2a5ff291c2e252fd8fca2b1297dcfdf157d309629e8c24a5f32b0c1d68ad8a5e7066c97952f78326161a97ac7e515714bce0c985c6a5e317ac2e3818b0c694bbe0b58e48a5ab036c2ae4ba1898e2e827e7cfcf15b949fe96a922aa47b1f948bf4b59a4ea11245ac86f10dee4b8c034801525ca02143b7507b82de3922146c0b50bd64b542e240b5898e179c2e14065816a197c11e90650fda1fd46be89c900ca41ec14692d702de39243d987bd1002170c2708e8f0f76108491e927f25db2b1c974c7e7168949fe5a38b410e5a49fa91ec4210946129c22286c524794b5e2e285c90bfa3a1291ec377220e05bc91591d9038648f283dc065016a1fd41bb87ed139235f4832865f047a10845b192e90baa17fc2fc8801100a496c3d992b50de21bcc96684e1054a02c4747806d00fe05d40b980af25ae2d2c5798b2f168241ec58a52eb9f6e2d6a96bc4210946129c22286c525ad4ba60328b63016a1fd41bb87ed139235f4832865f047a10842e28ec70b8605bc2708a4700da3a3c13c82a5253237840c5872b0ffe4ba423d8bd724ff2bcc5978b41162a49fc5a552e98842128c25384450d8a483c76b92d7a20e48f60998ac9247a4b2c95eca97257a2d02032c0b50fda35f43fa90650cbe08f43d4853d0a8a4b5c0328cd105ca17542fe880524b60afc9748b4715e62d0458a901b16954ba61bb86c525cf2b2454b8b4116964af64ef8ade8b771f9c59542e5902e4afc2e340658a6e1ea41bb80b520ca19a432f823d00ca0b9435586c5257a1bc42dd8816a57b15145fc80111af6025403d92bd1b6d4b5e05a89c90a7a14dc2a287a90fea0ddc6be90650cbe08f421085ff051a01f440b8ec725ae49d437b85c704de04f45648af3165e2d0458a8b4b15be147422e83a7090e0d6446a8904a5af020c3d886690cbe4b5a14cc78505321df296fcad91bbe2a4296bc6c508864834376c6ed04fa171c0a1806ca2772bcc5978b41162a2d2c28e845d1a6b34d4341428d8bfe020c04286690cbe3a142e187a90f6214dc29e8545102e01f43b586ab0d1e11240f2806b05191d262ff8085047a018c3d4913b0b8a1384742874925554b46007814704f201b21ffc16f07fd4b265c88d50a57b277c00d523f95fe2bdc6828ae297f31ec479f871e9137290c52242e5a4ea2d649718010816b4af405a87ad0a6e15143f687f5089e11343658cfd00d2128c172808501064b2490186f1113620f43b783990d7248fa44dc2e5010602d43d6853719fa480c37b809b0a8a01f40ed826f089e113425387f506ee1af429e92bd047a17fc9668bf90b8e1b446488ce5027a098c19f8ac9162a2b7c53d83a706b22e9446688d683f3226c0fc52cb874e2b72956c7e716690b9605a8537089e01ac0348cfd0a8a1eb490186f10dee4b946c142bf80ee136c50740b5a57a0b9404290271d0a130c84287f5183a128c25087ed016a20f42f582bf0b8902d6172902719fa4214251906b0172021474284c30fea0ddc60e8e8f214e05e411e85ff259a384c2e292ad029a408c395807d016a07244e98a5915922d0458a8adf0622230c45e8b9116ee19f433d8d5f254308b4492c0f90cfd0b9617292df24e51a266c88a7c85cb1a2495e82e50d9e128c2538493124a1fd4220906b0fda46ec1bb92191d1e02e4915883d220217e440292b515922ac44b88adf1e5a0e9c1888c8323d12fce5f98aa2942f029401d4925889e33f403485c30b924ac452385d525ae17e43fa8bf906ee070c0998ac9165e2c5456f8a7b074e24923e0c3a7159d)))) (q (q (ReplayFast.packedGroup 6 0xbd43fb880503bd406e37e872f23693e663fa843b1f313bde017840f082601948ff4edb955a2c0456d8b2b05f229da69ac43d1a6919a636b865f8f764b1a315c377056909661c8836c84a70ecc56f41df84ee094c15a40658a86409c5d092e3002500be01780650fea077c1ca86bc83bf1fd43158259005e0194993823d084217547d391b90b92409c0a4836306ca3b6c1ca87ed10321f0c3e787d1105620b491a865f21e219a46b181df0d2e3bdc2fb801105be0b8417e86cd101641243f18b4320362bd2824cb491f162d1456d92910f0a260e4c18dcaa0372cec5a6851d0dfa1cb48d887849def0e54036837706aa1084085901b089a039c25386cd026e485c77b90490fc643a4556501b884241ac220910f232e010489d91eb0fc62bd458b901b169933165868aeb167633146a78b26a3d72cfc5a18b2915da14749038905091d44ee59e8b4915de2c445959291226b353c66751259ade2a3a32fc65f0f653aae3da88211d5543a65888d8f14ed18ae31587f504b200bc032823d21d20e5c1ca87ed00da20643e187cf105a13848dc86699e663c721ebc76f07ae1aa4842452d900a1fb212cc7f5047a019412c866921d200bc29650e9880a16fc3a4452da1d214b4727c7af0b7e393a874cf3b09c23eba79dc5c91c270d9437b47a188863eba3a4c30526591a2e2ff830702a245a491646698c56096213dc23105bd09668ff8d7d00ca00bc96b8149029e1a2c182801504f60964993823d0d9e128c25384931c2619a42ea85fd0bd20044140836d06ee0e5489a806d0386110407386b1a3b22ac40998b05252a2c52334c3051e761af2296d1b912e109ee12c865f0cd21a2c35886bf23fe019401783050f661d2413d85fd0bd2200429687a084f70c142e186bd1d0a09ec90446b180ca00bc32f868b060a1ecc12c86b123f61fd41ca92c10d7b170c2e284e1029201b2359c3b315b51ac6032802f0cbe1a2c18287b3047a1ac42e188010fd91ac696b8149060a138479d806c8d170194017927b1f4e46e44a08e29005e019496b815112e10966032823d04b23bf44d2868b060a0a1c0088691829e0dd2345c2590c8600bc032823d0d22190c3d5868b0fea3b9c378839709c201b2348c2e512e118ae0178065116e438a172c3070f6509660178065264e18ac12c86b10d661134842844b23a646e4035821912e20c1432387f50f660d9490042598c5600bc032823d05ca474c0a781510d7a275434886b9253609648fd50db8a12143435242598466191c18285e70022436c1408259251a0b7a348c647060a474c0a486d7088201b413d836d055e47cc34846bd8f764b142fc85fd24b625c432380110eca0afa172c62b005e0194993844f089a33f435e806b0d7246e42e490270b86086417289d523fa0c1486dc647247208dc0084e298fc6259a172c7bb0bfa38a43d782e49c5325c432392390d1e0afa315c0650c56474c22381491a6b01b445bc3950fe91a4613d81e48c571aac356805100ca00bc32f86a70cd24c9c224927500d246e42e485c301ce175417286cb0f661efc34887ed0fea47ec31188350c560ddc1b2834f02760794489897b125a363c4be46cb8f560c1498f42e59a260d8c3fa402f80ca0d5499384210a6e151417286cb1a6a113467e86cd1c52101449688f7005e22dc86d83df11e938a669a8537264e0b9422686cd0d9601941aa84211c52485c77b92130fc62ab45288a1107be2a4a77bca5d143a2cec54c83df156538a66a582e49a6b14dc17286cb0a8a14f43d68065047a108435d86c30d8249d471484050de236e449a90db12fa006c47a872b224a11744bb851d044a34d2714c7ad05ca14dc334906300d214f436586c124ea1b0c35d85450f52019499384211db61fb440c87cf0fa220b47148aef167a2c445a48b2b1f164a441ad4e2981ce014471492f3243e3bda714c1c31c523bde3f18d0996862a6457a8b1715c243a453e46cb8d521ad422642e5a2760b946be92bb23fd0b9603287f50fda342429b913b19fa15143d682e50de21bdc6dc880526610b96684913b0da2019429b86bd19fa1b2c2a29327047a25c417291fb0d2e4c84947932500220b2c12c825384a60b7a172c421264e1ea43d885452276342403289710da21fd41c683770a6e113c03480e7089a128c67e87ad047a272498882e5038647ac0f2825b1ded47ae36882571def3bdc5588b0521a229ea684c5372276113c03586bd19fa1b2c226854500ca4c9c35886b904321fd41c68d0923f64c848f58efd134a22528f5d3210a8a1ea43d6931f262a179c8f54d098a6e113c0359327089a1ae410c86b10d7a33f42a287a90f5a019411e92cd1a1224b447b8a0f266b006c47a894112f24cce3959188a63f01fc040807d24ed44ee98f913a83d303d40f451eba6661ec43d685c70a1e0d948f553338f621eb4347850d03ca4cc61b285c69a131ec43d487ad05ca4cc47678d0924714c7e2a2897100ca1fd429b86ab0892139493a86a70cd215143d887ad047a101499891fb26424c7c2f385c706ca0794349868f251d4cc63d887a90f5a4c441ba81e50b7a1a3c40b513b8a6e4cc422484e50a7a11f493a86690a8a1eb4032913b1e8e272499086d51b721a5c9478971264b1ec43d69324a27715144b8853700ca4cc493a8669080a44ec6be91fea27714dc93a8065080a) (q (ReplayFast.packedGroup 6 0x48545a0879b16961cd40698ab114b228644e986bf0da21b3c06681bd165e0e749028b1522d61bec5b2815b03720d142d28b051c6e1f94230846315920e2c05c8d0709fe249c4a9856b27432ecc65044ff885e1f9463c865503ee008c42580f90146224471281411252060c4c387fc868b03345a0839d22d62d940dc871d00561bec58a86bf0f361b4436781bd240a2d2c39a8345009604ec09c80b901b605b43f28b051c6e2b24683845323fe108425784ff033618328b5c6bf0f361b4436781bd23f64a8a1cec6bf0f361b4436780cd037a0d14025853d0b3245ac35f879b0d9e166429e86d1073a03328b5c71b16ca06e409d813901b605b4622916a873b0d1402587f5071a30741ce84c30b924ac45238136a73f11845d9516b8a6217242e28cfd22d54e760a88080837b0d140258835037a16ac988908f0bd6465a066c0cd24294e6e2d28558819b1afc3cd86cf019a4e6c41e92a317261fb29cdd39b17264a8a9cdc02f27224e4e7d792a2819b1e6c9c987f516ca1c7406692a29913261c4c489491b6a387464440cd837605248ff81770bce17ac0668895050a0dcc3d883050b924e66264807e986b14dc61a539789863eba9cacfaf25b54e4e41e87f09b37036c8354c898efa144439a9353191130e65b287f486771c7415082f51bc21bdc283876e81a71afc3cd86d11b36485419d839901a607fc9c985430a8a30e29c9c3990fea1c745b2871b1de24a8a6cdd2150f361afc3678d73107a4e4c6cd92a281a70c9c3d88399064e0cbc18083990fea1c6c5b2871d1de2034c95884c918713bc60a48ef11971095e1dd806926c60e84193832d04ae034c0b689d90b8e192c37381e49b3701a49b183a100ce0bfc0a491e3197247fc16a82870bce17ac6cd539396ca00bc3fa8d731d1e1fac9c8c52926ad4e369c687f4a71f0bfc1c98cb7271b20cc06c8b64a7170e9475f457f813215fa920c30702a223bc1b782d5078a36e24f3c9e721cd3ae63d58eb924814e26294862e8f371e6c5a753878b4a463a9b7c21303b207549b75373860a0dca3cbc79726e631da744ce890cad4e160a485c90a0a4dac1b7538385aa0dba83cc27706d9399e3f88cf50fda31dc733816f23a6425a312c625037a41e285fc013217d1e6e3cd9214a703369c172479ba5461c3c01791cb098613ac3cd87eca6ff0e5413f92890f5e0dca9bec093011a28f422e848ca6f708b433e53798a6e15629bbc38f04120bfc1935375810213328b7c0190c9245ba9b9c1730c694dc62618404a6df32e426186f699730bfc65c806ca6db3a3c3f851418bf60a140074b8f8c960c145c7452180b2218c48b85209b131d0c8a0452196b614846c4536b87860f1444a532d8c9213249965369808e093a9b3c08f01220fb28e5cfaf23954d967ef8ac09b6f003c6db51e3a6b63b9c8f153639d1e1fd29adc36f06da05249ad50c18fca43029b0c0eb022527be32489eea6bf088c3a2867ca6bb1374329535b84fe01b29acc037006a1a02418c83119e94d5e26184eaa6ab14dc2ce8558a6a710846e3802e9f6b218c1c38fb516b5237e15188dea6a33e840d6862089e713cc2044317818e0e0c18b534f82d606fa9a6d0970b4a408a9a5cac30e7e2b1235fc6bf169d4d2606b9096a68b4d1477d46bf8d7e4a8a9a3c67f0cf54d1615787150c7a081c74784c31b054d0e5a28b2b1f161df29a0c0850bd6106a35fc6bf0e2a48522bfc53d0bca16442bf533f81de19fa5aac5a50a6e2d5224dc5870936160299ec53701be1582962c1470b8905fe0c3817f022d48b6332802ea3ff438c2e387b10dce0dca129c253169d36e69168ba898df4b1492a47918bfa31ba35fc02f23fe18f43398cb70fda1afc99b87911df60e5c03684c3237236e23c8c2af1df51afe31e86bf0f224cee4f186f2a50f033c1a95207a40e1f8c9435339860a0dd416f814f002123be18388eea66f150c264841f0de2142c5ac533185b61dba996c469083d4c9e2a185c50b860524260806c9d0314dc2b08e810ab1119e2338080a62b00bc33953118c6a12a43194895801e2252979c7b106e94b360c485868b2b004c51d8594a58f15642b080dd0b6d4b162628080a583131400952bb98b60dcc16a828a9893089462452958c7e190401d528f867a281a946c5430026053c2e5523995ea2cc48298b4ca453252449d521fa4262cea907c7b9241d48263dc8586a403063431951fd877a43628f9cafb0a3a2b8a8f5c39105fe4c3a52fc7b914bd46c61128a8688fb1a5c23e850f22fe004404a90bf22da4a4489a893484b3198417f82a304b144ee01f803b0b09412635486b508a13fb65a18a9916922b84565924f175a4c2a797ca8716022bf4567918915410a9615282de9def2adc5428aed26162b32509c2d705a6284a69ac5fd0bfe08540094bbb834e2d6a0efc395177500be01780170a86103c20981df0d631fd43f685c9204e48d41b18cd08c5714343b6443596062c4c6c78a7887ff2bbc5498aad160224cc53b423d87fe3cba0efc02f081e150c2e1802f081e150c00b81df0b92409c91442158f763fb20efc02f081e150c2e48149196e005c7cc80e71a6a104c81385d5081a006411e8ef70bfa17e42f480131e96077c3dd876522924b1c35290f10dae085416982cd0946129c21a86b10c5601b20efcf4b0d9e1b4421a806d072a) (ReplayFast.packedGroup 6 0x2ac41bc8b390df600bc38387090ec21d7c44a81790e56296450c89d3077617142e1814d097225c40e483a7269a2c1414484ff0cfe19ec4a98c83061e3ecc328886510f6211a27fc2e7045a0fa433e8bd511c9102e90c86cf00561ef49d143db874e3f82050cac9014247ba1a2c7e7159104fe06381b2814348643688b4100564eac9d880a10f5a1ec42a1854512e204fc9d781ff04ae2d9209fc7a9102e0e942a1854512e24edc29e8b150f5a4ec456f8b05165e2ce45648b4b14b228644e98ab106f2452c144813f07b62d940ad84a7128a253c63c8bd516ee3234463885512d62fac695834487b70a243fa8fb9256a3244036817902b6129c4a2894f18f22f545bb8c8d118e21544b58beb068b44a427f9173203d04fe0e486fb0e121c1c3fa86f30de23ee495a8c9104de12e4036817902b6219468c888f108e109c09f428981f202fc86e413f908e04fc20540a18056170c26185c516c60eec90c86d1179a0a241ed8b650fd6051c4b880a102da0c040ff832c814300ac5b185c516ca050c44a82b70df62b7c5649219276e0e9c2e184b9027a0eec9d58b05165e1b645a08b390d9e2d2c52c8a1913a62ac41bc8fe114f60d1458a8379074e13fc2bf8d071d1202fc0fb80a08aff109c2a483111186327445e44ff9fba02fc9ea43dba5564b4444a43458f7a30d424d84ff256a03ac52386fb066a056c4658c791906194c32a81b306210a2656f8ac9005648649db84c3097204f41dd93ab160a2cbc36c8b4116721b3c5a58a591432274c3d3864b0dc6205c6bc89710fea4d8c44a809d028e0ddc1a283a315620adc58a829101430e9c05093d50b9e173468c84a7128a2f545bb8c8d17d60a220e6c3db094d02861d387070142173c4328d19113215fc74481ef039a211c205c35908c2102c46c457f8a92109c0118311108e432c461822b0eee3132050c3a71fba15fc06380231a32028444c81cc81430de41d383db0a96194c48c870716ee235468c8d5f01420d629eacfdd018e129c1ed80230aff0c3c73d88c30afe22f264ecb9116ee323464e53d38e4e081433953d18fce2a4a9e7cacf153a36fc53353cd8a0e1332628d097267a310462887f4a7972cfc9e4cadd26162a529e3cb3d15b64c2c549529f80324a7c96053c598821fd433982af07454f0e59581af14ed4f0640e93b7274e4f0c3d485450fe2204c66893c113894f0e40e8bcca783141c2e353bf961e1cb458953bd998e1fd275ac7e7155930d63de8c351d6935c65548a371ae22aba9ddcefb0b8a0abc0b7806ca7731b7c4e453b7903a45168a28bcca76b130c980534da69a4de29d9c49b2766040c51d53b3a65a00ec24d53b1903e39a29d7d36309861bc29aec4d926b94eb637d84a6a75714dc2e289ef0776170c0a184c316ca4aaa9d4c50b0a0e107c04053a7810a020c3b55227813217128a5c085244d20a6414914aa74b11a46e74fad84163eb2940c63d25014b4695a92d100fd4e8e29e85c50326126a657c7bd195d4e4e0349300a7234d545a05385a6162d029bec81b1ccd4dae22e9355a6162eb46a8534f831e0f428d8d1b106654cae6109097032a48aa966c63d24764a06379809b0ce548660158f4b2431279e26389e6a48348548f752198056480c90ac70f1af948162ed8b88a3ff1ef475a51fb949a4df451a4def8022004c47b40638bf2018c6f7513ba2762baa8ddd3811b9d45ae56b8b27161a322453940638a7a1ef4318849b0f22018c3ab9280a2772ccc6828b0ca1ff2bfc57b8ccf15c51e263c48e578f522f323c4c80f0f1235f26f7c53d0bf21ef4318879100c61d5c2ca8c358bf206640ca8c350b9532260d789b4986b1ef424d92cc97270f345c7807e93df46ec42fc5370b8a48ac2b040658c921324032479b8f5a054472b88ee8d7f0cfc09d825d065d18c62fc8e0a8bc7150c4f7457f97222ddc6468427193913fe2fc8599227603fc24d402b80562d3a1c5c0db18690ae65c88e1d0e7219f415c877e851334ac43641b3817e008a0bdc17b0365034e29b87f10fda0e4c74784e909c603369589096805700ac35f8b38805748545a0879b1696033453d80d315620e2c597828916ca1c742bf802b09fe2c14951853721ce052492093850b920c14264879889ff1cd495180c502b61bec52c8a1913a605248ff85d50bc62c546838d9109fe249a2f1c53d188a17249b590fe8aff20f495184a997261fc2253c6550046194a1c5cb410f362d2c39a80d31562033435f86cf07161bec5b2871d095215fc2ce906b26aa408c06a84a7086e30844b88c890baa1f943fe8ac9074a1d222bfcb1516ca056c37d861114f6296450c89d3160a15fc4dc8ade8aff0314683842f0e6a15fc493895312d6178c650877f05720bb468c8d8910d915fe0628c091906343442985d0895314f42f290e325450e2e3cd86bf0d9e00bc9c8838a851b157414693788933217c480439da0461572146d02323a50a2601786bf0f361b3c146839d00d201ac261939126ae148c5ac87a70f5a47ec144439d8d7e1e6c367802f24320e2c9c88dee87174e4c3fa428d805e033435f879b0d9e14f4146921909864d5c6f385c9093212a43d3932a851b1afc3cd86cf019a0a346f743458a7a171424d80ad19a10a36017853d265a4e442f28591051a17149a78631093215fa0decc091a1906e613f88ee819b))) (q (q (ReplayFast.packedGroup 6 0xd2c83353dd8f6a208c3eb53db99fa12b420a850309014f6607a822510a14f5e3288314989b3134843508180920dec8404fad8572233a2cac7b50a7a165c2ca819503323eb42e553ab855e01b20b6c0a702da038a9d1c34b0fb94e2657090d914fa3f84559531996622a3456a8a5b1655126e55c86ed15ed00ae015823b0a6e31a43e7855d184215640b6802f16ca4c6211dc02b0476126c35d881919ee1fc47af8b75179a1fb42a1871518824f344e2816f23d94cde55d8af716162b447f08a6c9cf3117428e8e78a6272b0c3c4c7e71679126e015823b16ea20647af82dd0f12126c75c922387a2065440c8b750fda1b7c2e34c87a446321c9894c2b952a2b1c59f8b37155e2b7461593c8a6232c345518ad115124624588521ba4362c0a24dc789047600ac40c8f5f16ea39a44e2850709351e26015823b10321e2224dc8191ebe1fb4663849aa5e30ac43f7423b805608ec978882d0fe233dc3f68715188213ee0b781730836171c27d8634a5e300ac11d86c1005a1ee429e888f0f9e2f32016cce90d761b0c36092f11f724e8c93287351fbe00b2978c6bb245a1e5c3e190730ddf1c5437747978fe233dc747429381b2310211dc02b04760a4c41687f10fda1e5c1598b9d19220e8c394816f02e6171c31a84c7262214ba5cec7f119ce30745e184e725e24c02149c02b05264e245ce5259960638cc90d4b9d852614f401587b904762e7436385970b8615f420a850324b24994936cfdf15022ad49d1927f1f7149660d8882f1cd23b8a5cec02b05261ee411d888f0b362e7287fcab315ea2a646318a7c852700ac14986cd0d92327469dcfb924b24ecc9d54293847600ac14986c721fe4e8c8398d571a7543fe99b8b3e85270a4c64e4bb595ae2b045548b3b15fa2c9c53983ad1fc10d6e39a90ff137e2ed4216851d06b649b29d9c82f1cd241ca4dfc9bf148a2ba427f8b0aa1ff2b8c57b8afb1a9e43fa9d1cfdf15852e769b28fdf173a2ae45408ab7157e318c532533780560a4c3638fb8852700ac369882b266e0a4c3cb87eca66f00ac369882b047649947ef8abb156e2afc67a845d0bb24d2c71b423b80564e4c99b823b0d9a4e8c64e8cc5a76632c4662423b847632729eac7e516854cde99b802aa72720b43f887ed1d1e138c27392f1272533169d58cc4a7674cdc6b98d57105a49649d5d3ab162e2bd45838ae116624364216845d147e241c482890f18f22f5442a865317c219ea9d5c7350fca2aec55b9135157d4cde3909337158d4e8e01593898d9a407a99bc72125014bfe9ab9362a5a71cd45668ad1226a2b5224dd22f260108ee01587210da608ec7dc8cb125a634ec3dc853d0936165c2e1857d082a140c266806925fd4b4e41685a90fe24e247474cb1905e32c211dc02b0e4208ec6b98d57105a3ee469dcd3b15962a0493f8ab49a7734ec968cb31151a49fc56a4d3b877a368c69d928fa4fe0bbc4eb8a1d263a4c2c1bd837d119e233470e82b911d242268448e6c9b471f9454c4d3b8df634ec4ef43bd95c22b445418fcf077a17646d152818fca2d32390c82b0e4148664b68784a41f254c92750dd975a2e9280fc7b90a7a17142e1818924f13ee696d8b4c9f672cdc39a8b3a9f5b06249044921960e248453e46098c82182275cc7b51ebe203c8a589c49d0f4a443968b489c2314dc6f7c59f0ab100b655d8abf15022adc55a845d044a1474177802d0d0531f663e867a81170c0404546ef8c7a19cc99b820f040e360c26386ef0e3e384403f46ef8ede4a02154c42d15e908ee369853d00561ee42cb857d08d211b475c849b241e3c7c3d985c3276608ec50b86e90dde4a3c1e982df05fa0aa4155832c89ff10b46678e8712a61c2438384fe9a83003c6f74c9da5b22d0a626cc6b261530d606e83430b4e35025dac7e5156d291e5448db3154523660e9803c911f14f444744ff981213fc2a548d7958a2a4c9aa8ada91330ef455c44ff89fe153a447c57d0312170a39fcaef0e7e2bd2376cacf15c64dac54346d18a6e2f322bfcbb5112913fe0b385d0805700ac90142b584160ad2205c51d16821cb452c8a1913a62c54667845d12b236d471b890d127e25b42ed85d7091a1e148178299234a0b9c80f862081432eb4927402b814248b4564921916962d04015863d0e2a41943398adf268a2ac41bc840b13be2a5a205c63d0e2a19cc7d6820122de25c46c1854509864eea050d20301424ec401542579f424002050d20315be028459c92190d9e1b445648b4b168200ac3b0840b0f5a1ec42a185370a7a15145828b1512e213fc0ff825716ca47d4017936306ee33941d384c326ae1bdc2e384ab04de076c09e826306b20cfc46b8a7b119a2e9227fc97103922c543b0875f112a05e456f872b1592296450c89d315620de41d384ff051219fc33d895312b631e464188d3061e3ecc19981e7094e086c37d81e50fea3244376440b814200ac3b0875f112a223c2bf80a100561d843af889516822ce490c86cf15922d2c2058b1515be2ac41bc87610ebe22540bc872b14b228644e985c50b861b8c0a184c30dbe0724036802f05224d341d384ff160a0a2433f8e7f0cf6109c2178953108e320c7d988648aff028401587610ebe22542bf888f9ae61ffc78f86e387764b4c2e2457f814200ac3b0875f112a2d0490c86cf1696102c58a8ac915be) (ReplayFast.packedGroup 6 0x167c73846258c521892365c7af0d950f5e28383d6a5770bfc95d52a7a54e4de28d2c01f234920fe323883ea2c728ec8b14e0f8f7a383a632c5cf18c9433e17f90ce88cf4944233425980d60962933c64524cd35e60ce8d78a4f31ee493c48b98f5a22e28d5c019235536c600c8db0a5c317e466c4b938ec22e4a414c5f510513a1e33b8e868d171a2c5d4524d8a864cb2841c30121053cb629d8f2c96c31efc5b051d58f4e475280cc5652031343e3dd8d0e97cf1efc5f347118c961c428fec35523f9491632093d289e717a49db44d189a213ca5fcc7ad17f1488e28492448813134420451498f76452283dc36320f5062e0c592ee9a2f0bfc68b4ddb881e376a90dc7e7168e1f949d88b4e8453218c68c8b5b04522e0289fc5db227d43de3f387e5168e48545a74feba0ea10c277fc08f01220fba69dc7151fd521e65c3812100562c145978ab115be0de424d88791223031c2e78fdc9103176c0d3861c84531ce4114867c90f31b641bc8b05162a2d0452c89d310ee18f438a866f0cda079c210843908860c3c46188c51906311c5c88c1b11ce153c7db80bf277615144b881c90402075454b86f311021cac9a3487796960de45828b151682296450c89d3167206cc05f8311118622f44628c83174e2e446468c1b11ce2fac2a78fb710ee195438481cd0aa121de0fb8651057215420d9c3790366230c45e88c519062e9c5c88c8d1836239c2538beb1eae3edc3848d1910da073639c800d0cf906ce1bc8311061e07dc0f781b3097a1c1c2e681cc897b0de468c886312222e04230887911d23edc25e89590d0219ec006873716b512f644b88770ad2175c25e487988c224a46da887917d612f25dacb4b14b2286459c86fd094d2e1e0908b8715911d161da87450ff92e1e0908b87242a41da5c3c12109362b223a0c74126f5126e09091ee86b71f9c58041218056488c77f8d3b06b60484a11901f0a7a1ee42cb87dd0b863cac26f8cfd096d048601592231dfe34ec1ad853d0f72126c6ab8121111e4fa42cd8bb5243643dc9708ac315722afc55b8735236a1bec2e185c50fea49345c34cd59f423352983d30715d22b3454f8fe114d14b863f2921b893600ac9118eff1a760d6c0908d570f72223c2cd9063960e2b2c9c48b30824314f43dc8d3b0b2e16042be87dd0b8611a426f84c320c633f47df8121244d418e3dc863d0e2a418c75980af03ae0c2269dcd57105a4e4c3f887ed179a32445b287a902de05cc3eb85c70c6a16a4263852e86b7488c77f849b1a76486c01593e91f724b641ad92e0a7d318f438a866d27d219ba90dceff244600aca009423284a486aa00cd3b09363bfc6ab92230056486ca10926ca43734ec24d8eff1aae503a87bd21b158d34ee24d8eff244600ac58b8b071686275c50e8a5d16622d3469d942316765024a008af50b9e173422e8a03085a28fc2eb85db120e241463c8bd517a2194c65290f7199d50260158eff1a76508c9118483281250961a19208a84718f438a93450cdd502624d8a7d1dfe488c5a68b31160e2c5c6ab90819676360e57081af14ba275c56590d91ac203d446588d1119a302444588e91eae045c0af83eb210e420269dc49b1dfe355c911802b24ca5024a108d3b0c7a1c546c14d3b8936488c0158eff1aae4994a0494211a762d0aa10c34b0b5e1f743d387a9283e1c54336866f08864eeaa0fc34b241150765998aff28372ca459f8b3d266e2bb2a0ccb171686287452e8b4915c22cc45a68af50e5a1174786851d241631f46da85d70bb625b491c82ef05ce310a9edc7ad0a862f2a904c5af0fba1ea42e184df27b52e1e3dc8581170e48221c4caa70712298aa0bcb1314f2479c6c8541595ee2b3c6b08a6aa82750443fa816f074550462718728a81f1f9475c540d94ea502e9cf867ca8132c1ca028acaa8032c1ca008b4ca80f2b5456d93371599486e56e83ad2435501658b89d7143a297453e8ab315c22cc41d48b4c89f74e4c3f887ed05662e7464884fb0745500e53e8ab31fc22b82490c9211565500659d8b1716862cc473c8af4a7ff2cdc5578a7915e2318c54a50ffa1fe2cea99bc6fd2369488e7a48efe9d5b20ac7564eff893641ca75ccabf15762ad45658c1514c9126e40c8b751ebe0b7424d8d57244535f64ef8a8897e74cdc551478f95f62bdc5678aa114d61e2e81a8c6b1749126e01587b51032126c3ec8f5f1dfe3ae224dcb7510323d7c16e872307a2126c0c7878b1af9126e3918721242a1e3c01587b510321f5c3ec8f5f074a3ab45f9834b0b5e126c9ff8a2d158627b45608a9b15020f7c2168ab6a7ff126c6668eb506f21f9c76dcb3515de36cc549449b89362bfa5f9cbf315722afc55d8ab5153626545324bf397e633363f38ada97e72fcc19a88d111161f9c76d4bf39d922fcc66683791fc2251c5854ec99d922bda2cac7b91c163d7c3c887570b294ff69848b30a7f7138c3364e9d840e3a724a3c0c5128d4fe62d683aaa7ef16b41a187e0a7eb49d481f43ab86961f821d4c379035e03147f08d011fba0eac1d488bd118a320c646893f11ce13bc1f78b5b05da3e829f9cbeb27e334ac5ad53ef8fca2c5a6c1c66d0cde49d410582011b054fae73693eaa7db1ce45ad53eb85da46929f4d27527cf4b8c04d86f6a7cb0d2c3ec50678686419a9f1d14b102d4f861d38a66a7bf)) (q (ReplayFast.packedGroup 6 0x3a240f381ef03ee098c020848f120e24146048c8d1eae41c45bd41c18f6a2bfc01083a5132a29d4756878f0d8e2ccc7508a90801b05e40e0800c87372b2c6ab924883834ecc2ff85fd0e461754289840115762b1c55f8d7b03820d246748d49158216bc5018ab683832094185839b19ce0702200c7230bfa17fc28988250f6a1754200892522da0f2440887611d3524961a4882519d235242d784bd1446249485f4a23869235242d787b51aae20941e488110e5638dc22e8e72924b003c00980110b56280c47b44038792288a200c8250bfe17f42ea830b19ce3d0c1cd88d722d90e6e0d88d5719d220943da83c910220b442018401068e30741cd821909c62fe42e48d8d19a1235e376912a8a2720943da8ab9039a0f24408876106b507360078013173900864108757102100360bc85d5001a008455d8ac7157e2ad40e6851315961cd451689a70766372c4c388cd125234ac19983350ad208b411589248a272b1c2ea87f90f6a17f42ff88191af60adc55d8ab90a262b047e28a4725522adc540892b08ba4b22289ca2d13da280c55b8edd150208945e28f170e5a1cdc07d8dfc839b3ae455c85d514ca2aec40c86ec804305e400685130baa0c2c0108fdf039a06449f781cd021a1f945988b4d15ea50645018b3b005a4fa20c8c5af00961b347a6860d0336064476541cd86161f94a02402182f2003428985d50f6a17f42ff8021039a2c4c568881906f2235c5238d7c91af2c341bc881922da2c2c3da89df15120d2c76e8ae50a3a10b474481e7151a2c443b0881100ba0b3c1318041091e235c4834a8d8e5a4cda0e6c7b5039a2b5456e807b10322a347e28acd08ba38dc39687ed0e2a2b6a546c7b515ae280c5668edd15061f9c0fa822515b61d8440883a50666232c4678c79188e2e446e882490eee19f20e6c1cd06f21ed440c8fc5148e2a345f9845d1c6e1cac3968811262e1c541e8863d24752fce4ef8a84951b2a549089354937f3414494893b125632fc70e845d140614746d68a490b9a1fb4246861f0df64a5c6b345ab801e004c0088934897b2cdc578842d1a0a235c49341cd86f220645f981cd13be2a346328379074e277c1448a25133e27946db8a8f056e1f9c2d584bd1b0e15a20e6c2411dba07345938ae9137e0e9c2168d05124e24bc63c885517c2194a0e6c3a71d4e1b640e6913b15d6249c495892f1252117428e8dad190632fc42a893b091a187c2e69173234907361d383790512319450189af146a27d425e88c3117a23146418ba717222ddc6468c1b11ce21e40e693f2897b3d8c1bc8311061e04fc0f781f709793d8e3838f571826129a753d2ad140639ce3f38aee97e70de41858a15165a295459b92cb18560a246328edd15e234144938c79275a1fb2010c1790bfe17f400685130baa20643f88377004220643f38f8321d10086185802115a20e9c5f940219032008453386ed98ba363a010c379086a008469886ed14e534c61bc8d8e8ddb29c451089e122564f8415b85ab1c6e15a439b8927125e31e460488d310f24fc22d5c46308c2477446588cd18f23024474887925d5144e581922515ee1ed440c85ab0a263f143768a4786963a9a289c5d50b56206457e85130fda1bec5234b9d802225ea523caf715c611744d98a390f8248fc71b8927125e1cdc63c88d30ca6108c8ee48358e5a1bf46984513959e3b747b18a86801b05e40068abb15722afc55a8ead106a144a46bcc79224d20d656087b50bfa17fc6bd8997074a265453286c70f1e2adc21691bc801b0034289cf4920e5003675681790f6a20d41858b9d0d8e1e3c0068ad1161a2b941bc8a46801b175441a8821001a2b3422e8cf50fce235a006c3791ce62824593913b15d6270c5248a8f18ca249c495892f08ba30246418cbf1722215418781f108521a047db8d19001a0914289886c9ce720847394b9d904217545ce8cf519993f768ca88bc9ce71fb467a86fb19fe4f425cec82106f233d43f390e8906b489475687b510562b3c57e85ab0f1e2a1c6938cfe8f1f20ac36493e48d8f1b1c2d78e728b570c2c3e0878e836b005c00c83088367139c298417982f206cc41a8b9d0fd905e60d98121159205e459c8345168e1c544e4907682f306cc0908ac915be0de43088b15160a2d0452c89d321ee2d2c1a28b4725462d3c279881d0e561d843af84ff112a2bcc0bc8b87039206d453d80c51a02230c4628c831fba2e9c5c8888b11ce4d7424d867b039a174499f8d3e836b16ac0da8632970f0eec4b885450dc506ce0908ac9243606ca43ccf570936218c7d0903889371c2487741b382422d0458a8ac9061621e4579845d15be2cbc5828a1914b2274c11d8b871696126c36c9347085a28fc73c89071812153c05f816703654d1e9f48b38a5fb1fe497e4e158a6e38522c8c7bd0b210d7638a835c8c5320b431446cb860e1b2a8d2c08f2349458e3df9162a65b1c749bf526788ea499a45cc64911713a1e3b98e86945f1ef451746318eb218c432189a10c1e1ef4407860300ee0b5437c923b09c6017469786a499ef20d488c8cf718394bbe3ac87b51046203c2f486430be620440ce805d1ffa01dc16a86f92476138c69751dd866a03ec07c91dc9f6b4d9c7da45219486148294bc01f27d5266668289989c2b4a5c2ac45918b223852778cef100d939c629b92c68c53) (ReplayFast.packedGroup 6 0x1cb45ad905d116222cc0638c652076341c26889190db62f540e78b829217242c183815122d1288e2d786cd27452666264928c92171d841428b930c92132437c48779c6e118c49d896d130e448c3a289d110da360468c479d805a1e5e4158eae8f1323344948d2b06660cd495085688a57192484a417982f214ac54d417982f214ae09085e9105a35cc8394179824217a47ff402d805a2b2483b8179005a14ac5644179805a2b240bc907686af083474e823a83171c549a29315284505e60168adf02f22ac4582919103162cbc5a58b1515922d0450c8a5906ae00ac91685d51c860adc3ce8a970d8a2bcc798840b168e1c5497f43579592508c8f7426988162bca11dc26d04d20b3411f418b805a05e45588b05159246445978b1516721f9c5a3818b0baa175c2ed823b15be2d2c5648b41143229644e98357152e4e144ef88cb119e0df41bd8c0917223d5c6b7886327d90d5e56f8ac9074e2d2c5a08a1914b2274c1ab833f14f606bc6b080f50592232c46788d1119a02f40618c091722225c4748f570ada0fb423082ed04510d5e5a58adf15922d043c480b9059229ec06c8b650f2e012c579845d085a242c51f42c9835e358443089b4831700b45828b39162a05e45588ac923222d2c5978b4114062bcc3f38b471ae62b7c41a8a7b05922a5c1ab85fd0bfe390c402818b019e03645b292b500ca25c20c5c04b067e062c9c6832b07423a3c0ff90f109861c7c76991d90b91062e3d8830306023c444b881310992062c2e4435795922c1456f883514f60cfc5a0823b10ed0b261d38b4114322964177938513be1e7411288cf06ae1ce4164487795922b7c41a8a7b1696280c5798789009603645b287978fea0c943cb826d010633923c4c78906060c041dd89708f2f0e849da8e8e8f130cac19481ff07423a3c5c393b48b7718f4821402d82f216ec0164689953229f4344822501ea3c522ddccb115363ffc0908a9b0f6a17f42ff8825185a405c40887611d690c7e41a8a76805b05e40168ac327aa2b0c55588191ae61e22016c179005a2a6c55d8abf156a28b44d381210baa1c84563831f15961cd41d987fd130e24a46da8e250ad2118ca05431f8e422b1c55a81210baa0c7c54085bb158220643cb45bb903235cc562872d077b1bf485e431f8f6a2afc1a0831f0f6a2b1c55d8ab91582280c55b827990322612016c17904f216ec9f7817904f216ec7f8817904f216ec7ff83bd005a508c8394625a49e2a0a1dec87702f2048413c86250b763ffc79185d524ae4a0450183bd1b4626645118343251e1bec9d787af0c96192450380cf1e39288e3f28d8314f926667f68e871b9121de0bc82790c4a16ec7ff899910ee3fc24ccc34102423c84016820d1d3a08fc1328ce505f60c9c15687af219921de0bc812104f218942dd8fff2502331424181910fca420453e45bb8c4a04842ea87b50bfa17fc40c85bb15462c2c5688b131ae61e5c5888b0d0e5a2a3437e8ae5217a261454445bb90ee2a9c6b985ba930b0d0476c487790ee35cc3cb898521ae3334974883514422784530912b056e1e724c2c3410fb21b344c28add159a280c56b4985897a26fc7394925924e254c2b58bb3170521de51489e9153a2abc80b82b70f3a29fc41a8a631dba291c54f8a03155120d66c88da91ac11e76177930b119e23444668c471722225c4748beb133234b46e946258c4a1c847ff462590421c8467a8eb484f305e4550922515f61ed43908819160635cc3cb8b0115fa1cb437e8625159e09e485e86cd150d189657b8ae323e6117441a42798f822b3c5e987d914d650541a088cd150e23a4843417982f2003456482790bd241da13cc00d1592486c13c452b903e1f9c7348b4684f3003458a8ac9168229644e981790baa2b7c83b83790bfa17fc72182b70a561f9c5a387610c7a1c5495a827922de25c404e83a70c4a22f418781e70e474c5469d462596ee323469583330ad208ac33f452b801a2c145978ac915be05e483b92410baa31943f38876880320b47c143f39b1e29f211ecb3b0e2a2d220d8c14702ed00360bc800d0bd232740bc800d0bd2179c2f585d507e62aec55c8acb1af6100441d8ce91aae06c4391911915824d2c37d82b3183a294ca0884e909ce08f455b4401856e2b2c55c830b156a20b43f687f105660e8c0ad817308022adc682892b172214ac62b8ac68a571bec55c8ead0e1e2b049a58a5288031bec4168acb145a269c4f685a90a5618e456385110e6a41cc38a8ac10efa25b44b489491b6a3004329849b1b1227447fd43f382f200342f485e70baa4ecc200423d8bce16a431c83f307f61f843ed86cd0f5218942e48481002e08f2200c82d0fda1fc41598377061632441d181730f3a4894492852f0c7216b49f787e515ea3f742004925905a16a437d87e520e62b8438a8b3b19fe2a6436685138a261f5a3d1c34d0fc11e7641687ed0d8f1c3c839452b8b5214aa289c3210fc110066808a7c81371c5469d809b0de507063d189850f3900360bc800d15864f542fe85ff012a1ed40e08825079220443b0931283832b0c9ea8b0f0bfe17f404a8ac315b20de457f8b290baa070440c8b3f08021f9c7c18b3c8803293456189c7141a2b641d48a7518ca206404a87b506f20c2c59987e7167a1d8440883a7051201741678c8706963b74576851d085a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fa61778427127607d43b88c650fd21ce439b88511ba2423424d877510c62eec30f4851928a253c64688af0ad219e412447e998ca0bbc213896d09763ea438487e8884f07d44a4891d1152230471c8879049e03148e44029884a0a7c3b880250052214449d82c50bb21cd46328a03113626bc43b42c58ee2275c52e8af51406109c2eb85db120e241463c8c0917aa21e465282c5199d21464a48909125236d465591fb17d6109c57a8e25194e4e7c650442788ba28fa014c425053e1dc43ce8025005a0d54241842711d224ec4b6870b110200a42ec873518ca226c43b88bf0e86266a014c2410ee2275c52e8a7d018a06bc42885d70bb600a439c8b5b10da21640248119110a06f663c8c0910f100a62eb81af0ee23ea415c8709037a173c1c18028837b176c2eb81af018a3464431886d10b60b9c02487850232184c0de888485731df43bf861305ce0ae2428ca7d0ed303d43a1c2f9215a15aa385c96d0ee23a1c82f870b0bb21f8c63289cb10ed1c2e4b68e8720be3ea44b0877113ae2d2437e88b2884f120c1208949125232ac21388810a4217647128735125236d45f582410cf61c2c521896f20bd1c2e6da80f32819148652e80f314f9109e6da8e870cf6114c21385d90a421f8c5284521925215ac6da867b08c219f45f5894919562eca213c94919561b34241824114ba2d2407986fd14fa194c02585af0ed10a7e21280250f3a2cfc8f38521152a07d414f8d05234e2f4214fcb2d23ce319452a89cf169a2cfc21388e91276261c3f18e330ffa1d0c14f870b09ae13744e6474383ea374474c8945129a253c1c08c8d183622bc46385691eae36fc33c886323924272213c1f514aa273c4a488cd1b6a195c6c48427058d14863ce8025084a2cb48f38c65167e29544e78b4d04822144474893b130e1f8c5a2852124222bc42b4842d1f22249c4958c79181232fc3298bd11a46122c14e91608a431e7401291e7167e2d343a28a15139e2cb42418e330ffa1d0c4408a79035e3c1c81283810a41220636681912841214652a89cf0e63233449486ed8ad212f623183de884b1e740128af715fe2bec2128b06897743246e8442596061cd42ec8acf147226cc6e58987119a36d46538d8907bf1184163c3b323b900963ce802d10321fb437d84a9004a2cd45998afd161a2b5c5938aa9166e1cb40be8aeb058e2a3c6a3896d1b6a4492163c8191dba073c5394025805a20643f684a90df61e741aa8025146e2aac5518aa1154e2a7455782c7217a29fa163caab146e294c54f8aaf134627a45148aad1dba298c0d780bd11d224ec4b68d711f521df417682e70a2a07a42e78fb5076241720f4c1af1102417406181e90a9902f607a8949110e24a46da8653136a36444e0867d084e02f49024025805a20643f684a90df61e74523802515b22b4456e8adb058e2a0c6f9894517aa1892163cad915ba2b6c3968a53159a20643da86cd1dba299c07a80c50dda341c2ea842116ea204c9d38b9f074a271419a850111a212c44458041022900964058a47103200944db8a3d13fa2c3c5898b11151a4efc572931123123b7453681af01e623a449d896d0efe1df417682e70a2a0ae42e787f120ba0ddc16342b9835e03140de861d110a0be408c818722b903ce48e8887118231ca012ca4710321ed41aa8b9311d224ec4b0896d097a009459e80f315220bbc62e8dd881e703cc2e685cf05722bb428e93371a3a1e1c3998731128a0bb45bb8d2b0ccd0ae640c8edd14ea073e4ca86ed074a17547af40f3903203cc5769337116236ea079c7b51dba29d42128d9c804b20644df80f3004a214428a851b01261dc430c86130b9e1fc41bb8ddf0e5a46243bf8e37133e0bb4230805910d2245445a84bb0db6073c33e895318f20b9c1398001094d009642880930ee21ed444082b907020e0c012905d1f5a44a2012c02507be267a428ce6d0efa1cb454942b99dfe376417682e705de267c6438a9281e71dc440c82b90b9a173c3f8837701e626bc57788510e5a0b9c3bf49bf903230b44df48b18baa2fca428c5cf0b9a1dc451a8aef0e5a1dfc3be82ed0a2a184c45840f384821ed42418edd1bb20bb417380f28ee300dc019803510a103ce77f8771018a06bc7838c9510c6216c80880490c3e43a408c84d1110603cc6cb477193361dc465842b98f6a39e444082b91dba26bc4fa8a3517b22bba15cc88118ae246448f8bd5174e0ae49ac8cab093632c40d78b7b0c4132c65108a77190f1cb4268877c98af313c6868a2114ee27845ecc72d0efe1df417682e709a112f640c8b3f0fe20ddc25e8bd91d322a5225ec819097a2bc4616c5d514a62fce3958b7497b31ed476e8a79086a10964ca85d508492e7607a82f89727252448e88c1121224a481d88191ba2194c84986551726152486f4b939a1a400401191fb144a3b745104a4790321ed457b8aff136627e457d8acf16062c043968a471e5e23a449d896d0efe1df417682e723e63b745358ec916f61fc41bb8f07076241740b38ea51a7d2dee0d788810c3a41742ea838317b2204a523cdb5119a221c57b8acf15f628e44d98b011e1a1cb46ee8b8315c63cbc23184611dba29ac6958b89035e02ec4da48b38efe1df417682e70a2a13442ed8c65116338dc434805908c222d448a84bb0db609cc0e780010cfa32d425344d18a2a) (q (ReplayFast.packedGroup 6 0x248c5ea8c8d111a231c175909311560be408c80ef009221645c0867d039636fa0fdc183035e0314120864f03f624ac4978b91111a0bac1c241fb989e09043278183018a06bc6868d230b9a3ab40fd8959111604640468049084a216c8798fa10c260a648f341fb835e0314120864f05d6109421881191202221444e8c831b5e34046df838103f5060e73b8a7c800f009401688cd125236d40038ad5146226ac0148ae10bb23894682856908a6060c541821f01f6089407c8333077e19fa0c1cacd0d8203ac07a8a671d5a0c52003c0250306088c0038ab30ee636d498d8929154e17646828a9f0d8215a42298e2501d60c541c443859a1a348c08c85cd08490c561a5804b0b5e3b2c85984b51466110c042853085830b04210854f01720e12160c04b216612dc27e8cfb0a61001e0038185901600b2003cdb5004e060c1118025005a0d541608ccf1252424c48e8c4f207636d4466864f1a5636bc18a85cd000e153c05f83e3030a08947948a5c87c72a645128426862b24a4849891d189e36d42a5900105d60c5402b851b20ea06144b98a99127e2732160cdb5199e00940138183044600b41f183551252424c48e8c4f207636d448488cd0c9e34ac6d782c10b9a001c2a780b9070a47ec57a84278bb20ecc3c4438586964f7c02581910b5e1ea42e291d9026d001e6da8daf05d61524218800711f603e48858872858336d46d7892921262474627864f0a9640041758385011e0b021f1c887173a0f8a212c049093210c21f1c91d189e24a44668a7d1442176437643df88ba3c9a1c2cb8111f6001c7f5851b1bf625ca18bc42109150c563278daf000d0bae230867a858336d449488cd1a5619ec33e8beb08c22e220c1c027044624a4466891d004a313c0c142bb8d7616ea111c02d005200920c2cdb5043e23341128d2b0d060ccc1d7867e83073ab452a8b4d23ce1bb207bc5ff079e204a013c025005a2bfc01380f7130e06145678afb1cee060a07bc025004e03dc0168aff030b1cd40c1c029160d05860e9823e81ef00940168029159e2c1c6da88cd15fe28e44d98d8907be19ea014c8191ecd009e7568b02804b1e740128027145227a44d18aab15462a845538a9d15522abc5598ff90bb238dc014893b222621da014c46108c6268c5148028804f1e74012802716762ccc56b91f11f6603dc4c38dca81ef2c3452489c30e622cca063d0f910aa0fb2013c4250f3a00940168355004e2b645688ae115aa26ac4f88a3115ba3f3c2ec8317150607d407b893b12da261c89187fd05761c240c180c70b9e40ec30e892302c20c520c1c1f50bb238dc230846310c621a468c88e1070a060c5ad935f04460b044a9895b10ea320c8018b80830706140c18e25125624bc5c8886b16d10aee6e8877d0efe25144a682bb05d6323460d8e252076061482e40f78bb238dc2308463129224744948db50936423443c903b1c4a4d7c10f886516b603dc4234317804e2b4456c879d15ba109456a802515c23f3c2ec8e3708c2118c9698a31135600b41aa8241062e24ec4b6898722461f8c3fe8adb1102299c062842707c61dfc384886911c20e146c743e385760f8c17844278b9e06ac30e43e383ee126c14b8cdc862b231c18a4317946226ac014c9291b6a4e847124027884a1e740128029136e28f44fe8b0f16162c5c5898735004e14748da86fb0e0e1c2416289491a2a0a7a162c93b12da1e1417382b90bbe17745ad935121f10ae64c3896d12760f8c30f429f885a14744a4891d118224245e88a3f091e07bc22b854b0b9e3e843fa8d1910b60ddc5c090b50089009e3ce802916262c3c0128b170e6a10940138dc91511093e2619371053d009e5858b1715ca093c4c382c50bba1754120896d127623a45898b0f0e6a27f451e8317035a173c1c18621076a29b401382b8876b1b34a0f431796162c5c2ee85df16262c3c39a8fa913fa28f44db90f90f0a1dfc30b870920ba0ed41f642c596262c3c73a8b16853f46e44be424f962628f44db89491152230424d829f151207d4177908d049e0c5c431885b1b7e011a14fcae504821b3414f834b0322482214fcb0b147a26dc0798a6c805310943ce8025053e00a44e38a0d16522d0c2ec8c65058a2a4417784270aa224ec4b684bb2246359c39e873b0e71154621681f5177d109e54882ef03ea2d0c2ec8c65149a28344e3842711d224ec89184bb0e7a1cec39c8655128a25344a78c8d1836222c45788c7049e1da402380c5137a214c2a84769949a28344e3885910b621b443181a707024b7a39cc7090eea199c385c1a70c3d12ee4c3896d05de17644e887fd0f0a351c1da870920b9109e17781f5129222a4460908d1c72093c06280471c7a216a162cb29168617646328a0d138e0904162851d084e24ec4b689872246187c0d383e30e7a1cec33382ed0e12359a1f1c7fd07c61e12213c42d1292247448489291a46153c2479071017e011442c8b8103de2f42162cb291686176457687e3167a22043b48a74805300b4405829f084a0094016877100521c2c16285d90e6a319425d893b113621da162c2c50906109a385cc4f182632aa25dc949115232ac25d84bda132289225dc8cd0bb21cd425e8e36884f1dc41aa89d714ba2a64177842711d225b438586d90fd2175c2ed84bb0e7237f225dc2ef09761e1437d86172155) (ReplayFast.packedGroup 6 0x1fc48983b322a63ef43e98c5c84c71b0c29e87b90f660c1c1828f0b0fae3ccc1a580e504c617ec0e281050b0610343368c410fd645f2131c53d0afa160420a80990b95009e00387b90a7a009c17f8f1f0a5606e2013c007004e2bfc5678b03160e1cd434182630a911bb615782188d130ac410c461985a209aa2a8c7b9224113be2748450804f009c00385510f7214f430c87b309de165c28d46198f5e1a240a88619188a0dcc8a0879a8d13192c32487b9143623d4344896689df1a0c3dc853d0f6612649ff90ff09de0c1c18288f50d1325e447c8b8b1b911a0e3dc859b0a7a146c759852b0c963ccc07f81510c321604622914111dd1546003855104c519f62cb861d8d9a1f5a131c263067712a43f64263800e009c3dc853d06761ebc324864b04c6165c79981510c3223bc3cd836f050a17ec1ec46199f5e130c8dc4263800e009c19d864b0c921ee429e804f089a098c3e98f3302a231142998d530c3a160c2be88ef03360a1451d42638c9619243d7853d0c32054462285330c3a23bc3cd836f05960a842fd91db04c518767d787eb26ad18663dc8f33007a01fc3e7915286771ee429e87b3060a146c3e787d30b2e013c11d82cb042e019c38e928906763784263933104d516ee216851d236a1c1c38482c5123a24242478045238e152a2a8c34b0b361ee429e87dd0d9a146c759852b0c963ccc07f81510b06311423d451b8a7a0c141838f3309df132403290d516c9009e01384318e2a3f6a214cf0911bd0c56412898e800f001c770802c83233644493892f190622346cc4027804e18f438b84c3062a49445ac40278e2e4dc2003c02d000e0ed40c88b17004e0644003802d0e42009427784310c9210a2277c0250e42192c28d442992fa15140dc4191800e1c84016800703220ed61c98d8483230644277802d000e0e4c8418cb7076a1bec5a18ae1169a2a641f1ce8721790ed62148191000e00b41c99083093213bc90f801505fe32dc37d8cc7261e079c0ea8ebf074a35b42a8419189de10a4016800705fe0e4c1da8da703220f8a2a8c5d908f906462778429076a1934016800707260bfc1a091f90652079c10492bb196e4c9c0b686fb0baa3c840c8810d1e12506475f9291074a1ff49038987128a24a432a913a876b00b4003839309de0bfc1da854502a223bc3d992bb219e0a8c3f787c7064d0ed60168007072613bc21482ff076a0f8e1f18149261e084c1588cb689332ca49688b2c88fb4a443fe43e385fe4aec1b9806b00ce237c8f543b5805a0e4c17f834123f20ca410483e3257632dc27484e3029e05b427383b50b86126478e43b5805a053c2a1871f0b7a0ed423e44ef800e1c8427745499b922a1a277c00709de20646b944ef805a001c27787ad0c92192c0dc44bb91be084c15788ee83730bfc1c9854903723b9c03f84ba8a9332dc38d8ef089df10a4016800709de146e143801505fe0e4c75f908306e605245b2930f25064dba277c02d0862001a24ccf370c1910c617f83931ae612646ba832706861f1c0b687b30a5610c462944bb80fa0f6224cc2ff0932084c15892831dcd12661c982ff06820824194938f196e05b438d8ef118a6150c218c71f1af20f62214c02d044e001a213c17d159910966a38a8487cb44f445243e3872201b40a492ba877f46e44b34389a49e25446a34385a49e298218ac63d0e2e130c6f3424f8d860d0471a4227805200941c98cb718821c9439381491972314c867828107b20674042841a804b1c5465b401d8ce600bc3374007805a00940148007162e0094016801d004f1f8c588401d8e2a3bec032824f1f5d001e012802d004e001c555802915b200b45a1801d0e563ab4948863d0e2a1bc42618fda803b2ca45a18ead167e17646328a4d141a271c73b83b3130e26244c5898d123a230446689291c3a24fc42a8d2b06660cd42b4912322e603e4432801d044e0b9c423821f080e152a00eca4d138e21942b48a0d0cce417422f84ef0c36211c10f83e50039087e1f483ed06ee18643c187f4800f00b4012800703d31cac7568029043e2d34948863d0e2a07a210fc0290e56193c39687351d0e08f431e81e983d21bc4379927504fe0a1c5ca4007804a00b40038ad500522b843f185d915b607a47c08acc83d31c5431e86c1030b4cbc3364007800e0612077d0d30515001e0168025005200940778007130e25b40f4821f0a3a44d43c282ef153107a60778007130e009c012802d043e261c73b8a9905de28744eb8af512da24ec4748d470f0a0c5453e8689035e184c16091cf03d10c564b682ef0f0a14446a386fb0d8216bc9978d390cda19d425b82af0546491431f88ef007103be012802d005203ba160c3af05ce0fb2077c0ef000e261c73b8ab2843f3ab45a691e71c661ff2077c025004e001c4b680ef005a00a410f42238a3a060a10fc21f16da246210fd03b226a11742418ccf12b2256c486889711a610a46828d2b0bae3ab40fdca5d143a275c5a690f9247103be0138025000e261c4b6802d01de00a40fd891912462f545bb8c8d118e0bac73b8af51a563ec452e89d7212600b41aa8ead11022d345a48b8317d62ecc1168b8910ce21ac0a0c891028107ee0168025004e001c4b6898701de00a473b86c315ea4f7c2d787a71d5a0b020c1d0f90f0903be1208029030603140d781fb1232))) (q (ReplayFast.packedGroup 6 0x233493683430fba04e424fd3cb158d04e61c4898d10aa261c466853d02720df639a87e5031504e656c92f915222b0c1778f7b07da03ac0d08583093e04e20c5cab51b922a02078c0070b36039401387b901e249945a68fed06861f74369863d031503c607280270242175400380f10da60df4304c34320ad0df61c48987119a3bdc4a4837d26ca10b47ef929c81e3009c07281210baa0e244c388cd1dee262470e8db500a23cc4003859b07a617ec3dc853d01e20d0c75d922d0c121bbc7dc8697252249c428e877d0f0a1bec17087f526c60e841cf84eb03864a7c09d8a17027103c601380e5024217541c48987119a3bdc4c5893f1b6a014400385f71f724bec341859b0f7203c438a93e90fa21fb2341cfdf1ca90df657f8899236103c628e853d0c3e068409d8139256203fc94a80e71d6601a40ba83091df63442072c0270242175400387b90a7a03c42cb8c5f06fa49648318389130e263446088cd1b6a215435f868301ca329c229858301d61cde19a8f7b25711afe55f8afb15aa29c455383791a011a0e44c8acf14d62a8481a8ab887134b743f292b90ff90df636683578696415a14fc6c306820d5a078c02701e241ca0fdd307156d03c601393fd004e0e240fd81210482175414f8acb21b22d0c5838ae113ae287452e8b4d14fa2bd459d81af085a147430f893b12862524466890910aa194c19a8a3f07d60fb438380f108b60df487c467995964364a018b0681cb039456c43898d864fa20fdc02702423cc42ea80070f72166c1a59057223e3c2c839810d048214f40fd8f1f07122c1c5988b4d15ea2cec33c893b129224249a98a3f08a6160c2f180ff12cd19e628e861f034219e45b287eb01b21afa33cc02f25fd0e26984829f8b764b6497a92db0fca1cd455b8ac1085a14746e582b9236a262c48487070e1224fc1de848e83f70e2456590d916862c1c5708b3113ae287452e8b4d15ea2acc59d81fb0e6e0a7c4668909066619e451f429f86f223a449d8fb707d23e4488990f883f70de457a842d1d1207dc5a68b310a3a297450e89d7236a1bec383829f11d224ec4b68d251f6e444c0fd91a508b631f21c4d0c1071216ee3f28ab487134bd496c92db0fca0e221ded1a50c3d0e2639a89a713da28b455b85bb1581089e55b91031501078e02d915281cb4be453a8aab1fc22b0a013c027000e1ee429e80e52702078c2cb8227000e165c2cd83890baa098c4c5893f0779109637e8a8d08490ef69489213077a1f8c59593c31f16187a1c4c389000d089e1138b06877b2b3ca038adc83c7009c07280070f7214f40f186830baa17ec082858308a61ce490f83bd04134a441318987131236d470e867b15b2082459e473984821ce45a18b0715c22cec59889d714ba2d3453e8b49044e3a1c5468c5f0cf62acc4a989591812320c4458c728e7309049488263130e247444388c11b6a1ce4603877115fe329c5814771a5221dc43ba84830f36329c56e8b2d14aa273c5578c7314f11e6e4e38a4d16522b6453a8c7315551dd633d941a8ee319ec59947398d9a19eca0e46838a7a489c2c046599e5e2c0a209c4b30826238a23ecb2b168a2bbc53b91d11525078e0138ec5004e03940f1921f03d20ef65a18ae1169a2a645a48e87077907a60f4926284132cfc54886fd1a8d07a694887e3167a372454941e3804e039400387b90a7a0d2c82b86cd044e078c17f83931daa20cc8fc8f3301b208246e28cb70baa07a20f1c02701ca001c1a590570d9a089c94885770f7214f423e81e30032106432c857d01d617543b882628c9b1fd42758fae83c71ebc11386970a7a19340f1888f0baa17dc2fd82630022354c4c38583119a03ac34185c91dae05240e1813b04c238fc13d46838baa098c4c388cd0b7e38fc1ba457795ba501c56b447d800e0d2c82b86cd0f7214f43d983051e66223c2ea86b103d31bec0f4422796862cec5988b4d15ea2a345a441e9a522098c4c48e1d0fc64d0a072c02701ca07a476240e581ca190431f87af044e009c003859b13aa054429e8ba9237217dc2bb84cd016e01a407441e981ca190431f8227004e001c3dc853d1e6607a42ea847d0d060d344f591d501d61dd45598b4315322bd453e822500861c5e06291508d071ee431f853d0c823ccc0a881e90bee1ebc07f91d5016e3704360812923723a1426f8fbe88fb001c3dc802701ca18fc29e86411e6607a42fb85d50f5e089c3618f0b069646e4771815123721fd47428377072e19d407481e7016e03ac23e8ab315c22cc453e830f19260be223ec263130e23044668e23279d098e23e87e30d6507a629e8d370b0103960138ec5000e14f43dc87b3060e089c013826303d2166c07283890bf6071438b86830e711c5e1838305128223d44b3897914b623e21c4c597203d07a613180070a7a1ee43d98307060a009c38b85d50a7a1ee43d98307060a3ccc113864f0e721bec62081490b9210542c180eb0eea2d0c5708b4d153208f40f483888f1325449274775a5221dd4931478394b62d123bacdcb0ee30ecc3b4ce53130d1ce62a486b18d621fd4398c4c11f5d1c5e3dc853d1e6615f4295c4150b85098e003853d0f721ecc18382270d86098c2cd859701ca14ac80f85fb038a1524341cc41072e45f22a4c66d0fea10f47d7452b809e1b0c18383051a2e25dc01e896712f2) (q (ReplayFast.packedGroup 6 0xddc7d78397097e070c073850f09ce1fb43e7813310ce26ce5838af515662a6453e8933167526be0318ba903fa02044bf8025133e1edc3d0869b1d9e1cac1bb8393135719642bb8867169a268e5598b491532462459d499f97521d6c1dd8b8f0101266e350869b05b61db221ac7b70d6e08d435041fd804a07f421a898d80c6190c32386450f5a2ea42e1927b12de00fc26f8de892431f3c09983fe91b31cbc58048479fde2cc2348d26315c110d60fe802500c61edc5d4898b086a1ad446c87b10a864c7c344876d04ee2fe41b683951d7e0862344c69d046e076c3488e5e886b018c3db898b175207f40128533086a1ec42a18479089a4c7c470876d108e09dc5fc85c10c9a3afc34448e18f6e3ff415f81db0d2110d60288ba900c61edc3d98bcd0b8a236417f87cf029247643e880e7026e0ffe21a83ff0ece2c0c3978b068ecf14848188b308a4343fc39793fe886b196440583ff0fc643fa0fec0630d6e23840fe87ad0c8a191c321827b9752170c93d803f0072137c25841fd80c6238424186b7048200943db8ba9131623643d88543263e25fc11984530d3a1cac3b68083108e09dc5fc82d1265205241b681fd03ce1d9c0368377099e10d44c6899b0a4209ec49089511546303c536498d959e2b4456a8ae1153a299c2ec8d8e84f7263413d899b95ee2bec4a88b0684f709ec2904435a3ce10d4557452196622c2c5538a710766251a13dc27b162e2a8c53683b31f7909ee2e7895113ae287452e827b1566176c2eb86150a4243e447483ee92a317644a8498d961a2cec8f88e0714e523663d985c30b8a2364365498b93161ec48f1871b09861fd470985c693171ecc8718bc10e3a1fd2470c02500c623845d4896f8c8e191404b8967003625dc4bd88f7203624d2470c8e100c525465f48e7691c31adc3db8ba90242150c2e185c511b310540a781398d421d4c34d41218d6e1edc23c897f0241009603187b70c761aa4012853d06321ecc18386bf23061a8434d81391b6208d428384c90ed91f7e2a18019077649ea21cc63b08f225445e5402580c61aa431d87b7004a021404387a110ee1f7c2378fe70a0223646f48ba9088610e47d78ece91b308cc92948778a0e140c34d47df9752170c2a188d927b51e8634e850b0d41152643b8f5b0cd905e631d91ab24a22ea42e285c30292131c93087de804b018c354863b004a05e4354863b030b106c0a48c41030905e638a8efb0f4219b2012c0630d5218ec3db81790a92009447045498c762ea420d8149188219bc336854923ee254646c86a08837171c20d84e127f5238638a8d3b27ea19b20bcc0630d5218ec3db91ab1752048499387270a91048623c803d0d41018e0bc80630bd2048245fc343179d22ce2e5815106ce22043d947678d9a0d2c3b348b1906e1b249fc417980c600342f281218b2a0482006c063001a018c78081789157063c31b417980c63d1c0318179105a30fa44ec39310e5214626084ea83d3020c043871f04024c920bcc17900c62274428806302f220b43f887ed06763b741bb86fb03d22cec5598e99153122762d4882d0fe20e5c7d785292161226631f864100fd224643c807e910318fc320808088cf35fc21cc4670872020243cc307196521de3388f8f13c621da11fd153047e08047678ce504d905e6031817900190ffe1ff8b3490ef0c141b6417982f23d1c031487385fe316c1b6814902a2237c987484784ee4bcc2e247e98f52171234bc32115650fce58b884715650d7e00c8f8e84f72c1c58b83f3156509de5d4828104ee4c9c03f417980c609ec006c00d02f109ee0318f010fd21754439920b10a2018c2f3847f0bd620b43f887ed06ee0e5c1c98faf09c646e478880e710ee16b443a87a70f523d642e4835f06ca1a5c4ea801103d20d2c13d87e104c204da43bccc910ee261c1314877a48e25246da922121d210d468e8ae51b1e29a243ac5ad223e1b4c3eb487390b2018a433c7e316023b6c5564859905a0cea428c83300c5211e4a38a7c906720b47b347e98b2a018a3efc79b0cda138c036479d80d6138c5ca479b8ce20ac43364771810602144cc463586963c2a2cac82d0fe21fb44c783971f5e139c5e186350c5e4c842d681be893f20643ef4063800e1ee424f85f90ee2208403185950fad1dd61e388128ee3001c24f85f9024217e43dc881916ea0cec40980f7138a2e7c28381388e7f492c932449f893e41cc6ab80268e73270c5048a4910dd1afe01f803b0b0d17de4bd88f5126a23dc4bb891318c624b224fcee1004d10761a388391d61009e0138721000e127c09085f7004e1ee441586bf0a7a1fc43f68c9118ee05bc2e484cd002e006420e83091d651bbe36483568d7f3d2401343198c820c62341d38306e5127e3cb802689332bb439f8dc915090df679981051d8104e629e92790b9503c6182902c81cb031408c4027804e0394078849902722b2c86c8b4315c22d3454c8c4d14f904e607280f1004e04842ea8389130e26344668855093e0df409c4681896a12cc272853082732ca456c92f91522421c53a40f181ca009c00387b90a7a166c0788139159649945a18ae1169a2a6498e8fed0686419c98582ef044a0ddc78f87dd1676232c4678c79188e2e449a986810492493422981e7256e471209cc0f1000e166c0728027024217543dc8389130e) (ReplayFast.packedGroup 6 0x270c0174797983e281a3b3c75d0df10b9601f803d00fe263434f86430ed9039e03187b7004a039c40c80f681cf009403187b701ce1abc4108eab0f2209ee3a78e5e81cf039c18a802481cf009403187b704f617e42fe82e50d6a136c3b380e689b7006400884790eca136a073c02504f6018c17286b50d6e1aa42fe80e70d12004c85f805b039a01ec6a085ab1b6e006c01f851d07e225043b4c6fd1a3a431c73642e5804a09ec2fe80630f6e0ed41728767801e1a261e686599032085223ec34313f50ed63238305002248dc3b2868885cb009413d85fd00c61edc1da863b131a0b9409c889d00262f24206869d046a3e3a1dac02504f617f407380630f6e0ed440c847d0b2b0f3410a447d802642fc0e68e5f1a8216ac00d898d0e564cdc04b43b5804a09ec2fe85f90baa018c3db847322da004c0e68e5f131a00fc01c8805082616bc1da88d7125911ce3b2807f08d63c3a13dc02500c614842ca827b08fa11cc008447d80c61ad4354802508fa1a145ba447d81ce165403180250a421edc23e8013217e01dc0e68d410b56006c3958759266e25022cac063004a1484239800e8a430f34687427b84f6004423ec063004a11ce3b18b74889f052476b81c3026509ee073802500c61edc22787ad0c8a190c31d8097003625dc01f803d12f601fc0408d410d3e1cac99b827b1269113e4c6819f038e343c009419f8ec611cc34d40e7804a17a42ca402580c600940cf86450c8e190c073814f033a2672073c7971dc2039a074c3470111039e03180e70d6a067c31d80e912de054432186470f5e00944d78f210d06018c35a819f0c7625bc34386b70c861eb401285d50f6e0e4c7d7844f23720e945e18ec50f9e160c07580ff0cb23b149098767108e3f24290847c8ecf1da43fe444f80c61ad40cf863b12de05443d790d30d0e1adc32187ad004a17543db91b928221fb43e7858301fe113c5838659a1fe2cc2227d2130cb23f24227876708f9196632c85770fc611f2074c0250bce018c0cf87af01d205440078683105a3ebc191cbc3237103a632386451c52025a073c063033e18ec32186470c8a1ebc3d680250f6e224443986950a1200fc72f860d02a211c42bd85750d0602dc3ee837701720c8c0ba80e9069626ac7fb884701ce41a44b68867169a2b845a48af51c4e2a62439c063033e190c32386450f5e00944398087010205444d7c3d901dd2246031819f0c86191c32280250bca179c4d7847910e7224402e88730d3d22464488e5f0d3e01fc1698878912318ac16b8890935f018c3db85a9133f20b43eb499d810601f418380ee833f3b840cf48e18472436a0cfc797033d1ac6284850d0d35067e01280630f6e26740cf86b100320c146b18eb30b7a26bc041819d0e921db4344910911c11ac603187b7033e009435885430a7a4c7c42c8f1c8d63018c3db819f133a1ac4041814f00fa31543b689b7133e45324dbc99d0d62018c3db819f00fa266c4cfc415204d1ac603187b70f66067c012899f0d62216419d860d0f9e146a358c063004a1edc0cf87b3133e4c7c93b89bf0c1a460c93389a30d620dc44db8fae8d63018c3db819f0b7e1ac420f89c389d241224dfc82d0fe23ebc83d89b7898217224cfc7b7131a267c09c882d082a1fc483d85c8935f1edc008828106ea071c16e86b508f2136a4d1c2d305ae3ff24cfc60d230604e2077c0ef06e90b3616882cd0d39267601280630f6e021c86d85090a1a1a6c35b899d010e02143d892510b7a426a012c5950049236658b8ba514f91b2e3658aae825f04bc02646cb96062cdc53c8a9512662bc2227c8d91605039e7e58b3a804b1e5c77080251f2a039a1f9cae11efa2a62172c5430a8a26320e3c13900ba2e7c34e40e7889e00941d280630f6e067c0e38019060a3acc17288730d961adc35486b500a211e415f8ffd029e06640c781db06e63b141bb839707263ebc07385c717861f3c099886707e51b2e0128063038e0b9443987b70d3a01741e2814f0d9521ce16e876c8d97018c01281c7060a0b941d2821b0466076c1b9837710e62d3457086cb15310b96182878d050e1fd41b9814916c9071e3db819f038e150c38f931f00fa355c1ec41c78f6e1ecc1b385c4833f151417240258f2e0092083c107038e067a4c6c03d007e1a82490c5c30b8a053c09c8415007d0096770802491bb11cc5af489d85fe2ec2227cba900c61eb432286470c8618ec4c6896f0d6e09ea0fec3051ac5009603180250a7a2ea42e287b703fa0ffe32286470d7d07f63db87b3060a460c93c402580c607f401286450c8e2ea4040402583fa018c3db8087010a0ffc35a80790a021d6c39587a1043611bc0128ba90d1e0204767897f06ee37a422784e9196e21cc5a689a315c121ce3f18adb168a1acc54986cb85de27721ffc1fd07fe1a3e04380850a864b042e143ff80c607f44cf8ba9004a1b2c040844d0d1e43f4281864d0b8e0ffc1c9908310e50ffe0428cc703863b5c44e86b70d26014446e87f10f9e1f4409d83fe913b1edc3d082331d9e0ddc4338b0715ea2acc54c8db316751a3e5d481fd01020094031897f113a07f40428ba900c6267c3658081021626bc4bf8051004a26dc34785070b8e052476b81c311ba24843f848dd872a0d9446e49b783fa02145d48063133e020408589af12fe01440128ffd1d9e)))) (q (q (ReplayFast.packedGroup 6 0x4b043a7452d8a5a078c08d85370b8617145d4874f8f761cc468986470d0a4dd440b84e323c91cc618287988a5b078c29085370c8a237400983bd829e17120f1c7bb0a6e17f42ff84db03c618ec3d98307077a2a0c3cc43bd8f76078c31d85370f660c1c01e85e90bfe17f426d8f3100fe10fc84b85590b6e036c1c7cc410fea1cc432641e38bfa046c01e86d703c6496c0178a331c36197c54141e3807a390c01e87bb0bfe17f426d85e90a6e078c03f8151138e1b742ac41e3807a17a429b83cd258e046c36b82350eca090479885d50f76191432f8453082a17248a487b30c9a0dac37d82df05c20bd439484cf02572bcc5a38b2f16962ce456f8ab10a3a359c4b689731292242449f8705077a123208dc7bb0a6e04ac0f1811b2535078e31d843f0632078c3d9411b82561eec2fe85ff1f4e0ed48fb81390c8a046c8dc807f0a5a397a095c7bb0a6e0e3c290812b0e9e205c1e788f59cbe170c5d4849e833f1eec322819e82570e3c3dd88910256148429b8c210b862ea40a792c1093e133440e8bc2893f1eec24f48918a6e18ec18c879b0f664c9c0f1c307131904ae1c785210f7600f429b86d126f2171484b85c317524b1c40f85b7029e04b409592c103c6127e43b864718dd078e3dd83b51cbe350403d901703c6250447a801a871f1eec2fe85ff076a19c424f874f10360e3a338c5e90bfe17f43dd803d0c761e6c338892d027239c41088a83179208d48ce449f893e1a2640f898e893f17a401e9379212e16dc096803d0bd216dc29b92c70f7617f42ff83b50bd200f429b856101a204ac24f838f101a1864489449f9e621eec4028e5f00fe1914433869d0c9a08d437d8b4b15be2ce45978a9702430bbc07e896d1ace2bca07ec9490caa07d4558403d8f6a00f42d18c11139d00f63da803d0bf231d424f90ba807b273c4d787b50a6e00f4321875901fa1a242fe85ff024201dc8fb89a31eea290c37946898eb2190c3da8ec7154e0eec23c83f10d3620fc16c914c824300f407e89cf0a6e2e643ac86430f6a17f42ff84db00ee158495880a9273103f64e7853717321d6432187b501e2242c1838a79141e2a0c4cc403d939e26bc3da853701fa00f431d86a90f6600a4344843f125a2a9c2e291f7112202cc35080830242308a496c5fd0bfe2242344c5370ce20c6c0eb856101520c2201ec6890a6e4a6c07e8689153e00f484289cf135e1ed42fe85ff23ee04e48d691d325ca01a43e992990eca24b201ec6890a6e4a6c07e8689153e2a7429b89cf03fa42142fe85ff23ee46e401e4a9f8fa2002201ec7b50fae04e44028645007a1a7a54ec68901fa1f4c0044689a6f21a2407e87d318d12a268b6807b217e44ac1648d7a925b270c40788110bfe0f4416c8a9d038d1a264e787b50d1220843c886af0e9e03dc1c746898d1224b49bc41ad835a0faa496c0fd0fa61b42344c0fd0d124de2489cd35102223dc99a892c91eb4ccc47a46898bfe17f429b89cf03fa38444d787b50b4e1f4c3ea838f0eca20345e4800f02721ebc54480ef068240521c7cea91cbd09ee17f8661071e0a8c1b940fd939e1ed429b827b01fa18ec354843f0f66474c059898d03ba1e848fb86a081fb1a2429b827b210a273c4898aab204e169c02780fd135e07f493d9255153e47dc5544aab8f6a20643ed4aa98a6e273c0fe9085135e1ed48dc8a890eca0f3403f8d350f9e3c3a553c76327c52a46322847892271ed44108f6a84f709ec344c81918d109ee4e789af0f6a14dc0fe827b0c761aa42aa87b3113a1f642d383071f1e2a144108805009e467463785ff046a078a13dc9cf122617f42ff86891d5609ea344ca91122626bc4e7804f0bfa17fc54f80fd0bfe17f44e787b50d12003c3b283cd16e11a2629b89cf03fa26bc3448a898bfe17f42ea8a831a8244ac03d90bf1b6e2a242d54a9f8f6a1adc64b87d9104220140f182351a522a7634f86452445244e4e789130e9e2df2489ca91153a14dc4e781fd01fa26bc54f889d1416191404b8df9212e25dc00d893512fa244c4bc88f705de02e428e804301ea1bf43c38bff02292a7e40c89cf0a4226bc3da89c301ee3d7c407923717523504009807b1b6e405c39589412312006a54ec9cf0f6a1adc40c87d8820f053c0834a918b4e4de2547ca69232d2a268e8801a950f42443404a858a6e41fa541c5fd0bfe004a4e7c819139d29e629b85fd0ebe131c4f385cb0c924e72538c00f002600e2534c1c302e215721cec537073a30824efcdb713be35ea3a9c01700320c2478c461983c61d4c30c4845a2960f4402e884494cf03442af4a618b4e14dc8c74a5b8b46317a4e7c9cf149b0cec6344a47a10a1bd4521d08502361be24e7c9cf0bfa1b4251dc5a7223d28de1a09376884f2b742138ada940f34cc53c8b4502fa26ac54a49cf8f6a273c733876b101e17fc503800f13a928ce08d802e939f1ed44e78811079a31a24e7c9cf140f169c501c00926f1273e16b82dd139e27524f5d10f06e1275629b80d30fe200248878560939f21e4634461d8b4618724e3c53725ae425a213cad915aa109c56849c38bfa326a4dfc3c9042926de3608bec935f209418a8e6a84f71abc13d49ab88ba4f624b7c3031761235e3ae914e912311e409c48738f6e4142224cbcb1f1e0844035844889f720b427d486790ee105409c484780c6) (q (ReplayFast.packedGroup 6 0x3a944da440989e210224c7c5370ab2425c2d2902313d5053606987ed0fe20534159872892fb1eec1c78cf892ef1eec47c4935802224b66bd87e7128124869b18e8f1c9523e635c823508e6191c34e48dd99221fd245bccd12779178e03484411d0116de689838f8c8a191c03f414d8a6e1104271934d0b9101761c7921511f200f445b805d0b6e00ac1c785370bc623741dd85c30b8a130c0a1814d00da1c6436e897091bb017401e8b411672178c0428af316962cbc28e85b7071e14dc2e188dd25362c54963845d1562248439586df1a66333c4a989591906243484b87f5090e02e41bb93d692430e3c2db83bb007a14dc2e2814d12e2192c2e184c3028601b413e8de08bc7017445b85b70056178c1c748f98b6e1a1247ac14d0b9523761dd85c508f6064c5eb48b78b6e0e3c448d0e7104f1c7445b44d989b2121a2f1c53710be4a6c22393bb1a7516de9be803d0bf217a402e85fd08fe17541c78af31c862cbc5a08b151696242c3b0845d0a3a337c24384210a6e425c9bc85e3256216dc26180d101b601fc5b292ce8f2b05d4349458f9002201440485ff0a6e242c6dc80f115061e643d991e31c9e1c6c37a919b0b910e3e1c786850b1d1d9e6468e028b1f0e3c02e803d0a6e1b4440d85c50ce2170c56f81890b1e2bcc5a08b4b168e1cb4597851d14b2286429b8b15019a117478687010dfe31f44ac8db5121a24fc4b6848720a6440c21082e7234a4b1c84b861f1352408c2ed810d18851b7632082050cdd1a4e620806d0fea0abc337436586ca2d9c3fa4671903e1b422c7c7bd111e161c2c780988cd3069c87c438fa6fa0e3a326c5fd029205d42e486831506133224fc30500220a0491b836c871f0e3c24f803d0bf217a402e92a720ca16dc326842115e62c545a38b2f16963f345a0464d8a6e4b1c84b92b101b603449e28c410c7e19043fa8c9126e90e3e24f85e91e6217e402e803d0a6e470c404880106320e3c2108fa7087e46e44a0801b12ee25f449a8fcd11f10e3e29b90970ab216dc06d80d118820e3c326873100fe16fc077455b998e42a22abc2b32821127e02e803d0bd217e41ffcb4716962ce437e80cc82633a5c3f8411b8df603365798b15168e2cbc5a5817d1681017602e80cd023617e40988ec70c861eec29b8b630b8a4cac0ca922d038d04c6066805d0bf2046c29b855682371d6432185f90a42279c5c29162819b017408d8131019a1eec2fc863b0a6e1ecc2e185c5257e2664059885f23064bda066c7bb0c7614dc3d985f906320c1c35f843f019a2242098c11b00ba04c48ff87bb0c7614dc3d985f90b861714413932b032a02cc8b1922d093d04c606681308237046c02e85f90f7614dc2e185c5210a217c8bd819307fe30942c08475007e163c29b87b306022a1208dc05d023617e43dd853702621d8c5d483ff0f761714490814f076904c62fc85210a6e2e1447a411b80ba17e43dd85370b86171484280cd02361a3497b89ee823717e42ad40cd8a6e17e42e285c30a42237202ec537019a046c2f48c2116c60eec763819508f201741f8411b8262033408d86691d8e0eec3ac86430f7614dc5b1932b08f248b434d4669819a14dc5cc87590c86046c3dd85fd0bfe19c45a88479057e48b405490968263033408d85370262155e94d932b1d8d05ae1e58076826303343ac864302361eec01e85fd0bfe14b40b586dd0aae19a4098892c8cd31d643218669099211e41f8805d05a626843ca86f28cd3190c3b38f1b05aa26820b5c5fd0bfe033432187590a5a046c01e816b0f7619a409c416b88f210343499378819b033434289af0c7605ac066811b0f7600f429b90650b86263c43b8e84935f0334342803d019a046c29b85c3210a4b1c29b85c3210a17143dd8e010da2207c84b885f2826029c042806b099a00643228e2e93472d2c5a38b390e9f2a5c56f9189156105ae0b5922d0f7614dc31d87b3019a046c01e85c30b8a02cc995885f102e266403e86850e9d266600c81d7279a138c339498f8a6e1714963885f02864f12413c5370b86021c0418e8510bd05ae9be80cd0d0a05aa2adc7bb0ab51a1640e86d08ab74cac40b416b807a14dc06685c3210a4b1c2e2811b0f761b4484b881f13de4cac0539413010a205c03586851d221332066d37d019904c60288537002e19144338f0f25621724206855b02a64764963834f0b6e05ac09846dd904e26fa066c6dd0ce20332489c7bb0eca08d434e8a910d3d19c63dd85fd0bfe136c31d8671087e24b2066c913007a17a408d92a70b6e17f4066864508f21b743dd85ff09b61d9403f91490d3e034411a90971c361fd41bb8ac915e62d1c5978b4b16722a5c56f851d0dfa39b471589f2819b1b742ff85fd02361eec29b892d0272219c20680cc8dbb00f436e8e42922700f472146dd8f7617f42ff84db0bd2046c01e89130c8a18ec5198e1500fe1b7484b49138f7617f42ff84db0bd2046c01e8537254e1ecc349865f0dae1d3c3cc80a90166271a3a7c017087e4b1c18446938a6e488c20684150199046e3dd811b0c861d64485852d13ce3b1c1e780768a5b1eec2fe85ff00ed0dae06b827a82373d2c08d41e38c8a107c2e4869306d60b7a08dc11b0f7614dc0f1852d0c760c643dd85370f660c1c29085c30b8a31bc0a780130e9d14b60f18537253614b246ecba9029e) (ReplayFast.packedGroup 6 0x1d9406680390dae08d408d8153046a1ecc1c786450fea324426685c9028e0e8c17a82a482a71b5c11a87650baa331c878815305be0a9c14741538dae16c412f8261232e2ac45648b1515be2c146988a7a82371ebc3528479082a005c2e488b71c9103362fc80cd100a1d9408d41438db6102432940cd8bf203343dd880102371fc43f6839718820ffa066c3cd032600e42fc85fd019a050c08d801702a221e48dc84cd25ae138c9c0867502a6278a08dc3cd0286064c0b7811a83271ec42de8b6f0e3d05be2fc814311320ffa08dc16f0b921ecc2fc830500fe130408d8fda82df17e42fe847f007216fc0a487b3060a0d8c03f87f5083e31042774143819a0f342fe85f90286005c43c847905a61a7a0a1c5fd0bf217fc26d871f019a244c02883cd007216c42ea807f071e050c43391f70b92042c227854902571b2c5798b2f15be2ce454b91d114f5033606687bb10023d9c36740cd8bfe17f42fc80cd09b60c1436786d503d22eda066cf31007217e42ea871f019a00bc7ed84cf10a201fc18387b302561b540a9c24115e62d1c5a58b2f15be102c582414d96522ba46828b0a825718ec52c8af3168e2d2c5978adf16722c1428e8d1d0dfa10b44a68c79121a24fc4b5848f0c3e4a5c3c340cd879a20443f580cd02a23bb2066c3cd10221fac38f803900fe0334620812b0d9e01ac0ef82ad0c9a11442df81e2819b1bec1e685f9198e052432e85c906e2105416986a5019904ae37d83cd0baa310403686d70d9e504426784e904820e3c2db841f03c6114c170812a80734df401c41438f763c3a084c23500bb012c133403d897a28a201cc685029a017413e84410072042401e80150a6e1b8c0a9403d80ba09f40848039088210dc0a6805d007a14dc33893631d1e4e1c5b289d901be0c04196832903fe0d4a084c03900ba09f4220814d0a6e17e42fe85ff02860c0c06b800f0ec23cb408480b70b7e051c0368f4f05660ac46eb415381ae01749d893631d1e3cb40e281b116c9050e01c805d04fa110421b814d0a6e4d8c6b989d910023c7a01cc153007201740a6803d0a6e1714338868b1e5a029c835858b0285054e0a685fd007217fc007890b0bf2017401e93b11e5a050e5978ab115922c5453d8adf074e1e2a01cc14d0072050c29b8f04828700f402e827d088a00e415f8441086e10840a685370da217143388153029e050c03e8193005601b45b2864b0fea4aac1bb82ab055e1ffc3d981dd02de0d441328c2b220e4af48de416f805614dc2d28581150e012c97341538a6e00e433885c504fa017422084450842053401e815302920e2c0b7839d0fea1bec2c58ac916724abc278415380da209c0a942bf80ba110421b8445029a14dc3dd8ec70c861d645b19243038e429c15f4039807a17e402e814d04fa10dc24984450bfe17f429b93b10b1e00e4251835109621574252852d100a1d8430c87f1012a01ec615837713bd14b621b844508422b2459c897115be4ad41d386fb09e30d848f444a3807a17e413e8039029a163c9d8805d094641ac258c0b9135d00e602e814d086e124c2ff85fd0bf216941c58b650fda00bc4028a87256a00e2249c5ff0bfa1eec3218759057e14b4507849312f909f64e3814d00ba14dc5b183bb0b86171426184df09e24cf49a4906f00da279c4f5885f265601f4763864b0602080c13e802b090248340f284b104aa3c949b149eb807a053c44a49e78106242c0a944f1938e13c24e7c0351dbe27f24e3c5f9029a017401e9379212e16942c780b9276226be5978ac915be2c544c7c2c914f5257605487988b1f163c19d414d829a1a162f48684829b00f40a692028f371aac31d879a89e3017429b939b1509053602e84f1029a111499e883f988232da0a6c4f1029a20fc02e8441084200f45a38b3916961bf4597853705fe19c42e193870d7a2b7c7428a7b124232bc05c8b1519120d84442483f89e2053401e805d16aa29ec59782ff0a6e19c41c98cb720de425c2e18adf28220a9c58a80b919120db444183a51be919361e690788bc709dc8ba44f1829a017427884450bc513c60a684f08bc714dc2e28ba902923a02278c03d16722d1c5a586fd14b2274c02e85370b8a4d342e18ba90bc60524210843724f63a1495f83651f5e1cc42768caf0a060db458a883f074a2d04329872d128a39fc5bb846123b90a061e7814f21a5053601e8b47068a05344c7803d1c860f345978b4b168e01740a684450a6e401c84b84f10b4a02e4811826f14f6172425c8281060e26643418b4106ee1cb401e85f9162a17548328adf035e26d4442888712be23a449d8da50db50a0629b805d200e169422290972046172425c803d14f6390c1e684f105a60a0413780b90bf22c545978b4b168e3a042f18971221e193420a8be316821cb483287f515be1bec0d786db12ba26d24ccc63b1a25263e2fc805d0a6e401c2d2844526924cf484b80b90bfe17f48328c511882226465b8a88870b0e1453a44f190f2263a0a6c4f1029a00f4597803d212e02e402e8b5514f600f42fc8b150baa320456f81af136a364c441414d829a13c67d3805d088210dc01e8b47068a17fc2fe91b912e23ebc24f414d829a00f4901414d807a2cbc01e8e43079a2ac42fc8b1500ba14dc9bc814d212e4d342d2881f017217240ef8a7b15be50440d787f506ee))) (q (q (ReplayFast.packedGroup 6 0x242c5a3872d14b228644e982b7010e38dc7c0814318ca118c5798c83025a2a5c0508b5b249e07c44ac905d1f423e1a050c0a11a5500065a08b4b0e5a296450c89d306aa2ce437e80010bb6175c5ad81bd12d63ea43be877f05da43e4268903b1836258a000cb4116961cb41aa8e370002050a11ac2ff0726178a000cc0920760002115d02f044507b67b383cd010e205c3d387a90f562ea42f183970fd60e5413b86bd1b8a19cc03f81d32672080417e41e98eae206c8a241e3902e1ea42e1416f89be464a096c6c50309046e8a48adf0f761d940108d0f05b214840b781d105aa3804597812d15922d2c08d91ef0a8a078a08dc5d70bb60adc50c8a5910e221745ad80870aca1eec3b282d902362ce44e982d5074a020c1c7807f09b6120c4bb8a9705de07a4473896b07da44bc30b908b03b907a61778a1913a630246418f571eaa07a455888e9060222a446681e51ac2079c9b441e982be07769b390f910c60dec1f4416f8c8a0774352412d965e07440108d0f05b21484564812d08a60fc48f7412d8a422b243dd87651c022d2c15b8569125624bc4948e1d197e215449d91130fce2d1c321816f025a2a5a0f1c64303bf4b146f041dd8a8614aa0e8c0391609046e31d9032804300e42fe85ff00422a0c02d800f002200fc08d806301ce0fc449641918d5218ec09c411b9c860086010811b0072018c0c88819134106c632186b711ad064601c80630c861ed43b085ff0bfa17e416c82d5038e0fc437c86b514ad046e01093b1023505ce38a87228237008448585f9007200b401092151696008456f8b2f00722c142fc890b1592190c3dd87610baa046c49b896911ca24148898173152e197c229816e82e7242c5648761056e04b20b7c64311ae08d48ce86b9167228fc579412d874e28644e982ef209a27cc6968ab106f64ebc82e8e6e823732345bb8b150ad20e9c2298c5907e10336540925f2239008601085f90072033407dc689005903368a480218bfa00e4066875701f6018c3da802110421abc16c82cf19161a7c0e0849719dd03ee2fc803901f600b47a580cc81f71eec0669203079a265a066c0cd025a00e407392ed02de00e406680e700c617e42ea811b16562c4456d8b35158a03ec0b9847d063d05ce5958b11158a2b6c5288a1113961ed4556817315260ea45118a7681f717e4588803901ce2b145288a111396018c15b85fd0baa2bbc07d8a9305de0e9c0c88d651acd05ce177837903ea432c1d286588237033401c80630bf217f4073816f02360c2c2ea817308fa06c43f38abf134e28b455a8abb15822a049348a650dfa0bbc493892f125206bc6ce8c7910aa24ec1f790250b9e195414d83868363033401c80630d6a1ed440c8d8a8327431c6b3419192da25d4466892910aa0cd419990710ad234b407c821d08b22d7208dc1730fce1ad43b285d5157e2ad455d8a9b15821bf40c88a4f150219541778945129e323445782490436046a0c8cabb145a269c3da85d50322288c532417381f638c40b987e7157e2b04540851d0ed105be01c80cd01ce05ba096c03900c61ed42ff85fd0d5218ec0e3865881f71adc48940cd81f617e401c802d079a064c066812d036220047b341b185fe1ecc0d88e4c825b17545a080390bf22c545a58b470e5a38dc229802d028631e47c08af316721bf432986550842079c09641b182a2314a096c393025a20043f8412d879a064c17f85fd00720e4c6298d7527020c9c3fa814901c604b409481b3095d03ee06680fb240504ae5a38b4b16721bf45828b1515be2cbc52c8a1913a6120c68e812b128a253463c85cd0b9e323449f896b021215a20b9c7e71569042628e84591ace19a430f40fb879a0bfc0c98c5302a216da066c0390bf203340848b47165e2ac456f802d06aa2d2c5a0872d00722c142ea85f9162a319452c8a1913a6120c15b8e3702863024000864f01f615ac495892f1c3a2e444698b8308c2118c862822b1a5623ec33f8feb1fa903ee3278c090e5a38dc230846314b228644e982b7176603ec07c8b830cfe2d6c4ac895b1b6a23f449f88d312da3fac0b9854b04e23e820a1c72d1c6e11842318a5913a62492000cb4b16721bf45a0872d14b2274c63c895f176a1c14381800100b221a448a88b504e6050a0b9c4631812319469580f90cfe2d6c0e881ed1f42218c269861a82df0d6c55c4109a4061d943dd80cd0bf217540b78b4716962cbc5588b1515be2ce40b98b4b16721bf401c8b0515be2ac452c89d3079a1d943dd8483152e1ae447c8151060e21e48dc868304de0a8416584b906ee042453d80f3035e23a449d89610c3e0fbc3bc86da82e737cc0fa82ef128a253c64688af118e092410d856908a61a943d7838f02a21a0c1bb830e82df0f340c987bb0bfe17f435583b508e60c1c4cc411b8ad2114c34f40cd807217e4066811b005904ae5798b4716962cbc59c8b051b7648a468e411b8bfa17e43dd85ff09b61c7c3b280cd0256046c40482d902a61ab431d87f1233e1ecc83d8479082a17220a9c7f10ab61fb2095c7650bfa17e43dd85ff09b6244c095863b0d3647dc7c7412b8bf217f448985ff0072175402885b1069e054c8cb812a82a7070c0b993bc823717f42fc87bb0bfe136c38f80cd023648b431d93c50f6601a41848017016635da08dc5fd0bf21eec2ff84db0e3e) (ReplayFast.packedGroup 6 0x233c70e8b910286046c3a0905d0dfe060a09acc8318121cb48ee82eb12b636d442a896d026902fe112924f175a02fa0a0ca9708161b1457940bfa0761cb45c183331b6a25b408e40a398f21dcc52c89d316722ed424d870301f202fc42581410145057e3b580791129050e17687010efd04f681283ed05da3ed207ecc53029220fa063c0fd102e141c5d485c71102031a09ac15f20be313c89f822b023645cc37f90f900b21e141f6821f1202185c2a590f31fd5047682f8c4f227e0ebc5ad811b0dfe3dba08dd05f189e1dfc3be84d321f103f63d487a70d8a2ea42e280c788ce05246204079829e0f3c3f4881680bb000401087bb00ba207c4098c9b078e0f2c03c405d968e01741a24079801e004c49a4077837a2b1202ec0210f76000401c805d074a0f3c03c8f670c76201c03b8fe7018e03f41a7811b165e0474582411b80a216c48cb81c302e22ea4085862c81fb00e417f83932352150c9288207179635d4193922d06a60a4c33940c78d5a05e203cc05d079e000408d80211c022d2c07e80211c0201741e780c700f200e40008b05027a2ce418583cf074a0d544e98a1914b22cbc44a8b4715be2a5c27686fd1a8e25b44ba8949123a2154381865502be3cf409a413d967203f40108e0100ba0f3c06380790e9e2d1a07ec0211c0203f45a541359f6a0e1c17183e881fb0084700805d079e031c03c803900020e9458287bb13a628645978895168e2b7c59c8a970e661bf417780fd05fe0e4c09a8e510c8e12ec6ba9287064d04d61c982ff061611bc27683550d4a1ecc11c81db03a604d41b98d750a1e02e428885231a0e1e1c351842f12da25d4148891d10aa057c7da40fd952e0bbc50c89d3156203f488888e912da0e041c19088826b170425f8faf06e501e63dd8001004200e435c8e5f00f2067c23781210f5a07b45fd40c780ba0f3c0108e01000200e4063872b0ec6003c011412ba34a123a083c3050d1e0202063c107004238045a5803900020084700805d074a0f3c5828e5f09da274c50c8a59165e2c545a38adf15e62ce401d812b1a3a350c2ed894f0b9e173430a80c68243191c11987a0820f00e42d8805d079e008470080010dae041c17f8393160a04841b984291aea02e45a58b47167200ec37e8d0682430bfc0a48151038647d412d825d0652465c0b641078042380436b80390b6201741e783a50f76000458281070f5a1ec42a1854500ee042c50782330d4a140c2e381491dae0da40e181e504b604d4597811d962a2b7c558899514f5041e000802100ba17141e7815106ce2254050c68f0102191c689405d8f76008440b876301421eb408e805d0d56061202ec11d014215142a187b10f76008440b872b1c02000408d814f133a0a04629837506de0bec0ea81db072e041c090805d1345048635c89a2823b02842a285430f621eb43dd8021102e1d8c40980010072047421c922d112a053c4ce837506de07543f58672823b1eec01088170e56380401c8b4b160a2cbc5a38af3266e2ce208dc763112902863dd8021102e1d8c0008041877a225201dcaf3085a2ce2011c1cd217e004c00885ab1a82250499b801a8003008401c800100c61d945ba400180023a540108023079244e2011c001162a02843b091ff004618f438a923a8047000458a80a10042008c5648adf074e14f401c8b051d2a2cbc041803b008233642be8dcf098616640ef8a7b1a9a3f849b18ab0808300ec01081e9165e000458a8e951696008c56f8ac9074e028408d802b0a7a00e4229811d0b0203ac2e184df19fa12dc0209391152e012c53d81af1235047601d802300422cbc0008b151d2a07a45a58adf15920e9c050811b00561d848ff83bb05aa0b3c16c853d00722c142cc8a7b1fc22ac478f897103be353437a84c303e22a5c93e938480772ce40108b2f00022c5474a81e91696008c56f80a1023600ac01c876123fe0eec7058083010e223c23d85b917ae048c07f811d024a00ec42292b5152e1bec38e87eb1c8e048208dcb3900721d848ff82d9160a190c1f8923b08a611c437d8af3085a398451f40a1a406008e01c8b05004208d455880011d2a028456f8b150a7a2ea40f48b2f0236247c44488c31f62008c18c814312e1008e2908039160a2d2c5a0890b168e1cb429e80871752296450c89d301062ce437e8a8d23122bcc63993a51b9e29ec2e2807f08a6166409e849f1bba39fc2c0837712b603ac187886b0045046e010852100023a541e6881705a20b5c5a0890b168e028458a853d175207a45a58039160a2cbc70e8b910236493c54b831912e24c9c1ca8727056907c62cc849d04d64d8c1a841ed99fa137c0b785b50959077e3b0881705aa077a0e8cab9157e2b0451f8ab6837b2adc68e8ac082874c9c03587271fb5046e1e691ff0e56021c010890b0a7a2ea43de8521010619ec2298bd70afa373c08285770d9e048c0928d6f0c322a4c89284251529000601c856502360004016412d9cae204a000c02103d2000456f80a1879a207c1c688130f56178a000c11b0aca00e401683dd03a2046c15b802112162cbc5a58b47046a2ac400081ed05ae0f3443c8899046a2d044858b470aca0adc04380a10bb604b454b920f15622a5c50c89d31812320c81d82ef0e5a493c0f88db520ba4862096cb47048204b413440a1879a21e444c82351562)) (q (ReplayFast.packedGroup 6 0x941c987f50a6e1c842b284e309d21c6c2e185590ac217542d180fd2415047639083a521b20bfc75f8c53072600940a481510a6e20fc4ea83650fea170c5b282a71e421ca421484e9064e1f4c2ac411b81ce2c9207ecb25004a14dc06b889d03fa19144b340f7845e227c451884300ea175c22f8568817f236453e88cd11d23c1a051c63d0e2a4fa4051850b0d1a1dbc0c492e2814718f437886f3082a062493a87bf0d5a19cc0ea89e3230615048df407b80c62af202ec001157900e60ba8c40805718ec7774021800241ca002cb0705522cea000c001000a17a401c806301ce4bbc27d4005805600042f4800500421d7c05f880e804300ac00280010bd2008402e881301ee028c4dc807a81f71eec73240a387ba00042f4802100ba204c05183d101ef000427993b9245d028e254878d0fed026e6858ac080f31ab4866402b800a01e45a5802b00421e4203cc02b000a1dcc4e180010bd2026c9e0402b8056225400280788143004c00780111281026e00085e90042204c2798507177a47b203cc0010bd200844098195245e2f0c9a0405d800217a4279802105ba204a016cc7105ba382a015c02b005901063dd8765101d00b600085e909e607a43b293c08057001400085e9079a04b2010c7a9000217a45e64005903a0002001c6b71b15000601c800300c6008440c8b751ebe326c3ac8001032a0014354863b0835001600080390006018c0108b750eb220640028f5e800300ac01c800300c600845ba87590e56206464d8e010f6a0004007805b002229c40c880230d6a05bc35087ad0b8500ae01c800300c600845ba87591032326c7af869517921a340ca841b0072000c01088191ebe018c5ba87591792001670087ed0fe2155c9174003800a008401680f7005a001459780030002008444a8ac900722c143de802b17ae4b840808199099229ec8ff93b101fa2b7c1ed8ab080572b24020802b112a00e458287bd0a7a33cc56f83a700ba508c9f48ab101f63f8453d405d95921ef46798adf074e114c0208b41112a48545a58039160a14f459c805d0e5619ec4ac890d147e2bcc07d846914f603f490e405d912a14f466191fe8083225429e809a805b2d1c1a2800580722c1459780030f7a14f4000802100ba1a245a38adf000a2d2c0208319005a047408d8bd7168203ac3968079097e13142838faf26ea285c8ff88ef02a203fc1d2828b14f609ec558833510c20be203cc53d0f7a0c6408d8b41023a15f45eb808516962b7c2e588b30146054404c91ff0f5e373c091812527522bcc916823f23462a5a016c0030a7a1ef418c80210002001402e8039112a2ea40af814f230625c42e58bd70afa4c9c74281010059001640d8004808301745a38b3900722c143de853d169601045eb807901422d0454691bb15e5028644a853d0142489a020cb4b00ba2d1c01c8b0500822d040af8a8d08da2bca020c53d08ee010209ac63b0d4e1a6a08ec7bd0a7a142c28188b323fd046e3de84770ec646da083c37906b1028629e847717ae03fc08380a0818f1f0406340fd8a7a49bc78f86e911ea1afa07dc1012259026e6618ec680f3053c8aa402d8f3616e2001c021000601e407b800300f2008401c802d165e000432180fb15be3b1c44a8195031e0eec1d287590f762b2458a8039160a48549178b4b0972130c04d811b01fa2ac208dce8f275e2d940bb80b901b2263a07ecadf0c862c541bc891101fa0a2408d409b81362ce208dc37919060c3c1888c090c86296450c89d31eae3d5454b81f703de04fc68c8b87170208cc63f887a81fb232c47388c9209a086c54b869d20b61a9207dc7bb1d8e1d640b540f78ebe4ec4263914b03c5031e57d8acf154240d4535409b8e2a4b34916809a80f3000c000802100bb031c02e88950ee20f3c07b807880bb1d7c02e40f7829e1d244c5807d0dd621e2063c7a90f560cec87188031dcd02fe3d48f0480bb131c5e39254800700e402e80fb000502f68978b9a81471ecc05e85ca8007017401c802d00063d2c5a5400581ee15fa001c0210002017401c802d0ee6057c2768b1516822b7c5a38b2f14b228644e980051196249c4a9896b227e493c54b800315620e4c17f872d1bba1d046d782eb014619fc0ad809d23ea4774784938a80072d1c5a08b2f00722c1489f802100021dcc0af84ed15be296450c89d30006248c4638fb1014502f60a8888081471cb40a1874120ba2d6c3be86ff10c5000e276903b227e1cb408e8002800b13b401c802d16822c5463c8c09014602f4495892f12522e4442a893b06aa2b7c01c8b05165e28644e980050e82176c0d383b1222604f205ecb41165e44fc002cab10e5a2b7c01c8b05165e296450c89d3000a233c70e8b9102863c343a082eb10e22d6c47f8fa1017a3fac2a5400595622b7c01c8b05165e296450c89d3017a2ce407e83a50006056c41f40038e5a47741998003000a0bac1168fe91b6a25b40a140bd87260bfc3968a591432274c37e90bd0caa2a5c0f38d75064e02e419f854d14f6173c0d780bd12da046a051cc0909da2d043968adf162a00e45828b2f14b228644e980a3125624bc70e8b9111a6050c6ee87411b5e34ac33f825716b5028e58a8039160a3024597903b09da2d04396802d06aa2b7c52c8a1913a6008489f80a30c9e02fc54b840b02822bcc06383a5026a) (ReplayFast.packedGroup 6 0x358c322897881db010c0d78887119a242408b8157091a3eac23280ed080e240a12fc001163109761b9836d032a412a127cfa320e5085e86c91fd2571048650f8b088207040c1039036820720ac081863b0d5e1edc6c587d90242103420b8ceb06362ec209ad1fd0665040e31d86af0f6e2634181824f020620ac3eb8121026a12447b84135a1fa11e409a82390f4104d61668cee824318ec7ce813482071abc31d87b7131a15044b740e184ca32f40428c9e819723ec480886d00b213dc14c402b8056098c1ab8269103216343dc87dd105a032c081804f180e20bc12e853522f23a7c842826f0242085c2068477089601a403580e11a3602a4305808305f632ec13342178a6a160c12f857c82430944090844b235a3be2090c06900d6038400a82168057098c1ab8269103216343dc87dd105a032c081804f180e20bc12e853522f2111c21f8e9f024231d48ef85090056082c100806d01aa3cca015c43f0c7614d469d866f1f4e3104393826f01aa00ac3058f331e06020c17d4121942e327c10081210466020c69d876d2339032e1318357019645e422282608197032c8bc419786f23eec69240cb84c60d5c3dc858d180e09c41348819105a097421b844105122f9463a845308da0a4c30583d5032e032c0f89072819709c43dc8be508da206463a882d08a60a4c305819707aa110421b882f019607c67d781ef06dd032e63a85d504e21ee45f28453053631d40cb85350f722d345708b3115662b2c86c80cb06f207c445c884f11d10a4e2ea8271088220b441788190b1a14d43dc906b04de17ec05c90231f4e0a4c14d8b4d15c22cc45598acb21b20de47dd81f085370e244c38db50fca2b1c6538ac28527146c7d78c6726b50a2613183570f7216346038271086e09a4417825d0a6a0a0485d84950512019c74f8d1b221e285c64f808305f63c0c3fa87b30c96331a144c2811a36163429a80e10ab90a062c6853504bf066c12f4273969a2b845988ab3159643646af8c6b03e109c62c6826104ad098e134825d0d861b3435b8271203220b441788190b1a14d43dc826322f23a7c21080db01a201b4274843b005e3ccc139827d169a2cc459d8af516862d2428e8e870dfa46ca139c0f111b9098e40c882d105e163429a87b90502160c2be80eb01fe04042ea827305124a4413189871312233470e829b054a0aa41498e2315ad0aa67118ad4854b38cc19a4293852635a214dce2315990a4e37e86b306690a265a68b3116762bd41448b4284e7019c5b28273051f00bc9bc427380ce2d947a2860b0a0a4cb413942898a3a2d2474386fd0efa25b44a48653084245e2140c06b214e45e213ec7e3163d09ee1d98ad284ef106491a42738a6a1d4c9598f3284e345e435b86cd04c30984132426fa05241aa132c58d0a6a1ee413242698b1a14d43dc861d1f3628ec35b825704c209968578c7484c3163429a825f010a066c65e90ba84bf327c2ae425d8d9220ac7cd42578a6a1562081d14317ea37dc052810320d6182c7a6850d04aa4432121c5a70a76299a11ac235169d08fe3838e5c846b120c0028b071676247411a824303ea2a6411f824b8f6e08aa121cb3b160e25245e8423f8a9e03143c78a7c846b120c0028b3b169a08fc11a8b30847f252458389090a3a123c5e8894903ea07dc32988c1123a29744eb86fb0a963e843fa885b06ee3404022423592922cec2418005105a449a092c125164908be3dc882d223e27dc54c422d86ee24744a4854f061a35647e9422b80c62c9210fc9291c05043e2cf899e819710dc3d98ec315662b2c2228b3b0842120c2a385a3043e1b3435a8a99168607d4112865711b6043c6ea894f008e232c463885b066e0c3c189887d013e0dfc065421f8b4610dc3d98ec315662b2c289899f105e20ac5988ae121b22d341bc81f111d2230418880b920d63d720f8cae106f240d41f98a2314f907be183873083db23046808b0683d3046c56541e38a8e169c8708ce0821f25144a78b77115e231c19b824b021e0c4a0efc6550efe33b414a824303f107765d28861191107363db86b70fb106f60cd8182833f153c58341858f5e1ec420f41838c0e000430641798fe641ca0b8c017021505be3f684e70c7105ae280850d0c6d059629c853b12cd050e0a180df23ae15720a1cb250286002699e80df00d2002474787d30651050e761843f0285057e2d18e2c82874cf4592414181be0d0c2d38e5b027504fe48f8c09197e24e424791a50c4104f61cc882f0fdd04b641687ec824b044c64b806282270d1c592802521b22b841a08ab3160e0d2c53e8acb06f2251c58b8ab315c229f458387b9004a2b2c1bc8d01117a2ddc6af80eb17e2418a003cb4f15c206bc30880f50aca001c29b85a3208a4de48358b3b0842110405c8faf02261fd444286fb06c103f607e8678823b1edc68140fd905e33a46348063160e428c61e90fe81a72b2c559856506f20e9c05f404995c229f40d780f50c22159452e8a1d13ae1c845a6811d01a62b2c6b082c9106a232c46888cd0172175c2ed8c791116225c49f88e9022e15b4160908707d621c45ad8a9906ee059442e834103ba012419791cd090a079c106865b1675034e3908b4d14fa06bc1c9802501a61fd407e812306821f4c54c906b210e02e447488870225048e17f83291dd6037c158806c81fb))))) (q (q (q (ReplayFast.packedGroup 6 0x20bc40c882b012e005400b814d0cee051405380090a76035c056832916f23cac3e887d300d6157c1b5844b02962a1c04383d8801305140538c3f0012053433b80e3012e2064417882d019e0bfc1c9815702da02ac052868303321ecc0ef83d9010a1c4c8d785810b2e354a0ccc7b903bd051604b80150726051477d8198828b025c0a2883e83330bfc1c9837303324aea0a6c0e3012e0bfc0a687b90a821ecc0dc863b163906e60a687b905fe025c2a087b301c600540678393015a055c0b6837303324aec3218b1c83330a9c65b4157812e005417f839316f201ac49040ad814e025c2a087b901c630fc40c882f105a0bfc1c98dd70b1a00ac1ea88df07b20dcc04380ad1c8105360718b09187e038c4178ad3019e30fc416881903b6038e04b8017002a30fc40c882f004a14dc5d491b9269206e47d340a7812e005417f839318a6029c12c8b78812f30fc4158819105e20b406782ff072632dc04b81d50012053419480e302da331c1b9868318b61b9414382e501ce0f64389819902ae1f143d9853f03bd055e0ab81df9612076e58c8b25182a29ba0abc7b90a7e16020a6cc3f03aa002404b80e7196e1bec4158819105e20b406782ff07260c2c1a08f2b0fa21f4c3e38157065a4c3c05c816d00d2056c0338cc706e61a0c62d82cd0dc20a1c11c83a50f661a74172853f08224394684814d14ea2c3c60a8b28829b3d440a681d98ffa1cd4590414d930e26244a4891d110e24244948e1d22d649ac8fd9417029a48fc6d08f570e6a077a0abc2ff07260ac446f82131d7e0dcc12e8157003207640ca8069198e0f6437c80870995075665b8715012e039c61f81239032026613e8b24812f32dc61f8393012e310439280df024635d43e9866b0ac5025e04c8cb7187e20ac17f8393061207540ed828b012e01b439480df050e2de204bcc3f019e13a42739379012e013416f87d1096d0a2e61f8009196e1bec4158819105e20b4067828b0e5213a48bc93790ab2025c7a887ad0f5214e416f87d11eee482c90b929126461264503931885172d9438d80df1b79076e17f839305a6076c7728b7901be2d920eacc3f105620bc15080cf05fe0e4c3e987cf0b460c9c091804f03aa237c38d828b05a609aa184cc3f013232dc4158819105e20b417f83931d7e0dcc0ca83090652048c89884e309d214dc2e191791e420f62184c2ff06e6065479587d10fa61f1c12e83d923b6021c0d980d90f5a14e429a85370d3a462c8988e1b0ac503662ac855d09d21a8a04cccb70df630fc4158819105e20b406782ff072601ac033871d054e1c9c51b81231d7e0dcc0ab8009009a1f443e987c7029e026429b937907b21ecc8d68087071e2a1c340921f18ea114c2ea8209169a2a641f18b42819f0e4c3f882ff07260d0c19480d922ee039c0678157064e0754151882f10320c24041828b16ca32da184c2ff02aa1a0c1ec8c5a85cb020403f807d001d055e17f839302ad0026417800915a50b7e17f8393064e0ca450588df01be055e8078ebe812f0bfc1c9834121064b0c194812301ae037c38d90cf02aa020c0ca828b1d7d00261c9882f105a20ac04b82ff0a6e32dc37d8009068200ac194812301ae1c6c27481570ab2168c2134009905e20b44158097196e1bec29b82ff05ca0b7c3e980090b46282c5b28157084d0b7e65b882f10322b8416f906a85cb32dc417881915c23a7c16fc0df16ca498a127c58d08e21ad46fb80a19e9a1a0204bc0e715a502560008b1c80b71ee44128403145e0c7c1e586031ebd00fe2f7802c80371c5431e904080271ab431d86a080232254007c31f22fe006c85f80130022003c3f187e501422164479402388ba385a00dc31f001e0044009824f003616ac01f8023012900fe3db86b505c9008e011917f0c22060c33b80130022003c3f187e511e20284479889100c5006e011916d0022003c009824f003600fc04a831f05fa45fa01fc31f22fe0044009800f007e25ec3db87e3012e1e644c8403f8022003c009854711e20004012834e804700440078013049e006c01f805b0f720ccc4bd83090b2e166c2c985ab225642fc18c8023067e064435b88f70bee36dc16f879701420bfc1f8834fa47a23ca011c0110026003c199802286330c24008800f00260ccc3ea802386320c242c98597001e004400983330f72093c01f805b05ca064434f87590e56008a19fc0110026003c19983188613004c3dc800f00220c22199c7b90665093e127882b067d093e12786af0631093e4a580110026003c01f800100c600943db824e868b1edc3578fa2867f399c4a543338b1a14d4799431f8002252a18cc06312950c261e08f3284ff019c13f8de0852f40341d983eb07da0a5c160851d0c3e335431042fd88ba353c653416182c209b216dc7bf08e2238c209801908223c3c3508b6105b639f217dc3a5210d0bd63df857b033604e20fdcaf50a8e18440fd802515cd0b8e0008ae685bf10b428e8c7b1a390b563dc8dcc85a31edc31d8f75059f36ac35042cd8f5e0e4433086a306e61a0c372918485971eac3d480df22cd0afe58b8a7d15c220d456542b780ca0efa15aca4100022972159c4e918390aa62cf906a854b2b8414dc00115a50a6649d829392523642144cd2f0de1099e29b8bb084c71eb42a18545131a08cc7bb42618b762b820abc2ff1762) (q (ReplayFast.packedGroup 6 0x3ec0ce80a703050ed61ce859f0c521f6a1d4c8cf1722311c4658c79044a35440fa909d090a195a05bc0b700f90e766aa882b1d5e1b1c4158eaf1aaa1c3c0008e8a872320440ce880e871f2be45528b1b14de2b9c4998a8a84b3165c35a847110e6143412c438b80d22f7a1c4c9bf0c1e0ac41e58010859f0b3c34d434f835e0d3a1c2c001163500b640c859300590dfe41693f8855b0d2404440798c760d04106807904da0ab410690a081430284340857d0b0a02146ff437b8b2e1b046e18471204214043404375a7ce21dc6ed436f833a060a1b5c33d21450da6320821086cf0c04181807c86cb455c1d08c4113910cfe2f9833e819f42e42c985ef007e0b34067436390323d7c40893a70a1a060a1b0c82f18750d7e41d8c3086b718f43868f7e86b318f421893e686ab1aa421893e886a31adc1ab434fa0fa38ea19fc5f500210cce183807c864f198c2b043218c9e1b6411e83210c7a0c2c3368447063e41ac3ca8efa86430c8431e83270cda19bc223843f0416080406ac06d00fa03542ae43278c9e1b6411e4321959614dc7ae431f8c7a19b433793e713c60c666ed85070de5059659d816506161a5c8eb82be82cb0c2c34b8b3b0c7a05940788ccb060e01f421f866d0e322c9426490d482cb05941008d3a857f18f40788ccb1f1e0c1c21f807c84e71e843508f7723ee0d7a0f8c74b0e9a00420eec2ff06e5057e3d686f30a0e1bda09bc5410a7e01f2089c5a70686037409b40fda2062b82013c22b162e001c57a8b4d166214741a585a701fa1f7431a8b3b004e2d0c22e8421090e241c63c9353164903f62d38b1715ea2d0c22e8b4d166214743d387a9004e1084243890517aa3c345a48b25140641ac3e180db16ca025e6f384e10d264212013d3791649001e366802715660c2404b8b070056168c289882b105e03f44ff87dd0f52001c0258a8f010a2a1c2ac4007812e2c1c2d186cd01fa27fc0138ab30a2620bc570802b162e0c245988a7d164a001c06940fd804e2acc04b8b070d9a168c289882f15c220ac0158b1706122cc41a5869714fa03d41398b2526f241ac22084370172408c0ee83a503e1025e366802715660c245988547012e0d2c1a3811314fa2b842cb80c5162e077407a82170e86039c7a840978a8e1b340138ab306122cc45928063004a27ec07e40278d9a0d040048acb004e07343f085a300c63d72013c3411d4620b44158027160e27fc52d85a302be2d0c3d487ab012e31b47474027905a2cc441783411d462c5c2a382bf1ea2009c4fd8048857f0d042a3882f057e08aa184c82d0b52144a15fc9fb1d46002415f42f58fa6044a172c6b70d921b0c3e78d730b5a0b9459b8aeb166629cc59a845d12ae3c32172c5650b3e018c2d686110f921f3c57382e5139232043f886fb198e3a3c53790f509ce39642ea8d95248d0b9617a82e5160d0bd64dd8a4116422c7474384fe85cb4a444dd8a4115f22c845738b1d09fe2c6a16fc30722090b4e751804e827f1cd428e842d236a1c24383813f0a9506561b9836d032a0f62166c60f05620f3c1e680108563183c7af82150c060042153c7b90cf90a962cf91470aba4014150c0d500f90a2e5a18ae115324c2c5654277850e4dca12cd1df05ea4a2a11cc66f0cda083c223806c8427037c2ae42098c5e35cc3f684e70e51080e470801083bf1ac409c41db878a00420eac69b2752266a0e2c5450a8601f20dcc6430022219c79c41998f6e1adc03f40818f6e01fe4178c3080fb01f4040807f0021058636485a7009e058413541798fca2c5c0008b0882ef0004590416d8a6e1ee48bc8e9f0f6642140acd2b123c217220abc7e5054905360198035066d052e3da88291046100c0a2c0110be6289a016cf67217217bc0168cf7019f4d3c31940ad988e32fc6cf8ef5091502ae05589b9105a1fc41bb833b1a02231460d88bd16ee03141858611019e1edc7ec8ab7159a02b46b08cf1133d038e2c9899e819f151c0318ae7085a1fb437d8d011806194a056cb77021a151c7ec8d6115ca33c43dc87db069a1adc0318ae6815720b43f883770676340445e8b770b5202b441685a9067626e406786cd0fae02ac3f040cf821a0c2c1a687db0f6a1ee410b87e511b102b62a38f6500f502ae055882d06761edc0678063015a3d4c19040cf8f9a1ea4416833b137218a42ae93050fe21fb406d90a8815b20b43db80631ae62a92055c82d19e9025e6c28096814f452c408850d1025025e87686770012025c3d4906114b602ac19e80a7067a1ea452d804d0a6e14ec00487f10fea1f445b290e501be2a1c0428159038a05da055d0610f5243b400483291832037c61c80a78cee02b41c492912646261c0c588cd1b6a4f249e386251ac20e1204bc0090aba025c042922b0155025e33b855d01be029c03580d721da14c406782e5012e0c9c96182b1009a1fbc8c582771e25025e33b855d01ae037c053806b0a62033c1728f2b012e462c20c87cb0f65033e87680192106080c240804d064e12d43e887f08157157406f80a701ae43b400480a505ca420c0268203064e0cf433b87f10fea44043e886fb0e3a3d4490f80ad04123b4405540ad9fda2d32055c67707124a444c389890316233470e877d2791029e03687f509d21562052c4370ab1025e21b80091e5612cc3e8817880130e4c17f8c3f105a) (ReplayFast.packedGroup 6 0xb600d83f50036166c3dc808b005a1bbc88f882d165900b6045803f0cee006c2cd87b9073a2cb456e8a95105a00b404187831699022e00d859b0a7a1ee4045911f019f20b458c408b8ee600fc33b801b0b3614f43dc8b19105a21d40418f671d15020e3eb8f830da500fe00d853d007e0d4458e403f8a7a00fc041839d164214f4545802d0a7a022c569402d905a1ee4071839d019e00b4369408b81161ee40718535105a04147b386a9193904160828005167607d462e8e88820b0ecc3f28c5d05de432c0fa925f0676484a045c53d1549017e1d990ca807f0fd400dc53d00be2c6401f853d164a14f429a8af90a7a0e7400d8b2115ce20bc73487f10fda2c7c60e872f0e4a07ea00dc53d154a0e7401f85350a7a022c00d8b25020a2c6c57c842d164226ec5008a4115a629bc0d780c50a9e248c604885512720a5a082c00b007e14f404c408b8106017e1ce805f0b261ee441d87db068e30dc2a08cf70da6041404585ed02bd022e04581370f621eb4008823703ca284c2bc863307f64462082c2190dda4bc2045c1b70be218ca02fc7b901c6022c2f685f10022164c09b87b10f5a1ee402f86c30d9208c441687db04b60794992828302a5017e2c987b900be20dc0c4405f807e041402f86d2820b022c2f685f10af21ee40c881ee811708cc2c985410a7e20b4045858524020412123c7b901c508ce3dc80e30a6a14f435486b7071d07be29a853d071d057e042815e815f02bc0f0c5010c5d063e0578155831e18ca057c633071606fa045c47b09fa18ba01fc53f011602bc0aa881903c2164c01f85ef1c1e292c8a5930c83c3022c29e839d026e055440c81e1246e28bc3008e0b0e5607bc1d2880b04662a9400b85770fe20ddc7de8a6e84670e7404580af103207843dc834d0fb23d9c36941fba66e2c6a0f7c5351d6d078629a808b0a7a05541d28af915a62af45378aa51fc22c620c4c7d722be1f6a0aac1550c022e320aacb8d011604dc3d887ad0f7215c43018011103220443eb87db1e7e096c1a640af815e206415840af826e1eb4057880702aa08cc6944155815e201c0aa853d0a6a022c1a68555071d057e23b81050b0905563d687b90f9e15cc34d40af811614f405785350f720d343ec86a9071d02be09b87b90d6e091c4bf408b904a0e2441285350a7a04dc3d887ad0f72022c2b886030c02352400883470792204479f81e714de2c7457c8ae7154a3124545408b8f7220947af83cb0792004451787750a7a3a2a041c53d1631017e29e800b0131006e0fd8ae28017005c3dc839d0c7a1c5406386a9015e018c0458f83103220bc3e7882d030e028c09b853f0a82006c93a800b13c6057c37984cb0ede01a404182dd02aa1d249e2401b826e1c5400d840500be324477d41878e2a18f40c4801b20161bc2051c57d0b06066c302860b0a0a1bc2045c0af018e1ee41ce80091ae620643e887cf0146022c09b8ccb0afa160c1819136815f031c38a87b9073a14d47c18ccb103245e4354863d087e09940578d5b03c2041437b86f301060f5a063c715002e1ee469d80c70246163429a87dd19960c6c0eb895d03de41ac18f41238c7a1c543368d3b27d249d4004903e818f18f40c340178d860d5c063863f002e048c0c3c7151a7619b421e840f06b1005e29f8019002e1ee42cb84690afa160c0cd837c824700ac059806315f21b0c1ab802b0f720d841ce80b300c6031c31f804f053e2c7c58e812304be2a945378ad3035e03145908ae70a9e1cb428e84210cda1bec3be896d110e36d408c84851bb9048e01587b90d86038c05980631632302449c8923111a247c70e86c306ae00ac3dc8361073a02cc03180c70c7e013c14f8b1f163a2c844dd8a0114822b4c5378ae7154a1cb417c81af0a3a38ec829861f205e328c2e784f5030e43e2063c02b0166018c3dc86c301c62c6436183570f720d840598261018e048c015806315a62a9453781af018a065c55e42618d860d5c14f834105a5048e01580b300c62be2063c0b3018e18f40918f6684bf00ac3dc86c301c602cc0318b18824700ac0318122841b0a9c40c8006818f00ac05980630f721b0c16f807d040234ec5e582a71d46206413e82f4816700ac3dc863b01660b7c063807d235608cc5f340c781660944004802b0f721b0c31d8357073a006429f84751e1e09643508435041a031a128c8190599083631d83550e2a10f467d879d09d5031e1e0876d010a2602059c63b0f720d84361835700560e7405986a11eea10d44bf821b026e096402793e900f20a6c1e085871d2601f45e591af015e079c87d8eb3077d02ce36187b901c602cc55f825f1fe102ce01587b90d86038c1ab84710c7611d45e581e7041a02cc71080c727d209849e783c71b7e2a6c1d383c5000209421e3ca631a3e2992130c29b08e22314445926b1906239c49f839d018e09845638a2d13da2adc5328abd035e000414b8aca84c3031c1308bc91032180c7af83a500022a9464188e7206a29ba130c21704a31f94a0140c7959e2a8455c83792186031a059c471005618ec3618475179608340f391ab026e01f41ab87b9043609440e680891e1615d440c87b90f660b7c05985c504c20efe1df8c8315f229bc1e2cdbf15490efe4658f2916490a6e56d829b077d0f068c6862a877f1f8c57043bd8606460c16743bb9342))) (q (q (ReplayFast.packedGroup 6 0x2c65608a9b156e0a6c7e981f7134e28b42e680b085372b044d38a2d0df61c1c384812d157e02c67d0885b0161026e28c848e810b2af403b85470ee635cc04d86fb00ca1134042882d1591026e04d8ab681632adc560842d1b8e075455b8077158210b43fa865706ee2a6c2a380630f6e190c55a8ab70a3a00045658ac1085a269c51689ed24be07d435b81b1046e1ecc05882170de63ef4395804518520b12042d36325fe01a4261808485330d9c19641f38e1207cc7e9428d8b2e1ee462f804d1fa2370c35a84710966028416d86270a6a297a141cf41040e035a0d2c5df034909be02e8aca84d31c2438387771a5a44bc43740bd85de34b489780bd10da08fc7364263833645c2130c52f09fa17b47064229a6b208a2013c39d004d06e600c81b884bf0e741b1425b80020ada12cc0011bcd094606b82a4848714dc13742378a7a098a119cdf1012d08c629b9386837f2164011400d80020032085c4010045035e29c810a80fb035c03e40d181a201f20a8c15100f902a6054807c821714ec03e409d813a01f200ac015021505960b281be845b20943da8403101e204c3af83cb001d05163da882303be0f3c1e6814483bf208c3da8f5f10221d8419f4147828e01f20dfc3211565025e1828332804b009404b81be82833e0c01140978b4e0504590853725aa025c0178b650045025e2d38b210a6e4b54000814103be0094835802316ca034450d809683df1384349418d8c6618e42f9852e8283169c0f7411381ba0d0c2d3805102823794089818d045a334c0858c350606111c87593ab065508b608983430b4e37940c682432342042a0f7d3791641077e01281bf0b5e077c2d78819169a2c849bc821908824e520bbcfe3088a310406d8562804b05dc0128aaf14c22c820bbc1ef166e05dc01241fba7d2008a0bbc30b036e05dc35487b71642008c29b82be82ef05dc7dc41ef83de2c0c0db8a950b4e07ec1bb8b210433169c01181fda0d6036c61c41fb83ea0c3c4618ba716423af49bc41ef8a8e00960bb8b4d1642009496d41df94062c820eacd57004503ee3db86430eb2268497780fb07760e441e68203030614145e340ff8d6a154c0be80ff2229073e3218022838f031c01141c3803211d4168419d833a071a0e0c7b900c604040118bb9036200420dfc0631641021e3648347135a20e417b85a302c2021c0e041b78b4e0d2c64b41018a7a166c080877a82fb096464c415f86020ef20accae116623dcc54c410594ca2afc077cc15157502663db9180810b14cc7988085260100a60ba82af064a0e8a011c023000241cc1ce800901ce151c29b8ee1005220b4405869101de16342d387cf0b46026408287e3169a33845a1920b15ea17540be85c317522a1437d9261210a1b7435e4105968a2d245888b3d15de3e2c94885d912aa0ae2077c023000241cc7708009005220b440580e70a6e0e742ac906b0842474c05c814902a2053c81181c301de0414015834b192e009c3f18b4516222cf417e8aef02163b2a082cf35020a2cd46028a92820b3cd43f18a99169a2cec37e81f5222d03be2238c411fb50266011800120e6039c29b8009051a008c000907301ce14dc0fe87b7005220b41ce858d0f9e026403e86450f6603bc20692610fbe409c0ef40ef80fa191429b8001212e075420a8158813314dc0008151060e2ea48808f210c1a330c077402981ce280c3f885a71f5e0c8c4ea402384fa3a2c04c839d0012206418a80231642094402085d502be085419f880b163e2a945698b0900521adc0c9851314de020c0d78af9020a14747414193869607320afce8b013220640118041079a0cfc40583cf0022142440685d504a20e745908b1f161200a40e686b706961a7c090821b1e2d01067af8c9b00820f3c00841058532187a041c819039d00a65458009154a00a458d8df3129e215418a8ad310321ed40418a6f23121cac17d881081072a2c5698009154a3f04573808301170bbc37e81931be5008e0118b1e807f0bbc112815e804702643da839d1d162064590831500122c745528ad30e5a022c01183b5106628ec58d8bc51515008e0458e8b00122a9404c87b5073a206418a8ad316422c74396880b00462a2c01f8bc5136e2c6a011cb1d10320e743da8a3b04d2008a045ce8b01320c5456987b5073a20640048aa5163a2c840458af9020a3d9c58d81b710161fc4546837715ce0a9c76e8b0906c629bc1d28946836f1ed41ce881900122a9418a812d0312331c53781b71ebe204485c85d5067e3d1458482d71b1e0ddc1b841b794de002455288190f6a0e941e783cd037e004426a850102d611540c8c5931611022e1ce8b21163e2c74396808a8313288c43a415f83ea2f14124872b114a20445bb83a5172d022e7458099062a20640048b21163a2a94569815f01162a2a0afcb1d01322064590815f15f228ec13483b5004718740908b0906c62b9c1d2802282bf3a2c0048aa5163a026440c8b2104fa3d9c6d38b1b05be1bf45848a5315ce1b3476e830914de202c1b183a513290416545872d00122a94045cbc501073d9c58d403f8e5a2b9c54587892205006e29e802d00360fd440c85350ee600fc5928b1d151609ec39a8bae807f00fc59286a9024609f201fcaf915a62c9458d8b2115ce2a94545827b085a07d417790cb06ee08b43fa896d12c9) (ReplayFast.packedGroup 6 0x11c69d903d0e561d744a887a51de5011e0458ab900ee2afc55e830b1582497c73d842f008d033602587b70fba0d2c3eb830b073a03b406640ef8b5a267a076c08b03f502c649c89cc81170e7402587b701de1aa4045810f157d022e563808b01f60134540804b01de1aa40ea8ab514ca02c403b87b70c2203b455b8e3b015a24f207dc0fb009503be02580ef01f71adc0ea8ab5011629943db802b1576043c15f8abe81df022c05881d5156a012c3db8a81009a497c1a6839d01de2b1c4a180fb182e042207dc1d5156a022c53280770b3e168c0c58abe81df22bc0458a6503aa2ad402587b7073a2b1c66b8ab70d6a168c065899f103203bc56540ed8d52168c22284b3096e11bc0d940cd956e2b1c55d8a8100ee012c55a82ef105a206455f8acb0a3a176497e861b0c8624ec49e88a91c3a03341138d6704361cac37d90a51ff9022e025808b20aa2ad40658819159603b42d381768117012c3db808b105e3d82045c29b157e2ad455b804b036e2a042d380b115360e745638169159620645f78ac101162b1431880fa82d32ad42d3804b036e02c4924864301da1aa469d8715063e4f9c3368d9b03dd03b602581b715020e7456382ef01622a6c92f805f06ee086455e40b1809602c40db847d022502c614d80ed067a2ad41a08f2b016204265328abf035e2a0403b804b0ee60bbc15f8abb049e2adc0218e3b1276250c44388a910aa045c1988d9e81db2994025811d13fe2b1c55b81fd02120734540816900ba03b20b4c05d159639a4925410983fa0424540805d02d220bc55a410983fa299402e804b13fe2adc08e8ac7105e03b65658abf0a3a012c33b89a713da2ad410b8c15210e042407688e883fb012c3db859f182d05b62cf87510a6a45e410990b102c713941304077853601dc058c39d158d01de55f805d15962af403b8ab918d202c43f5821914ca008c38a804b0c86075455a8169182a2a0455d80ef02d902c603b8ab900961edc02e8acb02c602c455e85370046190c0ea8ab509ba133c3fa936306ee2a6c10b816915020bbc88889dd1582086c3549045034f031c139416995962afc02581b70555058e03b8ab900961edc0ad816302d2059c55e853703aa008c55a864316ca1ecc0328367042e2a6c7dd83ea8197168c7b240b18162075455a40b1957e01dc55c80cb156e02c453280ef056e2a02077cabf14ca1dcc0258241009a093c07740b1809601dc55c83dd0ff206dc540821705de069c05885150e76387c65640b1809601dc55c81b715020bbc51689ed01620fa41bb82191ea502c647488cd1e52088405841a787ba012c69688e9119a3ca439b8d2b043603ac5ed8aba81972afc03b8ab9009614740848223019606dc2d381fd034e012c24182270e5e2b14321851d150239b437d873d0e561edc4d38a2d13da05f45ad8ac110c61aa42aa8e210cde0a441a181d3042107f602580771572032c0db8a8105de250c42a81fc8197088c03b8ab902122afc53280cb056f00ac07740cb8a3a120c4d38a2d13da2a041138e6d00861cf415b8943121e069c246817d019610ca15bc04305de06bc44688af10aa046466b8d3d239e0c341c3422380ee2ae40848abf0a3a269c51689ed12da25cc4ba8909127e21540d390f903fa29940d7861f0baa176455d9179217610847f941fd80ee2ae42d383dd0ff2085c92483e9157a0ddc0fe410989062afc39d8109044e25a439d85dd10ad070639d85dd0906260c1134109957e177428e804b036e00ac5328abb035e45948e040778096269c51689ed0a8e0adc2e685cf157a0e74000802303aa2b1c5658ab5008e2adc28e80b3158201dc4a2894d18f2252449f896b02122aec0d3817d201a1cec0d78227038229920d3c5df0e1505f628e90f904461e1c39e817c8213323428e85d922ca15a415c861f02121cf40d3817d90da08fa059c6a927d1011e0ea8ab5009618441ce800115962b1c3db89a7145a120c0598ac102fa043423e8a231536497c54082ef00be0ddc1c087f510c61bec42d8655008e378c4a7417d80022b2c02580230c8605cc30881d5020a2ad20b9c6b50a7a05f2059c04b0d6a075455a80230c860e740008acb158e1edc77d817328460ddc16880b314460412168ca9b03ce2ad40008acb15020bbc02f40ad808618ec62380ad1f0a335a166c6bb17b906ce22281b30a6232a433a806b06d10afe60a826e856f0a6c55f42b38b1a3aea158c63f00f9012e02e804a831738ec55b407b90461ed41da404b873a2b2c5618ac70e6a2af403d8c69105a2afc0ea8ab51586062c02582ab805603bc53242a7905a167c3d485590fe20acc3f642a58f6a208c43a426d8b4e1f72025c063053e0a94017c5a71b360d2c011821926f241ac9728b6500520e8c01782ab1a7609b40259084854b00041cd429f94c2018a14dc29b00430084745429b853604b4564429b93722b2455a8b650e2a2b043878ac70df620b43f88d7306ee05d454d829b03be2b2c10b8f5322220aa45408ab900c602ac0c98a6485372ad41d283d30f6a2b043f88377158e35cc54d911115022b24977818914ca0ed40558ab883ef05d45b240b190da24c42e94085885a1c241768a2b12d6359a03bcabd00ee2adc560842d0a8e021454d8ac900c61edc14d8fa515021adc0d8823703ee02c455f41f7905a02d45e685eb1af5)) (q (ReplayFast.packedGroup 6 0x95a020cb5301521eca01fc02d0f7220b40b6402d805a164c3dc882d189500b62c987b9005a20b43ed803f008201ee0df806b8fca011a020c593105a154400a8b3b15ea2acc54c81f5160e01047e9894f118e31741174041905a349a01fc82d0b261ee42c481270c72058c8bc402d8f72038c41686a90f72164c308802d007e16042c191d50bda32f423d8019008218e40dd8c410ce62e5415787f6808314bc273806b172900fe3dc85930fb6047c41980150b26011c8478f5c802b008c00a8823007e1ed402087db069205140ef87150c7a029c91d8084807f208c020803f00f600540a58bef0bde4f7436087b5059a175400080ed161101ee0a588230f6a010400a87db17de0b344078f5f138a0fdc0b5403f802a01049ee86c110461ed4166803f028a077c38a863d229648ec19f818e807f005402093dd0d82208c5f787b5059a00fc2f7807b02024e9c057407b8082208c707403f9046010400a8bef00022c740008ad3002a01049ee86c300022a2c01f8a6d002a01049ee86c115ca1ed4166882310660d9403d804715462bdc1bc8d01018a23144458ce3034205bc0c6403f802a01049ee86c100022b9c00a936b1066011a00ac0150082208c01f87650ec6022c042c33f02aa004201fc0150082208c9ee80851ebe0b7401f87550f2622ac008403f90461ed402087db27ba00fc00a82a50da60d1c0f0818e810b021400a403f802a00fc042c33f0ec2008a01fc0150082208c3da803f045a1f6c4768f6510260fe429289c4807f005404a82dd070a010441187b5000223b47b28085019a02740238c2b02ae2c74545803f154902760a28022812b208c7af40158f6a208c020801527ba1f6c1a0809d016202ac04a40b18cee0e74369409d96e6010400a93dd0d6a000458e87b5104623b40008b210f6a208c020875127ba1f6c1a086b5117e02741d28d7300022a2c0008d6b119e2e449278b1e813b1ed441180ff0b21005600080ab163a005441187b500821f6c9ee80ab013a0d1c36980fb016102760008aa5002a208c3da804127ba02ac07f809d0d92062408085d50bde011c0ab8179000220d45374101902a452c0c7409d870a005441187b501fe011c0008ae715162b4c1d4930a802b008c41187b500821f6c0428b730722135400883c9069a203c2f783a527ba0e1400087f10fda0ddc37d8b6502b606ec0ba8639094212ac2b1813315f203ac0b88015013a04040008e991549040653f8a2513ca0cd466d84a681ff204440783cd067d03ee1e483cb00220cfc020852707f23522066c009104601043da8751014e04b41ce88bf067e203c0c7820900961c743b54041808202ae97780228083164c0008b0900022c742d4800115ce11742c985ad000203ec49788d30082011c2d680011d16052c05540418082164c2d485ad000203344ac889716122c74573845d01f704842b640cd81620f3c1e6801110461ed419f880f0eaa1cac02085a90b264a4c2d480410b2602c41e688230f6a0cfc407872b0002033407d8ae4819b010405883cd10461ed419f880f028a000439580cd01fe333c59e40ff9e1a2c7207dcb1d199e2c22076c001012a2c840908b1f1a8a2b9a066c5a905c5022e411808a8163077c01140ab95a63584537408b842a0cfc7af4041904601042ca833e810b16a436693dc81033f7c023407f8f7e160c03bc7bf0f5a2d5c09b405d8f5237ba025c82d1361011e13781d5156a012c02386b5156e022c55c839d158e1aa4560807705362afc04286b71502269c51689ed038201741d988e912da440c39e80bc80bb012c02386b501162ae455b86a9158210b403b8c0c808f012c3db805d00fe022c55c804714ca020455d923300ee012c33b8a2d13da2a6c0628d0d1232248c5bb8c8d111a231c19b90b7138204544de8dbf039621c412288a081030174023839d009602043db85971fa211c441d80a1009a0d1c64b408181562b0402e804714ca022c55c804b0f6e2adc0408a9b126603a454040818102012a055c05d008e0e74563804b0f6e30dc55f80ab156e147403f83610386012c31d808b1796079c0238a65156e2a040218ab90f6e2a6c2248dbf03a6230c3508cbf203902ae6e0837b068e013202ecab5008e29940458ab900961edc02e8abb057e2afc4cf882d0b52008c9f48ac1015635cc54d405d8162011c1ce804b0f6e038c02e859708e202840268255039e2f9a02ec04700961edc0718abf0162017455a839d158e299403b8ab71c76250c42a893b123a022c55c8acb042e1f8c8438ac51502002c1a08ac11f8e2a6a058c04714ca2ad41ce8ac700ee012c3db87dd0fb220b440c8abf1596085c0d781050b2e2adc0278e3b1276250c4668855210e0fb454082e11f8609aa023c39d158e022c55c807700961edc0238a9b0c122f4c1a1847d15761f7455b85ad157e147440c8acb139a492c49d93e9123a2e8c560404780961edc156804700961edc2cd87d710322b2c05880ff0a7a3d4a058c04b0f6e166c3eb881906a203bc185839d158e022c55c8077156e1cfc32180c7158210b455e8101177204e42298c0b03a1011e02587b701de2afc1ce8ac701162ae403b8abb008e16bc55b80ed0a3a2b042168abd0a96000460480b11595011e0458ab900961edc0778abb156a2afc18587dd0fae0d2c40c8acb0bb231940118643019a) (ReplayFast.packedGroup 6 0x17249cb80b080931b0402480850046027631e8d3b0e2a278c33683190ded01ee360882d132601ea042c0850093002c016c00900d5002e005802d0d82008c31e80490cde027400493451649027654c839d169a002c01686c100463e0c4178ae105de18f4024866f03ce19b42218ab3086203fa024c02d00871c54011402d873a0754570800b0196168c59d802d16862a640218ab3169a008c1778049129e256c6e886fb013a011c6b7813b0e561eb45fe80d6813b010c7ef404995322cec0218ab3005a2d0c0ea8ae1169a07d4457911a805b010c024802323ae002c35a87b7005a3e8c23586430086499404b87b2805b002c35a87b70086008c321802d0f663f7c02380f1012e11ac167402d8196035c3d8800b0046190c54c802d008607545a6809d0d6a1edc7ef8047050e04a43f58faf0dda1014379844103ca137c34c8de88197010c024409d95c22acc59880cb1f8229f459280e7008e0de40f688e91f19012608d92648087002c021809d06d6012204ec47d073a0a32024c043005a002c23e8b251662012458b404383aa2b84005802d16622a640218a7d00120a2c10b88cd11d20e748438b4c80872c9411880628017075457080431566027453e802d16622bd40058b1715320e745a680e1167647440248f5081c30e74011802d169a010c559800915c2027453e8af516622a6431e87150166050c1418239020a1aa4468828a8167008c059822a8087027418580431366027e59280e700c602cc01140438046038431e8a99013a29f41858af50086002c07e86fb01d6243c457809f0f6e1aa4139866f0436398a075c09d14fa00b45988af500162c5c54c80eb169a14741ef810f1f5503ae54c8af5013a29f4021800b01d62c5a07ec0e115322bd404e8a7d008600b40058b1701fa243409180eb81d60c5c15d412396622d3428e83df1f561c54087c10f168503f6070863d06162bd40168b3112e603f45a68b251ad21c54395933b003903f6070863d1532027453e830b00162bd4386835b13c61bcc3a3809e81c32bd454c809d14fa00b459d81f501c103ae229845d068a2d0a070cb31073a355c5a68ae119ae474445690610209027e0758b42813b0e74016809f02262acc54c85a700162cc457a8b17169a008c28e81d515c20bbc04e8b43044a11740708b3b0c7a1c5407e8673003a10847a889da81fb2a6457082ef03ce278c12486f311521cac4b680fc81c3089409d90611bd90276011809f02263f7c023809d1649032629c855d0ab2036c063cb651f31027632185a70a6e366c10c809d26f22d9479d840f012d027e583800b021a00b45988af5162e2a6452e89d703aa2b841ce8b4d004608ac0288b3b000a2c940738047042e499418580a30b9a173c0638c79181207cc0cf886510fe032404f8d5f119e233470e88e902b22f8488140c795ea2a645708b3114ba275c50e88cb11ce241c4b58135147e0564881822108b209a2051c54b1232247c6048b77197e24e46af8a3f0ace36ea028c6a90245002e028800b01c22c1c6698ab30a6a166c0168a99073a0fd45a6802315c20bbc36c8131168604cc19d813b167608f4063828f014504ee11281f51f2e3f92099cae1008e0de498e413195320fd4570839d169a0bbc0118cd31566166c01680f903ea04c407fc047042e03fa098c64307ea14d42cd87b906764a140788475217630bc167819b0fa229a4101813b134a036c5b240e18a8e008c59280e700c6033493240a3818e1aa431e8715073a1ee40c3801b0145002e0ea80e1005a2a641ce8a7d15c22cc40d78b0715ea010c52e89d7143a2d34011851d00162cec00291d11f56241c487890918f2302444688af10aa25b40f98ff51f2604640bf8d9f19ae421c07e809f058607ac27c8fe8820f2cc46608b4c81c30384005802281c314d42c687b901c242ec140858281c314d42c691791d3e4214070840d0046190c94292b1164900b6016839d169903e65598b3b0d5205942aa402d805a042c59d40eb93562c5a016c77300461b640988af51532014430889d7143a20b442c89b90fe235cc0238ae106ee2acc17781f51eaa230c45e8c83174e311c5bb88d511ce0ce466b824914fa16b40168217162e357c10e822107ce03ac07c81a102662e044248175112622d41d1817b0522057413a8106827310843278af5050a291c395875d24b904de4dc80228263012c2d4882d025a2c92097c72b00460a2434d412986da09740ca82d90d3901ee09485a90fc24fdc00a87d700f61a5a096ca0300c504a609485290b524db43d141298b521f843178639025e3d342d489b10fae1ee48c5405d905a0a9c02e813102a5049e416805d0fe204b42748e8e823f1b0422282b302520602087c42101c504263db8b75033a2dca082c043035e1474445890d02323eac05c8d5c820314245ba40ff86f2432a07dc59f0ea103b635481c281c71aa47b640cd8f72190c759836702be132423a8847030902c605886830b8a172428280108163053c5d540af8efa1e1c14a82bd05e102ae22286c10b4612dc25984fd0365027613380e6812b1904158408b85fe0a0c65b8c410e4a037c1658661064e1eca042cfdf01ce011a020c3e51b3d00fe4168535005a164c3dc803f14be160c2f88c9f1d3d00fe74f87b91f3600fc29a802d010a103485380e100d21a1c02040858b26)))) (q (q (ReplayFast.packedGroup 6 0x1adc3ac8643004d00be6dd8ae6804f1edc34d81010211007e007801f006221ba007c02714b2003c5128043148207540118a4d00a6288414f82190b4e00bc7d787eb20d603249b880d080a7014c51e8a591482010c0118a4d105a29140ea8a31182a0ad2029c02714b2003c512802b00e9010e013807514b1009e15a8a59008628a4004802680872964048800f144a1adc3db80870112014c0218a3880a728c452282b5001e289452c81b70056288460a8a3c8087003c5128a5901221adc3db80891462021c52282b5011e024c0298a3d013e187c4a188550085014e0078a2514b20234039807100de015c047805300aa005c75183510e7228d4510842d018a2fdc7cf811881230ad40078a2514b20244046808f06820d2c1a38a29144228c41d983ed11d2221c4668e09147a00ac0728a3881531584223843f1d1e0a6204fc5d90569003e52c82b500de01c402a807300a6015c0078667073a295439a900920bd01d60318a4080a338ac1f6400f801e008c52c404387664d9a013c7e51459003e0138a491f06003c518882f14b1003e0138a490c86003c38a83dd008632dc69d87150cda4f9c2709362808709040078027149200f47c186430e2a19b469d809d13c6000477e86f30dee0ad43a3875d09c21f9441e8011145a17ac119835d23c500f67c187151a76190c3db8819008602744f1803d16fe02a4024805080871edc32187150cda34ec004942306e900f638a8d3b0c86278c379875d0f4a1edc32187150cda1a8424881a6804f29643db81d51462009c52a8091011e00f40048a2d00860fb41d682b48087003c3218091011a23a447588a91c3a09343cf905e807b29640ea8a31004e295432782410122024c01e8c47115223ac4b68eff20561e1a013c39d14b1003e52c86af14aa015402b806f00e201cc029800f0e720904048808f004e28a401e88a7115a311c4548c83127e23ac4b68d5714623d54516833b10b22064021402794b21abc52a8091011a009c10d824d115a311c454893f11d625b4048808f1aae35cc5188819105a010e1f6905f11361fec002402794b21ad451a86af14aa190c0468093004e22b4454890d12da12342298ffd0e56417a013ca590d6a1abc52a802700aa015c037807100e6014c007873904823f5c03a804303ce027c19640438d6a1ec41b380b3197e24f48ac8a450fe220643e7889b000a010c08740b385fe28b451a808d0126123422983f101471f9400240758d6a28d4321808d0126028c3d882ff06ce0c74516807517ee1234210842d08a628e47fe841f0abe1b7c3e787ec80eb0ddc487885500ea024404783a707cd028e35a81e70d5e295404f832b0fa235ca04fca350c860244046808f012602e404f8bf7091a10b4328845314723ff4089872b14421e045ff8118813f02e4046808f120e243c604888d0232288406e8fd9147101d61cc8a308087190c23a86a50afa098c2c140278f6e2962007c6a914b1002e636806c800f052405840058016001c002810b004d00160078b07004e002c002804306820d2c1a38ab314fa2b848688379037e2b2a021c00b00861adc03a8027010f20b43ec4075801e092a021c22b001f2c940078b3b0086002c0138075003a008a03ac20104160942007c0271c2214dc2cf864f0046421405a92e5204e4c0c0078b1702721bec202825a804f002c013802300ea021c0db809901f2193c0038b2526f24214121408780ea008c013800b010e2cec36187150c7a19bc3368201041610fc22380d701a9021e0438075073a008c013800b0c9e001c592853726f242142e185c925ca3c8c0a48bc7018e0542043c0750056002a03ac027024a002a013c39d004e008c03a87d3149a2c9203ac0750f6e002c01181b1004e168c57a8b310b4e29f40ea8ae1013e06bc35b804f0a8e33848a9821b01ea2c9419b80d311a2209c873893f010d027e00580750d6e1edc01385a30b4e013c1a08b6b0046035c0d8864300122ec405f8b2480eb075401385a7013e01d4559409f964a009c0118d730f9e1f142d185a7009e151c6708b310a6e3c7c011800928462cec565800b06822b8453e823b059235840f380b91196425c63c8ebc810f175408340278016001c0ea811b010e166c04f88e9162e0c2c5708af5160e2cc4005824113ae287452e839d004e2d3401187b70d6e190c59280e7046e2b2c05987b306f247f459d8005036a3ddc692821b1f6e0fa448880a3026a0bb42e688cf234a43e465f9012813f2bd404f823482372acc592800b00c6039c3db86b7004608dc32188d7176202fe1b384c9204e06e2043ca7d160e03145988ae1035e065c0f44075968629f459885470b1a168c0f18ce115ea1d9c49b88e51106241403a808715c206bc6928acb073a008c08385d511223d4203ac45d14fa2cc4005824113ae287452e81d515c206bc6448d3f1a4226a418680bf07de0ebc1d8807516b622ec43182f30a2e136471d40e18992025a043c22b0a8e168c6708af50aca2d0c53e800b068e120c22e85b30ece22f44828313061e0ddc070883905ee021c08d83fc81c302e45988b4d0a3a121c21080e082370b740b0401d8c7a0072087c5d9147903fe0008a0081fb05441b940cb8c7a032c00e40eba04e060c2e140e1a12e2c92054c5370f66075c054906a81970804105806d028e3082042c1c502a2) (q (ReplayFast.packedGroup 6 0x231c42a893910a600cc58480c5136a2e941f08d0080672b4c02186cd1376091c1068b19034a06bc13d82c10c4200cc02b40138282004c00dc82f15a5004e0a08013002f20640024013802600247a9401380861fe40098017151600e400d927f163900e600b804d0091006e31d8013002e00e45458aa5028220b458c8043000e2b9c00d91030f6625d442a904f008e03b404b40398086008c39a8b1d0d520272009c00700722c7431d86a900261cac0118ee90e2a04ba009c039163a1fe40a0882d1ea22c2458c8007007a0f7413d8dcb12a2261c22988cd18b2004a01ec039163a1aa401e80228073010c02e80430e6a19dc3fc8141105a3d445848b19000e30546e58a6f130e4f7c4948038815708b401140a79dc22c8a04ccb230132027e011801506763d4c00240999646008c19d8b2315a6001c7a98047000a0e9c0538d271646008c6b98aa506f23e0c58d80431632001c8888a8b004e2c7404c8af91fc229bc2a88edd1612027c57383910e56294a04ccb230046009c58e8b19000e010c015861d1612027c57383910e5634ca03dce9f22f202e49b08264809b00ac1ce807b01560264026407d80fa1572056d2d516c9027e0038183002248c47af4099823e02aa014c0290ce5018629b80b0804b011c0048aa4800f0e7400387b5000a2c847a987b916121edc58e802521823d44770873513762b4c13d8dcb12a2261c2308463119a018201ccb1d1a0a2b9a019c3830359009609b8039000e2be404c8025000e1ed400287b915a62c2413d882d008600cc552927f15163b740578a6e80671ed40028007105a00ca012c025000e00e404f8ad315f2001c53787b5000a0ecc05680afa2b6251a056c0070f6a0014016c02d154902262168bd10ca60a74044409f8f72001c58440258f72001c584800700722be40038ae7013e026445880250f6a001439a80070c2202b4037c9bb00de2c6a056c6c306fd027e00387b5000a1ee43db839d004a2c7456983b316122a2c39a82251ef237aa02ed27f151500e61ce80390b3e1ea42ae882d024e1fb43f881f700b900e62cf87a90aba20b43f880390fd902663db80071639003e00780ae806300c4007817c8127003c01880bc8123003c11f408f8062003c14b408d8062003c07b4089801e07e2040c00f045101e60078031058901d600782c680e7003c07940718062003c87c406f801e13fa035c00f0ba1018e0078c7280c300c40078e0480b3003c01883b880af00c482e405580622e02029c031001e2d6a027c00f006221b2020c00f00b100d60078864803b003c431400d801e3462003c0070f6e015a003c7b90f6e003400e85a3006a008c3da800500d6001c01b40358f5231b200ec02300821ee43db800d0f561ea43d38715003a013c0328ba101d6130c036803501be081c0298147037a308201ac7b90f6e003402087a90e2a1e9c0278ba101d6130c032801d006a01b43da82110102439c0a4836f0e91013e0208715003a1ed43d5820b041e0a8c10282af16fe03f4040404b80d60012020c7b90f6e00343d487a7073a008c52687c526f2421412c85c90e3a0362003c3970f561ea40034037904e01b201ac7ab0f52032c1058201037a16fc03682a1016d00ce6b9827c8063286402089fd006a00cc01b8031140a0cdc46888970ade1764031403180e22834018804b13e900c602089fd01fe287402a8483006600dc0188a050bb24162018c03113c2013c2d3882d14062802018c0ff143a013c02089fd006200dc08680610baa17645008a051c2214dc15484210916243c457906d00aa013c0388a0d0f6e00d401880fb0b3e27c404c8d9f13c9018601b8041139d013e02089fd006200dc4fc806f00aa01c4506804f13c21aa43db806101de2812030c071141a01044fe8031006e147403084890842038c07f8a1d0fc61c545084061806624146468e2500c5013e02089fd13f2120c0188037009e27c4030806f80de2822030c10d13f201044fe8071141a1edc354806113d20cf41af85b30aa9013e241810d009e01044fe89f900e228343db83dd00e62824354806113d2040c03c8a1513ca02b4495909280c300c401980c5022a01844414073808227f44fc8031006e01be216848b120a01866469092808301c45068035006200cc01b8073141201047e889f500ea278403789f10112279404689f9085a122c487888d115e3e4c6cf8a05142a164c030408d80de27c403a89e1011227940388a0d00823f444fa8073006a00c42c685351916285401f8d9f140a0414456408980ea27840388a0d00821edc01a80310066000c35b89e91f361c5c4fc406f80e228340208c3d00ea27840388a0d00823f444fa8073141200c401b89e500de164c2c68a0513f210b4631848b13d2241c19e811d18f2285468e8a11019a2802037c071141a01043db8c8513d201cc84f806f114901d60388a0d008201cc5048035006200cc2cd82d513d2022403a89e481131adc1d5407583ea309a020c071141a00d40188033073a20bc50a89f100ea0d4402089e480eb0e7450a8071141a2804011864302e620bc4f8882d140a00c401989e1035e3da4487888d022d01ce5008071141a1aa431d8173038d01c69ac895b11a60532037cb770299018e07f8a1c80af018c2cf882d025901561ce8a1480a707140a380b680872c841ce8b22804f) (ReplayFast.packedGroup 6 0x3404b8084801b00343f58064802746642ae855901a2036c22386410d25000e0738002801f147c0208916801b14dc61c814921aa038403040099646000e011800910321fc41ce8b2100062a2c0068ad305de002440c80131636001c1bb800f0df61c6c7478aa503ea2134474896d1bb1003e6a58008801b002440c8016801300fc00280430026000c5458b1b13763d4c00480a7154a2b4c13d81f505de017c1bb83810fea1bec32a8945129e31e46008b7710aa25ac65691290125000e0078005000e000c5738a2314de00cc58c800d0d6e0754569839d182a2c242cb8ea308e201fc03b80a12516066c12a860b0a1a4432007c00700062b9c5118a6f00662c6400686b703aa2b4c007802515f1000e006802703aa2b4c0198b19001a1adc00a835714de06bc0028043001e2be400185cd0b9e004c58d89bb04f6006c2ee85df00e20144018401b800a075413d8ad300662c6400686b7002a0d5c53781af001e2be4021851d00262c6c00387e30c3e2c7c49d89370c8624246008a3f1d9a1ff200ac005001e2be40198b190086004c58d842d03aa000c2e6800d0d6e09040038b091ea21f8c58f8643005a147456989bb04f6005449b88e5117a24140479173025500566008c8d0ffa3b342b4400d8086003c57c8013000e2c74017800d0c2200544cf85a90b26001400f8ae6801b00bc58e81d515a6003c57c80071632006c5738a2314de0034012c7f9103208346c58b0901062a92006c00715ce288c53781d515a62c640078af90482004c58d89bb000a00344a6894f1836222c46387e500c60092006c043000a2c640078af9000e2b9c5118a6f03aa2b4c001801316360e7412089bb001a2a941a08ea30079003639a85cd0b9e01cc24d898700f2003428a861303b21d141db804e803707545698043001e2be400185cd0b9e00bc0098b1b163a09044dd851d0036206400282fd0e6a2c248da83570df61c240488a6f0fea01e41bb8949118224246da8bd1147e32840e58457005500be021801316362c740ea8ad3001e2be4001824113761b34573842d00662c6428e85cf0b9a006c40c80050e6a46d437d870901221fd403c803506ee252446089091b6a21745e88a3f091e32840e58457008a00ae04490b500a9007e584873500dd006e0ea8098802f39a4011400f800e003c5378a3b019e003c537804b0d922c840db8b1d069600e400b800505fa00ac5844017801e29bc00388191475003e00b802f00262a9458d8007002e1874573801b163a00fc0868003048226ec1ce8b210a3a09c45848767003e25144b488bd1106241424d935d1c321084211800f017202ec0608561001a035c0e48054801f26d418981ab0ca2003a00fc1af0a3a043450f8767128a24dc472888309364d744d4861f058234fc08b85db003d006e00b803f0d6e30f47cd8ad300922c2200bc017163a00ac584803f0036012660a80270009005e0158b09073a2c8400b803f05fa00e41a38c1515a500fe58c8033905a027a001c013000e000c57c80490c3a28ec5738a6f073a2c8401986b7163a013458c80150b3e00fc00287db16121cd41a38ccf04f64372026c0330d6e2c740018af9000e012430e8ae7073a2c8451d8611009a2b4c1a38c331612117417e80051cd2097c58f83a50242385a026c00700062be40248a3b14de187457380330d6e2c741ce8b211c7606bc49d888700ae2c2417e804d0009015e35b80070c3a01ea026cb211c76250c42a893b1b6a333c3958b730fe20e94174403380062be400380490c3a2b9c0098b1b073a2c8451d8a6f00662a9412089bb1f361f5c3ec8b090b3e0d1c58c8ad30242305471d80051276252444388cd1252087c6448ba51a5642dc19b8b1d01760e944d0808d163e1bf46764049873a0122025c007069609b2024c00315f22c84416802b103220bc58c8b09000a2b4c60a8a6f069606dc01c82fd163900e60038ae71d063a32019c02f00122064025402f9ae6008a001c02f1632000c537801316360904003804314462b9c2168033103220bc0028ad300722c741a8854b1ea2318201cc013027e2c6a019c00314de001c5118ae7008600bc58c80131636064c2a88b1d1cf22c22017c00314de001c2d6882d223d000e0038033154a0d040018b19105a021c4c287db05ca0642001c033154a010c1a080131636001c0178003192e066440c8ad3000a00e45738597007b30545844039885a3e2471d402f80662a940048047014600cc552834100722c247518ae7005e1754021824116ea1cac055851d00262c6c2168b1d13762b4c0d78e3b191e46d449d80c30e0e25246da8daf011100e60178b1d0c22010c0198aa500262c6c00385651cf23d4413c8ae6805f2c740198aa50012011c02180131636001c0178b091cf22b9c4c28819014500be58e80391276010c0198aa506823a8c01740398086004c58d8033154a002402383411376252448e890905262c247518ae7085a2f447228a3f0ca6079c05c80c308b61bec3838709065e007409e837700b20d3c5694027804e008a019c0c500262c6c0198ae71c8a248c60488c7127200e456980431c762c6482391588073004c58d80c500662b9c722891f174e001c20e8b211a3a2c7c1a3810d0a8e30644dc85b3014e016c0254033800e1b3407480c500262c6c5698d0d1232248c6048b77111a))) (q (q (ReplayFast.packedGroup 5 0xcec022870f0fea3ebc004c05d001200b403781f0800f000403e800d000a004c00385a1007601fc0568fda8027001c00280830076168400985a1003e032419d8c3916ca3ebc02e80a1080a0342009c00d0ab2004c22386651fb5001e00a8007008e001400b80190079005e01a80330b3a38244658c830fc6010c006855d0172005c0458310802f408c0128175072a2d4c00b4025987209dc0338016802b00544188f47004100560038051000a00640038033007e00f45d280f51196233c46888cd190632fc44b88e901321f8c02180151df6009401d4015800e00d4020803f008e0124011802706ee0fac1888015022210ac04d4027800e00d40238c390fe200a4013802b01720de40424029801a00bc0399085230e01da012c00d1f5e028c5e18e97202a002200cc00d0b12018c8118076802b0fa41f581a300e1002e03981dc800f0094052807b004a001c2ce801500320e7c1d0800d0015006600c83671872037c196832903fe012a003c07b1ae60094003802701be30e41c98e8f001a01740434027801a15742b08623210a015a012c02500f635cc0008044804b4644002807b0e1e32dc01d400785060094013800701be31049b187f5088e00a2052c00d260902662f0809880e306a403840a3801a0284811800900ee13848c340a1801a15742b0862309c2015a046c713011900b603980a10e2200b2050c05f0c921bc204fd2e3080a004402d806900ad0256030840501290276378805d00d9026622c856e812b016c030806500ad024e0168076811f059c035408d80ca0042045c3790055022602d805680f7010c000807a810f015c9528008810b0c4401a40838fc6010a03fc5a518d901f6021807b8fc6001203cc77f09ae1e12012c283004900262e4800880ef1714004407382920022037c14f001101a62f5800880cb179c00440638bca0022030c4c70011017e264800880bb130c004405b838a002202cc53d0011002e2ce800a80af170c00440558b8e002201dc7e50055000e001803a80a3000c129404d800649ca025c00306a5012600189d2808f000c56f4045800620f2021c003168d01060018b4a807f000c579403d80062c5201cc003160900d60018ab08067000c53d403180062d02011c0031671001e1c9808a8007000c02387e500020012001c023000e000a000c001001100be86a8008805b0544004400d8a6e0022003c009000e14dc078800c8057011c5644027812a0092002c005169d00962b080a9088e19ac9b1401f80d2168406d85630192112a00bc0d7014a005a00ac0d7014a005200dc3c303b5005e06b85590aba1104150806c802b035c03e400d8676) (ReplayFast.packedGroup 4 0x1f40018045000a0cec01d4003800e20c4001400780423d1c001c005003e000c00a807c8007001401d8003002601f2001c005003e0124023803d004a002c0018987119a36d400380170061001e008807c800700d4003803900460104023807d00060044018800d0bc2118c71b400d8092004401884830c22003c46589530019003e4e88c791812320c24d8fb1003a0b9c007896d1b6a0bac013842f0e0e194a013c06b20020202007c079001d0076029804f003a02444204025808201f439a80110061005e6c4800d85d601d2005c07d072632dc0068c390dc2002a006c39305fe32dc61c871d00e60034341808c800701f400180290009000e001800500fa1f94009802a8007001c01c803f007a008c0018041000a0124308801700621cd46678a5312a61c243838c090a96023c2a7401780fa001400f80118c86009c012806900ca09fc00b8011072e01cc14286830df2017c04b40258eba1d6c0128069002100a600a801e801f003c3c240278c86009413f800c804b1d743ad801100de015402e86df1fb5007e3f2829a802f2d9404e400d802e017402f8faf00da003400cc07304ed005e5e38088802b18f438a80950fea027c02e8fae8027018c02c801300ee017403980368027018c02c8056801b016c049400780020134003807d001a)) (q (ReplayFast.packedGroup 1 0x1c61c801900b5001e001838d0fea30e4017805f00c21b9c04b801b2265000e000804d000601f4387800700fa472c001400780ba0024202805a8007) (ReplayFast.packedGroup 0 0x7b0002001401d8003071a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2155660 : (runProg 6 (evenMask 217) (s2155660,get4 s2155660 0) p2155660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h44 h45 h52 h58 h59 h61 h64 h91 h110 h122 h125 h126 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2155660 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3243,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,(R Z3961 u45 45),Z875,Z875⟩,Z1637,Z2425⟩,⟨⟨(R u71 Z310 71),Z3425,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1041,Z4034,Z1041,Z1041⟩,Z1798,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z507,Z3641,Z507,Z507⟩,⟨(R u121 Z1251 121),Z4118,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z1994 71),Z2757⟩,⟨⟨(R u7 Z697 7),Z3875,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1492,Z2219,(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3295,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z903 27),Z3979,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1693,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u1 Z379 1),Z3501,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),Z4052,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1837,Z2644⟩,⟨⟨Z561,Z3713,Z561,Z561⟩,⟨Z1306,(R Z4136 u45 45),Z1306,Z1306⟩,Z2034,(R u126 Z2793 126)⟩,⟨⟨Z739,Z3906,Z739,Z739⟩,(R u126 Z1526 126),Z2262,Z2909⟩⟩,⟨⟨⟨Z141,Z3318,Z141,Z141⟩,⟨Z951,(R Z3997 u45 45),Z951,Z951⟩,Z1730,(R u121 Z2523 121)⟩,⟨⟨Z433,Z3566,Z433,Z433⟩,⟨(R u7 Z1124 7),Z4083,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1883,Z2687⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3763,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨Z1416,(R Z4155 u60 60),Z1416,Z1416⟩,(R u121 Z2106 121),Z2819⟩,⟨⟨Z787,Z3924,Z787,Z787⟩,(R u27 Z1553 27),Z2320,(R Z3050 u91 91)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3372,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z996,Z4015,Z996,Z996⟩,Z1760,Z2573⟩,⟨⟨Z468,Z3603,Z468,Z468⟩,⟨Z1163,Z4101,Z1163,Z1163⟩,(R u70 Z1938 70),Z2730⟩,⟨⟨(R u6 Z647 6),Z3805,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1459,(R (R Z2168 u110 110) u122 122),Z2847⟩,⟨⟨(R u65 Z835 65),Z3943,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1590,Z2399,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3247,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z3965,Z882,Z882⟩,(R u1 Z1647 1),Z2431⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3436,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1051 u69 69),Z4038,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1821 u44 44),Z2624⟩,⟨⟨(R Z525 u91 91),Z3654,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R Z1263 u91 91),(R Z4123 u45 45),(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u71 Z2002 71),Z2766⟩,⟨⟨(R u7 Z706 7),Z3884,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1508,Z2250,Z2886⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3300,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z911,Z3983,Z911,Z911⟩,Z1704,Z2470⟩,⟨⟨(R u65 Z402 65),Z3510,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1095 70),Z4056,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1842,Z2675⟩,⟨⟨Z567,Z3719,Z567,Z567⟩,⟨(R Z1318 u122 122),Z4141,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2048,Z2802⟩,⟨⟨Z751,Z3912,Z751,Z751⟩,Z1536,Z2266,(R u121 Z2937 121)⟩⟩,⟨⟨⟨Z164,Z3325,Z164,Z164⟩,⟨(R (R Z973 u28 28) u52 52),Z4001,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1741,(R u121 Z2531 121)⟩,⟨⟨Z442,Z3572,Z442,Z442⟩,⟨Z1132,(R Z4087 u60 60),Z1132,Z1132⟩,Z1895,Z2691⟩,⟨⟨Z616,Z3778,Z616,Z616⟩,⟨Z1420,Z4161,Z1420,Z1420⟩,Z2135,Z2834⟩,⟨⟨Z792,Z3928,Z792,Z792⟩,Z1569,(R (R Z2327 u110 110) u125 125),Z3086⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3378,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z4020,Z1001,Z1001⟩,Z1774,Z2583⟩,⟨⟨Z473,Z3616,Z473,Z473⟩,⟨Z1174,Z4105,Z1174,Z1174⟩,(R u70 Z1950 70),Z2738⟩,⟨⟨(R u6 Z653 6),Z3826,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1468,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2854⟩,⟨⟨Z847,Z3947,Z847,Z847⟩,(R (R Z1609 u28 28) u64 64),Z2411,(R (R u61 (R Z3129 u45 45) 61) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3259 u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z3969,Z892,Z892⟩,(R u65 Z1675 65),Z2435⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3446,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,Z4042,Z1057,Z1057⟩,Z1827,Z2629⟩,⟨⟨Z538,Z3661,Z538,Z538⟩,⟨(R (R (R Z1292 u25 25) u28 28) u58 58),Z4127,(R (R (R Z1292 u25 25) u28 28) u58 58),(R (R (R Z1292 u25 25) u28 28) u58 58)⟩,Z2011,Z2782⟩,⟨⟨(R u71 Z721 71),Z3897,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1513,Z2254,Z2890⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u126 Z3304 126),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3989,Z925,Z925⟩,Z1716,(R Z2483 u110 110)⟩,⟨⟨(R u65 Z409 65),Z3517,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1102 70),(R Z4060 u60 60),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1848,Z2679⟩,⟨⟨Z574,Z3742,Z574,Z574⟩,⟨(R u27 Z1339 27),Z4146,(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z2061,Z2809⟩,⟨⟨Z760,Z3916,Z760,Z760⟩,(R u27 Z1540 27),Z2270,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z190,Z3335,Z190,Z190⟩,⟨Z979,Z4005,Z979,Z979⟩,Z1745,Z2560⟩,⟨⟨Z451,Z3578,Z451,Z451⟩,⟨(R u71 Z1146 71),Z4092,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1912 6),Z2695⟩,⟨⟨Z625,Z3784,Z625,Z625⟩,(R Z1424 u91 91),(R (R Z2143 u44 44) u58 58),Z2838⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3932,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R Z1581 u91 91),(R (R Z2353 u45 45) u62 62),Z3096⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3385,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1011,Z4024,Z1011,Z1011⟩,Z1780,(R Z2591 u122 122)⟩,⟨⟨(R u27 Z480 27),Z3620,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1184,Z4109,Z1184,Z1184⟩,(R u7 Z1971 7),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z670 70),Z3830,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1478 u125 125),Z2197,Z2858⟩,⟨⟨Z856,Z3953,Z856,Z856⟩,Z1614,Z2415,(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u126 Z3291 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,(R Z3973 u60 60),Z897,Z897⟩,(R u65 Z1682 65),Z2450⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3486,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1073 6),Z4047,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1831,Z2639⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3707,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨Z1296,(R Z4132 u45 45),Z1296,Z1296⟩,Z2023,Z2786⟩,⟨⟨(R u71 Z729 71),Z3902,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u126 Z1520 126),Z2258,Z2899⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3308,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z945 u91 91),Z3993,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1722,(R Z2487 u110 110)⟩,⟨⟨Z421,Z3546,Z421,Z421⟩,⟨(R u7 Z1116 7),Z4079,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1852,Z2683⟩,⟨⟨Z578,Z3759,Z578,Z578⟩,⟨(R (R (R u27 Z1347 27) u28 28) u59 59),(R Z4150 u60 60),(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R u27 Z1347 27) u28 28) u59 59)⟩,(R u121 Z2098 121),Z2813⟩,⟨⟨Z777,Z3920,Z777,Z777⟩,(R u27 Z1545 27),Z2275,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3351,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z990,(R Z4009 u60 60),Z990,Z990⟩,Z1751,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z459,Z3594,Z459,Z459⟩,⟨(R u71 Z1153 71),Z4096,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1923 6),Z2700⟩,⟨⟨(R Z632 u69 69),Z3791,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1449 u25 25),(R (R Z2164 u110 110) u122 122),Z2843⟩,⟨⟨(R u65 Z828 65),Z3938,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1585 u91 91),Z2388,(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3405,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1034,Z4028,Z1034,Z1034⟩,Z1794,Z2613⟩,⟨⟨(R u27 Z490 27),Z3629,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1210,(R Z4114 u45 45),Z1210,Z1210⟩,(R u7 Z1978 7),(R Z2752 u125 125)⟩,⟨⟨Z686,Z3861,Z686,Z686⟩,Z1482,Z2207,Z2869⟩,⟨⟨Z866,Z3957,Z866,Z866⟩,Z1620,Z2420,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3244,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z876,(R Z3962 u45 45),Z876,Z876⟩,Z1638,Z2427⟩,⟨⟨(R u71 Z311 71),Z3432,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1043,Z4035,Z1043,Z1043⟩,Z1799,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z513,Z3651,Z513,Z513⟩,⟨(R u121 Z1252 121),Z4119,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z1997 71),Z2759⟩,⟨⟨(R u7 Z700 7),Z3880,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1493,Z2220,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3296,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,Z3980,Z905,Z905⟩,Z1696,Z2467⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3505,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z1089 70),Z4053,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1839,Z2645⟩,⟨⟨Z562,Z3715,Z562,Z562⟩,⟨Z1307,(R (R Z4137 u45 45) u60 60),Z1307,Z1307⟩,Z2038,(R u126 Z2794 126)⟩,⟨⟨Z745,Z3907,Z745,Z745⟩,Z1528,Z2263,Z2910⟩⟩,⟨⟨⟨Z161,Z3319,Z161,Z161⟩,⟨Z952,(R Z3998 u45 45),Z952,Z952⟩,Z1731,(R u121 Z2525 121)⟩,⟨⟨Z434,Z3568,Z434,Z434⟩,⟨(R u7 Z1127 7),Z4084,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1886,Z2688⟩,⟨⟨Z610,Z3764,Z610,Z610⟩,⟨Z1417,Z4157,Z1417,Z1417⟩,(R u121 Z2107 121),Z2823⟩,⟨⟨Z789,Z3925,Z789,Z789⟩,Z1562,(R (R Z2323 u110 110) u125 125),Z3083⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3373,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z998,Z4016,Z998,Z998⟩,Z1763,Z2577⟩,⟨⟨Z469,Z3613,Z469,Z469⟩,⟨Z1168,Z4102,Z1168,Z1168⟩,(R u70 Z1941 70),Z2732⟩,⟨⟨(R u6 Z648 6),Z3808,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1460,(R (R Z2169 u110 110) u122 122),Z2849⟩,⟨⟨(R u65 Z837 65),Z3944,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1595,Z2401,(R u61 (R u57 Z3116 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3254,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z3966,Z884,Z884⟩,(R (R Z1661 u41 41) u49 49),Z2432⟩,⟨⟨Z315,Z3437,Z315,Z315⟩,⟨(R Z1053 u69 69),(R Z4039 u45 45),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1823 u44 44) u52 52),Z2625⟩,⟨⟨(R Z526 u91 91),Z3656,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1269,Z4124,Z1269,Z1269⟩,(R u71 Z2003 71),(R Z2777 u62 62)⟩,⟨⟨(R u71 Z714 71),Z3885,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1510,Z2251,Z2887⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u126 Z3301 126),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z913 27),Z3984,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1705,Z2471⟩,⟨⟨(R u65 Z403 65),Z3512,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1097 70),Z4057,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1844,Z2676⟩,⟨⟨Z568,Z3721,Z568,Z568⟩,⟨(R Z1319 u122 122),Z4142,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2054,Z2806⟩,⟨⟨Z752,Z3913,Z752,Z752⟩,Z1537,Z2267,(R u121 Z2938 121)⟩⟩,⟨⟨⟨Z187,Z3327,Z187,Z187⟩,⟨(R (R Z975 u28 28) u52 52),Z4002,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1742,(R u121 Z2532 121)⟩,⟨⟨Z443,Z3574,Z443,Z443⟩,⟨(R u71 Z1139 71),Z4089,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1900 u69 69),Z2692⟩,⟨⟨Z618,Z3780,Z618,Z618⟩,⟨Z1421,(R Z4162 u60 60),Z1421,Z1421⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2835⟩,⟨⟨(R u1 Z795 1),Z3929,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1570,(R Z2328 u125 125),Z3087⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3380,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z4021,Z1002,Z1002⟩,Z1775,Z2586⟩,⟨⟨Z474,Z3617,Z474,Z474⟩,⟨Z1176,Z4106,Z1176,Z1176⟩,(R Z1952 u110 110),Z2739⟩,⟨⟨(R u70 Z661 70),Z3827,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1471,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2855⟩,⟨⟨Z849,Z3948,Z849,Z849⟩,(R (R Z1610 u28 28) u64 64),Z2412,(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3260 u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z3970,Z894,Z894⟩,(R u65 Z1676 65),Z2437⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3469,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1063 6),Z4043,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1828,Z2630⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3663,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R (R (R Z1293 u25 25) u28 28) u58 58),Z4128,(R (R (R Z1293 u25 25) u28 28) u58 58),(R (R (R Z1293 u25 25) u28 28) u58 58)⟩,Z2016,Z2783⟩,⟨⟨(R u71 Z723 71),Z3898,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u126 Z1514 126),Z2255,Z2891⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u126 Z3305 126),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z3990,Z928,Z928⟩,Z1718,(R Z2484 u110 110)⟩,⟨⟨(R u65 Z411 65),Z3519,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1103 70),Z4062,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1849,Z2680⟩,⟨⟨Z575,Z3746,Z575,Z575⟩,⟨(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59),Z4147,(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59)⟩,Z2062,Z2810⟩,⟨⟨Z761,Z3917,Z761,Z761⟩,(R u27 Z1541 27),Z2271,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3337,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z981,Z4006,Z981,Z981⟩,Z1746,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z453,Z3579,Z453,Z453⟩,⟨(R u71 Z1148 71),(R Z4093 u45 45),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1918 6),Z2696⟩,⟨⟨(R Z627 u69 69),Z3786,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1426 u91 91),Z2145,Z2839⟩,⟨⟨(R u65 Z821 65),(R Z3933 u60 60),(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1582 u91 91),(R (R Z2354 u45 45) u62 62),Z3097⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3386,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1025 u5 5),Z4025,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1784,(R Z2592 u122 122)⟩,⟨⟨Z481,Z3623,Z481,Z481⟩,⟨Z1186,(R Z4110 u60 60),Z1186,Z1186⟩,(R u7 Z1973 7),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z673 70),Z3831,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1479 u125 125),Z2198,Z2859⟩,⟨⟨Z858,Z3954,Z858,Z858⟩,Z1616,Z2416,(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u126 Z3292 126),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,(R Z3974 u60 60),Z898,Z898⟩,(R u65 Z1684 65),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3491,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1074 6),Z4049,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1833,Z2641⟩,⟨⟨Z556,Z3708,Z556,Z556⟩,⟨Z1297,(R Z4133 u45 45),Z1297,Z1297⟩,Z2025,(R u126 Z2787 126)⟩,⟨⟨(R u71 Z730 71),Z3903,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u126 Z1522 126),Z2259,Z2902⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3309,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z948 u91 91),Z3994,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1724,(R u121 Z2516 121)⟩,⟨⟨Z424,Z3550,Z424,Z424⟩,⟨(R u7 Z1118 7),Z4080,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1874 u5 5) u45 45),Z2684⟩,⟨⟨Z579,Z3760,Z579,Z579⟩,⟨Z1412,Z4152,Z1412,Z1412⟩,(R u121 Z2100 121),Z2814⟩,⟨⟨Z778,(R Z3921 u45 45),Z778,Z778⟩,(R u27 Z1546 27),Z2313,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3352,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z992,(R Z4010 u60 60),Z992,Z992⟩,Z1752,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z460,Z3598,Z460,Z460⟩,⟨(R u71 Z1155 71),Z4097,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1924 6),(R Z2723 u49 49)⟩,⟨⟨Z633,Z3792,Z633,Z633⟩,Z1455,(R Z2165 u110 110),Z2844⟩,⟨⟨(R u65 Z830 65),Z3940,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1586 u91 91),Z2389,(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3410,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1035,(R Z4029 u60 60),Z1035,Z1035⟩,Z1795,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R u27 Z493 27),Z3632,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1213,Z4115,Z1213,Z1213⟩,(R u71 Z1988 71),Z2753⟩,⟨⟨(R u7 Z691 7),Z3866,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1483,Z2214,Z2875⟩,⟨⟨Z868,Z3958,Z868,Z868⟩,Z1625,Z2421,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3245,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z878,Z3963,Z878,Z878⟩,Z1639,Z2429⟩,⟨⟨(R u71 Z312 71),Z3433,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1045,Z4036,Z1045,Z1045⟩,Z1803,Z2621⟩,⟨⟨(R Z521 u91 91),Z3652,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u121 Z1260 121),(R Z4120 u60 60),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z1999 71),Z2760⟩,⟨⟨(R u7 Z703 7),Z3881,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1505 u62 62),Z2221,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3297,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z907 27),Z3981,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1698,Z2468⟩,⟨⟨(R u65 Z396 65),Z3508,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),(R Z4054 u45 45),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1840,Z2646⟩,⟨⟨Z563,Z3716,Z563,Z563⟩,⟨Z1312,(R Z4139 u45 45),Z1312,Z1312⟩,Z2042,(R u126 Z2796 126)⟩,⟨⟨Z746,Z3908,Z746,Z746⟩,Z1534,Z2264,Z2911⟩⟩,⟨⟨⟨Z162,Z3320,Z162,Z162⟩,⟨Z954,Z3999,Z954,Z954⟩,Z1733,(R u121 Z2528 121)⟩,⟨⟨Z437,Z3569,Z437,Z437⟩,⟨(R u7 Z1129 7),Z4085,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1889,Z2689⟩,⟨⟨Z612,Z3775,Z612,Z612⟩,⟨Z1418,Z4158,Z1418,Z1418⟩,(R u121 Z2109 121),Z2824⟩,⟨⟨Z790,Z3926,Z790,Z790⟩,Z1563,(R (R Z2325 u110 110) u125 125),Z3084⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3375,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z999,Z4018,Z999,Z999⟩,Z1772,Z2579⟩,⟨⟨Z471,Z3614,Z471,Z471⟩,⟨Z1170,Z4103,Z1170,Z1170⟩,(R u70 Z1944 70),Z2733⟩,⟨⟨(R u6 Z650 6),Z3817,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1462,Z2170,Z2850⟩,⟨⟨Z840,Z3945,Z840,Z840⟩,Z1601,Z2409,(R u61 (R u57 Z3118 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3257,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z886,Z3967,Z886,Z886⟩,(R u65 Z1670 65),Z2433⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3439,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1054 u69 69),Z4040,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R Z1824 u44 44) u52 52),Z2626⟩,⟨⟨Z527,Z3658,Z527,Z527⟩,⟨Z1286,Z4125,Z1286,Z1286⟩,(R u71 Z2004 71),Z2780⟩,⟨⟨(R u71 Z717 71),Z3886,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u126 Z1511 126),Z2252,Z2888⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u126 Z3302 126),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z916 27),Z3987,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1707,Z2480⟩,⟨⟨(R u65 Z405 65),Z3514,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1099 70),Z4058,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1846,Z2677⟩,⟨⟨Z569,Z3722,Z569,Z569⟩,⟨(R Z1320 u122 122),Z4143,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2059,Z2807⟩,⟨⟨Z755,Z3914,Z755,Z755⟩,Z1538,Z2268,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z188,Z3331,Z188,Z188⟩,⟨(R (R Z976 u28 28) u52 52),Z4003,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1743,Z2537⟩,⟨⟨Z448,Z3575,Z448,Z448⟩,⟨(R u71 Z1142 71),Z4090,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1901 u69 69),Z2693⟩,⟨⟨Z619,Z3782,Z619,Z619⟩,⟨(R Z1422 u91 91),Z4164,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2836⟩,⟨⟨(R u1 Z798 1),Z3930,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1575,Z2340,Z3088⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3382,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z4022,Z1003,Z1003⟩,Z1777,(R Z2588 u122 122)⟩,⟨⟨(R u27 Z477 27),Z3618,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1178,Z4107,Z1178,Z1178⟩,Z1958,Z2742⟩,⟨⟨(R u70 Z664 70),Z3828,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1476 u125 125),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2856⟩,⟨⟨Z850,Z3951,Z850,Z850⟩,(R (R Z1612 u28 28) u64 64),Z2413,(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3261 u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z3971,Z895,Z895⟩,(R u65 Z1679 65),Z2439⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3470,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1069 6),Z4044,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1829,Z2632⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3670,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R (R Z1294 u25 25) u58 58),(R Z4129 u60 60),(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z2019,(R u126 Z2784 126)⟩,⟨⟨(R u71 Z726 71),Z3900,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u126 Z1516 126),Z2256,Z2896⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u126 Z3306 126),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z931,Z3991,Z931,Z931⟩,Z1720,(R Z2485 u110 110)⟩,⟨⟨(R u65 Z412 65),Z3524,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1105,Z4077,Z1105,Z1105⟩,Z1850,Z2681⟩,⟨⟨Z576,Z3756,Z576,Z576⟩,⟨(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59),Z4148,(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59)⟩,(R u121 Z2093 121),Z2811⟩,⟨⟨Z772,Z3918,Z772,Z772⟩,Z1543,Z2272,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3339,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z985,Z4007,Z985,Z985⟩,Z1748,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z454,Z3589,Z454,Z454⟩,⟨(R u71 Z1150 71),Z4094,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1920 6),Z2698⟩,⟨⟨(R Z628 u69 69),Z3787,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1428,Z2147,Z2840⟩,⟨⟨(R u65 Z824 65),(R Z3934 u60 60),(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1583 u91 91),Z2382,Z3098⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3388,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1027 u5 5),Z4026,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1786,(R Z2593 u122 122)⟩,⟨⟨(R u27 Z484 27),Z3625,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1190,Z4112,Z1190,Z1190⟩,(R u7 Z1976 7),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3832,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1480 u125 125),Z2201,Z2862⟩,⟨⟨Z860,Z3955,Z860,Z860⟩,Z1617,Z2418,(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u126 Z3293 126),Z35,Z35⟩,⟨(R u27 Z900 27),Z3977,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u65 Z1685 65),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z368,Z3496,Z368,Z368⟩,⟨(R u6 Z1076 6),Z4050,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1834,Z2642⟩,⟨⟨Z557,Z3710,Z557,Z557⟩,⟨Z1301,(R Z4134 u45 45),Z1301,Z1301⟩,Z2028,(R u126 Z2788 126)⟩,⟨⟨(R u71 Z732 71),Z3904,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u126 Z1523 126),Z2260,Z2907⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3315,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z949 u91 91),Z3995,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1725,(R u121 Z2519 121)⟩,⟨⟨Z425,Z3563,Z425,Z425⟩,⟨(R u7 Z1120 7),(R Z4081 u45 45),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1876 u5 5) u45 45),Z2685⟩,⟨⟨Z580,Z3761,Z580,Z580⟩,⟨Z1414,Z4153,Z1414,Z1414⟩,(R u121 Z2102 121),Z2815⟩,⟨⟨Z784,(R Z3922 u45 45),Z784,Z784⟩,(R u27 Z1547 27),Z2315,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3353,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z993,Z4013,Z993,Z993⟩,Z1754,Z2568⟩,⟨⟨Z463,Z3599,Z463,Z463⟩,⟨(R u71 Z1156 71),Z4098,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1925 6),Z2727⟩,⟨⟨(R u6 Z635 6),Z3801,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1456,(R (R Z2166 u110 110) u122 122),Z2845⟩,⟨⟨(R u65 Z832 65),Z3941,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1587,Z2390,(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3413,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1037,Z4031,Z1037,Z1037⟩,Z1796,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨Z496,Z3633,Z496,Z496⟩,⟨Z1215,Z4116,Z1215,Z1215⟩,(R u71 Z1991 71),Z2754⟩,⟨⟨(R u7 Z694 7),Z3868,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1484,Z2217,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z872,Z3959,Z872,Z872⟩,Z1635,Z2422,(R (R Z3236 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3246,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,Z3964,Z880,Z880⟩,(R u1 Z1644 1),Z2430⟩,⟨⟨(R u71 Z313 71),Z3434,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1048,Z4037,Z1048,Z1048⟩,(R (R Z1820 u44 44) u52 52),Z2623⟩,⟨⟨(R Z524 u91 91),Z3653,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u121 Z1261 121),Z4122,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z2000 71),Z2765⟩,⟨⟨(R u7 Z704 7),Z3883,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1506 u62 62),Z2222,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3299,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z909 27),Z3982,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1701,Z2469⟩,⟨⟨(R u65 Z399 65),Z3509,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),Z4055,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1841,Z2674⟩,⟨⟨Z565,Z3718,Z565,Z565⟩,⟨(R Z1317 u122 122),Z4140,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2045,(R u126 Z2797 126)⟩,⟨⟨Z749,Z3911,Z749,Z749⟩,(R u27 Z1535 27),Z2265,(R u121 Z2936 121)⟩⟩,⟨⟨⟨Z163,Z3321,Z163,Z163⟩,⟨Z957,Z4000,Z957,Z957⟩,Z1736,(R u121 Z2529 121)⟩,⟨⟨Z440,Z3570,Z440,Z440⟩,⟨(R u7 Z1130 7),Z4086,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1892,Z2690⟩,⟨⟨Z613,Z3776,Z613,Z613⟩,⟨Z1419,(R Z4159 u60 60),Z1419,Z1419⟩,Z2117,Z2833⟩,⟨⟨Z791,Z3927,Z791,Z791⟩,Z1564,(R (R Z2326 u110 110) u125 125),Z3085⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3376,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z4019,Z1000,Z1000⟩,Z1773,Z2580⟩,⟨⟨Z472,Z3615,Z472,Z472⟩,⟨Z1172,(R Z4104 u45 45),Z1172,Z1172⟩,(R u70 Z1947 70),Z2736⟩,⟨⟨(R u6 Z651 6),Z3823,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1466,Z2188,Z2853⟩,⟨⟨Z845,Z3946,Z845,Z845⟩,(R Z1608 u28 28),Z2410,(R u61 (R u57 Z3123 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3258 u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,Z3968,Z889,Z889⟩,(R u65 Z1673 65),Z2434⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3441,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1055 u69 69),Z4041,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R (R Z1825 u44 44) u52 52),Z2627⟩,⟨⟨Z529,Z3660,Z529,Z529⟩,⟨(R (R (R Z1291 u25 25) u28 28) u58 58),Z4126,(R (R (R Z1291 u25 25) u28 28) u58 58),(R (R (R Z1291 u25 25) u28 28) u58 58)⟩,Z2005,(R u126 Z2781 126)⟩,⟨⟨(R u71 Z720 71),Z3896,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1512,Z2253,Z2889⟩⟩,⟨⟨⟨Z88,(R u126 Z3303 126),Z88,Z88⟩,⟨Z921,Z3988,Z921,Z921⟩,Z1710,(R Z2482 u110 110)⟩,⟨⟨(R u65 Z408 65),Z3515,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1100 70),Z4059,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1847,Z2678⟩,⟨⟨Z570,Z3724,Z570,Z570⟩,⟨(R Z1321 u122 122),(R Z4144 u60 60),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2060,Z2808⟩,⟨⟨Z758,Z3915,Z758,Z758⟩,(R u27 Z1539 27),Z2269,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z189,Z3333,Z189,Z189⟩,⟨(R (R Z977 u28 28) u52 52),Z4004,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1744,Z2541⟩,⟨⟨Z450,Z3577,Z450,Z450⟩,⟨(R u71 Z1144 71),Z4091,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1905,Z2694⟩,⟨⟨Z622,Z3783,Z622,Z622⟩,⟨(R Z1423 u91 91),(R Z4166 u60 60),(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2837⟩,⟨⟨(R u1 Z804 1),Z3931,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1576,Z2342,Z3095⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3384,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,(R Z4023 u45 45),Z1004,Z1004⟩,Z1778,(R Z2589 u122 122)⟩,⟨⟨Z478,Z3619,Z478,Z478⟩,⟨Z1181,Z4108,Z1181,Z1181⟩,(R u7 Z1965 7),Z2745⟩,⟨⟨(R u70 Z667 70),Z3829,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1477 u125 125),(R (R Z2195 u44 44) u59 59),Z2857⟩,⟨⟨Z854,Z3952,Z854,Z854⟩,(R (R Z1613 u28 28) u64 64),Z2414,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3263 u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z896,Z3972,Z896,Z896⟩,(R u65 Z1681 65),Z2444⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3479,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1071 6),(R Z4045 u60 60),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1830,Z2636⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3696,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R (R Z1295 u28 28) u58 58),Z4131,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,Z2022,Z2785⟩,⟨⟨(R u71 Z727 71),Z3901,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u126 Z1517 126),Z2257,Z2897⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3307,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z937,Z3992,Z937,Z937⟩,Z1721,Z2486⟩,⟨⟨Z417,Z3540,Z417,Z417⟩,⟨Z1110,Z4078,Z1110,Z1110⟩,Z1851,Z2682⟩,⟨⟨Z577,Z3758,Z577,Z577⟩,⟨(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),Z4149,(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59)⟩,(R u121 Z2096 121),Z2812⟩,⟨⟨Z775,Z3919,Z775,Z775⟩,Z1544,Z2274,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3341,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z986,Z4008,Z986,Z986⟩,Z1749,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z457,Z3593,Z457,Z457⟩,⟨(R u71 Z1152 71),Z4095,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1921 6),Z2699⟩,⟨⟨(R Z631 u69 69),Z3789,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u61 Z1437 61),Z2158,Z2841⟩,⟨⟨(R u65 Z826 65),Z3937,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1584,Z2387,(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3403,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1032,Z4027,Z1032,Z1032⟩,Z1789,Z2594⟩,⟨⟨Z487,Z3627,Z487,Z487⟩,⟨Z1207,Z4113,Z1207,Z1207⟩,(R u7 Z1977 7),(R Z2751 u125 125)⟩,⟨⟨(R Z682 u110 110),Z3854,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1481,Z2203,Z2863⟩,⟨⟨Z863,Z3956,Z863,Z863⟩,Z1619,Z2419,(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u126 Z3294 126),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z902,Z3978,Z902,Z902⟩,Z1687,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u1 Z370 1),Z3500,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1077 6),Z4051,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1835,Z2643⟩,⟨⟨Z559,Z3712,Z559,Z559⟩,⟨Z1303,(R Z4135 u45 45),Z1303,Z1303⟩,Z2033,(R u126 Z2790 126)⟩,⟨⟨Z735,Z3905,Z735,Z735⟩,(R u126 Z1525 126),Z2261,Z2908⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3317,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z950 u91 91),Z3996,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1727,(R u121 Z2522 121)⟩,⟨⟨Z431,Z3564,Z431,Z431⟩,⟨(R u7 Z1122 7),Z4082,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1880,Z2686⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3762,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1415,Z4154,Z1415,Z1415⟩,(R u121 Z2104 121),Z2817⟩,⟨⟨Z786,Z3923,Z786,Z786⟩,(R u27 Z1552 27),Z2317,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3359,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z995,Z4014,Z995,Z995⟩,Z1757,Z2570⟩,⟨⟨Z466,Z3602,Z466,Z466⟩,⟨Z1158,(R Z4099 u60 60),Z1158,Z1158⟩,(R u70 Z1935 70),Z2729⟩,⟨⟨(R u6 Z644 6),Z3803,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1457,(R Z2167 u122 122),Z2846⟩,⟨⟨(R u65 Z834 65),Z3942,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1589,Z2392,Z3103⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3415,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1039,Z4032,Z1039,Z1039⟩,Z1797,(R (R Z2617 u49 49) u52 52)⟩,⟨⟨Z504,Z3635,Z504,Z504⟩,⟨(R u121 Z1249 121),Z4117,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z1993 71),Z2756⟩,⟨⟨(R u7 Z695 7),Z3871,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1487,Z2218,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z873,Z3960,Z873,Z873⟩,Z1636,Z2424,Z3242⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2155660 ok2155660)
