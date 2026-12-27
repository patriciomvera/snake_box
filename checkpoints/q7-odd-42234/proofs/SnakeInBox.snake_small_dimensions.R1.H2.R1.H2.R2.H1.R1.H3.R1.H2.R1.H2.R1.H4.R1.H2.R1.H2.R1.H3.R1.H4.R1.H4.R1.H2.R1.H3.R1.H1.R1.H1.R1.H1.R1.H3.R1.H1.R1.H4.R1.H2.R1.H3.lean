import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 103915996995733) (lf 122060556427466) (lf 1106053)) (node (lf 801725406134829203) (lf 103916332548268) (lf 15504023779) (lf 12080021528)) (node (lf 12819095703) (lf 48933703852103) (lf 16040943791) (lf 126458065109076)) (node (lf 129204361732267) (lf 15101206729) (lf 3326223) (lf 129204361732267))) (node (node (lf 1613957) (lf 105015777091751) (lf 123709890928797) (lf 15436128358)) (node (lf 1237015) (lf 1144019321196298398) (lf 1062975421309026468) (lf 116559507521576)) (node (lf 15235063971) (lf 120410416455883) (lf 17248919729) (lf 2080986)) (node (lf 12684992683) (lf 1761367) (lf 3408183) (lf 12684992683))) (node (node (lf 1417349) (lf 3825639449) (lf 122610245099727) (lf 14362001415)) (node (lf 120407194837147) (lf 55531042054213) (lf 6912811049) (lf 17047126068)) (node (lf 99517413531813) (lf 14027432133) (lf 208914457788476) (lf 99517413531813)) (node (lf 16040468655) (lf 48934106603545) (lf 3490133) (lf 16040468655))) (node (node (lf 927837191354318982) (lf 105015911276699) (lf 12986944728738332016672) (lf 1523857)) (node (lf 10537361557) (lf 56630687899719) (lf 1071985919098699946) (lf 1917114)) (node (lf 127005875298467) (lf 13893198023) (lf 3219847) (lf 127005875298467)) (node (lf 12148170915) (lf 119311441764553) (lf 3252619) (lf 12148170915)))) (node (node (node (lf 1204359) (lf 103915996881045) (lf 122060489179290) (lf 11275378728)) (node (lf 29139004497941) (lf 1564735) (lf 15772475619) (lf 14362001432)) (node (lf 1318945) (lf 114912455614601) (lf 17114718415) (lf 14631485526)) (node (lf 102816082649251) (lf 1531274456747122708) (lf 3277079) (lf 102816082649251))) (node (node (lf 1122439) (lf 855785096552530070) (lf 1826911) (lf 2080901)) (node (lf 100615985488019) (lf 1441185969377509408) (lf 131407143526567) (lf 15704850472)) (node (lf 12013887651) (lf 129207314800843) (lf 130857723101360) (lf 136354475212896)) (node (lf 15906250925) (lf 12617996333166656798742) (lf 3350935) (lf 15906250925))) (node (node (lf 1679533) (lf 8120639529) (lf 140202699612319) (lf 15033491552)) (node (lf 120407194820755) (lf 125907840311491) (lf 8120770601) (lf 125356540198966)) (node (lf 6641602578041397330052) (lf 15906480325) (lf 140203773386943) (lf 6641602578041397330052)) (node (lf 12819226791) (lf 66526426882121) (lf 3424599) (lf 12819226791))) (node (node (lf 663569) (lf 855787295844155546) (lf 123710025179345) (lf 14362484822)) (node (lf 12684861589) (lf 118211393167559) (lf 15906726117) (lf 117661166649416)) (node (lf 8486322024707295297670) (lf 16040714439) (lf 3514795) (lf 8486322024707295297670)) (node (lf 12282388627) (lf 136903762043081) (lf 3449251) (lf 12282388627)))) (node (node (node (lf 1597587) (lf 846776247694688404) (lf 6510321741) (lf 1523845)) (node (lf 83418980732527781374738436) (lf 105015911309471) (lf 15772442787) (lf 15435874328)) (node (lf 123705863954589) (lf 119310502109321) (lf 131407411994799) (lf 15705227350)) (node (lf 837765199746654370) (lf 121510599237781) (lf 3178801) (lf 837765199746654370))) (node (node (lf 1122313) (lf 1515577) (lf 123710025195735) (lf 1105944)) (node (lf 819742003734659206) (lf 15235326147) (lf 127008761233574) (lf 12483723316)) (node (lf 55528894275619) (lf 5436448837) (lf 1851570) (lf 136354743648356)) (node (lf 8707709976289488486564) (lf 122060287959190) (lf 3506497) (lf 8707709976289488486564))) (node (node (lf 1433745) (lf 136901614297269) (lf 8265145767599913156766) (lf 16644104312)) (node (lf 981871590655615122) (lf 125908377215173) (lf 130307900137643) (lf 17047142454)) (node (lf 56628540153895) (lf 5436465223) (lf 140203706269886) (lf 56628540153895)) (node (lf 1450033) (lf 66526963769429) (lf 3375457) (lf 1450033))) (node (node (lf 1712273) (lf 4094074925) (lf 141302345474265) (lf 15033573472)) (node (lf 2214846487) (lf 127008023044291) (lf 130307900350637) (lf 126457259802696)) (node (lf 101716705222823) (lf 53331750412361) (lf 3195149) (lf 101716705222823)) (node (lf 1482805) (lf 136904298930377) (lf 3219847) (lf 1482805)))) (node (node (node (lf 172037) (lf 1396149973103861782) (lf 123709890977949) (lf 1785861)) (node (lf 117110136348821) (lf 140200551833775) (lf 130307497435301) (lf 98967321215016)) (node (lf 2617548835) (lf 972888033719779464) (lf 140203773452463) (lf 15302606948)) (node (lf 4094009381) (lf 120960776315028) (lf 3424565) (lf 4094009381))) (node (node (lf 1286289) (lf 3825655849) (lf 123710025162959) (lf 1523719)) (node (lf 84628054252200188107210772) (lf 1017924579749298371) (lf 6913040457) (lf 125356405981236)) (node (lf 125905424130211) (lf 14027432139) (lf 17181909208) (lf 17047535718)) (node (lf 4228243495) (lf 1777753) (lf 3178833) (lf 4228243495))) (node (node (lf 1695879) (lf 136351858475188) (lf 1843297) (lf 11275477032)) (node (lf 4093878293) (lf 8412670172895966150788) (lf 1071986469458690250) (lf 1786042)) (node (lf 127005338443943) (lf 14027448523) (lf 17249018081) (lf 127005338443943)) (node (lf 11879686313) (lf 66526426865689) (lf 3514795) (lf 11879686313))) (node (node (lf 12013707411) (lf 4094074925) (lf 9445746397716005191840) (lf 16644186232)) (node (lf 10805829787) (lf 8486466157489704943750) (lf 201218077802542) (lf 117661971955796)) (node (lf 828755251310133384) (lf 14027448521) (lf 3326221) (lf 828755251310133384)) (node (lf 1387139475112755220) (lf 122610379350219) (lf 3506557) (lf 1387139475112755220))))) (node (node (node (node (lf 1204357) (lf 99517816152213) (lf 122060556427418) (lf 1089553)) (node (lf 1220629) (lf 103916332548252) (lf 15772459235) (lf 12214255640)) (node (lf 14966579351) (lf 114912455614661) (lf 17114718439) (lf 15705210964)) (node (lf 102815948431523) (lf 8265082710607389065360) (lf 3178773) (lf 102815948431523))) (node (node (lf 1105927) (lf 105015642841255) (lf 1008927827197264028) (lf 1917061)) (node (lf 47832447000599) (lf 1144019320927797406) (lf 129757741613220) (lf 14631108648)) (node (lf 11476983971) (lf 120410282221763) (lf 15906513073) (lf 125359358771296)) (node (lf 15906218155) (lf 1540282755513507910) (lf 3424567) (lf 15906218155))) (node (node (lf 1679493) (lf 8120639541) (lf 140202699612375) (lf 14362402902)) (node (lf 102814874558611) (lf 55531042086981) (lf 8121000009) (lf 12483739702)) (node (lf 125905692598437) (lf 14832771277) (lf 141304358887647) (lf 125905692598437)) (node (lf 11745452199) (lf 53332287348809) (lf 3539285) (lf 11745452199))) (node (node (lf 1187857) (lf 105015911211163) (lf 12986944727638820388896) (lf 13422960712)) (node (lf 12684861595) (lf 56630687948871) (lf 1941613) (lf 16644522104)) (node (lf 127005875364007) (lf 14966972619) (lf 3350935) (lf 127005875364007)) (node (lf 12148170899) (lf 136903762043093) (lf 3375481) (lf 12148170899)))) (node (node (node (lf 1335431) (lf 846777897163571364) (lf 1810525) (lf 12080685108)) (node (lf 46732801155093) (lf 4228309039) (lf 15504007363) (lf 1785880)) (node (lf 6509830175) (lf 119310502125705) (lf 17114718383) (lf 123159664394326)) (node (lf 129204361715875) (lf 1531272257522401300) (lf 3375385) (lf 129204361715875))) (node (node (lf 1237127) (lf 828762948696850582) (lf 53332690001999) (lf 1187847)) (node (lf 118208171532435) (lf 1441184869865881632) (lf 130857387704518) (lf 136350717116456)) (node (lf 15235113123) (lf 129207314768067) (lf 140753461969072) (lf 17047486560)) (node (lf 12684992677) (lf 122610110881991) (lf 3375425) (lf 12684992677))) (node (node (lf 918828892453732484) (lf 8120639513) (lf 140202699579599) (lf 15301927012)) (node (lf 120409073901723) (lf 125908377182403) (lf 131407546245323) (lf 126456051843126)) (node (lf 8412490009117514285188) (lf 15906611405) (lf 140754603065566) (lf 8412490009117514285188)) (node (lf 16040452263) (lf 48934106505241) (lf 3490135) (lf 16040452263))) (node (node (lf 1187977) (lf 846779546229620890) (lf 141302345490649) (lf 1785873)) (node (lf 14832345237) (lf 127007486189767) (lf 15906726093) (lf 14631370824)) (node (lf 1384489) (lf 16040845519) (lf 3547567) (lf 1384489)) (node (lf 12550824099) (lf 123709622493385) (lf 3506553) (lf 12550824099)))) (node (node (node (lf 1597603) (lf 846777897163456660) (lf 6510321693) (lf 13422862408)) (node (lf 99516339626131) (lf 140200551866551) (lf 8634112179769926238370) (lf 1916952)) (node (lf 88521290514576) (lf 119311039013001) (lf 140203773485263) (lf 136353804124246)) (node (lf 1053937981860438178) (lf 121510330671253) (lf 3211569) (lf 1053937981860438178))) (node (node (lf 756683911430455428) (lf 3825655861) (lf 123710025195727) (lf 11275395112)) (node (lf 963857191810515078) (lf 13624729795) (lf 130857387475110) (lf 116560312827956)) (node (lf 55528894308389) (lf 7315529805) (lf 2039929) (lf 17047519332)) (node (lf 1433647) (lf 118761685827734) (lf 3522881) (lf 1433647))) (node (node (lf 1695889) (lf 136901614297257) (lf 9371954918371161194654) (lf 2080775)) (node (lf 1286173) (lf 125908377247941) (lf 131407411962059) (lf 13423296584)) (node (lf 96218610196643) (lf 6376005711) (lf 17249067257) (lf 96218610196643)) (node (lf 11215841098488869093392) (lf 53332287332377) (lf 3408225) (lf 11215841098488869093392))) (node (node (lf 1543675923) (lf 4094074909) (lf 141302345474257) (lf 15302008932)) (node (lf 4228128799) (lf 127008023109831) (lf 15906676941) (lf 15705112648)) (node (lf 97318121808009) (lf 53331750395977) (lf 3244301) (lf 97318121808009)) (node (lf 33538661720085) (lf 1008925627905638600) (lf 3391869) (lf 33538661720085)))) (node (node (node (lf 1122437) (lf 1396146674501730326) (lf 121510733455565) (lf 1785989)) (node (lf 810733704834072708) (lf 140200551833759) (lf 129757741859012) (lf 100066832859176)) (node (lf 11208532131) (lf 972891882211819656) (lf 9372022478413690945710) (lf 15436824678)) (node (lf 7315234853) (lf 118761551593620) (lf 3506485) (lf 7315234853))) (node (node (lf 1417361) (lf 3825655833) (lf 123710025162911) (lf 1523847)) (node (lf 84628054252196339615170568) (lf 1613893) (lf 6913040425) (lf 126455917625396)) (node (lf 99517413499043) (lf 13758980293) (lf 17181909176) (lf 16644915320)) (node (lf 11879702699) (lf 53332287348821) (lf 3342673) (lf 11879702699))) (node (node (lf 1433759) (lf 136351858475176) (lf 53332690051105) (lf 12080783412)) (node (lf 6241361941) (lf 1630279) (lf 1071986469458690218) (lf 15033909344)) (node (lf 127005875314855) (lf 14027448519) (lf 141304291852512) (lf 127005875314855)) (node (lf 797232803100295312) (lf 66526963769417) (lf 3342701) (lf 797232803100295312))) (node (node (lf 10403111059) (lf 4094074909) (lf 9445746397716005126304) (lf 2080785)) (node (lf 10671579287) (lf 1646665) (lf 16040943847) (lf 14631469140)) (node (lf 828759099802173576) (lf 15101206735) (lf 3162383) (lf 828759099802173576)) (node (lf 103916265447603) (lf 122610379350171) (lf 3383707) (lf 103916265447603))))) (node (node (node (node (lf 1335429) (lf 103916265447589) (lf 999920078253801626) (lf 1187973)) (node (lf 29138736029715) (lf 103916332482716) (lf 15369789635) (lf 1523736)) (node (lf 14966841503) (lf 119310502125765) (lf 16040911055) (lf 136353669906516)) (node (lf 129204227498147) (lf 1744981) (lf 3227925) (lf 129204227498147))) (node (node (lf 188423) (lf 105015642742935) (lf 995415378645057692) (lf 16644087928)) (node (lf 47832446984211) (lf 1441185969646010416) (lf 1892455) (lf 125355600674856)) (node (lf 12013854883) (lf 129207314784459) (lf 140753462198480) (lf 126458870415456)) (node (lf 11879686309) (lf 1540282755513507862) (lf 3506487) (lf 11879686309))) (node (node (lf 1417373) (lf 66524279119897) (lf 122610245099679) (lf 1785863)) (node (lf 120407060603027) (lf 117111478853827) (lf 8120999977) (lf 14631223350)) (node (lf 125906229469349) (lf 15906513101) (lf 141304358887615) (lf 125906229469349)) (node (lf 12819226795) (lf 66526963769431) (lf 3359063) (lf 12819226795))) (node (node (lf 270353) (lf 855787295844221098) (lf 123710025212121) (lf 14227767313)) (node (lf 14832345243) (lf 118210990497987) (lf 7315693613) (lf 2080954)) (node (lf 6715398561535624495238) (lf 16040714443) (lf 3416479) (lf 6715398561535624495238)) (node (lf 12550856883) (lf 123709622509769) (lf 3408249) (lf 12550856883)))) (node (node (node (lf 1597575) (lf 846777897163571348) (lf 53332555767885) (lf 12214902838)) (node (lf 46732801187861) (lf 4228309023) (lf 15504007331) (lf 15033171992)) (node (lf 6509830173) (lf 119311039013061) (lf 140203773485287) (lf 125358687682646)) (node (lf 129205167055019) (lf 12544200349672429617172) (lf 3490073) (lf 129205167055019))) (node (node (lf 1368199) (lf 855785096552431766) (lf 53332690001951) (lf 1105937)) (node (lf 118209782145171) (lf 13356277955) (lf 130857387704486) (lf 17047027752)) (node (lf 8338730055520019054755) (lf 981897982156300482) (lf 140753327751344) (lf 126459138850916)) (node (lf 15906218149) (lf 122609976533143) (lf 3408193) (lf 15906218149))) (node (node (lf 9961593105864873607174) (lf 66524279021593) (lf 140202699579551) (lf 15436144742)) (node (lf 120409073868947) (lf 117111747322053) (lf 130307900334283) (lf 15704965174)) (node (lf 8412526040113556504708) (lf 8707854109071898132676) (lf 140754603065534) (lf 8412526040113556504708)) (node (lf 16040583343) (lf 66526426882073) (lf 3318163) (lf 16040583343))) (node (node (lf 1319057) (lf 855786745484361882) (lf 141302345490641) (lf 1786001)) (node (lf 14832607389) (lf 127008023060679) (lf 15906726061) (lf 123158724870216)) (node (lf 97318121824421) (lf 8781650092566125297862) (lf 3383707) (lf 97318121824421)) (node (lf 12550824083) (lf 136904298930389) (lf 3539321) (lf 12550824083)))) (node (node (node (lf 873787397950718084) (lf 1499191) (lf 123709890978005) (lf 14228168788)) (node (lf 117108525670547) (lf 140200551866543) (lf 1876069) (lf 16643981336)) (node (lf 123156108132496) (lf 972891882211819716) (lf 140203773485231) (lf 17047404630)) (node (lf 1053944578930204834) (lf 120960776315076) (lf 3375413) (lf 1053944578930204834))) (node (node (lf 900799099506311300) (lf 31339772813337) (lf 140202833862875) (lf 12080701492)) (node (lf 963870385950048390) (lf 15235342531) (lf 1071983720075411622) (lf 117659824472116)) (node (lf 55528894341157) (lf 6241755205) (lf 206716306915384) (lf 15705358438)) (node (lf 3288719399) (lf 999917878962077846) (lf 3547567) (lf 3288719399))) (node (node (lf 1302663) (lf 136901614280873) (lf 9371954918370892693662) (lf 2080903)) (node (lf 2214830101) (lf 7822338331541218279556) (lf 131407411765419) (lf 14228602964)) (node (lf 127004935774371) (lf 6375989319) (lf 141304358969569) (lf 127004935774371)) (node (lf 11879702701) (lf 66526426865737) (lf 3440993) (lf 11879702701))) (node (node (lf 10134659219) (lf 499765) (lf 9445746397716005191888) (lf 15436226662)) (node (lf 4228112407) (lf 7896134315035445444742) (lf 15906676909) (lf 136352864600136)) (node (lf 828759099802173604) (lf 12396576851988690042896) (lf 3260685) (lf 828759099802173604)) (node (lf 1387141674337476644) (lf 1117015867454570708) (lf 3416479) (lf 1387141674337476644)))) (node (node (node (lf 1220741) (lf 11437260579666835849238) (lf 121510733455517) (lf 15033475168)) (node (lf 954848892909928580) (lf 860289795624386718) (lf 129757741858980) (lf 12483625000)) (node (lf 11476967587) (lf 972891882211803272) (lf 17248936173) (lf 1917146)) (node (lf 11879686315) (lf 120960574849172) (lf 3522869) (lf 11879686315))) (node (node (lf 1679505) (lf 8120639543) (lf 140202833862863) (lf 13422878792)) (node (lf 84628054252200188107194376) (lf 46734412128323) (lf 8121016393) (lf 15704948788)) (node (lf 125905692565667) (lf 14832738507) (lf 16711876792) (lf 2081002)) (node (lf 11879702695) (lf 48934106603593) (lf 3375445) (lf 11879702695))) (node (node (lf 1695903) (lf 105016045559979) (lf 12986944728738600517712) (lf 12215001142)) (node (lf 6241624093) (lf 47833655337027) (lf 1071986469458493610) (lf 15302344804)) (node (lf 100617059360931) (lf 14966989007) (lf 3162371) (lf 100617059360931)) (node (lf 12282405043) (lf 66526963769369) (lf 3285391) (lf 12282405043))) (node (node (lf 12013723795) (lf 103916399665325) (lf 9445746397715736690848) (lf 2080913)) (node (lf 12819095707) (lf 44535120453701) (lf 17114718443) (lf 123159530176596)) (node (lf 828759099802157192) (lf 14027432137) (lf 3211535) (lf 828759099802157192)) (node (lf 101716973740197) (lf 121510733373595) (lf 1105925) (lf 101716973740197))))) (node (node (node (node (lf 1597573) (lf 103916265447573) (lf 120960977551514) (lf 1089560)) (node (lf 46732801122323) (lf 103915929829532) (lf 15369789603) (lf 14227767320)) (node (lf 8191210140627843104918) (lf 119311039013063) (lf 16040911023) (lf 17047388244)) (node (lf 129205167038635) (lf 1531274456747122756) (lf 3277077) (lf 129205167038635))) (node (node (lf 581639) (lf 855785096552530086) (lf 1008927826794610844) (lf 2080773)) (node (lf 84022336846697872777953286) (lf 1441185969646010400) (lf 131407143526599) (lf 126455112319016)) (node (lf 15235080355) (lf 120410416439491) (lf 140753462198448) (lf 15705309280)) (node (lf 12685025453) (lf 1540279456911376406) (lf 3522871) (lf 12685025453))) (node (node (lf 1679517) (lf 3825541145) (lf 140202699612367) (lf 1785991)) (node (lf 120409073885339) (lf 125907571876035) (lf 6778593321) (lf 123157516910646)) (node (lf 125906229502117) (lf 14832738501) (lf 141304358756543) (lf 125906229502117)) (node (lf 16040452267) (lf 53332287348761) (lf 3408215) (lf 16040452267))) (node (node (lf 401425) (lf 855787295844221082) (lf 141302345490653) (lf 14228267092)) (node (lf 12684894365) (lf 127007083520195) (lf 1639370194458083372) (lf 116561655005256)) (node (lf 8486285992611741450374) (lf 14966972615) (lf 3449251) (lf 8486285992611741450374)) (node (lf 12282388643) (lf 136904298930391) (lf 3424633) (lf 12282388643)))) (node (node (node (lf 1335443) (lf 828761849185206420) (lf 6510321749) (lf 1523717)) (node (lf 83417800140907063963435012) (lf 105015911309487) (lf 15772442819) (lf 15301640216)) (node (lf 6509830169) (lf 114912455598217) (lf 131407411994831) (lf 126458199326806)) (node (lf 129205167022243) (lf 121510599237829) (lf 3522841) (lf 129205167022243))) (node (node (lf 1630343) (lf 855784546461073558) (lf 1576312652513787934) (lf 1187975)) (node (lf 118209782210711) (lf 13624713411) (lf 1071983720075411622) (lf 100067638165556)) (node (lf 1351717) (lf 1053955576194228418) (lf 1859763) (lf 15705342052)) (node (lf 15906349229) (lf 122060287959238) (lf 3440961) (lf 15906349229))) (node (node (lf 1302673) (lf 101717107974313) (lf 9371954918371161194702) (lf 1917063)) (node (lf 837756402579759250) (lf 125907840344261) (lf 130307900334251) (lf 136351656640566)) (node (lf 1368103) (lf 1695823) (lf 140754602934462) (lf 1368103)) (node (lf 8781505959783715651750) (lf 53332287332425) (lf 3342687) (lf 8781505959783715651750))) (node (node (lf 1450129) (lf 1548349) (lf 123709890961617) (lf 15033171985)) (node (lf 8117414157133615939732) (lf 127007486173379) (lf 130307900350669) (lf 125357748158536)) (node (lf 92919941079177) (lf 1712209) (lf 3178765) (lf 92919941079177)) (node (lf 6863008549520194945170) (lf 136903762026697) (lf 3187075) (lf 6863008549520194945170)))) (node (node (node (lf 1089541) (lf 1396149973103861798) (lf 123709890977997) (lf 14362386518)) (node (lf 117110136283283) (lf 140200551866527) (lf 130307497681093) (lf 2080792)) (node (lf 123156108116112) (lf 936859236700815496) (lf 140203773452495) (lf 15034171488)) (node (lf 3288703013) (lf 990910679573102740) (lf 3391797) (lf 3288703013))) (node (node (lf 9887797121271134814212) (lf 66524279136309) (lf 123710025195679) (lf 12214919222)) (node (lf 963870386419851398) (lf 15235375299) (lf 8121016421) (lf 14631206964)) (node (lf 99517145063587) (lf 7315497029) (lf 141303956054201) (lf 136354877866086)) (node (lf 4228259887) (lf 122060220711062) (lf 3440975) (lf 4228259887))) (node (node (lf 1433735) (lf 101717040857256) (lf 9371950412022486253726) (lf 1187864)) (node (lf 6241394717) (lf 8412634141899923931268) (lf 129207851638955) (lf 14362820694)) (node (lf 100617059377319) (lf 100949364644900102929465414) (lf 17249067233) (lf 100617059377319)) (node (lf 11879702697) (lf 48933972287513) (lf 3490145) (lf 11879702697))) (node (node (lf 10403094675) (lf 499757) (lf 8302034753247350751392) (lf 1917073)) (node (lf 6375858207) (lf 8486430125394151096454) (lf 1067481769849749676) (lf 17047289928)) (node (lf 792726454291169416) (lf 14027448525) (lf 3293453) (lf 792726454291169416)) (node (lf 1387141674337476628) (lf 1117015867454570696) (lf 3441021) (lf 1387141674337476628)))) (node (node (node (lf 1351813) (lf 101717107957927) (lf 123709890928845) (lf 15301910628)) (node (lf 954862087519248516) (lf 1144019321196298414) (lf 125909249589412) (lf 109962437656616)) (node (lf 12013838499) (lf 1663051) (lf 16040960209) (lf 16644784248)) (node (lf 11611234469) (lf 990910679573102740) (lf 3359031) (lf 11611234469))) (node (node (lf 1286277) (lf 66524279136281) (lf 140202833862815) (lf 14228185172)) (node (lf 102815008792731) (lf 55531042021443) (lf 8121016361) (lf 136351522422836)) (node (lf 125906229436579) (lf 15906480331) (lf 140754200232120) (lf 17047683192)) (node (lf 12819243183) (lf 66526426882133) (lf 3391829) (lf 12819243183))) (node (node (lf 1695919) (lf 103916399648923) (lf 12986944728738600517664) (lf 1523729)) (node (lf 10805813403) (lf 47834058006599) (lf 1062978719843958954) (lf 15436562534)) (node (lf 127005338427555) (lf 16040730831) (lf 3195139) (lf 127005338427555)) (node (lf 12550840499) (lf 123709622509781) (lf 3309935) (lf 12550840499))) (node (node (lf 12013756563) (lf 103916399665309) (lf 9445746396616225063072) (lf 11274616856)) (node (lf 14966579355) (lf 40136939708425) (lf 16040943823) (lf 125358553464916)) (node (lf 102816082665643) (lf 15101206733) (lf 3260687) (lf 102816082665643)) (node (lf 103915996995749) (lf 122610245001371) (lf 1089543) (lf 103915996995749))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xee41e283db0cd2198c1d782ed063a19d416885e68adb08f401c803d084e19dc2f1856d0b3e14bc212862f007600e43028755019a102426b826b050e025c437808090e7004406685b290e313f42a8486f81420862435c2cb09352196240867288cf10944168550884b1094214840b10d6119c2a9867110ca19e2436c4c10ce921ae212807100de14ac416c4fd0ced115e20a866c884b20b42128053009e115420a845690d30f8c29c48678ce20f7432b485180e201ac2618850905b20b433e48658ace195a431c0970421159e1ee856690c3174c298485f828a05f22d1c5e90b45217624484d8907f0f6441f44258cfa00f401c8427086a10922e5c03b0c0a047c0a445a58b9617642d245d3801e004424945bf890220d22b2c5bf0aca174c22f485b85c20b041d18761070d2166038806b00a618bc01e860505f20b6418b47798c5e1814245877890af120429848558cea179e25b86728acf092c087853508be159c2f3485388ce14e22e2c0a3021e0e942e2856d0ba2117a428c31d0cc5213e05183a4909b16f4051856d0b8a0e92423c84703ed212e15b832c909310d423d48478fce1652422c2530455210e12a853a9083058425a481b80e201ac263881a907f092c29a45b3865e10222b5c56b0b6520f61978406900301bc400483b88160e7241cc1e103c600522f8c0390c0a082c10981e301390bfe1d382ff0175157e2f8855e906f01c403582ed062d15f62be804c906b01c4037803d0076140c419c4f70a5106660cc8197055520c612a817c905f043c230482d888619b22b7c56f006d20ae038806f0a5920a62618662904f022c1c44825848a14d2411c67d086a19b2410c2e10745207e2f5881d8ad20e2240dc3170cc50a0e157833b05b10a06141804505011f361bf87cc903301f4058481782b605ea40ac3450682126a409c5071023057c25647f185e61fc2407c34705a92036178880b09560edc2838505015e0182405c01305e212ac258850702c920261a382d8900f141c295480580da01c4334867107ce11f2401c5030ce9200601d803d00e213dc29647ff803e008430984c1098e188430f87fd8902127a3fdc71507c61c1a3fcc7f90de2131c35347f9897212ec34f47f785d612aa3fac2430a691fce24087448fe3141425547ef83be1d8a3f6c50309591fae2b685c507451fa627e877a8b9317a42e447e78bf617123f2c4830a611f8e04b80cd01011f860a287df8906173e274849c8b03173c2b1c04d0ac616023eec52f09b502f608780bc8fb70ab417b47d984a214f23ebc0cd04d91f56279804a8fa713a429447d184a614f23e7c2d109351f36279852c8f97079414982668f93112c3e3c5170a951f1617684aa8f4b056c3d247c3839201822b3c5670ba917d62d685978bea165a3e0c5eb0b1b17642c647bf8b3e17ec2d547bd8ace179a3ddc5e70bd216ba3dcc1df04cd1ede1f7853c8f6b094429d47b3828a12723d8c1dd04a208a23d7c441065210223d6c5030a9917ce2fa85f28f4f1e9c0fa47ab865610223d4c415080516762b5859c8f4f165c2b285e50a691e960ee824f045515a62b485c08f4717642cd47a18bea16fa3cfc2550a791e7622183b68f370fb429c479983d2079c00a479385da1e4a3cbc2d106391e561f785388f270f841d94791890212c23c7c5030a551dc63b885968f1b0774128822a8f170f9c3c4c5590a711e1e17683e907651e161f183b08f07127c24e834909ea012a3c0c49f093a0d2416a477d86d21df23bfc18f09c11df60e680608ef7154c2a54779891a00523acc7590e4d097e12f84028eef12342984775890e14c23b9c5090a951dc62fa85e48ecf0aec24d475b852e11342a847598eb21d6c0c6818f030e19c4324861d0e561c5c1958329064a0054030804b0ece03340f6829701da099a3b7c267020a100a3b3c7590eb606340c786710c921874395871706561d9c00a876d819a100a3b4c0a304311d863b085c48eb31cac3b4875b031a061c33886490c3a1c5c06580cd018e1d9c3ac8755009610043b5c34b09b11da63b484090e2d1da63ad818d0e2e19c4324872b0ecf112422380608ecb15942cb81f68ec7122429847618ada16f22aec001026a15723adc72b0ec61d6c3b0852f04da19c43248297052a018438b844708111d8e3ad87610a5e09b433886490e560a5c14a806106521c5a3b0c6490ce21cac3b1875909c21d6c30e87610e2e0ca403082950eba09b23b1c72b0eb6192430e829704da07ac0f680150ec21c5c22484088ebb07ac0f680148eb719c4324861d0eba038c38b80cb019a1d543ad875f89b613840d7833f00951d763ae861d0c921d543af81eb002a1c5c338864901960cac3ad84e08ebf187432487550ce2099407e875f09b6138419f8761002a1c5c0638329009601840d6812d839204b23b0c32b0e2d1d7e07e86710c92073403085130e551d7606687168eb71cac3acc5150a2601822bec57d0ae300dc2b0c5610ae11d5e247832b09bd1d5624784910029157601b855d0bde15ba3a9c5fb0b3d16e62bd85ef0b711d46194874f888e10023a6c32705711d2e2be804c8e930ac415784d88e8f08f429a4745828a127a3a1c2490d350f261e4870b07b61ba21e4c3c507921bb2357c23d04861aba3a0c7410e861be41e286fc8e870f441df870a8e831c1438983bb0e51) (ReplayFast.packedGroup 6 0x9241218698919f060426e48cd8896113400643b3917e0ad41d948cb831e225a464c30d0a510ea605183a881a303fc06848c78e66131435648c582be12d2461c27b09b12306270864b032122fe017802b076522f608180b691770d9c17c488f803e223a45cc05b08a922de00f801d041d22d6248845383c214c2227c45300ba113a459c05900aa115242dc48f0a611a6e08180b28cff220442d4247891612aa11cc2390d3608ec33f4239848e08e434148b18d16028c362488191021c2c1e6868c9147004c094832d09c119561cd80eb07291096212841b0ca9224e056822891030f141ee868890ef18ec1e280148ca3003c0f1865090b71ca438983c70d29203600f801d0425202e017802d0969192608e86488cab0fe420e864b0095194604b864f841e08340d5814a8c9b0cac15c464b89b2068c2704649833e0522323c48b1019190e245880a8c7f0ef442d40158c2e005231ec6150c7d18de30686368c77187432346358c4a18f2319c6290c7518c631186348c5f184c319462d8c1618c230dc6070c5d1816310862c8bfb187c2fe45e18c1217822eec6110bb916de30d85b680c3181403045b58c0a16d22d4c6030b5100a600d8028804717fc011458f802e163a300c01f110100ce00d8032806b006c01a40618c020182006c00d00c1002e00580608013002403040158c86005231fc63f002918de31b80148c8f192400a463d8ca2005231dc655002918d632780148c6718f400a46318c6a0052317c631002918b632680148bfb192c00a45e18c6600522eec63b002916de32380148b6b18bc00a45a98c5a005202bc0570029015602a8014805f00bc00a402d805a0052014c0290029008e01180148b1f17f400a405980b20052015c02b002900de2d480368aeb17742ba45858bc216122bcc5b50b1d0d5e2db8356806f15e401b45738ae600da2bac575006d1dfe248877e8b3f08fc2cf486b891621aa406c00d1019202e006880a90c300bc449407f80fe2182409c00d10ed171e24185c68feb123440941d3878a1fd2033c06703a5024600c809086eb01a41ba408f8032023a440c19f11450d160388344901f008440748098042202217cc02f05f10bd601782f485ef00bc17b438380e20e0a04dc01d0135027600e809c83b701bc0ed411380da044a08ac06d022900ce0148032822f01b408b4035805200d23bec02f0ef902c601580b0816700ac05940b7805602da05ac02b01690596016816485ab008416a409f803a027a0b4c02d02d1059e016816685b3008416c42d780420b5a0a6c01f0299052e00f814a8293007c0a445fb86762202141c0210505167e1e680a30a6a178c2fd859f043122be0878241054d22b607684271157012414348a9865210021afc52706be14b2453c3290912143c26c45e9891212d22e6c2350ed105be0b783168b3317a42cc42cf859e128a2e3c4ef09b20cec24d45a585e20fca2bdc0ff04cd09ee27584ed009501362bd804c8113022413d81f68aef00dc2e685768b27028c11a821b0b4a0ea22afc5f30b8d00062af80008ac300dc2b085928fbb1f7413248a5836e06d410b48a3823a05322dcc5b90099228609781f490cb07b4432489f8886154244ec6f9079a1a1a44dc4bd0dcd2266167849a912f09b413280e30ebd1f5627a87d48b2301342bd8590912b056c11342a1820204143c2429f8542016c14f43cb81460f2c1d3489385ea0d6c1b4852891230eec1c347818f02223e010849e868b0d141c147f98ff21cb437784c10d491f0e01687c2911b142c445c2950a9922260eb850b0a55221e00e80210735221632380608bdf1944030457b8bde15ea441c4b90e352206157832e8bcf1c7c1f786ea8b130074010839c88cf19d433e8673100a19e4212807100de014402784c50cb2140c41a852b0aa21224256815b08cd15fe2f38678814f0134053857f0bba1622416c293045d206613080ce900b109433e882d0ef51f6e33e87d38aa614e23ccc51b0a511de627d84aa8eab01c403784fb0fa5175e1f7875489a707f4298422389a6088c33c8669007200f41f183e7084d134e33684250cd20ec42eb8051009e18bc029803d0162206403d867d0a62220420484d30aa2152c233c4670539135e26b84088baf088c33c84250bae116440285550cf9175e33482230cf2109401c803d084e0f8c3c283af015a0f8c2eb853d0cea00e4302862f00a60944129809b0cb20e6c3ed8755097619ca111c669044619f22d3c5b50b4d175e3bc82f10f31088e111842500e201b42ab847d0a960f9428185d70cc5088e01c803d0446109a440c01100f616ca111c07100de21fc33a85030a52088c24484ab09d20bb44148672844720d4240822290ff12dc25e86730cc60f843cb42238a621094028804f0a0615442a584ad08ce088c14e487d89ae09b243dc04f007221e603f80ce8f3314c4302862f0f3121de00882f101620eda43ac1dd0a6121be0f285309073181431788390a61219603d826683df07bc2984797897a1e5a3d1c1df0fc91e5e3aa86628ebb051432d475580e201ac3cb45d983c614c22e0c5c10f4607da2ebc4bd0ce915b62ec85d688cf19b42ab84668a8b219433a446788ce109431786050a8a14c43ae826108120cac33b4545807200f4213867108ce0a4c32e854505121094038806b0ef619e411e856d0a6a)) (q (ReplayFast.packedGroup 6 0xa8a000c0010c0d0346021803f000e001400182890a9e15342ee843d087e10d406843a9831a0a541364353832609aa17fc5350f760a9a010c021003a0f7c1cb401782f21822000c003000a001c3068233000218d400b8615011309d43b84017802e187400380050006008400e85b7082a0e7200bc007000a000c000863507ba183441285ed0ad617ac2b685e50b2e17cc0878459046609d404481f5115e0664145828d0b12043c1ee86030bfe005c2b3854108c60d4c2be40018c1a08cc003800500060bfc30e839f0c7a0004314439f84ea022c20783d303ee20742cd40018c1a0e7c146828b00060014003827505fe18740878233110e13941dc83ef0c2e184c00085d50b12117c21482dd8fd218c2042c42b11e9000605186030bfe005c2cc85a30b9202140fa821b05ba046400089010e960b7c1d4439f80060014003827505fe1874087860d046617d4153863d0b5e13942d187690c2d0e2e05883b681a3034403081c704d90bfe30689650c2e028c1198275073e0ee41f683f10c2a184c045838b03ee16542cd87e70b1a0bfa1cfc003000a001c13a860d12ca185c119801d073e102c23c89350c7911e604583c10b82209a1cfc2750c1a259430b80a30466008400e839f0c2a022c1e0856503ee10a42cd858d01720424314855508f125961f385390aaa18a249ac9350b6d0f5e1eb86170782181a1ebc007000600141eb862f0c360f4c4b2861c87af0f5c30345898b1218724b2c02100360e041f2831c92c712f4302495b877e14d240cc18d00c10376260861281b3008400f84a281af10042db40d581b20a9c06b80d50711036606e80d9071115e621a854e808718a440c8007000a000c02185e50be6258c2a385dd052e098414a85b70c62102419480608087001c0028003008618d440c85790c1a08f42ab861d004200744ad88ed07720e6c31e49639032155c30e8003000a001c2c4852f0bba077c2db86310c5a13f413a85510a82112422384e300c225860c684da8b13001c00280030816103c2c4863c903318a440c854d0a9604144b0844700c2223430849618006001400385b6903318a40038003000a140c30280430c6a14bc40c495f898a17824aec4fb0f89256e00380050006010c29a863491d712dc302488f882a16da423c43f00c1206644784b70c3d108e28584228f0f1e1c3ff456989560e36258850702c9010e02188190c15010e00380050006010c160c2410c35010e02182c107d2256c29c42c18a5e223c30f804309ca185430982c1108e166c2b488eb0ffe18244ae853d07720f9c1c6840f0c39257602184e50c2a001c002800304a6186c1eb838d0816103c2db861d0862100c1f38945076123ae02184e511d61852423c04309ca1854475880d84ea07da021c007000a000c30b8043101a211c30a88190c5a186c4ae861f0ab214e41f88613058209d41c5484787da221a40cc1df0c212036020803f0462206430581df050a203240cc2410c0d15961e0808b108e213a278c3bb021e1594413421f843e12c2211c50900c1010e278803f0086108c213888707de001c00180050c26257430f88190972181240cc6290a5e00fc00380030a0612ac17a805d088e0d842a88819081113c6278857983ca1842278c5890c2a187430b860d0c0e103c1dd8007000a000c051810f0af2170c46d84f092bb14bc447495b8aa618a23b0c3bb109e1d8446d495986c6101a2bcc23b000e001400185790172022c278c60b03be1772272c3e3110d09de27282770a8113be27884ef0095255e137821092ab031c203495389821ab24a8c4e90a490e2e1e0808b0b820e2a4a7c2ad05f1253605186968ecb1d942d0494b84ce06841364949852609923acc7590db51576338800b001218ea098c1310ab91de62448778928f0944113494581f602c24a1c48b091a18c24a0c2190372086a16ec2dd074d24fe0ad825302f1021604281f6918314bc460493d80160034015493b89f612b249cc2d309351dc61ec808b104a1dc40fb4937877e0e9249ac415073110ee1f88538887310ec21c88e69267009c01283a6926300dc2dd492f855e0cec16b492d922a0e72495c487027a1272494c6f7120e1ce206dc10d01b6117a493c3e10729246648c8400924b13a424d49238b0a0242490c64909bd247e0f3891d892214c23bac1e70ee9246e07f8080923303fc203491782c612d248ac0e100ee026a489c3dd0a69244604a80ee8afb0ccc2be490f86720e0a486c10f054d242e32d8009001a002c31643c5878a1c52484c40f0df5241e24087ce920b0f74345490389821ce2480c0f708561d2a47fc4bb0e7123f600585e091f7002c31a48f987ba20921b9c41106e523de03983a491eb0dc423048f385a20e52043c08707110af6026874b0ade0af400048f1897e1ce2477c4bb0e6d0af615e838691db0f4429a48eb8116181a474c3e9063917d604588af0bea07da0c2c491030a136a473c00d001200b22e7c4810b9d239624184f10941238e240849c91c30d8c2fd481f903e14d246fc1e90a61237626386ea91b70f4c41348d989921bba46bc2490a690dce1b9845c91ab127c24d81ad0291205640a83828fd71fac2f148d391a61bf41de86ec91a70eec1e186e68b07160c04848d186d20bd2442c48109551a66034806508c119b63368884881b103416183868493) (ReplayFast.packedGroup 6 0x1bc29485430a5904d609a86110ce512a604b839c826b12543ed803d09520fbc331860b097204d433a44a9892a1f6c038806b007a185409a86750972198c1f4861a826b12543ed806f00d61224246861d0952129c40d8659026a14dc0bd461d80e201bc01d803d1065186e42c82b5062d185e2a9867c8c2b0ac416c4613880219b2308c4830ced183606684068c170ac416b4609856206d209ac03b1086053409a4271900a09c2303c2f50955180e0ad84c50cb1023618d894f0639021e129853a806f17cc3d0840f070e021c04680370a81037611580dd045117fe0c784de8997083c10580e9099517e60ef820b0beb09f413f804a8bb70784243820f0416127424f80e90692132e0d7804a825b124426581ad025a0b022e0c1eb03da18da2dbc255006516c61a580ed009511d61c083eb08e9169e0ac84ac89cf19740058009001a18da19bc1e30912078417f81df11820acc255403f895a12ac1738161005d00de0cd803f066e00dc2ed84e68b33256420145898cae002c00680090c3515f611982168acb03a404d44398d3608ba09ac06f00d605da021c13500850006000843889df000449e44af800213ba215c00111cd109600088ca80af000402b4423800222ca1ebc00111850ece000842480ab000402a402b800200aa02cc00100b100b6000802c86ab000445f402f800200ba17fc00110150b7600083b2858700043ea42c18002225a13dc00104f50afe000878280970004025427980021d7a138c66d00e201b4424422581360e720dcc5fd097218ba0dac34905ad059e07180ce8263067c0c840b984ea150201fc2c3057e04c2003c001005a00bc25b8006803b044c23d40078c0a122427d84ae800b0e9c1aa83a48007028c05c400180060f5c00040038002001c00280030c7a0ee44434017891214444b040018002005c00e861f000e0014001803f0c160944127842280c314342a6404384f21e9a020c0fb016500fe0038005000618c4020803f03e20a1c0008043000e001400186290b6e177414987cb12920464065881880430bdc1db401f815e08ba00dc36f062d005e0028003000e007430f80170c6a000400d801f098a18240bc815b11d5005e00b861d0c521554308800100860a4c2a682270a9e072c2be40178c0e0014001800702ce18b400b8615036a0e7a00bc629002e0004003800500061774318855309fa0a4c2a64017800a000c003801700c2223c0104061802e001c00180050c6206e4314800105360a64030857d0a2608762ab854a8373000c00080430c5208a434d85570a9d005e0038003000a18d430d81670c5a18740878017036a0004021827505fe0a241144017803a187c000801b003e06e411284c5002d06e600e861f0002010c25b84c50c42225430441b5800a000c003823102ce0b043164167808622da0a8c40106d6136208cc513088e154206ec1c902cd03460dc80d081b304640fa40d1836a0a92000c0010c3e007606c84e90c45000600380050006037431a81510c1a03441dc85650a6a178c2f687530ad6000415282a703a2087431782dd0c2e10ac00e814f04e110ae003800500060374211c95f0c690b760688007000a000c1f2861b021e187200ec01b003e05da000c0010c16010c00e801f12ad08760018005000e0374261863482a3188c314828909fa15342ab8003000e001430685dd0c52000430580dd0c6a03441dc87470bca17cc1448043003a007c10885890b31037631480d10086007400f80010c16083c29b8041000e001400180dd051217742a6888d0a9e108c27e819301fe09b206ec00700060014000860b0086007400f861b042209bc06883b90aca037400a83e70c3a043c16e82a681bb001c001800508561814000860b0086007400f820f04aa178406881510c3a0fc406e4151800e000c002842b0c0a1834000860b0086007400f820f04aa17840a885650c36028c10e85a30b6110ae0038003000a00043058043003a007c10782550bc20344215861d07e21ffa215c60d0aca0344021801d003e0004305820f0856185c0038003000a186c05185370b36169c2d8c5af042209bc48645a78b4608622cdc2890f5910ae0038003000a00043058043003a007c107861b042209bc0688537077215941f3861d021e0b743d68289054d09c630d80a304390346000860b0086007400380050006007c13882890bba18a406882110b1216640688003000e001413888870c2a162430e8629051217dc2fc87bd0ada10ac312861b021e0f4c22f84290aa6153a2ccc26f0086001c00280030a82138c31885b709fa1544224844700c20ea40c683ff09b90346314855704e2034431442718aca09c22bec43d108d1596000860b008608c445b42718002182c021801d000e0014001801f04e2168c2d385af0bda10ac2b24271800e001400182710b5e1ef42be86350857181c0038005000620fc215457d8c1a085c10c80a10002182c021801d000e0014001801f041e09542f0861b02a2028c310878700290b7630e85b10ada001c00280030b12117c21482dd0c5109c6000860b0086007400380050006007c13885658c4a1e24108861d04de243430d42718a66183410b814f0002182c021801d0036007c107821104de0a940e8817704b5065e13881f5032e0a92272c159096511e60c6826c8857221c31e43df839a))) (q (q (ReplayFast.packedGroup 6 0x1d943b442d986320c6c1a082d88b6b04043be4581839600e600280388aff001422688cd00160024273802d005608ba01bc1f3006d150e0f48892806f006401b40898496022224bc52f114502161e18084885713cc49c43e58a0e169a122c48d118908fe24885fe844714342f4413983ca252207bc36101ed04c624b860880e30474098406b80f62512031c4891285014e002800b0012003430240518fee013a020c07b0081013e0028009001a002c17f403b800a1f0a01cc00b0855001601c84e30076199c32b805300a2013c035890b000a0be4338403b848a198c031867300761f3a037c2d1073901ae11f867900e201ac32c824d0cad01ae038823100c619cc037806b10bd01c609c8669048a198c01d807100d6088c18b82e51071088e122866300c619cc163822285ef103c4484139847e19e409c85350bca1e8401c84e3048a198c03186730076126c2a182d10ccd08fe17b865d0272018c33982450cc620142eb866707ca19a432b823f109a150a1f2c0630ce60914331803b00e201ac1f4831d058e20e209cc2450cc6018c33980050ce20f9433c85d70272199a17bc1dd05ed150e0318673000a19c401d8039081e138c3b3889088ef09d411981f4848b11dc33c82450c2e20aa23bc245000a01c4037853308ee156c2964477848a01c403784bd100614a2217c1eb0a610fd612182750f4d08fe028804f00a608fa1eec1e50526089a122c4e3007104e61e9865680730bdc01c86790cae04e4217865a82730f7433380050ce20f4420782450116207a01cc03903da198201ec08b046a07da01cc42f007600e42e580630ce61964028849f0cc207ac0f285b502ca0b1c1568663096221b201cc3dd0cce001401e8039084e04e42da805300a2013c1fa890b000a19c4207867d0cee19b4330832b03ca100432e8429088619a43b0865687bb018c339803908ee0f7433c880507ea19dc33087e503d607b42da809b05960e7209cc0630ce601bc0358139024a05da1fac0630ce601bc035857e87bb00143388051009e014c2f8890b0cae0f7441282450bca165c1fa85430cea0014031867300a6014402785f11216195c2c0839d05a214cc1cc887f07ed17c611180630ce60b2c23b803b0e8a018c33982cb0bee0e7400885f08bef018c33982cb08ee00ec24f86570eba160600286710c0616042fb4603881602e22f8c039013516fe1fb83948b031ef447c457f828a20c22b0c1ed0a6111de32c84770cea150e03186730eaa19da23bc0630ce612fc26086790bae198a11fc23f0cd911ae08e814a88af063c26d406380c6195a217c1df0cc10fd60298051009e242c041880c80c719f403185530cfa1254038806f0a5613f4400406380c611ac33a40638cfa150c33e842f0a1a018c2b08663092a14cc002803b00e201ac01e84ab0f8a0b9c1fa82d9063910be33e84951069018e0318679085e180c22b442f80c619e42b0866308ee197411d842f0afe178c3a9821a8aff08ec00289130ce1018e031867c8ac319f426185438cf2018e2a9806288ef19f401d8459829e1fb222bc03b0fda19f2217c0a101461e4c33443e5800a219a1cfc01101350be6120839e85ef00ec298427183ba251a12fc11b029508fe214857e844700ec41c40f785660bda002c67d0aae0012036c56100cd0016038806d000a208c23d4005800a115c333406380e201bc3c740058cae0014031883f0cf1018e33e80f700a2013c0298270800b03dc038806d04be10a423d880501ee19f412f842900c6197411186570782178c3f3875308b219e411f800484bf178c3f3867d01ee088c32b83c1109e197441180638a9e0a4c33040058c56018c00240f78aae19f2002c0a3109e25043b4800501ee1604217422380e201b4028804f00a619a4111825f0cf20f9c1f2425f84be19cc111866900e201b4028804f00a619b421882f908ed097e11186690cae0e1401d8051009e014c12f85430cda19dc2188401065620e4044890a8aff00ec201853103be21ea2a2c1df0a61097e11186690076014402780530cda1984218825f0a61027604e82108a87195c1188245049a196c32c81450be113de0ef8210894b0cac20043e58c4a11da17cc3e510510ad615a82f888cf0a24457403b8c2200ec233857f0ce9119e252848108cd11ae25b8678826b0334135403b88d604d433c803d0076199c1ca84f70ce6182c25b86750c3e188a27bc1350cf212043cb8674807700ec028804f00a600f427b846b070a04d433c803d0ce61854428446b807601440278053007a11ac27bc483090a0cbc309446b8ce604d433c807100de01ac01e84c3096e198c33a84890b7e187c4008529094e0c5c30a83eb0ab500ee09a8679009e014c01e8543007613dc33985450c3e130c415866308d611541f08615106d151609a86790a86215427bc1350cf201c4037805100a6120424186750a3612f433186210a5100ee09a86790076198c25e84c30a8900ee30e854300e201bc0288053007619cc24086210f3100ee30e803b007a125427b86228c4b10c43364623826a19e4038806f00d612dc294831b094e19d230ec1350cf2122424188548a87150c30f86750c3a198c310857f826a15fa310c07100d6121424b8317063a0eac45d461f807600f4244848109ed187609a84bd0cf116fe24485be8c3724c41ba454380e2) (ReplayFast.packedGroup 6 0x14c33a84bf0ce125c6223877292df0a44147800a826b07b409a496d8cf20e724a3c1df019a251c3b6496b91d60e6a4b4c4030802031c191804a92cf03343b6894b04ce102433c889701da259619e842692c3002433a45c183ca17024afc50112c1225e20b889692b303dc1db4021801a180c0104957865213fc26c494f929619e24a4c32700b11b9e193800c8c27012430943d58dce0f441ea494788120cf42fa89458f7209ac0e281928c0b06ac14345e18c0a18d425f85e092871214243802a928300340658408927b17d40ef809c8e9313f43a443b5805e00ac1da493983d6060c136483f8de6131c35446e78dce0f6c37e41c7838e1bca376c157039d0f561ea86ec838f1cd4388883f1041054648c8151038e003249ac553111924c61aa842290fb14bc1ff887c91f707ac47d491b889207b406683a910cd244e0a981ce86771004201833b018e012a487c48d085d243639c89098d5a130437b48fb831e09b2469c8fb016522e602f88b890a303fc3d685fb00ba01da37cc1dd04a2214429881210c9d0f3e46986e9079e1be2473c8e70e0115e62aa8578920300e4301822c91fb1b6c20786d491f7040c07d840482a30ca40a8489d865210cc20043d987b2227247cc009018a23d60c0804a91e71a643374245809e091417f48eb80ea00aa473c40f0e49071e26c81c709bd23460048053001612dc2fe41818a2a060426d48cd8aa2231420048cb8282082a462c3650bf5230e0d08210917f12440c584da8193030406488bf009503fe20080ff080d22fe0c2805481ff03fc03b48b782c608ba459c6f5098e1aaa454c92f05ae0d1c20048938012033a1a9c28f03ca0d4a157c2b1055e137c41a874904c61024082889291230414448461f8c06187c19484dc910f077c44348a38a6222d40f18054911f0044195888e912f10640254879849e2142344c87908110f661ec83bf0d11224e1b5800c911f223c204489180ba03f42fd8408911f039407e80ce910f17d4108487f9152002243dc0fd080521b63b688550801219e00483630c19218e0f1886290bf0cec15782d490b31b4c36f84c10d3921562fd82af00b121460ee820e909b1104006800906a91c2e15682f4879f0f3c38543c9848608cc367407780ee0f22424c7330dee211e25c8738907f1bcc1ea870290730eac17a4837852a0a5c0054835839a071426d481d903a1c1a419c10501fa1012418c69d098a1b721e4c0e1019d0f0e1e486f50e260f0c3944125896a0494298482b84aa082a346c7150e560bdc38343c58e560f1439f43c190560f0434383c70df90f061dd83c10d1920ae38586f907a61a22414c30d06820b52413c04b064a0f5a411c1df09b613ac13d86298bea18a240ec3d1077e1cac21887148fef002c3fb47ad8b3217ec203461f89fe14043014137826e187a1f5c3eb0f59206e2868550903314c40f081e3005d202e297820e8fff120425647ad8902196200fc44d089618b40b1801f0a5e079c3d684b4803f058c117801f075a0912316c1e90012058c3164655805a08ba312c3e10c49026e1cd865501351d1628b87448f770cac26c47ad85e200ba00fc01f045e18b43d687bb0ffe00aa00fc29b003d201613a82a69007160425848018bd615b423047ff85e212d23fbc009001a18ca3edc36b020a073400541a98a5614940d481da8fab0774127889481cf039c08947d1801a0024005801489df142c28484ee8f87077412785f08f771234245802a86b70d6c17a47ad8a2e146430147998526154231bc4370c6d1e5e280879383ae14a23c7c1e303c218ca3c4c88d0a9a1424301478788061004063832500951e0e12980328efb0f8c1d7477187de1f423b2c24b047a1a0a3b0c3ef0fa51d7e25688d10961062e0c5800a8ebb14642a64439852610e42a846a789fe140400445b18b621a9425f872c8b6312dc26286a6800b00142d845b7800a16da2fcc0050bf1176e00285da8003001400044ef800a13ba257c005095d1096002842487af00141eb400b800a002a004c00500110036002800c8587001416142c1800a0b0213dc00504f5191e0028646857f001415f4033800a00ca01ac00500691d56002877c809700140254279800a09e23a2c2eb096519f6002803900120034005802f096519e6002841d0836012a33bc1ad042119d6002800d11f517be0028447089217ba265c54d0b0208ba1a4c005028a1ecc24f8349099519ce1d688bc8beb00142fa461b88ba036c30d4671800a003447e45b5800a08ac25885b5095919a61b284090f3a10042bdc0e50c211086082857a839714bc25882470396059220fc005083e1084025466787862082331c41b080d1986002800b001200342ee419189b2064426e465d800a13f41eb84dd0a9a064624881c50321196e075820c8cb3001416888f30936127c32a834b035a012a32bc52f0206246a196c36105660cb231bc005064a012c20c80c1080518b6056822e8c5714642a8461181f61842314c0c704d5189617483ae8c470404040462186b2243a30fc15502f118761f383ae825b00141958325018e0334025812d00ad185e19e832e8c2b102420080e5019d184e02284268c2301ec0674609800a153c2da854a8c07001400484ee8bff242438b45f78506102420080e5068e109a2f8c157044d17a607482868baf0a6428a854c8b97)) (q (ReplayFast.packedGroup 6 0x31c4a2409381261cf2167c37d062d0abe27982ce812714cc116885903be120c30e8957120213a44af849d027e051c1a3897d0bea012c15782a3084201540498622868f0c9416483470c1a18ca4f3c255069120b649a855312e2277c3e845c18072003430184e70b8220b24f2c94b0325278e0f287e50e79278649a855312e216244efc44913bb0a5c2a749db926a154c4b889970c7a11242a7484583ca21122e9c5d311bd268e14b89d88bfb17f44ec86f90753268c0f680cd0751276606588fb138d17f614a8837052e00342fe49c780b611244da89af865625024d1c515031a268c247832b09c1265e14a899693330ca427f885b0efe01622f4c1ed0842252c2f4808090b3216436088590e0e271c39548598a6608b449a855312e22164224890b133218f24c2c329130a26ba4e1c05b0196100c204833d115a184c213826b01d6188c492832f0026064a492c32b031e015242cc553126a153c3f48837052e002429fc00d0c61023635889590a7e10cc2ac808d10b114fe4ac84330dbe1b744e1808d8ab20fc41c0853f0b6e0232116c22d0dc52406241892480330d4400c422d92b208b437284470892275c330422d8d861b5c36a86db0776256421488fd0b8a1a12113c5471202055c116822703d202ca4ebc2991099186e3e180dc89e3186c27884350dc927560eb8526868b14ac1a285269333157417c858892ef1a5c42786d08c7b0024006863c909b154c285854c8f930024006800b0c5d18f6005863c89e313c430d4699890613a441a44f18dae1b5447e86db085213c230dc9590dc5006600c861a896b1114426401f8532007a0e2c50d1332122403087c90a96113401d84b5009e07142708835067e0cb230dc6990c35234600688d08c470334311494583be251200fc519003d04962468124825b1344096457f889615fa472c48311c921ee223897690a30e4c4284821820a21ea0e5c0130395118e0228462877b0ef441049a38a2a268a433c8670ed9223e44784a49083123442043e788620f9a41cc367107110ae240842a800b06bc002442d885a042c22f45b3853616ca1fac03707e9255e274895692f70fa41d8897b075d27164e2873293a714b41af8382907f20fc39740218a72152c2a789710a1600821dac3b1090613a4298849d00fa047c1da49d18aa614ea2edc13f0bb5172e04582350b9521663da803510b210160a282550bb605a60be817903ae05a206fc47b01be1012490c48309d2126c24e885f1241273e2ac843a939b0a6c33044f189e21a1230ec48310e91826298811f093907f62a9854f0a761dec28487e901fa22442018409067a0cbc242853103fa127a1f3c3e7076218742aa860893971a7426386d292b31b943f486e080430fa401080fd0202256420449c9938e1b024e0c9c10e65271e17c8696937700444dd8408938b1bdc26386ac8bfb00242fe49c389721b4a4e0c4b90ded114e2438452937f10541f68394937b02dc04049ad834a069c10846f9801226b206ec251116a077437c853101ba123c47541b980a6002c004800d037115ee200857b081126ee1b2832e90f3051443c49b98db61b0c36b89a50d0926de14c855091f301740088327019e1022334c3690cd122fe45f88f900ad239620e8679095e23940cf84da850b0ca432541a184f20684142476b864a1daa4dac297130201524cec4f50586031c4ba49578906255a32ec4fd09d219744ce85249367051c33c85be92370cf420444a189fa13a4250407788060e7407e80768943120c41a84db00e212823ddc5ef0a160a543dd891b136307b44a74977865226bc4bb875093230ca44c849af84f6255a3c4c40b080d132e0f282930f12132a4d6c00b001a17f24a7c3fb129d26ae1ce864f041e04ec33c47238e461c3436489a50d1d269e4d387109353004400982b703dd16ce449800d0b65269e39386930d9a2696087800293470a54212805693431b4c2f187e70dbe1b6c33386d68ce3002433884c50bf9267e201807707391776004800d0bb926764cd84470705197602380490cb9266e27e854a82a3123c195815089af033426b81348133011404c49998886152a32ec65d0095265e14b8837001a002431e465d864a19724cac399072a24543d64993819a016235dc2430d752646325897e846f08dc10c423f89d608fa4b2c40901d625924aac1eb04d5233e0e282668ac305fc132455d801a1572231c27b0a02233a034c5d30ac10196034806508c51eee21287bb0c6a13b413d832b0cf225520d8c4ed0361263e13e814103be082a4c6c059065d262e24889570016140445f4967891e0cac325423f864a08fa31dc63d081e18ea311c1ed12ce188c0044989891e0cac4ab895f1281261e02585f501d6084a32dc65b0095261606384088c53077c314804a836309f40ec8187028206c24c1c0cb129625d23ddc4250c6a123c3dd4425892207ac212498183da259a4bfc6790f0d25f60ef85f512f923ce275832506fa0b3420d834c8cdf0024338466591e619941e8866e92fb099c13280c712f91936247864c92fb061c025446b864a0d32089c19f08d503e607c80df81be044a23ac41508e925ee05682e5005d25e621b840292ef0394204496d92ea19e44964099813225b24bac679080519d614b8295001219d24b9c32f0c1919d614a82970ce925264a4874e8ceb) (q (ReplayFast.packedGroup 6 0x122c246802a848b260416c8017001a002c01788030489072e17381ca86bf12c42c084aa840b0d941b084aa837312b41b484b0803b007401085550876008400e843512b215542bc8297052a08144b881b8840b008400e843512b215e42aa83e706be25c4102435f803a008421a89590af20a5c14982950aaa152c01a840509be0d94130c409019a09840568530840b0a5c14a82891216265c2e087d1040a16221a6c34d0c0618a21a6c253099d0b561b08314803b00843c58021139e007204ec3df013a0a8a158c1a302690abe191834c840b09d42e541b1878204d40f5805681bf12142438056815b12142438058811b07b43eb401d804214cc00e84f10119027e219843702d1007600e8848813b06fc295401d8042007421b84330fee1cf4049c4e90906257a00ec0930042156404f801d00be0dec1518981015a027420b8419112e186c0d840ad86f6156404e8419112e0b0c0ec835e813b11ec07c8402803b008404f80ad0126037c10284df003a105c20c889710e6186a00ec5590eda007404e813f028e25a402b401d8bea09fc1bf801c840b15640d840df8042156401a87f703ae1f3406f8419018e100a06fc1d70586012c4ea81430b0205da056c559120213a442f8989101e0b541bf80de813f00842ac805d00b614e404f82050a36106423782c30a49027e48082af05b2217c4078832812700842ac80870f6a14e449080ad086610dc23284df051e0fa40498865013d024e0f2886f07d2121406680930c1902b60108559010e02b431f805f06f606a41b280df082e106444b82c30a5a069425182bf05620b5231fc021015a1564043863f051e137a31fc98107d1137e3e48053098219ba257c483030e12bc26f462983ca094c422803b0451024e197894b0125187e16e849b067e012a30dc1471279185e44b87868b7b001424e445384ea1b021f4c4b503ca21bc24289430ca90b7624f81ad09350b6615780cb130223ec02a42af80b601744d742058196100a056c0cb03ca0a444a5889712f1024e02382868043024c05684430aa600820b4c7c90cde131c37c409f83da03340048081013e0f02015c02f00560eda056c6e50b7a024c1f4853d05ba02b40ef85b70a62081416c82e905ca05a439e409d83be027406383c082d3077c2988377005e03340b484450ce600240408207078108160ef83e90906114c242823f1262110422280cd00120f042fa8205055d02b616e85bd01260fa429e80ad04ad12d6243842e8783233c13542dd812616f41f4853d03ca21bc1288783096a0f0416c806905d20b94017896f0256099416e88ad075a10042fb832f067223a21e0c1e507d212142438355078225ea25ac1e501260fa41bb885b12f624c41e0c3c1096916f6056890c8b7714b429281c103b5150e25c8732815b024c05687070e560fa43cf89c8815b02b4424437783d62472188c5bb06e902b604980ad0e0e1cac4e4879f080a0fa401a423f875e0ec41bb82e90b7902b60f2825310de133c2428487047e0334056854301020a441888867088225922fcc78d00761ec22f8c19304d116f603584d78812185c20142dd85ba049c11742d986320ac416c44b58882111400584b4899f079414785f088d708cc10c43c1819a02b4147808104ce027e074809e86ef0ebc1d882b300d61022188c1ed015a0a3c1488039045509760d78286847f00ac016822a8363095c29d40a98652101a049c533045a024c41680a882e725444e387d081531c54049c173012614cc11680a9126a154c4b889df00a61be425d866e815302a439e417390b202a439e80dd8aa6210a054c533045a21640ef80dd01520ea44ed85530fd2216c4b8842908921704004855d0c760eec2e289e081bb077c248818f13d6208c27f800b019609ac11f85f481532164299822d03be25dc4ec8169117214cc116885903be024c4bb80a901ba27640b986a702d20334151800910ce252c133835d000a076c294417382d210a40828657078221f4041860d081609720b4c0cd09ae20a420440a990b214cc11681df0362276406680a91172063420483250c5102a6299822d10b2077c04989770152276406682550a7a0ee424781690d4e0a8c004886712fa2604133840b101200141bb8429117614a438381731016020c2de417382e60c5c39c87330c7e1bda0b4c533045a21640ef809312ee02a44ec80cd04aa14f41dc81b100ba196c4f683f302d217e4041837d062213ac192846b0812102c214825d8b7a1c1a054c48f0a6608b431980a9051e186a054c0a90d4e095424781df0012219c19484cf1056202c00288eb09ba09743d844cf81520024066832908120d743538255091e077c30f8135041a133c475852902da1e3230fc0a900120334194840906ba219c35381df04120014040861f0a5209740b6827081530a4405487b092ef21642998545045916f61c485bd0fce25da32dc1df00ba27b410481350842196a4f6c0cd010222f431149eb8a02063441149d990b618ca4a8c3a9001620dc4ec41138226052c0d5813490530c942fa465b819a077c3c3898108120974192865a812714cc116885903be024c49a855312e220a42a28485090e27ac004895093d711244da4951890e1214318489989e62262414c5530fa6216c48084fd105225424f4c40f0b892516022861d828e0afa1a3c5f50096) (ReplayFast.packedGroup 6 0xf3c385850306be19f4123860b00ae0334331457b89020b2c25a85e90a6111be18a88a9125e11ba0e0c57b062a17c42818551052e19f40e086110c2f10043b685b48c2319f433c890f05630164066840906b20d84259816503b214a40d782b08383122c0e045f1862a08543cc829303ca145c4c185c08bd307b41ef45b5840a12344a4457b82d2111c22484350a0616d433e854703fa16fa1aac3830a510a0e26184c50d3d07f633c841b07f605fc0ea8383050609a20b4c76103fa05a422187850efa0bcc17883550af6122440d82a104e115ee2bd832f09ae011c308435583fa110c3be82f105e60f8c48785e903720d522f4c1fd0ec614342448377075207b42d382ff0b6e26ba21bc447089210da237c48b038225020b4c16903fa17a42a9850308de1f4a253c0770a9d11be253854b0a9a112414e81c908de09c22f4c1fd0aa625c428189df0b69043608682a68b6b222c33e45b389160bd2237c4b3091620e210fc5030ef507a600881ed019a26d405b876d0722020205ac297019602d20b4c1fd0b9a05a4244850d0ec6237c43782ff0656275c460416983fa17344e8825304a205a424088df08de0f7a0b4c9d103fa05a449781e9043e111c224870b0b66011c20d86630af2224c29b85e88b670b5c30585b70a32245a10fc5b51152122c10f853083d324bc0fe85cd042a21bc245860b1152106c22384490c1a015c2e0416984a2094c0fe85f103d214dc25385e90b6611240b445b383fa17a4253896d0a9e012402285b283d307f41ca839b0136106c48a81e900ea185c22384490012186e14c88b68c2f26ec3bd45f184a208540fe829303ca17c429b84a713be17a42e045f1872a026c4a789808bd30a643ae45cd83ce1dda0fec55303f9172e0f2894e844f111c22482268b6f111c224800c8b6b0ab445445a7888e144c19489910812123c4c9458180120034014457981fe0e622afc3ef0f3d137e32684a900ad07f60fe89710ec221a427e87e90a9a112421a828909be0374043853b068a08c40eb85890fa2157448584e70a93043c051825689bf07f43f484490ec225c42a4893509bd15260fe87e9086a1d8432e87f88a5b24bc09884e083fb25c40fe44f184aa263a0fec4f103fa085437089df0b8107f627881fd13be146e00680090a23002c318425784321efc40241fd89e214440fe80dd04ae153c224866084af0a742a480fd081226a426b41fd89e214443b0851b0a76095c0fe854f0892137a0fec29d0a9207f228dc7610ff114463bd854d08920a72278c4f10ec2142c42681bf068913c620a89bf086a17ec20044cf8aca09a2253c4470f8d11be16588d488cb14442d3443785ea0d7a218c15b04a616d444a442f840a0acc1af43ad8a221382072c4090802039447c4367803a027c1b38449052e206c2bc890f0757032c14b844900b611a40ef8403082e184c2f84367813e00742a9893512e20d4e281867c8637146402b82e7048d0c5614a862a8383145c17784aa813f007407581c109161234244809f01960414217409f813e0c5400e81c109121234245852f01d60c6c220835300120a3c3164353891a0d3624586328637115445c842306ce0d741b580cd10ce12cc234861302b6076c1a98283800a14a204fc315003a0704240848b01d610c4219834d0506027c17a850702c612ca18ac437003a0704244848d091614bc0758063019a0c6c02f850711720f0421d83ab096600ec18a43ab875a0eac04082070a7910ee1f488ad12e510de00e80eb08ca1564219809d086e002404681bb100d10de00e806303810c6e1518468862b070c0464283803a03ac0e08465087610cc2408489091a122c29783f10a7a0a0c253802f0cfa033430683c111c20cbc18e85b707d10a0e18d831500520a0c306442f80b601540f68468879f1fd400541c181d6007421781c1002607ac3fa800b086e032c082842111f6151445683e91079070600e80eb085e10a42a2873d09f61de412282db104e031c0e08437088a11bc1ef832b05ce246426c83cf0816138c38a86c10746157c05c41c184e2070433e446f820604142f4446993ca09b20e0c511031a1384046832b005d06f60e081bd09591196234846d0a7110ee2328852885f0d9c1b584aa81d70074075842789121cf21b2c6b90e1a1b242e6868e86971c5436086d10b9a1a5a19ec0cb09ad03ae00e80eb0e7a13ec30b8245830e13b426d40eb803a03ac246848900c603343b681b90812184c02f832106c906e6066834b0ed903ae00e824501d61fd419e805d03720584151433d803a03ac0f58245067a09c220bc8ad08050fa602388aa81d7091439e8985003a03ac1384365884e064c07681348697246c439433d8a8a270a075c0cb01d509c61af803b0eaa12b2075c01d0a8a100c20488ad067a0cac21383df01d607b41e08622848b00744c0827106ca1fc4487824484e3260400e806304e2141425582ef085e0162138c981003a09140f587f50016032c4a5826704da048c13880ed080509c61438271016b02d408b8106848b260400e824507be105c1f482b31282102428380c7095a109c0de834b068614a220bc4010806032c1af82b3005d09164c0824509f609ec17f80c70f550fa6309801d096212ac28385810326032c2a288ad04d10f9e177874c87bf00b401784b086d30034005802a86cb))))) (q (q (q (ReplayFast.packedGroup 6 0x57e3d689150a1600ac22484470312031c12e828703aa03864648398806311242238443085200ac0b480310bde16dc2ae800b121621dc0178581062e0dbc1be8589065e20942f5856d08ba102c203822501c20e72018c4470056057c06f8659093e226416e83b90cf20e7448a8565080e0cbc00981490cf20e7437081d7122a020c0b48443052a1f2c1348259038600c439d415f805607bc1fc816902fe1b8c11c81c102bd05fe0f7867903aa0fe41fd850b00560a540bf894f072e09a429782b9000a14a4183809a8627142c0eb817b041a0c4c2a3888884731b7410ec4b70e6908360ba8601039d057e10e87ed02be015a0f7c50b088e110c0158169044a08341ce80450aca0384203832f00260adc159814d047207bc2e3c3830dc516fe0eb86ec87071b7c25b86dc84730e740418395077205a414a83830f9606ec0e1825902ea08e42d3c73b0c2215862f5858d134d13be0d781ad10c5133e22384490012145401584890ec60ecc03c8399060a12aa0bcc25902f111be22484470922002c28a83b285ff1224286846f066a0bfa253c0050ced12860cf89a30011126602e83290c2910be12c817487871abc4dc4323919a224414e41f989020b72067c0470646015406741e9852a158205ec02b07c2003c0f440bb852e032c4a54003821e08ec00140318c2217ac2c685e50b2e1abc0ba817b025e00c405e81f90d6a1a0405180ba870702341c143b78bea06221dac1df129d0e5e1fd867912720f3a1c1c39d122a133a19ac1c110210cc615988ba84b70cd4198845c843b0b9c15c41ef922e07ba106c047059a08920fec5310383122c2468056817b1b1c05e868280771c94348870f134a1b2a015c16900761b8c01d802b02d20ea40cf80e39346258201dc0e3005600ec27e821c81cb09144bf403b81c600ac27e81c104b6039401d848309d2255c48089450b8e127426d874912ea22fc03840e580ba0d5420e8679083609ec0c283830a5206740d381a50eae218c02a403b84b6070401584fd01c6083420e867904f600ec0c2805f0652039402c84dd1182025c03888c28077070401d81fd11a10d56252840108060c94060827b0191096e01584fd038218fc24184e912ae205424e84db0a5201c40eb864883fb00ac27e80e303fa1542106c4a51152267a0fec88f037e22a403b841d083609ec1aa41c1807605a401580e309fa25fc0cf804909da0e0c29481d90cea15420cfc51306521dfc2d340e382d200ac223843509fa00ec07185ef0e6e1bd426084b90d561cc40eb848309d2205429440e3805600ec07186df097a1b4a0bec5f109b9038e224844707520702015c0e300561054200819f0aae05f41bd85fb094d067e071802b0f52032c20a84010aae05f41bf837b065e07f4373417d8aae1ea420a80f908f503de0a384f5094500ae01581690e7501ee443819f041900ae370807b01ee106c33c80e30c46267425a838f0056121416582dc81f70a4c07d414183b205040be40f781ee1b820cfc14104b503de03d819f083619e4071803b01ee2674165892b0c620e3e06681b9137610241ac8529033a069c09a419f82d201ec33c841d01c600ec0cf82d3133a26cc25142d3871e1cd20cfc03b02d2038c07b899d05ba128c24286050286067c09a84870bc103ee10a81e50f32252c28585090196170207bc7350de612e4397407b81c600ec200840301ee0b4c1cb83b700f603ec301806b09de25243cc899f0eea24ba1cbc39702d20ed4217439781c6100c20080c7085e24bc436833b058624aa1c7c4b70c590b4e071840100be17ec02d899f0493142c14a855083fb0a542a740e3886a111c071841b070619e420e8169007611240fe89610dea1cdc28581d50a520b0c25041fd8076038c1c786e1086a111c285829503f9038e1cb81690dc600ec0b48397088610d41e1863f0b7e21443d682cb05a6112422381c1086a111c1c18443085218241618499018a015c12480e303c20842124c9a10a6a08c4124815303ae05d2304c50b0a52075402580c501be182402b463f807618a2317c4b70df118a6314872d0c5b12f43774629896e130c3784397807605a41cb8629089205a4223839712c210d422184b50b7e2384165860d00ad18a631486f48c571bd425c87368c531cdc250c4b90e610e5e01d839711c2183431182cb096a1282311c03b0c0f1cd425b872e8943258c3174437896e014a217c1690b7d0fde0ec817d035a14a20c4c1eb0016062441b8264876b21441fb8398872f110c0b484350b7d0e3e22484470383014c25e87c8807700ec22181c110360e5c4478437085e12841c783b4886f00ec0e081c5091221ec2ab844310360e5c447850d115210dc20e8679083609ec1c184db0be30674294443780ee206a217c81b09121d4420180fd04e10e5e286848908860c544c8875b0cf90706370803b0a06110c18a85f10eb619f417983b7102601ac0588975001e0ac201dc42f0382105421a87a90ea2129440d80fd05ea00ec11141c1885e143424481c1072e206c447887b0c0d0e5e217850d091207040b4844907660e5c21b46118eca14d22f4c92d080516ce245848d00a910be0e086e0872f122c217824701fe0ab41fb83968af714640ac84ad0b6612ca237c4470892013a1f3c48b07ce00321e7c2951362015a0e0c1c10af624bc23784470892) (ReplayFast.packedGroup 6 0xac1ce84a909be03fc18d8330800f00c4003803b00a319e4019c3f908c5001e0158033058a0b440b48449088e00c42f780090016001c37c403b806213f401588f302d2018403a85d700760a0401982c505a2112408a825900ee0bfc02b80511112075c0a9830f02f501d613d804b03aa149a038c27b11e9018601d81690dc61124015803100660b1408a803b050201842a382d1088605a427e807100ee0bfc02b8491123e01ea038c02b006200cc01d82d111e609ec025818109120e0a030c8f30a4207544c5804b00ae045403b403b805600cc1688449088e05a401884fd0f760ea42fe867d086d00ce224844702d200c427e80330076107433c846f11ca0fe413d896708c613742f780390b0201c40ce81770ce100ee0198449088e198401d803302d200ac01884fd0bae01840e481bf0a56149c2748259072a0c4c183822300a1018603089010b8d00ee0198449088e1984019802b006223cc0b4803b04f6012c0c084890906171a01dc449006200ac479803b0a8e01d203dc2590cfe0a0404d85eb0b1a0f0c04180ef07fe13840e1820d106101de062891080eb00c40198449088e05a427e8901073a03fc04a832b00ae062c19a891300a30e0c0c4403b8a4207544c581510096015c04a839c806711242238443085205a401580310f760ea44a884a10b6e17042ae858110ee00bc11e8535062e17ac1b7856d105e1622018c03100a200ec33c841b00660e4c370804182d2077c2fa80fb00f500ce370802b00a200ec20d8679006205a40ef85f501f602ec0f480bd028e010428481df0bea07a402083790066221c25381a50a5100ce33f808307220c7401988cb0462169a020c3b70a7d00ee028803100561004201807505a217ec02e805f0076214402088cd00fe0a7442a816703ba21d4090821080832144201802b080217ec312804106c2017c46282d1064621043d28745119a0774110864e807705a4028802b0062100403a85fb0c4a19fc16888c5059a077c436833b0f3217d430b813b0422082c041803a80eb01440158031080610040b484a901320e541ce89270772020c02080750a06142c28480ad00ee02d430f8487090a033c4c640b582fe077443a822f056e049c24940ad82d2032c2e0858912c215743e880030f821d1a03ac03100ea01dc2a8407580a200ac4938099095200c4201840103be032c03a861f015a215c243848501be0ad42c082cf131901d6018879900a2077c1ce8083072a0ee40158927013210040b4807506f20c8430b8361062e012c2fa8033119600ee118873b007614d203ac403019605a42a882950cfa1be421b896080a31b840158075058a00c402888c50a16142420481b901961442028c02b00ea0b14168816900621e6405a867902be051c33f855105120a5402880e10e7501463cc802b00a219f424682b0816b00c43cc802b00ea0b440b4840108061db42fd85b50c4a19fc48a80b50512038439486bf0e261a5436783c90a91038630885e30ea608741b240b5867621b40c181eb005609940d781a701c1026e04d853480eb01d4370409b8d76026c25b86b8813712dc412868e80eb00c403a8169005626742f4890709461f3c33c841b028604f4242838f0bc101d607b803100ea107433c80fb028e02f404d8509016a057204dc169005600c403a867901f602f407b815f013502f601580bd0291026e12c8679083a05741bc81fd03de026a0fec033062e0bac0f341ef86f207641fb8529061609740d681a306da05d41fe86e712aa00b20a4c1b9019a0524204415f852e15420aec00d0a2105261bc82d481ef03dc370414780560f8411f40f78062092203ac5e9006300ac01884470892002403a850b11c203dc0af82cd0f5a18342bc80c50096075427788c881ef00c42238449001207f42238449006200240158075059a1eb4062804b03aa03dc0b482d111c2142c2bc830d119214ac0d18547039e01fc0ac807990621b8a03ac03100ea01e40f184a9012e19e4253814680f300c403a844708920024008800f02ba00ac2858011001e03dc1ce809501fe0b0c19784a300920df43c9814880eb111c22480310012142c221802b00ea078c25480970cf20fec1cd8081094e075445e85d302c601e40f74075888e1124018800900ea07f6007801102bb0f3c3704075888e00c4224800901ee01d203cc3070a5101d60b48443006219fc223844900120e74041807500f205fc30d85d281ef0044066860d03da0a5413383e9065d00c62248447005605a407b82d1058a00c42f7803900161be401784b703de014a018c02b01ee0b3416280310892111c02b83b70dc103de0188449088e00ac04c815d0b6e00e4005802f0b0207bc18b837d009603dc0fe4147828e128a0fec4470892014c0b4862f0bdd07be28184b282bb00c404c802b02ba037c16187ce82bb00c40ae815f8dc20a541da415d80620e7404184430d3605a433f815f01fe05fc43a815d056e015a0bfc6e30c221d942b0415f81060a540ef81fd02be08a41178207038609920afc73b0c221d9401dc5eb0b1a1c8c25b803a80631124223802b02d200c4168815f0bde1be425b835300a5057e0158031058a015c0af867907f605fc37041e78b62062639888ef0d5505fe14a893882bf00c401582c500ae142c168816902be0cd411c86e282bb0a640ae81e7045d)) (q (ReplayFast.packedGroup 6 0x16a4011858f07ea00ac48085fc8077006c4388025804a1cea013c48d0c9d00963708025042a001c014801b0f320a4c0f285030a1217041d580cb004e09b420b827f023a048c09582bf07ba093c2d840258dc20094388402781960a5c13340258d9a001c3a0803b004e181c11e895b0bca178c2f587a10fce15b40128727081e0bdc40f82bb0106019439a84bf0d520fd435e8145094613cc443405381aa00aa01dc7110a06006c2a882890d9a167c349402b8be61e8420682770aea161c10c8769014a023a013c0070e0500960138025074e1902014c0070052007428c801b0ef500a6014801b00560a5437140398022014a014c0610a2a00ec01c86d7113e1a64014406180721b82029c2e5071500ee00d8007074200ec124822c80770e840038741003600e401486d500761d62028c2f709d2010624187668077142c4db86c30e8e17943d082f705762404370402980520e0c01cc01b049100ae28585508053006c18a80510dc1006e0038447089200ac00d83530039006e22484470056002c2db80090aba110c3e88007085217bc01c863b00361704330401b800e18f402983bb0016002401780290e8e17942f185eb0f421f9c2b682f7077a117415d801b0f9100e6015844708920d4a015c02b00722134003801d0912112422382708073110c01583a90dae001c2218741007210a401583a9045a01c40208215036601d436d803b096e074c25f86dd0d621f8434e403b8db623f42b3865f0c7217942f185eb00c21e843f3856d05c60e2449b842d007501d639288e70ace1a42038c0070852110c01583a9045a010414c86fd0e0212dc25f86ff0d4213a43e187970d0e1acc1b78825021e2002020c6d50dae06cc36d86390cbe1b7c47e86c30e8e17942f580610f4215b417182e105ee10b422e856304b60c4201dc8f7014d00e600384430e8200ac1d486e300561de416d848907ca14541d484430852018429a823d095a058c3a14031800e1b52015c447000e142c015801d109a154c0e481bf0a7212cc1a28307100d00ae370873b08861c44018802b0072181c0208449088e037c44c8945076e0d1a01cc00708861d0422484470e0600e446b895b04621abc11384ca8073001c21484430e821c0c01882fb036617942f185eb0f421f9c2b683a3126e24cc3328727081e0bdc22e845f04b60d441ba80f10b7100c60038443005600c411686df097a1bca018c73b0056110c03880310072077c14a8007088600ac22384290c5201d44ad82310bb600ec046826504da037c02b85f507f6205427982c9055d00ee3a081c307ba1842018c007005600c201cc6e10e76110c015844700e200ec0038443005600c43a0850b00ee235c4ad80390d5d01de0038429088600ac03ac5e30fce071a038c70f097a1ba201cc1e502ae10e2018c70511361c02015c449088e00ac3fa803900620c6c01d86e08073110c015850b090212b40b18007088e11241af82db0e8210a401c853103be1b5403086110e521c4c36789e90d2900e62238443089200ac240835f0e161fd41f288d4805700ac01c87f50636010437040618bc61f9c1d186d68083142c14a80cd011a1ee40dd85f506fa14a4002833f0c1900e622384430af600e414188b280731cc446c86a48057111c01c87f5063600ec03c87f50a16075c0ac84e5008205dc0ba825906120a642df802b0a5101062858601029a073c0d685470a4d00ee0088007019a07b421d83c08073110c223857b107d00c6240835f05ce2062015c1a30329001e0158007086a155c23a400780c219e401884fd083a09ec0c28967000e00ac47980390076015406481e3012e0204080855080770104015803109fa018433c841d04f601c401d8660808300e4015803109fa018433c841d04f601c40c289670076001c47989a3094201042c0802f07260e4418c403980c219e401884fd083a09ec0c289670076001c0b4802b007201dc02a86e300ea0f8405583b080eb1544144829b0d5e19fc30880750d0a1b5c05186c280ef00c401580070076018401c84fd0cf2107413d8071030a1772038c379065205f201cc67909fa107413d818502d2067c07289a3030e19f429780390b0213742a883fd0cea09ac0ec860502ed0186018800709fa0d5401d87510cc200ac0308031000e13f41aa803b10fe1d4400584a502d22584301802f0f3a21dc20188f312fe02b4041804080c300c43a8803b000e13f41aa866100621d440b4803b000e13f41aa89611216090c13a887f094a002c2ae8603005e1e743e881d30bca165c0fa812f005200e433e897f01f615440bc86748077001c0b4802b006223cc27e805b075226dc01d841d0cf209ec038896708c607544c5852f07fa14a402b807700c2025c4de407787c20ebc1d8830312d501d62f1875304321b0a030c6e3016e19fc30880810bd6020c2c683c2807700ec01883a902d21b8a01dc02b0076001c018805107520b441c1405180b6017c40d848904e100ee01883a900b6267c003c449088e110c2148169005600c427e80070bde16dc33e80090aba002c45d88770b12002c2c0867d00a6092c08785350bd615b4230836f062e0b44317400780620144003802b02d200c447984fd116a00ec16882c500ae025c2ec84cf07320c3403080c5080e13343cb81e680c309ec02581d5119100ee45a83a90886) (q (ReplayFast.packedGroup 6 0x1cac3db8035002605044e8802f0e4219e421480690dc900be017853d07c60ee44e880270e2a1b442e28696805f00bc009c9d100261c82016c10f0d15004e29e89d10022003402e801309f61cf2009c6510026018403183de80270f8c009848b048e12b415682ef013200b401d853103be1a22016c65107c6016c0b281dd005a0e444d54061891a16cc0e080590cf9017600689d10dca1edc49781df005226aa016c8d310661ec2013c02704a20034030805d0ca200b42d98874805b009c128800d00c2017432887d907c6077405985f9045614140b0802d05de091a02ec02704a200be4e881dd084e10c2013c011004e1e7c01783e300b900be008802701ba00bc032807106ce17fa038c4f1081601a6014872106760e72032c02701ba1b92017c8bd0022009c06e82550e56103c383855f006a04dc372844f03be14c424587e30845009e0068061004e00bc3e9403f8ef606a414b835d007500be00385330bce00fc38c40278816018401380110e420e641ca8063012e0194017893110da2142032c48b00e1018e0f08776804f009c03186e5005213da031c06107c60fbc008840b001a018c009848b0ad20ab41ce82030a61018e2058063091212340a5804905ae0e7404b8423131a035a031c75f04be046c0d281ad10c215a2013c06107de0f8c00680650a6e018c10481ff0356193c013825f00261d7a031c061001a019429b865100c6102c03080650a6e00343288069040214c2034c20f101607841ce8569055a0f7a032c06107de0044006853b040e07ec0348065036a04c40098071855a15a2032c065009226b44e9406990760182032c5bb0682274c30581bd03b50186008805d8056001c2ff402f8ef2122445a85d9005d00fe26386a28023156429c83ed07e2210c006801106ce00fa008c00d0ab214e41f888430021014e4588708807f1c6446e86a28023272c36e400d80222214281800d027e238c018c4e90e7900460088481001a04fc24f81e113ce1fd40098539060a1e04434835b05ea14140d44011801a04fc47184e90aa61cf2006c48100ba004403285590062014c3ec800d110a00fc2d2400d80ca156402e851d0019014e02e805305e2017402982ad0fe60194240849b0a3a1ffc0b285530062156445c872101d61b92029c481110a014c030403180ca154c2408945085600c4025406580ba12043da88430a76018415684d30ff90186240838d1109017624085d907bd0036240849b0a0e14143d982ad001a12c40b287d900ba191c05781050f61017643582c707e5014e421851d0f65014640686c0809f0acc102832e808b040c01dc451000e1152018c7210062011402386e50fca12d41a340318f1e0b2c0184039880a254a018c0990e4100ae390809f0dc900a6390809f012e1514487834c804b1b041a586970b4616bc4574023825214bc24b84db067e1382007c6e5000e1b62004c0f301e20862003c007086a003c004899a801f003c370401b8832225c00ac143057d003e004800f13be25c428d400f800e10d4004800b8a16152a004c557000f006c0048007043e0072004c0090dc6006c00587990a12006c014800b00460092005c0090052003c005895701c5002e007800b00a20092007c009001600a400780e30a260ca43d781190efe031c0668263007618d2007c0090e62002c014801b004a0174018802b0e6e12e437a80390716003c00a402b803600a40058007004a01742fb802a80631cc401882e90c5500c617982f1067a2582004c0310036002c0048669113e013c37040318012006c01885090f3100c6004803112ae002c018800900a30144284889e80a3006c13084b5064e0052018c009001600c428983290f5e04643bf80c7019a098c02c803b84f61d5a018c00b00761e74004805d006201a4058403b8062002400582e905a500c6003800b003617dc004805d005200ae179851707ce049400ac0290036001c02c876d0c26064c4a388ad0269002600580290036002401d8015053621c200ac03b002a120c00d8029001600244d18871111e040407e879d0762100c40c83b9081600c430885e50f421a1436d88db0d610056005801b0052002401d89a3070600ec00d8029001600244d180071036143424480150512223c3e283d511461164015403b804a1b82004c00906d1009600580290036001c0dc836901960eac00984d68017002c003822d0016009400d803b0232013e1948513000e12643a884090c26031413d81908077006c01480250076002c4e688708077009401d800700161d0436b86d50db61b0c3a385e50f42014201dc01b0052009401d801510e20a6c468403b80160e0c003800b004a1d0400d881b0a1a122414486d50dae12b40a7802b03e21b6c307865f11fa1b0c36e8747047a17942f185ed103e1e843a9856b00a500ae35785350bc61d4c10b86c2802b206c28684890536013a005c0250052006c003800b01c6144c194877f0e9e102430980c7019a012c015863480170094014801b000e008c00581730a260ca43bf874f0812184c06380cd00960054015c48f0ed5008e10a829302320b642e0400b804a006c005832910f6102429780cd1331002e01d8297000e00a4012874109ce0024006800b0aba18ec14b8007132e1d1c2f287a105ee0aec11e82890bda15ac06a85e30ea6207c004800b001a) (ReplayFast.packedGroup 6 0x106444b84af030e0ff419480cf04d90086003801b0e7a106444b88a7002e12bc03283f905220b6200dc0070036120c39e401b800e008439c80490e7e006c36080310f6602da024c0070146005400e401b800e07c4010801300520124383801d0e7e0224395800700421ce400d80b7897e1ab2024c00700421ce433c80b7002a2422010c007002600a4061873f00421cac06a808900921c1a044c6c10ca623b42f2859700a20f441fa4021800e030c39f841500421c1c36080890d2d030e24080070146006c00380a30902003439580c3002b19e420e801481ab001c39f80210e56120400989450cf21c1c47685e50f4200c424e849b0f6604fc15d868d0c8615a4176880e8063001c01840218902225c20c861c8027001c00986c104821a5a009c231000e004c010814501461ab406b873e8043202c2de8212802708c400380d50e7e028c29d879f08e20e44009802081af093434b40d5800e034e1258696819b246401d8400812b03b4074809506560202051c0cd014600ac168890100c103363568733019a23fa067c04705220192066c06101461de417384890dca032603a853080ff07740e5807e8147028c36086f70d5a27140068902814701844e2848303e21ab437b84e90fbe192426080a30e71031616d82e10ef21ce2061c9c90e0d03060f2885b10de247c02180ab008e101c2cc8065104221f2051c4fb09b5000624a8533118e12dc000873880f701ec1e08403080e0d8c032407b81961dba02ec00f00ba0a5c14a80650aaa01ec3b9405d81460172052c509014902fe446807b0a9502f6222844100c902ee1b3800e816f13d43e7408d86c6023201fc0070dc900be01f88790bb6121401740b58aa6021a059c3e10cb102c617e8301070d012602486e480070f1c00140af800e2072023c1e5008d025e286885c805f025c01740ad818600ba055c0cd005d01f603e802e814f0be434540a593ba0192051c5550a9e153428a807a813f0efc3f5895a813b23ec3ed877e80eb07ac03a4039800e1bdc39c80350a86001c01c873880cf0a342c880668133094c04c409b853e041a04cc93f102e06940a64081810200ba047c733000e1c62046c105007501fe0f081e3005d01ee21e843f00c901d60f6802e80db1dc437b806d0e66211c03d873c80db278c372405989fe140403240578e661cfc25b873880ab0d842704047851e11e2021c4a50eda00be02a805900ae0192000c6e5005e13a4399827b09d6138c023800100f61b4427d84890e7e05ac11e80750bca17cc39080c700fe0744295804309c2063404682750d8225f404c82a28087138c39584e9091213ec399873f047a01d42f285f30e42178c3a9827b01a619ec31384d10c42208c3e286c1078a02e402188a5082201b203fc02f04f6138c00084e9091213ec399807b0da21cfc11e80750bca17cc39080c70bda15ac2cb84eb0136023c268807f0656208c0ac81b10d8210bc13788a0811f1cac39080c7011a09d4360808f12f9026e017827b09c60004274848909f61ccc03d86d10e7e08f403a85e50be61c8406384eb008e075c291807f011a09d4360897d013a02660828408811b1e242a0407f891213ec274873300ea17b42b585e50be609ec27184d10e420ca419580c710460194360827501720a942058289080610940468445084501d639f8535098601fc1e2402f808e13ec24485250dca00bc19c84d8805f13ec023852703b2012c03d86d10e7e08f40eb81d10a4a0004395848909b20d6431080650f8a02fc1e287470bda15ac047802f04ce09bc03a82aa805f122427d84d909b607b4492802e811f0a241548075821e1a5a023c55b000313ec000804700ea13ac1bf852880eb0004023848907ca023c276809900e901fe3e286f680eb011c24483e5011e13b413d84fb095601fc03a806480ff01fc39080958182101a047c4fb0a5211cc236837b00ca0d54017c489005d01d644e8720808f14840ec84fb0912011c4138720808f076427d8489008e01d404784d880eb075c03288a70e41000603d86d109121cfc04a81d103b2075c11e800100ca0a8c3f8837b0e2a1b9404c80750bda15ac04d847b08661c8204dc10901ce03e415587b908a501d603a8696800313ec24480010959026644b8720800301ec04a81d703b205540b8816d0e7e1b4411e814f013213ec37287470bca178c2f987530136138c275827b0a46044405186c1013e02e438a840b000211ea051c11104fe0cdc4c3842108f5027e368894d0435026e27d84890135026627d84890132026e26c85250672023a04cc3b904f6148c088847d08fe000420f83d8812b13ec39f85270a5613a41c0873309861bda047c77900ff18dc196407b82b601e6244893a80ef1134225806480eb0f3429a4071878e1712034c5590f3501963fb80070cd9018e12a801280931c8439e8679091213ec122403f83ba0d22014c66b000e19ea013c6d1000e1b12008c0110eb2004c12a800d004e10a410f87210dca077c01485450eee122424586330226251c0248886804f009c37287ef0e79009e01380070aa61c240e2871c804f009c34b80070d15009e1e383a10026095412880270022043c22f80630da21b0c2a98503126a00fc2a640638baa17241e3884e80c31cf402ec0070e39004e4e88013005500be3bc84fb065a1362009c9d10022)))) (q (q (ReplayFast.packedGroup 6 0x12f438d881b012e0a241b0857d029e088a014c023006a002c38f80110e2e00cc29a85e50be602e400c86eb04ea1e9c2cb81f70bd615b41b980db005201ac01f40538f321b1201bc023006a002c38f80110e2e00cc29a85e50be602e400c86eb04ea165c0fb85eb0ada178c3f387a10e421b643ad8709006e10a41b980db08ba0e8c33380b1007d00de39086d9052e1c74005871f103601a201ac72109fa1c7200cc2750066002c38f80110e2e008c3d385350bca17cc05c819b09c6165c0fb85ed0ad6178c3a987a103e21c8436c8619009200641448293052e201401b82a5115e1b14336810b114a15f401a834f01b2018c0268582803307c4005871f0066008c29a85e50be602e427180490e421c7400c870900ee21c200cc71d00161c7c00887170066008c29a85e50be602e417d82750f4e066c2cb81f70bd615b42f187e70e4221c4214845d07460ccc00c40498e421c7402486d880a3124422b404980be063414a87dd09ba136c1f4884a807f002c38f80110e2e090c1ed85350bca165c27187bd0e3a09d436c87210c321c6c0068097002e1b1418f8477007a00240cd82890516012401f887100a2177c214807706e21c2416f84f906ad013e09c8799031a01da011c01100a5007e00f8719096a1b6200fc00b0e3e0174390850d09221d8c092812900aa008a006c0790852007c384800b0e3e004444080330a6a178c3f3800d01420e92006c079003e002c38f80111102003435b82750db20a4c0f280330a6a17942cb822f02b61a8c42b8719026607d2006c00b0e3e004403c84290e2e00342ff804e801b1b6414987d5001901e636c85030f31003600686a280e30734036c10506d60192035c00b097a1c7a006c00b0e3e132425f84c50dd61c6c006871880d312f438d405d896e1c6a019c00b00661c7a029c7170016241438f404f8ace1a2a008c0110db100ce125868a801b12043e784e909020b4421583eb016607e4298803305d60b9c0278075001a1b62019c03305a21ff424087cf110a1e4428f816e80671204019848105a21ff446a811f10ad00262f6856b0bc61d4c1468009054d0046390871d0aae13f4008403d847a17942cb81f70bda15ac2f18753032e08dc457804100e6248a01ac0730431007e00f807680631224064832b00da0eb44a0402f80d6002a012c4b70e31004605f8720801f1244017400b801e1a8c005871909761c6c008800b001e000c3518719098e1bac3b080790df5003e012800f00ba17fa012c68b00161c6401e87950dd6220c01e80310016210c01a86b710d21b14029810f0006166c012403d8aa61c8201ac5cd006900c60348716801f00f437d80310d16021c43485390d8a1c241f687210e2e003c2148070807b1a2c01e86b701ba1c8201ec03d07a61c5c02ec05d000501e6001805d014e1c5a01ec08b0712170c2ce8275000600f405a86c48017002c018c5530005004600886b68017000c0058060801f003c49a80a50a95002e2748483001613f4018400b80ba01e42a5854f0a26002c14b800e80f313a402e848309fa153404684d880db143c270403581321dc401a400b8076002c032405b8196016c4a5826708d20254143406b800e000a033c0ab080d00de139810c8057013401c4029805600a401b4063805600a415e4051805600a43a5404d805200ac0264049805215da020c0290ae500fe0148570807300a42b7403380fe14c2018c54d0a9620d403b402f84f2063c0d0402b8c8a001c32940258466095a010c48300290076001873f0037004c00ac0010e65003633c80cc800700ac034802b0146000c3cf8003001a1c8400a8994801b1c843728697002a030400183990da2028c001823b01060054395879f06ee1b0448a804304ea101c028832b0b2e03242d6846710f9000e05183b900560e141f787fb0d2e1bdc001800d0d8201b436887210dca0054030890f008601e40628429029e164a006c0a300c6000e01580a3001a1b040368002801b1ce439080a30036003401583ef1381006e01583ef00721c82001c7390d2e1b441c283e307de1fec37b801b0ba216ac2ca858b08ee1b4434b82350e5607c4051816b0ca619ec0878003033202140f9802505560a2c033401b85c21f9c1e540158176001c05180150cf2107420a801b00c213ec27681850912192c14283b312ce045c2328531048a0ff4032807d0135006e00384150e56107400a86d10146006c1f787b70462095434b86c1021e007401087150dca001c33c8075005e0a2415082a304ae028403080330f0900be33c894f129601ac3c24021883a006c1f780070146005433c84150f6e095400e86c104ea1cac1d080250dca0a2403a8531129602ac248873c803b0b141cf839a8037001c42480138036004c00ac007002a1b92006c253001a00bc00e4015800e028c03683668027001c00d8013007e012439e40138042001c39f801308161cac01880410cf200540a1848109461ce416884bd0ded0106003870707a223b42f287a1000e1c1c003873d00820e1a010c0070e7e006c009840b0d5a00843958031011217943d086e50e7a0794241809312ae1fdc14880cb05b223ec21483f90b9602f405780450e0e1c54346881f013e0aec04182db05720202044c53511da0f6c25f89290e0d008620c82c3000e1ab401f80070e7e0084478404983ca) (ReplayFast.packedGroup 4 0x122400486b70a8a1b62004c7210e3a1b64019800b0e3e004438b861904ea008c29a87a70bca178c09785970fce07dc0418019081617fc2078413082200241a78035003e0034362803d051221c4214802b0082161400b875b0e1223dc4278090802f1224032803b031a005c4ae839d0b9e14b200fc011003217fc20582750066002c38f80230a6a17942cb81f701061c6c005871f097a12dc375806f0e310026390871d09fa1c7400f800b0e3e00cc01185350bda15ac2f187e704ea07c439086d9005200b401b82ab100a0a240db804d001203d436283a503ca1e64384857f009e012402381af050e216c05640378c32004438b80190822104c014802b00821614016840f04ea00cc005871f004614d42f2859703ee17b42b585e30fce1d4c39086d90216043c02680910366034447b80730e12086c03b80528057004413a803300161c7c38b80230a6a17b42b5802b0f4d00b600887170032104420982750066002c38f80230a6a17b42b587a70c3200e4015c02d033100a6008871700321044209800b0e3e00cc01185350bda15ac2f1875304ea1e9c39086d90c3210a422d8799055620140cc86c5114a0a34015401980161c7c01980230a6a178c3a985e50be607c4390871d0db202e427180350092006437580370cda00a421487990d8a)) (q (ReplayFast.packedGroup 3 0x414081805a800302a402180070d82000c1378075004e006402580e9010202840818065031a09b4144846b0b42165c0fa812f00021f7c0474019800e000c0c381af0042136a009c00701a6000a008c0070dca01d400884d504da01c40098402802f001c00e4013805e001c37280130062015a008c409005e001c372807500220dac04e80670816225c33c807104da063405e873f1102011404080830e0e034c40f40119296073403684088017001c37280c707fa002c055848f07ae001c372800d81960162005c3fd000e1b9406580590efd000e001873e8013003438d80090d6e1c7436c800b0e3e1e8c012400d8e3a) (q (ReplayFast.packedGroup 2 0x1b9400680008007001c3728001018e002c13d81508003001c00080030656006c2034001800e1b9403a8001003a01ea000c02f0022001c372800104fa17d413f8325001e019c00288970686156c2924001800e1b9400880030002014427480148003001c372801107d2004c03a8017008602a4000804700ca) (ReplayFast.packedGroup 1 0xc2002400386e50002032c00180750156063c248800509c20b04028812d065225bc1514005800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h45 h52 h58 h59 h61 h62 h64 h76 h105 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u63 := (R u62 (R u61 (R u57 Z3106 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3110 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3112 57) 61) 62)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1301,(R (R Z2323 u105 105) u125 125),Z3898⟩,⟨(R Z417 u105 105),(R (R Z1529 u96 96) u126 126),(R u121 Z2516 121),(R Z4016 u76 76)⟩,⟨(R u71 Z729 71),Z1804,(R u120 Z2836 120),Z4117⟩,⟨Z1034,(R u120 Z2054 120),Z3390,Z1034⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1353,Z2368,Z3928⟩,⟨Z474,(R Z1583 u96 96),(R Z2592 u122 122),Z4037⟩,⟨(R u65 Z828 65),Z1880,(R u120 Z2900 120),(R (R Z4139 u45 45) u63 63)⟩,⟨(R u70 Z1091 70),Z2170,Z3574,(R u70 Z1091 70)⟩⟩,⟨⟨(R u70 Z275 70),(R u32 Z1387 32),Z2419,Z3959⟩,⟨Z610,Z1707,(R u52 Z2657 52),(R Z4062 u63 63)⟩,⟨Z882,(R u70 Z1944 70),(R (R u62 (R Z3184 u58 58) 62) u64 64),Z882⟩,⟨(R u71 Z1146 71),Z2227,Z3713,(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1466,(R Z2460 u64 64),(R Z3988 u29 29)⟩,⟨(R u70 Z664 70),Z1754,(R Z2752 u125 125),(R (R Z4085 u29 29) u53 53)⟩,⟨Z939,(R u71 Z1997 71),Z3320,Z939⟩,⟨(R u121 Z1251 121),Z2251,Z3854,(R u121 Z1251 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1312,(R (R Z2328 u105 105) u125 125),Z3906⟩,⟨Z433,Z1534,(R u121 Z2525 121),(R Z4022 u76 76)⟩,⟨Z739,Z1832,(R u120 Z2840 120),(R Z4123 u45 45)⟩,⟨Z1041,(R (R Z2140 u41 41) u58 58),Z3427,Z1041⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1371 u123 123),Z2382,(R Z3938 u63 63)⟩,⟨Z512,(R (R u32 Z1612 32) u64 64),Z2633,(R Z4043 u53 53)⟩,⟨(R u65 Z835 65),Z1892,(R u120 (R Z2908 u116 116) 120),Z4144⟩,⟨(R u70 Z1099 70),(R Z2195 u59 59),Z3613,(R u70 Z1099 70)⟩⟩,⟨⟨(R u70 Z279 70),(R u32 Z1393 32),Z2424,Z3964⟩,⟨Z619,Z1725,(R u52 Z2667 52),Z4070⟩,⟨Z892,(R u70 Z1950 70),Z3257,Z892⟩,⟨(R u71 Z1153 71),Z2231,Z3719,(R u71 Z1153 71)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z1478 u125 125),Z2466,Z3996⟩,⟨(R u70 Z676 70),Z1777,(R u120 Z2780 120),Z4103⟩,⟨Z950,(R u71 Z2003 71),Z3337,Z950⟩,⟨(R u121 Z1258 121),Z2257,Z3861,(R u121 Z1258 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1320 u122 122),(R u62 Z2343 62),(R Z3912 u29 29)⟩,⟨Z443,Z1572,(R u121 Z2532 121),(R Z4026 u76 76)⟩,⟨Z769,Z1840,Z2845,(R Z4127 u53 53)⟩,⟨(R Z1051 u69 69),Z2156,Z3545,(R Z1051 u69 69)⟩⟩,⟨⟨Z141,Z1375,Z2409,(R Z3944 u76 76)⟩,⟨(R Z521 u76 76),(R u65 Z1676 65),(R (R Z2644 u116 116) u123 123),(R Z4049 u29 29)⟩,⟨Z854,(R u6 Z1918 6),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4150⟩,⟨Z1105,(R (R Z2219 u105 105) u123 123),Z3618,Z1105⟩⟩,⟨⟨(R u71 Z302 71),Z1405,Z2430,Z3974⟩,⟨(R Z628 u69 69),Z1733,Z2736,(R Z4076 u63 63)⟩,⟨Z907,(R u7 Z1965 7),(R (R Z3263 u123 123) u125 125),Z907⟩,⟨Z1163,Z2235,Z3758,Z1163⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u32 Z1492 32),Z2473,Z4000⟩,⟨(R u7 Z691 7),Z1786,Z2786,Z4107⟩,⟨Z982,Z2016,Z3373,Z982⟩,⟨Z1269,Z2266,Z3868,Z1269⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z1345 u25 25) u59 59),Z2359,(R Z3921 u45 45)⟩,⟨Z466,Z1578,Z2586,Z4032⟩,⟨(R u1 Z795 1),(R Z1849 u116 116),Z2850,(R Z4133 u45 45)⟩,⟨(R u6 Z1074 6),(R (R Z2166 u105 105) u122 122),Z3566,(R u6 Z1074 6)⟩⟩,⟨⟨(R u70 Z271 70),(R u32 Z1380 32),Z2413,(R Z3951 u29 29)⟩,⟨Z550,(R Z1687 u105 105),(R u52 Z2650 52),Z4056⟩,⟨Z875,(R u70 Z1935 70),(R (R (R Z3099 u116 116) u122 122) u123 123),(R Z4157 u63 63)⟩,⟨(R u7 Z1127 7),Z2223,Z3689,(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1424 u76 76) u96 96),Z2435,Z3982⟩,⟨(R u6 Z650 6),Z1744,(R Z2747 u125 125),(R (R Z4081 u29 29) u45 45)⟩,⟨Z931,(R u71 Z1988 71),(R u120 Z3307 120),Z931⟩,⟨(R u120 Z1202 120),Z2239,Z3763,(R u120 Z1202 120)⟩⟩,⟨⟨(R u65 Z402 65),(R u62 Z1499 62),Z2484,Z4010⟩,⟨(R u71 Z714 71),Z1798,(R (R (R Z2828 u53 53) u56 56) u63 63),Z4113⟩,⟨(R Z1001 u116 116),(R u120 Z2043 120),Z3380,(R Z1001 u116 116)⟩,⟨(R (R Z1293 u25 25) u58 58),Z2304,Z3878,(R (R Z1293 u25 25) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1303,(R (R Z2325 u105 105) u125 125),Z3901⟩,⟨Z421,(R (R Z1530 u96 96) u126 126),(R u121 Z2519 121),(R Z4017 u76 76)⟩,⟨(R u71 Z730 71),Z1826,(R u120 Z2837 120),(R Z4118 u53 53)⟩,⟨Z1035,Z2059,Z3412,Z1035⟩⟩,⟨⟨Z88,Z1359,(R Z2379 u126 126),(R Z3930 u53 53)⟩,⟨Z484,(R Z1585 u96 96),(R (R Z2593 u116 116) u122 122),(R Z4039 u45 45)⟩,⟨(R u65 Z830 65),Z1883,(R u120 Z2901 120),Z4140⟩,⟨(R u70 Z1093 70),(R (R Z2191 u41 41) u59 59),Z3575,(R u70 Z1093 70)⟩⟩,⟨⟨(R u70 Z276 70),(R u32 Z1388 32),Z2420,Z3960⟩,⟨Z612,Z1710,(R u52 Z2661 52),(R Z4063 u29 29)⟩,⟨Z884,(R u70 Z1946 70),Z3245,Z884⟩,⟨(R u71 Z1148 71),Z2228,Z3715,(R u71 Z1148 71)⟩⟩,⟨⟨Z315,Z1468,(R Z2461 u64 64),Z3992⟩,⟨(R u70 Z667 70),Z1763,Z2753,(R Z4087 u29 29)⟩,⟨Z942,(R u71 Z1999 71),Z3328,Z942⟩,⟨(R u121 Z1252 121),Z2252,Z3858,(R u121 Z1252 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1317 u122 122),Z2329,Z3908⟩,⟨Z437,(R u32 Z1539 32),(R u121 Z2528 121),(R (R Z4023 u45 45) u76 76)⟩,⟨(R u32 Z749 32),Z1834,(R u120 Z2841 120),Z4124⟩,⟨Z1043,(R (R Z2141 u41 41) u58 58),Z3432,Z1043⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1372 u123 123),Z2387,Z3940⟩,⟨Z513,(R (R u32 Z1613 32) u64 64),(R (R Z2641 u116 116) u123 123),Z4045⟩,⟨(R u65 Z837 65),Z1895,(R u120 (R Z2910 u116 116) 120),(R Z4146 u63 63)⟩,⟨(R u70 Z1100 70),Z2201,Z3614,(R u70 Z1100 70)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u32 Z1394 32),Z2425,Z3966⟩,⟨Z622,Z1727,Z2729,Z4071⟩,⟨Z894,(R u70 Z1951 70),(R (R Z3258 u123 123) u125 125),Z894⟩,⟨(R u71 Z1155 71),Z2232,Z3722,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z1479 u125 125),Z2467,(R Z3997 u45 45)⟩,⟨(R u70 Z677 70),Z1778,(R u120 Z2782 120),(R Z4104 u45 45)⟩,⟨Z951,(R u71 Z2004 71),Z3339,Z951⟩,⟨(R u121 Z1260 121),Z2260,Z3863,(R u121 Z1260 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1321 u122 122),(R u62 Z2345 62),Z3916⟩,⟨Z453,Z1573,Z2537,(R (R Z4027 u53 53) u76 76)⟩,⟨(R (R Z786 u76 76) u96 96),Z1843,Z2846,Z4129⟩,⟨(R Z1053 u69 69),Z2161,Z3546,(R Z1053 u69 69)⟩⟩,⟨⟨(R Z188 u76 76),(R u32 Z1376 32),Z2410,Z3946⟩,⟨(R Z522 u76 76),(R u65 Z1679 65),(R (R Z2645 u116 116) u123 123),Z4052⟩,⟨Z860,(R u6 Z1921 6),Z3052,(R Z4152 u63 63)⟩,⟨Z1110,(R (R Z2220 u105 105) u123 123),Z3619,Z1110⟩⟩,⟨⟨(R u71 Z303 71),Z1410,Z2431,(R Z3977 u63 63)⟩,⟨Z633,Z1736,Z2738,(R Z4078 u29 29)⟩,⟨Z925,(R u7 Z1967 7),(R u120 Z3295 120),Z925⟩,⟨(R Z1186 u56 56),Z2236,Z3759,(R Z1186 u56 56)⟩⟩,⟨⟨(R u1 Z370 1),(R u32 Z1493 32),Z2475,Z4002⟩,⟨(R u7 Z694 7),Z1789,(R u120 Z2791 120),(R Z4108 u53 53)⟩,⟨Z989,Z2022,Z3375,Z989⟩,⟨Z1286,(R Z2271 u76 76),Z3874,Z1286⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z1346 u25 25) u59 59),Z2360,(R Z3922 u45 45)⟩,⟨(R Z468 u76 76),Z1579,(R (R Z2588 u116 116) u122 122),Z4033⟩,⟨(R u65 Z821 65),(R Z1850 u116 116),Z2858,(R Z4134 u45 45)⟩,⟨(R u6 Z1076 6),(R (R Z2167 u105 105) u122 122),Z3569,(R u6 Z1076 6)⟩⟩,⟨⟨(R u70 Z272 70),(R u32 Z1381 32),Z2415,(R Z3952 u29 29)⟩,⟨Z551,Z1693,(R u52 Z2651 52),Z4057⟩,⟨Z876,(R u70 Z1938 70),(R (R (R Z3100 u116 116) u122 122) u123 123),(R Z4159 u53 53)⟩,⟨(R u71 Z1139 71),Z2224,Z3696,(R u71 Z1139 71)⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1426 u76 76) u96 96),Z2439,Z3984⟩,⟨(R u6 Z651 6),Z1746,(R Z2748 u125 125),(R Z4082 u29 29)⟩,⟨Z933,(R u71 Z1991 71),(R (R Z3313 u96 96) u126 126),Z933⟩,⟨(R Z1210 u96 96),Z2240,Z3817,(R Z1210 u96 96)⟩⟩,⟨⟨(R u65 Z405 65),(R u62 Z1500 62),Z2485,(R Z4013 u63 63)⟩,⟨(R u71 Z723 71),Z1799,(R u120 Z2833 120),(R Z4114 u45 45)⟩,⟨(R Z1002 u116 116),(R u120 Z2045 120),Z3382,(R Z1002 u116 116)⟩,⟨Z1296,Z2306,Z3881,Z1296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1306,(R Z2326 u125 125),Z3902⟩,⟨Z424,(R (R Z1531 u96 96) u126 126),(R u121 Z2522 121),(R (R Z4018 u29 29) u76 76)⟩,⟨(R u71 Z732 71),Z1827,(R u120 Z2838 120),Z4120⟩,⟨Z1037,Z2117,Z3415,Z1037⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1365,(R Z2380 u126 126),Z3934⟩,⟨Z490,(R (R u32 Z1609 32) u64 64),Z2594,Z4041⟩,⟨(R u65 Z832 65),Z1886,(R u120 (R Z2906 u116 116) 120),Z4141⟩,⟨(R u70 Z1095 70),(R (R Z2193 u41 41) u59 59),Z3578,(R u70 Z1095 70)⟩⟩,⟨⟨(R u70 Z277 70),Z1391,Z2421,(R Z3961 u45 45)⟩,⟨Z613,Z1721,(R u52 Z2662 52),(R Z4068 u45 45)⟩,⟨Z886,(R u70 Z1947 70),Z3246,Z886⟩,⟨(R u71 Z1150 71),Z2229,Z3716,(R u71 Z1150 71)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1476 u125 125),Z2462,Z3993⟩,⟨(R u70 Z668 70),Z1774,(R u62 Z2771 62),(R (R Z4089 u29 29) u63 63)⟩,⟨Z945,(R u71 Z2000 71),Z3331,Z945⟩,⟨(R u121 Z1255 121),Z2254,Z3859,(R u121 Z1255 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1318 u122 122),Z2340,Z3910⟩,⟨Z440,(R u32 Z1540 32),(R u121 Z2529 121),(R Z4024 u76 76)⟩,⟨(R u32 Z755 32),Z1836,Z2843,Z4125⟩,⟨Z1045,(R Z2143 u58 58),Z3437,Z1045⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1373 u123 123),Z2389,Z3941⟩,⟨Z516,(R u65 Z1670 65),(R (R Z2642 u116 116) u123 123),(R Z4047 u63 63)⟩,⟨Z840,(R Z1900 u69 69),(R u120 (R Z2911 u116 116) 120),Z4147⟩,⟨(R u70 Z1102 70),Z2214,Z3615,(R u70 Z1102 70)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1395,Z2427,Z3968⟩,⟨Z625,Z1730,Z2732,(R Z4072 u53 53)⟩,⟨Z896,Z1952,(R (R Z3259 u123 123) u125 125),Z896⟩,⟨(R u71 Z1156 71),Z2233,Z3756,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z1480 u125 125),Z2469,(R Z3998 u45 45)⟩,⟨(R u70 Z679 70),Z1780,(R u120 Z2783 120),Z4105⟩,⟨Z978,Z2005,Z3341,Z978⟩,⟨(R u121 Z1261 121),Z2261,Z3864,(R u121 Z1261 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1322,Z2356,Z3918⟩,⟨Z454,Z1575,Z2541,(R Z4029 u76 76)⟩,⟨(R (R Z790 u76 76) u96 96),(R Z1846 u116 116),Z2847,(R Z4131 u63 63)⟩,⟨(R Z1055 u69 69),(R (R Z2164 u105 105) u122 122),Z3563,(R Z1055 u69 69)⟩⟩,⟨⟨(R Z189 u76 76),Z1378,Z2411,Z3948⟩,⟨(R Z524 u76 76),(R u65 Z1682 65),(R Z2646 u123 123),Z4053⟩,⟨Z863,(R u6 Z1923 6),(R (R (R Z3075 u58 58) u59 59) u64 64),(R Z4153 u53 53)⟩,⟨(R u7 Z1116 7),(R Z2221 u123 123),Z3620,(R u7 Z1116 7)⟩⟩,⟨⟨(R u71 Z308 71),Z1416,Z2433,(R Z3978 u63 63)⟩,⟨(R u6 Z644 6),Z1741,Z2742,(R Z4079 u29 29)⟩,⟨Z928,(R u7 Z1976 7),Z3296,Z928⟩,⟨(R u120 Z1193 120),Z2237,Z3760,(R u120 Z1193 120)⟩⟩,⟨⟨(R u65 Z396 65),(R u62 (R u32 Z1494 32) 62),Z2482,Z4004⟩,⟨(R u7 Z703 7),Z1794,(R u120 Z2792 120),Z4110⟩,⟨(R Z999 u116 116),(R Z2034 u56 56),Z3376,(R Z999 u116 116)⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z2272 u76 76),Z3875,(R (R Z1291 u25 25) u58 58)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z1347 u59 59),Z2362,Z3924⟩,⟨(R Z469 u76 76),(R Z1581 u96 96),(R (R Z2589 u116 116) u122 122),(R Z4034 u29 29)⟩,⟨(R u65 Z824 65),(R Z1851 u116 116),(R u120 Z2887 120),(R (R Z4135 u45 45) u53 53)⟩,⟨(R u70 Z1086 70),(R (R Z2168 u105 105) u122 122),Z3570,(R u70 Z1086 70)⟩⟩,⟨⟨(R u70 Z273 70),(R u32 Z1382 32),Z2416,Z3956⟩,⟨Z553,Z1698,(R u52 Z2655 52),(R Z4058 u53 53)⟩,⟨Z878,(R u70 Z1940 70),(R (R (R Z3102 u116 116) u122 122) u123 123),(R (R Z4161 u53 53) u63 63)⟩,⟨(R u71 Z1142 71),Z2225,Z3707,(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 Z312 71),Z1456,(R Z2456 u64 64),Z3986⟩,⟨(R u6 Z653 6),Z1748,(R Z2750 u125 125),(R Z4083 u29 29)⟩,⟨Z935,(R u71 Z1993 71),Z3317,Z935⟩,⟨(R u121 Z1246 121),Z2242,Z3823,(R u121 Z1246 121)⟩⟩,⟨⟨(R u65 Z408 65),Z1512,Z2486,(R Z4014 u63 63)⟩,⟨(R u71 Z726 71),Z1800,(R u120 Z2834 120),Z4115⟩,⟨(R Z1003 u116 116),(R u120 Z2049 120),Z3384,(R Z1003 u116 116)⟩,⟨Z1297,Z2311,Z3896,Z1297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1307,(R (R Z2327 u105 105) u125 125),(R Z3904 u76 76)⟩,⟨Z431,(R (R Z1533 u96 96) u126 126),(R u121 Z2523 121),(R Z4021 u76 76)⟩,⟨Z735,Z1830,(R u120 Z2839 120),(R Z4122 u63 63)⟩,⟨Z1039,(R (R Z2138 u41 41) u58 58),Z3417,Z1039⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1370 u123 123),(R Z2381 u126 126),(R Z3937 u63 63)⟩,⟨Z495,(R (R u32 Z1610 32) u64 64),Z2632,Z4042⟩,⟨(R u65 Z834 65),Z1889,(R u120 (R Z2907 u116 116) 120),(R Z4142 u53 53)⟩,⟨(R u70 Z1097 70),(R (R Z2194 u41 41) u59 59),Z3579,(R u70 Z1097 70)⟩⟩,⟨⟨(R u70 Z278 70),(R u32 Z1392 32),Z2422,(R Z3962 u45 45)⟩,⟨Z616,Z1722,(R u52 Z2663 52),Z4069⟩,⟨Z889,(R u70 Z1949 70),Z3247,Z889⟩,⟨(R u71 Z1152 71),Z2230,Z3718,(R u71 Z1152 71)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z1477 u125 125),Z2464,Z3994⟩,⟨(R u70 Z673 70),Z1775,(R (R Z2776 u53 53) u56 56),Z4102⟩,⟨Z947,(R u71 Z2002 71),Z3333,Z947⟩,⟨(R u121 Z1257 121),Z2255,Z3860,(R u121 Z1257 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1319 u122 122),(R u62 Z2341 62),(R Z3911 u29 29)⟩,⟨Z442,Z1571,(R u121 Z2531 121),(R Z4025 u76 76)⟩,⟨(R u32 Z758 32),Z1838,Z2844,Z4126⟩,⟨Z1048,Z2154,Z3439,Z1048⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1374 u123 123),(R (R Z2406 u45 45) u63 63),Z3942⟩,⟨Z519,(R u65 Z1673 65),(R Z2643 u116 116),Z4048⟩,⟨Z845,(R Z1901 u69 69),(R u121 Z2943 121),(R Z4148 u53 53)⟩,⟨(R u70 Z1103 70),(R (R Z2217 u105 105) u123 123),Z3616,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 Z301 71),Z1403,Z2429,(R Z3970 u53 53)⟩,⟨(R Z627 u69 69),Z1731,Z2733,Z4074⟩,⟨Z898,Z1958,(R (R Z3260 u123 123) u125 125),Z898⟩,⟨Z1158,Z2234,Z3757,Z1158⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1481,Z2472,Z3999⟩,⟨Z682,Z1784,Z2785,Z4106⟩,⟨Z980,Z2011,Z3372,Z980⟩,⟨Z1263,Z2263,Z3866,Z1263⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1344 u25 25) u59 59),Z2357,Z3920⟩,⟨Z457,Z1576,Z2573,(R (R Z4031 u63 63) u76 76)⟩,⟨(R (R Z791 u76 76) u96 96),(R Z1848 u116 116),Z2849,(R Z4132 u45 45)⟩,⟨(R u6 Z1069 6),(R Z2165 u105 105),Z3564,(R u6 Z1069 6)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1379,Z2412,Z3950⟩,⟨(R Z525 u76 76),(R u65 Z1685 65),(R u52 Z2649 52),(R Z4054 u45 45)⟩,⟨Z873,(R u6 Z1924 6),Z3097,Z4155⟩,⟨(R u7 Z1118 7),(R (R Z2222 u105 105) u123 123),Z3683,(R u7 Z1118 7)⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1422 u76 76) u96 96),Z2434,(R Z3980 u76 76)⟩,⟨(R u6 Z648 6),Z1742,Z2745,(R Z4080 u29 29)⟩,⟨Z929,Z1979,(R u120 Z3298 120),Z929⟩,⟨(R u120 Z1196 120),Z2238,Z3762,(R u120 Z1196 120)⟩⟩,⟨⟨(R u65 Z399 65),(R u62 (R u32 Z1496 32) 62),Z2483,(R Z4006 u53 53)⟩,⟨(R u7 Z706 7),Z1795,(R Z2804 u126 126),(R Z4112 u63 63)⟩,⟨(R Z1000 u116 116),(R u120 Z2040 120),Z3378,(R Z1000 u116 116)⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z2274 u76 76),Z3876,(R (R Z1292 u25 25) u58 58)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1350,Z2366,Z3926⟩,⟨(R Z473 u76 76),(R Z1582 u96 96),(R (R Z2591 u116 116) u122 122),Z4036⟩,⟨(R u65 Z826 65),Z1852,(R u120 Z2888 120),(R Z4137 u45 45)⟩,⟨(R u70 Z1089 70),(R Z2169 u122 122),Z3572,(R u70 Z1089 70)⟩⟩,⟨⟨(R u70 Z274 70),Z1385,Z2418,Z3958⟩,⟨Z609,Z1701,(R u52 Z2656 52),Z4060⟩,⟨Z880,(R u70 Z1941 70),(R (R Z3104 u116 116) u122 122),(R Z4166 u63 63)⟩,⟨(R u71 Z1144 71),Z2226,Z3708,(R u71 Z1144 71)⟩⟩,⟨⟨(R u71 Z313 71),Z1460,(R Z2458 u64 64),(R Z3987 u29 29)⟩,⟨(R u70 Z661 70),Z1751,(R Z2751 u125 125),(R Z4084 u29 29)⟩,⟨Z937,(R u71 Z1994 71),Z3319,Z937⟩,⟨(R u121 Z1249 121),Z2250,Z3824,(R u121 Z1249 121)⟩⟩,⟨⟨(R u65 Z411 65),Z1513,Z2487,(R Z4015 u76 76)⟩,⟨(R u71 Z727 71),Z1803,(R u120 Z2835 120),Z4116⟩,⟨Z1032,(R u120 Z2051 120),Z3386,Z1032⟩,⟨Z1300,Z2317,Z3897,Z1300⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
