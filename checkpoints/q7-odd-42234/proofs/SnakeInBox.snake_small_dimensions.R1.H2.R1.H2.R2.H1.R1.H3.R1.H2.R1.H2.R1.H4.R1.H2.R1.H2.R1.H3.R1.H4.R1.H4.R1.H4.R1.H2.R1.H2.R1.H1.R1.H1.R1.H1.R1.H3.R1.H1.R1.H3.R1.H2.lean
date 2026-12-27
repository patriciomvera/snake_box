import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2431407 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9372022478413690945710) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 16912621692) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022429913260) (lf 122610245001371)) (node (node (lf 253969) (lf 17249050865) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 138553095848026) (lf 58827831877675) (lf 58827831877675)) (lf 117111747322053) (lf 17248788697)) (node (node (lf 6641530511650192507012) (lf 3162431) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1450033) (lf 120410282221763) (lf 131407143297191)) (node (node (lf 10537361557) (lf 15301910628) (lf 10537361557) (lf 10537361557)) (lf 3825639465) (lf 16174948553) (lf 110016824868412175078228012))) (node (node (node (lf 1597603) (lf 141303419347153) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 102265856147496) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866543) (lf 12839492372788972978204)) (node (node (lf 1695919) (lf 3260685) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 139654889193596) (lf 837765199746654370) (lf 837765199746654370)) (lf 13490512067) (lf 7181459523)) (node (node (lf 48930482233365) (lf 3178833) (lf 48930482233365) (lf 48930482233365)) (lf 3959857203) (lf 6241787981) (lf 1080992019110461640)) (node (node (lf 4228112411) (lf 10201653272) (lf 4228112411) (lf 4228112411)) (lf 34638710399019) (lf 414379549934632980) (lf 139104127590573))) (node (node (node (lf 1122439) (lf 68726792364093) (lf 1122439) (lf 1122439)) (node (lf 11745435815) (lf 128654940913716) (lf 11745435815) (lf 11745435815)) (lf 5033730115) (lf 139103053717709)) (node (node (lf 1812127763) (lf 3277079) (lf 1812127763) (lf 1812127763)) (lf 12684992683) (lf 3246987285079943315464) (lf 59930162274341)) (node (node (lf 7969822190145161560200) (lf 3309933) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339638579237) (lf 5436465227) (lf 495454789460115498)) (node (node (lf 2214846489) (lf 15436144742) (lf 2214846489) (lf 2214846489)) (lf 7010609527555859234970) (lf 14899937430) (lf 69826572574767))) (node (node (node (lf 237573) (lf 69826438225983) (lf 237573) (lf 237573)) (node (lf 101716168335525) (lf 126457259802696) (lf 101716168335525) (lf 101716168335525)) (lf 55530236715075) (lf 14967070927)) (node (node (lf 29139004497941) (lf 3309863) (lf 29139004497941) (lf 29139004497941)) (lf 7449468971) (lf 8560262142083443769540) (lf 1044961022799544484)) (node (node (lf 120409073868947) (lf 1187973) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163571364) (lf 16040714443) (lf 62129722712141)) (node (node (lf 6644129827) (lf 12483436602) (lf 6644129827) (lf 6644129827)) (lf 4094074925) (lf 14564368537) (lf 132507192058063)))) (node (node (node (node (lf 286739) (lf 62129856716849) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 98966247473176) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1564735) (lf 999920078253801626)) (node (node (lf 647175) (lf 3195139) (lf 647175) (lf 647175)) (node (lf 10994736874783114616866) (lf 131956697071716) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7822338331541218279556) (lf 1153043565163249824)) (node (node (lf 1237015) (lf 3227973) (lf 1237015) (lf 1237015)) (lf 62125695672361) (lf 129206509461699) (lf 1071984270166769830)) (node (node (lf 12684894365) (lf 15704563818) (lf 12684894365) (lf 12684894365)) (lf 3825639465) (lf 5704933395) (lf 132507057873069))) (node (node (node (lf 172037) (lf 9445818464107210014896) (lf 172037) (lf 172037)) (node (lf 8412526037914533249156) (lf 125355600674856) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1144019321196232862) (lf 16980353243)) (node (node (lf 270353) (lf 3211535) (lf 270353) (lf 270353)) (lf 3020251173) (lf 15503794375) (lf 15369789635)) (node (node (lf 3246879176145877778440) (lf 3178845) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 3959840787) (lf 7315628109) (lf 1080992018976014504)) (node (node (lf 6375858207) (lf 12080701492) (lf 6375858207) (lf 6375858207)) (lf 279256166205636634) (lf 119311307415701) (lf 9298240007368015970476))) (node (node (node (lf 1122313) (lf 68726725247036) (lf 1122313) (lf 1122313)) (node (lf 127005338427555) (lf 109963645616186) (lf 127005338427555) (lf 127005338427555)) (lf 5570617411) (lf 69825364451407)) (node (node (lf 10134659219) (lf 3277083) (lf 10134659219) (lf 10134659219)) (lf 15906250925) (lf 396360752573218824) (lf 486444291670442020)) (node (node (lf 50031738740763) (lf 3309935) (lf 50031738740763) (lf 50031738740763)) (lf 33538661720085) (lf 5302214727) (lf 130307900334251)) (node (node (lf 10805829785) (lf 16107233392) (lf 10805829785) (lf 10805829785)) (lf 846779546229620890) (lf 1777753) (lf 69826438324303))) (node (node (node (lf 630813) (lf 69826371108926) (lf 630813) (lf 630813)) (node (lf 97318121808009) (lf 139651399532616) (lf 97318121808009) (lf 97318121808009)) (lf 46734412161093) (lf 140202699612319)) (node (node (lf 83417800140907063963435012) (lf 3244331) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4058562945784431853606) (lf 8560262142083443769480) (lf 56631493189671)) (node (node (lf 1286173) (lf 11275378728) (lf 1286173) (lf 1286173)) (lf 846777897163456660) (lf 8781650092566125297862) (lf 59930565189677)) (node (node (lf 12013838499) (lf 14228267092) (lf 12013838499) (lf 12013838499)) (lf 8389107741) (lf 52233044189259) (lf 140203773485287)))) (node (node (node (node (lf 1204357) (lf 62129789599792) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 119856968712216) (lf 95119098552483) (lf 95119098552483)) (lf 8523341871) (lf 51133398294605)) (node (node (lf 1302673) (lf 3326211) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 131956831289446) (lf 129204361732267) (lf 129204361732267)) (lf 8412670172896167501956) (lf 1859683)) (node (node (lf 10671562903) (lf 3227975) (lf 10671562903) (lf 10671562903)) (lf 97318524526761) (lf 1053955576194228418) (lf 128108608659625)) (node (node (lf 14832607389) (lf 16912523388) (lf 14832607389) (lf 14832607389)) (lf 3825541145) (lf 48933972369429) (lf 139104127639757))) (node (node (node (lf 1220741) (lf 9445818463007429755056) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 138549740404776) (lf 56627600613411) (lf 56627600613411)) (lf 4094042145) (lf 121510733455517)) (node (node (lf 1319057) (lf 3326223) (lf 1319057) (lf 1319057)) (lf 4094042157) (lf 8486430125394151096454) (lf 15504007331)) (node (node (lf 119309428007063) (lf 3342685) (lf 119309428007063) (lf 119309428007063)) (lf 12148170915) (lf 15906480331) (lf 61030211084331)) (node (node (lf 14966595743) (lf 13422878792) (lf 14966595743) (lf 14966595743)) (lf 105016045559963) (lf 120960776315028) (lf 62129856929895))) (node (node (node (lf 79791760605864921497911300) (lf 139104127525053) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 126456320278586) (lf 1384489) (lf 1384489)) (lf 13624713411) (lf 1827035)) (node (node (lf 12013723795) (lf 3326241) (lf 12013723795) (lf 12013723795)) (lf 8707709976289488486564) (lf 128107132035271) (lf 128108474425509)) (node (node (lf 102815008792731) (lf 3219847) (lf 102815008792731) (lf 102815008792731)) (lf 270245118056103956) (lf 7449731143) (lf 1071986469458690250)) (node (node (lf 2617548835) (lf 17046757502) (lf 2617548835) (lf 2617548835)) (lf 4094124077) (lf 5973286937) (lf 110620845065368920025317422))) (node (node (node (lf 1417361) (lf 140754603065566) (lf 1417361) (lf 1417361)) (node (lf 128105521225897) (lf 128657088397396) (lf 128105521225897) (lf 128105521225897)) (lf 97926090784102505085681668) (lf 17248805085)) (node (node (lf 117108257235091) (lf 3211569) (lf 117108257235091) (lf 117108257235091)) (lf 16040468655) (lf 50033081278531) (lf 56631426072614)) (node (node (lf 2214830101) (lf 12483338298) (lf 2214830101) (lf 2214830101)) (lf 12013854871) (lf 62127843418185) (lf 62129722662989)) (node (node (lf 15235080355) (lf 15302008932) (lf 15235080355) (lf 15235080355)) (lf 103916399665325) (lf 52232909905995) (lf 140203773485231)))) (node (node (node (node (lf 1335431) (lf 132507192074417) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 131951596797976) (lf 125905692565667) (lf 125905692565667)) (lf 11732696719070832476190) (lf 68725718605853)) (node (node (lf 1433735) (lf 3227913) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 138554169589866) (lf 102816082649251) (lf 102816082649251)) (lf 56630151012419) (lf 6778806307)) (node (node (lf 1237139) (lf 3162443) (lf 1237139) (lf 1237139)) (lf 797232803100295312) (lf 5167996997) (lf 132506789388489)) (node (node (lf 2214846487) (lf 1187847) (lf 2214846487) (lf 2214846487)) (lf 101716973658265) (lf 51133264076821) (lf 132507057823917))) (node (node (node (lf 73735) (lf 6577340466) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 116560312827956) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 34088618950688) (lf 16980353237)) (node (node (lf 1543675923) (lf 3277077) (lf 1543675923) (lf 1543675923)) (lf 7315365933) (lf 48933703852103) (lf 1876069)) (node (node (lf 6789122479188201341064) (lf 3342687) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1466515) (lf 15906480325) (lf 495455339820105802)) (node (node (lf 12819095703) (lf 14630838362) (lf 12819095703) (lf 12819095703)) (lf 105015911276715) (lf 14564253847) (lf 69826572574823))) (node (node (node (lf 7379454313395251101828) (lf 1153060608667254972) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 252227970163589156) (lf 139650460008506) (lf 252227970163589156) (lf 252227970163589156)) (lf 15235375299) (lf 1827023)) (node (node (lf 29138736029715) (lf 3309861) (lf 29138736029715) (lf 29138736029715)) (lf 4228259887) (lf 128107132035269) (lf 128108474179749)) (node (node (lf 120409073885339) (lf 1106053) (lf 120409073885339) (lf 120409073885339)) (lf 103915996995733) (lf 14966989007) (lf 1071985919098699946)) (node (node (lf 2886000675) (lf 11275477032) (lf 2886000675) (lf 2886000675)) (lf 33539064504349) (lf 1777865) (lf 140203907735787))) (node (node (node (lf 1417373) (lf 140203706269886) (lf 1417373) (lf 1417373)) (node (lf 8560118005452542083208) (lf 125358956118106) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125907571876035) (lf 14967054497)) (node (node (lf 99516339658901) (lf 3227955) (lf 99516339658901) (lf 99516339658901)) (lf 12819226791) (lf 12175328513094859710530) (lf 131407277777095)) (node (node (lf 6241361941) (lf 14228168788) (lf 6241361941) (lf 6241361941)) (lf 101167016493206) (lf 132505178595529) (lf 68726792429645)) (node (node (lf 1351717) (lf 15704662122) (lf 1351717) (lf 1351717)) (lf 139100906021021) (lf 414381199000682522) (lf 9372026984762366017710))))) (node (node (node (node (node (lf 286725) (lf 1974385) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 17046683665) (lf 55528357437477) (lf 55528357437477)) (lf 1135011022429913244) (lf 122060556427466)) (node (node (lf 385041) (lf 141304291885296) (lf 385041) (lf 385041)) (node (lf 58827831894059) (lf 139652607492186) (lf 58827831894059) (lf 58827831894059)) (lf 125907840344261) (lf 17248755921)) (node (node (lf 7822122132367603810436) (lf 3350935) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288719401) (lf 129206375243971) (lf 1071984270166999238)) (node (node (lf 12684861595) (lf 15435874309) (lf 12684861595) (lf 12684861595)) (lf 3825639449) (lf 8855378520966094717072) (lf 132507057873125))) (node (node (node (lf 873787397950718084) (lf 141303419314385) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 109962437656616) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866527) (lf 12839492372788570325020)) (node (node (lf 927837191354318982) (lf 3293453) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053937981860438178) (lf 127007083520195) (lf 7181459491)) (node (node (lf 2066179465188917542920) (lf 3211601) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 3557187619) (lf 7315529805) (lf 1080992019110461608)) (node (node (lf 6375596059) (lf 11274616839) (lf 6375596059) (lf 6375596059)) (lf 33539064487979) (lf 396363501956268052) (lf 9298240007368016167116))) (node (node (node (lf 1237127) (lf 8389492828) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 131953475846196) (lf 127005338443943) (lf 127005338443943)) (lf 5570601027) (lf 139103053717661)) (node (node (lf 3422740499) (lf 3162395) (lf 3422740499) (lf 3422740499)) (lf 15906218155) (lf 360328107062231048) (lf 59380406698052)) (node (node (lf 1269787) (lf 3342701) (lf 1269787) (lf 1269787)) (lf 33538661834789) (lf 5436465223) (lf 131407546245323)) (node (node (lf 2214830105) (lf 15704342535) (lf 2214830105) (lf 2214830105)) (lf 855787295844221098) (lf 14497136790) (lf 69826438324327))) (node (node (node (lf 368645) (lf 8523726942) (lf 368645) (lf 368645)) (node (lf 128104447402149) (lf 128656283091016) (lf 128104447402149) (lf 128104447402149)) (lf 46734412128323) (lf 17114587355)) (node (node (lf 46731190542357) (lf 3326247) (lf 46731190542357) (lf 46731190542357)) (lf 4228243495) (lf 7969930299079227113608) (lf 1062975421309026468)) (node (node (lf 837756402579759250) (lf 10200743941) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163571348) (lf 14966972615) (lf 62129722712109)) (node (node (lf 3615787041520735256611) (lf 13422362641) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 4094074909) (lf 119311307448473) (lf 132507192058031)))) (node (node (node (node (lf 548883) (lf 62129789829200) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 102264782405656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228341807) (lf 120960977551514)) (node (node (lf 385055) (lf 3219847) (lf 385055) (lf 385055)) (node (lf 10994736881380318609451) (lf 138553766936676) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 8412634141899923931268) (lf 1153043565163184288)) (node (node (lf 1252017190627065862) (lf 3342661) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 7583703085) (lf 129207314800843) (lf 1071983720075411622)) (node (node (lf 14832378013) (lf 16107044869) (lf 14832378013) (lf 14832378013)) (lf 3825639449) (lf 6107586627) (lf 139104127639781))) (node (node (node (lf 303109) (lf 8892402629997261095088) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 126455112319016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228358193) (lf 14832853149)) (node (node (lf 401425) (lf 3244303) (lf 401425) (lf 401425)) (lf 4094009387) (lf 13893165251) (lf 15369789603)) (node (node (lf 3246879176145877762056) (lf 3195229) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 11289668610479358230546) (lf 14027432139) (lf 1925227)) (node (node (lf 10805829787) (lf 12482723847) (lf 10805829787) (lf 10805829787)) (lf 279256166205571098) (lf 121510330671253) (lf 9298226494919463764140))) (node (node (node (lf 40134926082057) (lf 141304224653533) (lf 40134926082057) (lf 40134926082057)) (node (lf 15503515811) (lf 116560715481146) (lf 15503515811) (lf 15503515811)) (lf 6644359235) (lf 69825364451359)) (node (node (lf 10403094675) (lf 3178785) (lf 10403094675) (lf 10403094675)) (lf 12684992677) (lf 114912455614661) (lf 59380406452260)) (node (node (lf 50031738707987) (lf 3342703) (lf 50031738707987) (lf 50031738707987)) (lf 270246767524986916) (lf 6375989323) (lf 131407411962059)) (node (node (lf 10805813401) (lf 16912449543) (lf 10805813401) (lf 10805813401)) (lf 855786745484361882) (lf 5973385289) (lf 69826438324271))) (node (node (node (lf 630829) (lf 141304358887615) (lf 630829) (lf 630829)) (node (lf 128104984289445) (lf 119860995244116) (lf 128104984289445) (lf 128104984289445)) (lf 55530505183301) (lf 17114587343)) (node (node (lf 83418980732527781374738436) (lf 3260715) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702699) (lf 8560262142083443753096) (lf 60480052543558)) (node (node (lf 1946378261) (lf 12080021509) (lf 1946378261) (lf 1946378261)) (lf 12819308695) (lf 1712209) (lf 68726792478797)) (node (node (lf 15235063971) (lf 14630469649) (lf 15235063971) (lf 15235063971)) (lf 68723570810925) (lf 52233044189211) (lf 131407411994831)))) (node (node (node (node (lf 1335429) (lf 62129655382064) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 125354526933016) (lf 99517145063587) (lf 99517145063587)) (lf 8523341855) (lf 68725718605909)) (node (node (lf 1433745) (lf 3350935) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 138553901154406) (lf 102815948431523) (lf 102815948431523)) (lf 1630279) (lf 6913040483)) (node (node (lf 10671562903) (lf 3260743) (lf 10671562903) (lf 10671562903)) (lf 132503030849709) (lf 1053962173398221003) (lf 132506789404873)) (node (node (lf 8117414157133615939732) (lf 17046683653) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416622761) (lf 51132995625029) (lf 139104127639725))) (node (node (node (lf 1351813) (lf 811091) (lf 1351813) (lf 1351813)) (node (lf 56628003282983) (lf 139649252048936) (lf 56628003282983) (lf 56628003282983)) (lf 34088887451696) (lf 139103053766861)) (node (node (lf 1450129) (lf 3178773) (lf 1450129) (lf 1450129)) (lf 7315267629) (lf 1646665) (lf 15772442819)) (node (node (lf 88520954912905) (lf 3244383) (lf 88520954912905) (lf 88520954912905)) (lf 12148170899) (lf 14027432133) (lf 59930565173323)) (node (node (lf 10671579287) (lf 14227767303) (lf 10671579287) (lf 10671579287)) (lf 103916399648939) (lf 118761551593620) (lf 69826572574827))) (node (node (node (lf 110512261243017) (lf 140754468831452) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663461) (lf 128655343566906) (lf 26940786663461) (lf 26940786663461)) (lf 15235326147) (lf 14967070927)) (node (node (lf 12013756563) (lf 3178789) (lf 12013756563) (lf 12013756563)) (lf 1433647) (lf 114912455614601) (lf 130307497681093)) (node (node (lf 120407194837147) (lf 57349) (lf 120407194837147) (lf 120407194837147)) (lf 270246767524872212) (lf 7449862223) (lf 1071986469458690218)) (node (node (lf 2885984291) (lf 10200743953) (lf 2885984291) (lf 2885984291)) (lf 4094124061) (lf 1777877) (lf 110621361578709332567638062))) (node (node (node (lf 1679505) (lf 140754603065534) (lf 1679505) (lf 1679505)) (node (lf 6789194545579406164104) (lf 131955623329876) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97926681079912863791333380) (lf 14967087265)) (node (node (lf 99516339626131) (lf 3309873) (lf 99516339626131) (lf 99516339626131)) (lf 11745452199) (lf 58829979639883) (lf 60480052314150)) (node (node (lf 4093911069) (lf 13422362629) (lf 4093911069) (lf 4093911069)) (lf 12819161239) (lf 12396576851988690042896) (lf 62129722662957)) (node (node (lf 12013887651) (lf 15435874321) (lf 12013887651) (lf 12013887651)) (lf 103916399665309) (lf 52232909905947) (lf 140203773452495)))) (node (node (node (node (lf 1597575) (lf 141303419363537) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 138548666662936) (lf 125906229436579) (lf 125906229436579)) (lf 12819325103) (lf 68725718556749)) (node (node (lf 1695879) (lf 3178765) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 139653681234026) (lf 129204361715875) (lf 129204361715875)) (lf 12027628456416746422278) (lf 7181492323)) (node (node (lf 1302679) (lf 3195211) (lf 1302679) (lf 1302679)) (lf 1080961229026328720) (lf 6241755211) (lf 132506789388457)) (node (node (lf 4228128799) (lf 1105937) (lf 4228128799) (lf 4228128799)) (lf 101716906541208) (lf 48933972254741) (lf 139104396091597))) (node (node (node (lf 188423) (lf 1859763) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 119858847760436) (lf 96218610196643) (lf 96218610196643)) (lf 32989107322912) (lf 14832803997)) (node (node (lf 1812111379) (lf 3162391) (lf 1812111379) (lf 1812111379)) (lf 3984766962290204688420) (lf 44535120453641) (lf 59930162520133)) (node (node (lf 7969714099905612644488) (lf 3178861) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550824099) (lf 15906611405) (lf 495455339820105770)) (node (node (lf 14966579351) (lf 15301640199) (lf 14966579351) (lf 14966579351)) (lf 105015911276699) (lf 14966907031) (lf 62129856897103))) (node (node (node (lf 237585) (lf 139104060407996) (lf 237585) (lf 237585)) (node (lf 252224121671548936) (lf 116561655005256) (lf 252224121671548936) (lf 252224121671548936)) (lf 1017924579749298371) (lf 2089183)) (node (node (lf 46730922074131) (lf 3162407) (lf 46730922074131) (lf 46730922074131)) (lf 7449485359) (lf 128107668906181) (lf 130307497435301)) (node (node (lf 102815008776339) (lf 139269) (lf 102815008776339) (lf 102815008776339)) (lf 103916265447573) (lf 16040730831) (lf 1941613)) (node (node (lf 3422871587) (lf 12080021521) (lf 3422871587) (lf 3422871587)) (lf 68723570860085) (lf 1777817) (lf 132507192090831))) (node (node (node (lf 1679517) (lf 141304359002353) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123400) (lf 126458467762266) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111747289283) (lf 17248805073)) (node (node (lf 117108525703317) (lf 3277107) (lf 117108525703317) (lf 117108525703317)) (lf 16040452263) (lf 12175328519692063703115) (lf 131407277777063)) (node (node (lf 6241624093) (lf 14630469637) (lf 6241624093) (lf 6241624093)) (lf 104465954029718) (lf 16174948559) (lf 68726792429613)) (node (node (lf 29139809902627) (lf 16107044881) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971885) (lf 423388398255423514) (lf 8855513644349823500462))))) (node (node (node (node (node (lf 548869) (lf 62129856946257) (lf 548869) (lf 548869)) (node (lf 55528894308389) (lf 17046839422) (lf 55528894308389) (lf 55528894308389)) (lf 1135011022429847708) (lf 999920078253801626)) (node (node (lf 647185) (lf 3162371) (lf 647185) (lf 647185)) (node (lf 58827831861283) (lf 126459138850916) (lf 58827831861283) (lf 58827831861283)) (lf 125908377215173) (lf 1153043565163249872)) (node (node (lf 7822230220957683957892) (lf 3178821) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7583703087) (lf 129207314784459) (lf 1071984270166999206)) (node (node (lf 14832345243) (lf 15436128358) (lf 14832345243) (lf 14832345243)) (lf 466997) (lf 6107603027) (lf 139104396091627))) (node (node (node (lf 1089541) (lf 141303419314353) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 116559507521576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17114325167) (lf 14832853205)) (node (node (lf 1187857) (lf 3326221) (lf 1187857) (lf 1187857)) (lf 1053944578930204834) (lf 13893181639) (lf 15504023779)) (node (node (lf 3246879176145877778452) (lf 3244369) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 3557187603) (lf 6241755205) (lf 1049465172316979368)) (node (node (lf 4228112407) (lf 11275395112) (lf 4228112407) (lf 4228112407)) (lf 34638576115755) (lf 414377900465750036) (lf 9298240007368016167084))) (node (node (node (lf 1368199) (lf 8389492796) (lf 1368199) (lf 1368199)) (node (lf 15503532199) (lf 138550545711156) (lf 15503532199) (lf 15503532199)) (lf 6644342851) (lf 9298154428528259072156)) (node (node (lf 3422773267) (lf 3195163) (lf 3422773267) (lf 3422773267)) (lf 11879686309) (lf 396356904081195016) (lf 59380406698020)) (node (node (lf 32437539397651) (lf 3162479) (lf 32437539397651) (lf 32437539397651)) (lf 33538661834773) (lf 6376005711) (lf 131407546245291)) (node (node (lf 10625473221738958618640) (lf 15704580202) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 855787295844221082) (lf 122060287819926) (lf 61030076833871))) (node (node (node (lf 630789) (lf 8523726910) (lf 630789) (lf 630789)) (node (lf 97318121824393) (lf 131954818023496) (lf 97318121824393) (lf 97318121824393)) (lf 55530505150531) (lf 14967070879)) (node (node (lf 46732801155093) (lf 3162411) (lf 46732801155093) (lf 46732801155093)) (lf 7449468967) (lf 8560226109437932765320) (lf 1062977070777794724)) (node (node (lf 981871590655615122) (lf 10201636888) (lf 981871590655615122) (lf 981871590655615122)) (lf 828761849185206420) (lf 16040714439) (lf 68726792478821)) (node (node (lf 11208532131) (lf 13422960712) (lf 11208532131) (lf 11208532131)) (lf 8389107765) (lf 14564270233) (lf 140203907735759)))) (node (node (node (node (lf 548899) (lf 62129789829168) (lf 548899) (lf 548899)) (node (lf 88255274414894044026257412) (lf 109961363914776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4228341791) (lf 122060489179290)) (node (node (lf 647199) (lf 3227907) (lf 647199) (lf 647199)) (node (lf 96218878664867) (lf 139653278580836) (lf 96218878664867) (lf 96218878664867)) (lf 8412670170696942895236) (lf 1153043564894748832)) (node (node (lf 10268893331) (lf 3162439) (lf 10268893331) (lf 10268893331)) (lf 7583703081) (lf 129207314768067) (lf 132506789404901)) (node (node (lf 12684861589) (lf 16107217008) (lf 12684861589) (lf 12684861589)) (lf 466985) (lf 6107586579) (lf 130307900350669))) (node (node (node (lf 565253) (lf 9445818464107209818288) (lf 565253) (lf 565253)) (node (lf 8412526040113757855876) (lf 128654135607336) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4228358177) (lf 121510733455565)) (node (node (lf 663569) (lf 3260687) (lf 663569) (lf 663569)) (lf 7315234859) (lf 15503777987) (lf 15772475619)) (node (node (lf 88520954929301) (lf 3244381) (lf 88520954929301) (lf 88520954929301)) (lf 1482931) (lf 13758980293) (lf 61030211084387)) (node (node (lf 10805829783) (lf 12483354682) (lf 10805829783) (lf 10805829783)) (lf 270248416591036442) (lf 120960776315076) (lf 9298240007367613317292))) (node (node (node (lf 79790579942186610048679940) (lf 141304224653501) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15503581351) (lf 119859250413626) (lf 15503581351) (lf 15503581351)) (lf 3615931174303144902723) (lf 1576312102422429726)) (node (node (lf 12013707411) (lf 3211553) (lf 12013707411) (lf 12013707411)) (lf 15906218149) (lf 128106595147973) (lf 130307766132963)) (node (node (lf 10404224882845128286226) (lf 3252619) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 270246767524986900) (lf 7449731147) (lf 131407411962027)) (node (node (lf 725166411895472272) (lf 16912539772) (lf 725166411895472272) (lf 725166411895472272)) (lf 1548349) (lf 48933972287513) (lf 69826438291535))) (node (node (node (lf 9887797121271134814212) (lf 141304358756543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160357) (lf 125358553464916) (lf 128105521160357) (lf 128105521160357)) (lf 55531042054213) (lf 17114587295)) (node (node (lf 83418980840616371454885892) (lf 3309867) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879702695) (lf 1663051) (lf 60480052543526)) (node (node (lf 4093878299) (lf 12080685108) (lf 4093878299) (lf 4093878299)) (lf 12416508055) (lf 62127843434573) (lf 68726792478765)) (node (node (lf 11476983971) (lf 14630920282) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 51133398278219) (lf 131407411994799)))) (node (node (node (node (lf 1597573) (lf 141303419363561) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 126454038577176) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705583) (lf 51133398294557)) (node (node (lf 1695889) (lf 3178761) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 139653412798566) (lf 129204227498147) (lf 129204227498147)) (lf 56629748359235) (lf 7181475939)) (node (node (lf 1253527) (lf 3293511) (lf 1253527) (lf 1253527)) (lf 132503030849705) (lf 1679437) (lf 132506789404841)) (node (node (lf 1302559) (lf 17046741118) (lf 1302559) (lf 1302559)) (lf 12416622745) (lf 51132995624981) (lf 139104396091621))) (node (node (node (lf 1613957) (lf 811059) (lf 1613957) (lf 1613957)) (node (lf 56628003266595) (lf 102266661453876) (lf 56628003266595) (lf 56628003266595)) (lf 34088887451680) (lf 139103053766813)) (node (node (lf 1712273) (lf 3195157) (lf 1712273) (lf 1712273)) (lf 4094009381) (lf 44535120453701) (lf 15772442787)) (node (node (lf 101715631349909) (lf 3277151) (lf 101715631349909) (lf 101715631349909)) (lf 1532083) (lf 15906513101) (lf 59930565173291)) (node (node (lf 12819095707) (lf 14228185172) (lf 12819095707) (lf 12819095707)) (lf 103916399648923) (lf 120960574849172) (lf 62129856929871))) (node (node (node (lf 6198790635083801870468) (lf 140754468831420) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663433) (lf 131953878499386) (lf 26940786663433) (lf 26940786663433)) (lf 13624729795) (lf 17114587355)) (node (node (lf 801725406134829203) (lf 3195173) (lf 801725406134829203) (lf 801725406134829203)) (lf 3288719403) (lf 128107668906183) (lf 130307766132933)) (node (node (lf 102814874558611) (lf 1105925) (lf 102814874558611) (lf 102814874558611)) (lf 103916265447603) (lf 14027448523) (lf 1071986469458493610)) (node (node (lf 3422855203) (lf 10201735192) (lf 3422855203) (lf 3422855203)) (lf 8389107771) (lf 14564368585) (lf 110621361574202983892762670))) (node (node (node (lf 1286277) (lf 140754602934462) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034123428) (lf 138552693194836) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 97926681115943859833552900) (lf 14967054545)) (node (node (lf 117108525670547) (lf 3162419) (lf 117108525670547) (lf 117108525670547)) (lf 12819226795) (lf 58829979607107) (lf 495452590436827174)) (node (node (lf 6241394717) (lf 13422862408) (lf 6241394717) (lf 6241394717)) (lf 104465954128038) (lf 12396716465226540220432) (lf 68727060930637)) (node (node (lf 15235113123) (lf 15436226662) (lf 15235113123) (lf 15235113123)) (lf 139100906021045) (lf 423388948615282762) (lf 140203773452463)))) (node (node (node (node (lf 1335443) (lf 141303419347177) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 139648178307096) (lf 99517413531813) (lf 99517413531813)) (lf 12819325087) (lf 68725718556701)) (node (node (lf 1433759) (lf 3195149) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 138554572243056) (lf 129205167055019) (lf 129205167055019)) (lf 12027736546106405347334) (lf 6913024067)) (node (node (lf 1253401) (lf 3293515) (lf 1253401) (lf 1253401)) (lf 1080961228892078224) (lf 7315497035) (lf 128108474212521)) (node (node (lf 6375612447) (lf 1187975) (lf 6375612447) (lf 6375612447)) (lf 1531963) (lf 51132995510293) (lf 139104396091565))) (node (node (node (lf 319495) (lf 1851570) (lf 319495) (lf 319495)) (node (lf 11342766243) (lf 125356405981236) (lf 11342766243) (lf 11342766243)) (lf 1597507) (lf 16980353229)) (node (node (lf 3422724115) (lf 3211543) (lf 3422724115) (lf 3422724115)) (lf 11879686315) (lf 44535120437257) (lf 59930162520101)) (node (node (lf 7969822186296669536392) (lf 3195245) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12550824083) (lf 8707854109071898132676) (lf 495455339819909162)) (node (node (lf 14966841503) (lf 15301927012) (lf 14966841503) (lf 14966841503)) (lf 105015911211163) (lf 14899937478) (lf 62129856897071))) (node (node (node (lf 368657) (lf 1153060608667254972) (lf 368657) (lf 368657)) (node (lf 252227970163589128) (lf 119860189937736) (lf 252227970163589128) (lf 252227970163589128)) (lf 1613893) (lf 1826975)) (node (node (lf 46731190509587) (lf 3211559) (lf 46731190509587) (lf 46731190509587)) (lf 3154468903) (lf 128106595131529) (lf 1062977070778040516)) (node (node (lf 120407194820755) (lf 1187845) (lf 120407194820755) (lf 120407194820755)) (lf 103915996881045) (lf 13893198023) (lf 62129722712165)) (node (node (lf 6644097059) (lf 12080783412) (lf 6644097059) (lf 6644097059)) (lf 68723570860077) (lf 14564270233) (lf 132507192090799))) (node (node (node (lf 1679533) (lf 17249067261) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034107016) (lf 128657491050586) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907840311491) (lf 14966988961)) (node (node (lf 117110136316053) (lf 3309875) (lf 117110136316053) (lf 117110136316053)) (lf 16040583343) (lf 120410416455883) (lf 128108608413863)) (node (node (lf 3394471143134332141588) (lf 14630821978) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 104465551376534) (lf 14027432137) (lf 110016382146554406048989228)) (node (node (lf 55528088969251) (lf 16107315312) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971869) (lf 122610379350219) (lf 9372026984762365821102))))) (node (node (node (node (node (lf 286727) (lf 62129856946225) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 92369177608216) (lf 55528894341157) (lf 55528894341157)) (lf 1135011022027194524) (lf 122060556427418)) (node (node (lf 253959) (lf 3187075) (lf 253959) (lf 253959)) (node (lf 10994520702001000833058) (lf 128658162139236) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125908377247941) (lf 999920078052524192)) (node (node (lf 7822230220957885309060) (lf 3195205) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3288703017) (lf 120410416439491) (lf 1044962122311188646)) (node (node (lf 10805813397) (lf 15704342533) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 5704933443) (lf 132507057873101))) (node (node (node (lf 73733) (lf 9445818464107210014928) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 119858042454056) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 17114325151) (lf 14832853197)) (node (node (lf 139273) (lf 3162383) (lf 139273) (lf 139273)) (lf 1417261) (lf 127007486189767) (lf 15772459235)) (node (node (lf 3246879172297385738248) (lf 3342673) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 3959840803) (lf 7315497029) (lf 1080992019110232232)) (node (node (lf 6375596055) (lf 12080021511) (lf 6375596055) (lf 6375596055)) (lf 279256166205636650) (lf 414379549934518292) (lf 8855504637150434525356))) (node (node (node (lf 1630343) (lf 8389361724) (lf 1630343) (lf 1630343)) (node (lf 11745419427) (lf 139650057355316) (lf 11745419427) (lf 11745419427)) (lf 5033746499) (lf 1826911)) (node (node (lf 5570256915) (lf 3244315) (lf 5570256915) (lf 5570256915)) (lf 12685025453) (lf 396360752573235208) (lf 55531914428452)) (node (node (lf 50031738724379) (lf 3285391) (lf 50031738724379) (lf 50031738724379)) (lf 29140480991253) (lf 7449747535) (lf 130307900334283)) (node (node (lf 10805829789) (lf 16107044871) (lf 10805829789) (lf 10805829789)) (lf 855787295844155546) (lf 14899789974) (lf 61030076833839))) (node (node (node (lf 368669) (lf 8523595838) (lf 368669) (lf 368669)) (node (lf 128105521160359) (lf 138551887888456) (lf 128105521160359) (lf 128105521160359)) (lf 55531042021443) (lf 140202699612367)) (node (node (lf 46732801187861) (lf 3195179) (lf 46732801187861) (lf 46732801187861)) (lf 7449600047) (lf 8560262138234951729288) (lf 1892455)) (node (node (lf 981886983952629915) (lf 11274616837) (lf 981886983952629915) (lf 981886983952629915)) (lf 846776247694688404) (lf 16040845519) (lf 59930565189709)) (node (node (lf 11476967587) (lf 14227767313) (lf 11476967587) (lf 11476967587)) (lf 8389107757) (lf 1794139) (lf 140203907735727)))) (node (node (node (node (lf 9518817198302440767492) (lf 508967238280806448) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274414894044227608580) (lf 116558433779736) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 8523341883) (lf 1810525)) (node (node (lf 9961593105864873607174) (lf 3252619) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082665643) (lf 128658296356966) (lf 102816082665643) (lf 102816082665643)) (lf 8412670172895966150788) (lf 1153042465383121056)) (node (node (lf 10268893331) (lf 3211591) (lf 10268893331) (lf 10268893331)) (lf 91882494582086001678942224) (lf 981897982156300482) (lf 128108608659657)) (node (node (lf 14832345237) (lf 16912449541) (lf 14832345237) (lf 14832345237)) (lf 466969) (lf 1744981) (lf 130307900350637))) (node (node (node (lf 1122437) (lf 9445818464106941382832) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 131952670539816) (lf 1368103) (lf 1368103)) (lf 4228259873) (lf 139103053766869)) (node (node (lf 1187977) (lf 3293455) (lf 1187977) (lf 1187977)) (lf 3288703013) (lf 15503843527) (lf 15504007363)) (node (node (lf 101715094462613) (lf 3277149) (lf 101715094462613) (lf 101715094462613)) (lf 12550840499) (lf 14832738507) (lf 61030211084363)) (node (node (lf 12819112095) (lf 13422362631) (lf 12819112095) (lf 12819112095)) (lf 279255615845777434) (lf 990910679573102740) (lf 1957999))) (node (node (node (lf 79791760533807327459983364) (lf 141304224522429) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486285992611741450374) (lf 125356808634426) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13356277955) (lf 1576329145188204574)) (node (node (lf 10403111059) (lf 3277089) (lf 10403111059) (lf 10403111059)) (lf 15906349229) (lf 110514274869385) (lf 128108474425541)) (node (node (lf 10404368998033204142098) (lf 3187075) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 252230719546621972) (lf 6375989319) (lf 131407411765419)) (node (node (lf 1335331) (lf 17046683655) (lf 1335331) (lf 1335331)) (lf 4094124085) (lf 5973385241) (lf 69826438291503))) (node (node (node (lf 1286289) (lf 140203773386943) (lf 1286289) (lf 1286289)) (node (lf 101716705222793) (lf 126458065109076) (lf 101716705222793) (lf 101716705222793)) (lf 55531042086981) (lf 14967087313)) (node (node (lf 99516071190675) (lf 3178801) (lf 99516071190675) (lf 99516071190675)) (lf 12819243183) (lf 58829979623499) (lf 495452590436827174)) (node (node (lf 6241361947) (lf 12482723845) (lf 6241361947) (lf 6241361947)) (lf 12819259543) (lf 62127843434569) (lf 68727060930661)) (node (node (lf 12013854883) (lf 15301640209) (lf 12013854883) (lf 12013854883)) (lf 95509714816837451367415836) (lf 51133398278171) (lf 140203773485263)))) (node (node (node (node (lf 1204359) (lf 132507192074449) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 128653061865496) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705567) (lf 68725718605901)) (node (node (lf 1302663) (lf 3211529) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 131957099724906) (lf 129205167038635) (lf 129205167038635)) (lf 56630151028807) (lf 6778806339)) (node (node (lf 10671546515) (lf 3342663) (lf 10671546515) (lf 10671546515)) (lf 132503030833321) (lf 5436448843) (lf 128108608430249)) (node (node (lf 2214846491) (lf 139271) (lf 2214846491) (lf 2214846491)) (lf 12416524441) (lf 46734814781461) (lf 132507057823949))) (node (node (node (lf 1105927) (lf 679987) (lf 1105927) (lf 1105927)) (node (lf 10846892702916925472774) (lf 109963242962996) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 34088887386144) (lf 14832804045)) (node (node (lf 1204243) (lf 3227925) (lf 1204243) (lf 1204243)) (lf 7315234853) (lf 40136939708425) (lf 8634112179769926238370)) (node (node (lf 119309428007061) (lf 3318163) (lf 119309428007061) (lf 119309428007061)) (lf 1466531) (lf 14832738501) (lf 61030076801067)) (node (node (lf 14966579355) (lf 14630469639) (lf 14966579355) (lf 14966579355)) (lf 103916399583387) (lf 14967054487) (lf 62129856929839))) (node (node (node (lf 7379382255801213173892) (lf 140754468700348) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786647049) (lf 138550948364346) (lf 26940786647049) (lf 26940786647049)) (lf 15235342531) (lf 14967070879)) (node (node (lf 1220629) (lf 3227941) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 119310502125705) (lf 130307766132901)) (node (node (lf 120407060603027) (lf 1089543) (lf 120407060603027) (lf 120407060603027)) (lf 103915996995749) (lf 14027448519) (lf 1062978719843958954)) (node (node (lf 6644080675) (lf 11274616849) (lf 6644080675) (lf 6644080675)) (lf 33539064504365) (lf 14564368537) (lf 132507192090855))) (node (node (node (lf 1417349) (lf 1153061708313116862) (lf 1417349) (lf 1417349)) (node (lf 8560081976655523119240) (lf 139652204838996) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 117111478853827) (lf 17248805081)) (node (node (lf 117110136283283) (lf 3195187) (lf 117110136283283) (lf 117110136283283)) (lf 16040452267) (lf 12175256455500821782594) (lf 128108608643271)) (node (node (lf 4093878293) (lf 14227767301) (lf 4093878293) (lf 4093878293)) (lf 104465954128022) (lf 14027448521) (lf 68727060930605)) (node (node (lf 8338730055520019054755) (lf 15704342545) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021037) (lf 423388948615282714) (lf 9372026984762366017742)))) (node (node (node (node (lf 1597587) (lf 132507057856721) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 98967321215016) (lf 125905692598437) (lf 125905692598437)) (lf 17114325179) (lf 12839352759550854397980)) (node (node (lf 1695903) (lf 3244301) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 139654083887216) (lf 129205167022243) (lf 129205167022243)) (lf 12027736546106338197510) (lf 6913024035)) (node (node (lf 18143619751945) (lf 3342667) (lf 18143619751945) (lf 18143619751945)) (lf 1466419) (lf 5436448837) (lf 132506789159081)) (node (node (lf 2080595991) (lf 10200743943) (lf 2080595991) (lf 2080595991)) (lf 34638710399027) (lf 414379549934633028) (lf 139104127590605))) (node (node (node (lf 581639) (lf 2072701) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 126455917625396) (lf 127004935774371) (lf 127004935774371)) (lf 4765294659) (lf 16980353181)) (node (node (lf 5570207763) (lf 3227927) (lf 5570207763) (lf 5570207763)) (lf 11611234469) (lf 396360752573235268) (lf 55531981545509)) (node (node (lf 7969822190145161576584) (lf 3244397) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1482805) (lf 1695823) (lf 486447590205374506)) (node (node (lf 1318945) (lf 15435874311) (lf 1318945) (lf 1318945)) (lf 102816351084699) (lf 122060287819926) (lf 69826572574799))) (node (node (node (lf 630801) (lf 2089087) (lf 630801) (lf 630801)) (node (lf 252227970163572744) (lf 125357748158536) (lf 252227970163572744) (lf 252227970163572744)) (lf 46734143692867) (lf 17114587343)) (node (node (lf 46732801122323) (lf 3227943) (lf 46732801122323) (lf 46732801122323)) (lf 4228243499) (lf 128107668971721) (lf 1062977070778040484)) (node (node (lf 120409073901723) (lf 1089553) (lf 120409073901723) (lf 120409073901723)) (lf 6936804533563976614036) (lf 14966972619) (lf 68727060930667)) (node (node (lf 3422904355) (lf 12482723857) (lf 3422904355) (lf 3422904355)) (lf 68723570860061) (lf 14564368585) (lf 140203907735783))) (node (node (node (lf 918828892453732484) (lf 17249067249) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1400875) (lf 131956025983066) (lf 1400875) (lf 1400875)) (lf 125908377182403) (lf 17248805025)) (node (node (lf 117110136348821) (lf 3277117) (lf 117110136348821) (lf 117110136348821)) (lf 8781505959783715651750) (lf 129206509478091) (lf 131407143526567)) (node (node (lf 10805813403) (lf 15301640197) (lf 10805813403) (lf 10805813403)) (lf 1515577) (lf 16174948557) (lf 110016824881924623630434348)) (node (node (lf 55528894275619) (lf 16912449553) (lf 55528894275619) (lf 55528894275619)) (lf 851282596235411612) (lf 121510733373595) (lf 9372026984762097385646))))))
set_option maxRecDepth 524288 in
private def p2431407 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bb4375822f04ee1c7c4f2849710c6219417181a9011e22ac44788df046d30263a0873b0a3a13da602c87b140230063b28ab0910f27e41c98695016602bc139822f0dda1f0c43f8a048ddf1b9c0fc89f90d2a02d405980af012a024c377875b0eca1da43b386c1105a20c450087af10021c7c42a8853110e30041394887879a2794128869506fe099c37686eb03a21254602862f0bae27b44ea888710723024605c39313b9302618f832113c2107c1be85b710e9221e4cc895d014a20dc2c6800f110a221c44d88d300da0824603c0e10699301630785c913d2167c2c2862913d91bbe4fc86950d8627e434a81f908ba1bbc4f2846d17d51bbe05a80b3015e1c7c417827709ca1ebc11784930ddd300e13b87af180308bc3764bff870a0c841e7834a97fb27945fdc75d17a52fe6122837c97ef191c3034bf5913601b25f9c3cd108d2fc64f08bef87b6211a5f6c2e1050d2fae2e989e8959b221c5664be98eca210a5f3c5d913c92f9607285a097c720c44fe4be18eb6210a5efc3e5108d2f761908bdb81ca0d325ecc69517af1d945e94bd58ebe210a5e9c46d0d852f4604787d1115e24dc4a44bcf8b8e17042ec84b09233253c48c440388a214b42474401880601e42004bcd90ae21543218b7a9797091413d4bc98fc609243824ba9895e2ea25e3c53709112f1625687030b8e1f8c3f0811b01452f0e29b848e97831a943704bbf809604aa5dec60d0c06171c067863502c52b7e31a8ade977712ac22d4bb9894e1c0a5dbc5d70b852ed6339813a976712a42e14bb1847a0de25d7c7af10c92eb632c84a50b892ea63f08702974f261c3b2897e97030b2c03f4b7f8d5a1c0a458c8b113052dc611786f296ab088438d86de96872d0c4b74b4f881e219a5a6c3cd06a52d16353883c800304245b88001071600ac014802706a60d3c095842d16992cee110871b09831a9c3c186de80030e3c5b881090052009c59d8001175a264a000cb3b071e25ac1968b71021200b401480270002254c09581bf0332042c45f888f11562d144c18b4f12ee169c5bf8b190c1e17644bd89730ca2130259dcb7102122d544c9865b005a009c5d385d9167625ca5aac38f12d60cb45b881090052009c00089530256066408588bf111e22ac5a28983169e25dc5bf867717512d462a28b80969f2d442e984090b820df432c8b54968b0cb45a2840906fa0ddc1178393169e259a5d6c12b037e2cf44bb865b005a00a40138bad174d2ea65d485c6975b17642d389730c1e13062e3868b092615ac2604bab865e2b8a5d4c02d004e124c25484c512e522c659a897e9127023c44988b0974f2cf45bf8976974b0f6c1d44ba390761d4a5d0c1610c192e7e41b85a2973b113c2584b778f2e01fa5b8c10916e2264c2e889730b9e25dc2e48b770212256c0008953034a104408588bf111e2c5c2e088ab0952191c047898317371f344314b5592ba25541268b5501452e6624286dc96f71e6c5bd4b978f722e5634986ea97271a4c3784b91848a1c125c7c335083e0f125c6c66b17171fcc4384b8989521c0a5c3c7cf10c92e1617c80a29707124c3754b818a8e218a5bfcb1912f62df632885c096f71e7403f46f58f861bd25bcc4810b59230e4a788c296ef17045bac64710cd2dce19783c496e3173c59e897696df219c2a9886496db023c0a788a9118b25444624b6b8812219a5b4c3f507892d9e1f2835296cb1a6c3764b63890e01fa5b0c3d5108d2d7e330850b0c192d7623d85ac96b71e8403f4b598c8e218a5abc4ad0b8d2c66016802916312d5632e85c096a70cb441e4b5190ce174c32385c0967b174c59e4b4f8056009c12d4b4592b6254c43388650aa62d125a6c837005a00a42d189770ba61704323865b10ce264a5a5c5d30b812d26015802906a52d1e3128606968b1f3c04748698c8e21a25a1c321168300ac014834e967f0cb41c98378967b196c2e04b3b898a124c2e34b398f72219259ac69316692cde3b7897e966b00b401586c69667198c2e34b31892e1baa597c339066e008a596c94d11bd2cae18f8838965312a458b4b27890a13aa592c78b10a92c8e2548706964300ac013825e922325344884b1f8d3620e258ec7c310c92c6e4408852963316142d14b178baa170a475c8c9128e23aa58ac32107b60d2a589c53700fd2c4623686c6961f1a4c3624b0d8b0a20e257cc52f15f12c2e37086df0a721e6403f4b098dc21b7c29c848895ff159457f4b078fea15940514b05853e1d62581c6950eba1cea580c6950eca1ce257fc2fd01452bf6286829f00452bee34a874095f314c44294af7876a181a57ac6ab10792bce3f2887b10e12bc606b85a095df07e41a54aed869607e43714aeb88462ba6336887895cf05843034ae581be0d32571c6ad10792b8606f85a09587003c1038ac295bf18cc03f4add87f22aea56dc33b067a008a56cc7530eb20b3c298807e95af0be40fb4ad591522b4e036888b11392b463d886ec959f221c06f8acd910a003a565c6b30a1a1d5a564c6b30d6a008a563c0e7158b003c561c06d110a2b064a7889a957f023c2b98abd914e253c4904abb8f261e4403f4ab98a162ade3338602956b20ec5514ab38ede2ac61f28844955f12a42de4aad801e023c444895111512aae454808e9553114c2288750954f0e5c09f4aa5822a170a551c2450e0d) (q (ReplayFast.packedGroup 6 0x10242078c5a915321445f880b501622e6445489fc973321445f880b50162309464a884b109e2e644288bf1140a328c4328c9f8812327a651c09500e61ecc3dc89f913ea1a9c3a88ca18a1e12b42de4c9f812201bc20789e1066a0f140b280cf0b8132564288bf1192302d4058868c964f02d40578b2697332e6464a885117e202d40588c9110961a3264ac093012a1a9c35287fa99232e644fe87af10a227b405a80af0c1e32444fa863913d2161464a845d193e325c4f284a909d1327e38789e5192f172c2cf4c958dba1b8c387871103f227944ec85cb071a0c342cf8811097a097a648cb9910a22fc405a80b10126025437387ff184b21f43464bcf866620f25ccc85117e202d405888a896571c645cc48a991021a32428c9ed17e202d4059806f133a0254039860f0b921a042e985d90bb627a432289e513aa161464a89f11152309443a88510fbe31cc3ca883117ca27742cf85a11656117406b8c970d521b445e7836b06c92146340860f0b92174c4f485d913ca176c4ea8bf10b0a0e3c64a89f1184a21d4049809513fa3244428878b0ff61a945f289dd0b3e168422e80d7193a2764186804b04be07e437083670df20dbc2e34c9d8d4a088438886e09923176c4ea85d313d232445f289dc9923215420485db13aa0e3c2e989e90b92024c04a83f513c2167c22e8c9719221a9c3fd4c258b0a024c04a8a05184a1ff43c586a717ca277464b845d0b3d30963ca885517ca27741fa8c2513c1326e207886491532fc443889d50b0a183c2d080e313ca167c234845d17ca22a44ee4c9988122ce2632cc650dc522a65028bf112c2267404a88a90d4a1aa43558bcf0232008a454c999014a257464c89f9192e1d6c3ca89fd0f6630dc40688650c9206a416c889d811e22a44a8830b113a01b264cc78b192f21543718357107932562e48c3a99270c841a64c918f5e1f7c3f489fd192227c464989d9061a20346348432992702cc0578711048a09ec13b839303f22ffc4ee4c9193f21d741aa8c8f8d2a1b12646c7110db922ae455808e99171c3436e4c898d4620e2643c71b13b132163e188629907183c500887f13fa31c44f88bd517be27e44ee8c818d4e31ee197883c95b726744b0874d0e8a20f463d8ada98ff1d6c63ec60f108531ee2868acb077e183263cc76f0d8531de1e6860f108d31d60fc86c498e71f7c3ec89f50d3627e2624c0fd02812fc65f889fd0cb631245008a050c8e183c05a80b310c6210c3d7875b0ce220b2638c76f10852fc632d8c4914022814323860f18e20cb419a8bf113b931c64318c370f7227e4637cae313e9312631c8c4898db1ec434d86ea960b1ad45824c6b866a0f0a634c3cd0eb6215261cc4931871319e20487af10e53196110872698c702c4057837f071e275408a85d7027d2ede08a8bb698c311742d94c5f840a2c3a624c65b1891317610286c698b7278419a83c498b31d6c3614c578f72218a62ac0e5069d314e102834a989331245024be58b9e2f92624c65113da27a42c286711892191c30780b5016617dc2fa886310ce050c27687af0812103c4f08335078a214441689fd18a31ee43d989f513f2313e3568750989b045409f4c4b80de258408a811902053126039806f0ca21912623c3cf0751311600e801f0d6d310e102835298830c3412e4bfb8d2a2fea61fc0b501661f643c2882c987b0c344064c3b88da167a61cc7af0dd530de3d98862986b1a543ae86c498670f3442d4c3180da13dc48c889a985f092c3854c2d84961c1a615c62910ad30a62c285a0984f14443064c25816a02cc20788650f5e22044164c2390f6214a610c6b71079303e3e186ea97fb1f0c3764be784a610ca5f1c46b0d85217632386028ddf0ca441c43558bb627e434a85d313d20d54500876517cd0d5637789d9040a080c0fe8bfd0ba627a44ea89dd13f21a542e4835506b617644f28bd308da1d6c3ae8c0f13fa183c37dc88110b90d5637789d903f2081410181fd17fa174c4f489dd13aa27e434a86b90b9202d405980b1012602442ec89e517a611b43ad875d181e27f430788810d16307c5f1882d0b6e196c1aa83f50e4a10a437d837c983f0cb41b34c1d88ba16d260dc75b10b530663b2884497fb27e434a8bfd14021d942e989e917cf2f4c5f34bfd97fa305e2ed89d49827161c2c48ac497fb1bbc4ec89f90ba608144ee81fd040607e434a89e9182a305c60989fd0bb22ff260bc99d12c2035c4438365087a0cc41998022982b1a543b3846f0d85304e2e480b5016222042ec89e508da169c2d1860f0b0a1a2c32889ec982301bc4b0836106d20ccc0814c0f8d2a1b0c2d3859f0ece302e2c3888697c702d4059875b0eba2f8a443c99912ba029406d80e315891bbe37789f503f227e405980af110e302c1228276981b1a543ae86c298171a5438a86c30eba27f2602c4b7024d2b560e180e102492b06204837c9113254444448df95aa023a447c8451401222e0368ac111b5221e5f5846d17cd1bbe4fc86950dde27f43ae87b103f2172405980af0d861bb4406822f03a20abc1398c0b1332257405980af014a1bb4375880b045e10fc28f84b50a8609cc1bf88871116222444e8907001e01b4238832501ba16241a6817b0b41221e4cc890f09351bbe0fc89f90d2a1bbc44389dd03fe301450287c304a2266405980af014a) (ReplayFast.packedGroup 6 0x3ae01480ea81db00a4076420d80560832104c02b0411083e015820e841700ac105410b8076042a11bc03d046d08e601e8238893700fc24d449f807e127a24ec03f093911ce016847288e300b42384475805a11d22b9c0ad0ae5013e013804e809b009c0264575815a15d2028c02700a103a601480e8973b011c5ce4bc7806a2f1a5e1c035178512c602384b0891b00d42464059808201622c1c0b50b0504060188100820700c408141058062041218cc0b306310c76059831c839b02c40e640558082015202bc04100ad2bfe0238afe891300d424441078062041a18dc0b3063508b6019822c849f0114127448f806a123a245c0350915124601a8490845700cc11542278066089a114c0330451089601982249a1700c46854c878a5a321a201c03508052216349869d0d3e003c1058885129e234a6a3c07d080d35163d988649a87142c3014d418cc2180a69fc4af0e1534f628586ad0fd61d4269dc05309d133b62548cec9a7312a42e34d378bb216f269ac5670aca171a699c27f0e7534c614782fe9a5f120c3724d2d8f1a1d4429686dc9a5706dc1e24d298f0e1e2403f4d278eb62032692cabb10a9348e14b83c29a4305e442348a7914e023a68fc2c30545347626384c9087e11d268dc3ed108d346607083ed0699345e1f688471a2b05e41a648a380da24dc4514d1390661b0a688c75f1089343e3498a6c99ef124c67b8862911322240074ba397460f0a484c94d1211241e4a889069a1b1d745384d0b819606040824d0980a604e20f7c1ef03da0f0a683c2bf078534163f488789a071ebc43c4d0185e60f2a67fc7af16b133f62be8686957b2af40474cfb853e0f0a67cc4790db933de32385bc99eb12842de4cf38f722d62678c65b10e933be331887899db17642704ceb87960f0c0c18ad896ef1d6c40947a58f322dda3d1c7a300fa1e92486c94f121933a636286cb0d2e11c2673c6930f721bb2672c24506e9338e125837c99c301ec03c87a699bf181c30182cf03062be403f4c2d8d6230b266ec41d15fd336e321864100fd336631e863f00fd335e03d807d07fd33560de842899a70d941b0818d020533461ea8a5296132c2401a86e0999f1a4c5e94ccd842a1b7a5c2c0451709332e3f3842110e5332618a87e7105d331e01880350b6533162c28c3a9987109c3368874998321d465fc1b90b8d329e3498695151d229e4a788a6990f11442884c73806206345bd4c3f806200d42da4945929e2512605c32106952f6620f837c965f1d6c57ec30d102521261e6884895b70cd41be4ac98d2631721e0c851078111662ea8aae878311641e08bf10b92170408a89d50b9e18944f4445994022b6c22c860f1086211c15c875b07822fc44b0899d0c4a1a044f485c10b7a046408a8b6117be27544f089dd159212b42548cb1004627944f881cf08da1de42cf8c0b0b4d2b2624989f5177a28144b0899d165e1bac3e189f915921d4457e8752977b1a445a94b2f812625844ce809510022b245a94adb88b228145008c8713fa0f045f880b50166024c04a860f1086211c3ad8b2f079a20b440087af10ca10245b08b9913c232ac56d83c2965f02d4059875b105a20c43eb870d13f21d944f8437186e220f222ccc8713fa0f045f88091012a01cc597887b187e329c43a887113ea1ebc63986eb0926171c20f836f177a20f422c8510965f28041e08c8713fa2fc405a80b1012a01cc312887f13d21a3443a88710bb21ebc3ef8c730fb227944fa89f917b227c437584930b8e309c1b7883d0d5225844ce8023165e2bd2613c01f019e309a643c3c10c4a0f043148c86997b1ee43d989f50d5a27e265dc09100de328265cccab107932de07285a6996b2cbc41e4cb388da12fa597c961133a2cba655c09100de0cd4650c33902c5321e4f48ca10c1e28042ec89e51956321c4fa4cb18d4a2d4a643cbd513f21ab46434caf8fd221c2655c60f17aa27e465589f10d4e321e5a98c8699571a4c3b78bd299432fc44b0899d0c1e214450085c1023232844ee832d17aa32ac4fc4ca18b8204645008961133a2f545f789f913c22b2464fc335107930963d78752915311b42d348518c520f02427c40910c90f065f880b5016201bc0398851078219143468881184a213c42589fd140a327c432809500e61ee44548ca113e932b62d5813a878318e41e04cab959220f2654c205069d329e43d87df10e1320e3758c6f892616f2628c9f50f8627e2454c7af18a1226e11f870487832fc442883c113e2280430780b501621a344f68999014a257463889fd10fe28145ef8843108e2d844ee877b0ef21d941e683e913c201b44fc832f1136253c64f88a710ca219c2a9864b011e1f3c63743c190a22fc405a80b10c1e22a4500868d19062144454806f00e61914500860f0782321e5ef89dc8783183c5f883c0964f012c12d43c18782217c05a80b10d1a28044ce80950b7a1704084888318c6321c2588719164d321e22b844f094216cc4f280d701fa27542e88843024e1d6c0258c870db90f0642f80b501621a3450085bd0b8212b45ef89dd07821c3444143c18d4a280405a80b3012601c44b0899d194e2d84421884713c21d6c1e6832f168a20ac36f87af0436219401182a30812033c1e04ca790be220a652c5d11947012c2624c9588ba1312641ca051906316e5b089e09733))) (q (ReplayFast.packedGroup 6 0x17dc28d85fa9cc706dc3054e61849a1c2a72fc24706e939765428b7f150d396e0c080cb020134561908d1497131c3c5c44b6d86420d341d483a701be068c5b64e59914224d43264e578f16216a68ac3d91a2939562948ad29ca72aac47382889ca307ec1a74e4f8f161b8a603c32107b2301a726c27f0ea5392e1ee8845055a0e9a724c417082a2aaa723c77b133939164ee8017003600644a84e4394de1ee453941a5834a066c0944e418d261b1a714c1a11c5138fe30f8891125d38f6294861f12620f5c0364e3b803224f26c7cd8f01d538e639a8288800300a40138001024d38de24286e49c6b045409e4e338992278a718c4850b5938be60583d71c5b07ec5624e2b88fe16b2714c32107ae0d3444880bb1192053a713c38906420f6c5f788451b82302c6f3834d0a5207ec06f859517ea227c446883911862394350814f1c4b0a241d64e17914e385c5554e238d2a2902710ca430f7228fa70fca410f66290a70ec0e30255386e42b88550f422b7a70cc46d0989385e5fa8463111138563898b889c271a6434b88889c23161c2c48888818303040854e0f8d4e1b7a706c0e701be2fd444f8acd113208c4027825a9c170cdc19c89609c1304545d9c5dd1765381e12584af1bc5381623685a29c07029c055825e9c03050c3034dff88da167c4198b109bfb0b6c17282589bf7111441c4df98b42169c6de846f17e92b862c48ae088c7161c231859e9bef050c1d44df588ba1b8a6f9c6ad0ea537c623686ca91d7053c47582889bdf2a243d98a869bdb08bc5fe4deb8d6a37a614a87529bcf0c841ec8de581ce0d326f1c01b002e01126f0c04b04b9377e39d851d0e81377611782589bb71a9c3c786e29bb3012c2644dd78d4a1c3436f4dd5895a1c2a6e9c6950ece1cea6ccc6950f9636626e8c78b0f2a27e461b89fc9b9f08146054dcd840a1b2a6e5ca9d0f722a4a5b6c2e116d9337e42b8cdf10a537262af8c869b8f1a5c27c4dc58f9621926e1c7d70e0537061c483d786420f5a6dfc34f0b2f20cc2cb86c69b7b161c2c48acc9b7716344464db98efe01b44a14db793e626fc46f4db58bae36ce08a85c09b631a846d7c58b107136b61198231155936ae0fc8bfe9b531b8436e82cd0449369e3ca88269b4b0c342194da3822a0dda1ebc3d71b4308041a54d9f84be09740e882389b3b16342c581491559366e1868381086536663628aab0ece2b4a6cbc417082a237a6cac83b06ed364e34a88388577080c1e8830705020aea6c8c14b1589363e45b889e93db27b400d8017003224aa6c6c473001e242a6c5c6930d2a29bc3f48a709b131a4c34a8a7b0fd229f26c3c32110710aee3b482ba9b0b0cdc1274d8388de167a6c0c38d070a287a6bfc3cf135135f614887549af719ac336801a9af30a7c6754d778722012c12f4d758f4a01fc24386e29ae70bdc17d81f69ae309243854d6f853e34a43a94d6d9a521d426b5c0a10abe1d644d282a09ad3011c02185c297fb1a6c5fe4d5f9abe359e54d87651519359654d8a9f152a358e3d887389ac306dc0b14d5f9536355c5464d5d994e356e3b286c29ab325644a38d578d2a1b0a6a5cd4b152e1d945444d55806600c41b24d538d6a3546198883c9a9f1acc41e4d4d8d5e1c0a02cc0af00b1352e3af876f150d35260b1860a98a700840f9850f0eb12f162d9818f0b59274608c83769363007419989b0939b010c022837a939301ec0b149c5808e011438549c18ea226943d649bd8ea626e637189a183ce26824dac205162926c607b89ad86ca0d8c165822693530c841c08c52934b1d44161875893430afc112499d84062c3a4cdc6af1789008e4c68022932325e44d2497d932226824b0c995133925664c4899a92ab25d44aa495192da25424a7c965129d25364c2894c928f26044a3493d92d224f249bc971126d24ae4be892a81472584051491d92c2247248dc95f123501060178040806f255c01b4903804a240a02cc02f00b10156017805480af00bc02b404f814e013a026c0a7009901460538050809f00e4027404d80720132028c03900a1028e4ac80a28037006c05140198032028a00bc0170145008e4e48022934b26d401149a1939a008a4cec9d10045266e4e2802292ab26c401149519352008a4a7c9a1004525364e08022928f26f4011493d934a008a49bc9ad004524ae4dc8022923b2674011491b9336008a04cc0990045025e04b8022808f011c0114045808a008a020c041004500de01b802292072554011409b8136008a021c043004501b6481806c801f240c00748d192062342471c90311c5023e49b808e922b24dc48e4913926e2452450c947114122464a388909203251c48948ad929a22b2446c94d1119235e4a688d6917f253445f48b7929a22da44cc94d113123d64a888f491fb254449e48fb92a224aa47cc9511235239e4a888e691ab254446a48b592a222d2457c94f115d23de4a7890091cb253c47248db929e236a45dc94f11750cae47d832a91eb23dc19548af91ea0caa456c8f90655229647e832a811f22bc04748a1915a023a036c8a500d9227e44f806c91232284036400f9122003a446c88d001d2f1600d8bc4910b00ac4424d2d8d4e34b256ac38315a91bd634d86f499bb011c66e4ce3866e338a5b4c32f16d12f263588bc8960f011c583430f81560c3a0e2c0a90389) (q (ReplayFast.packedGroup 6 0xcd44a889711f120f3c6bf897912d22f6c1cb8964998300540098011198226543d78c9b1efd33063d78015002600443ef87e70fca1f644a680a313121a6c37584930cda33027cdc66b01451aee35d88429f33164c41c4f9790723e5635f85a29f2716741a74f918fae385235dc8390d76167a7c7c5d3198d3dd600a801300220cb44a88f751f1b3e244c84f8b984a21927b8cf7113213e2600a801300223e1e01a80310b6a183c5ef8f7112f93e163f2866b10e13e0e3ca8f81908a25f27bac0150026004419689511eea0f3c7bfc335126d3df625489849ef708143624f798cbe2bca7bac013002200541968951070a0c7c7ba8bdb129d3dd60098011002a0cb44a88f79132a0e142ed8cf108123dd27bcc385063e2f6c4b2833512e2385c2e48e349c2f103c1c2831f12be255c012834d0696379c1d383a910ca219c5b7843301be074c15782e103462db42f58e169eef06fc09c4f75806200bc0a08f73837e10d27b8c03500623dbe31c85b49edb1f9c3f280a29ed736f446982089ed31a5c34c8acc85db01dc017803304f209f4176831a9ecf1ee44064e35806200bc71a4f65865a25b27b1c2e711bd3d863b780229ebf11bc2338ac49ebb1d6c3b786e313013d6e2af860a9eb3174c2d84f57840e323a7aac78f0f1a01fa7a9c3fb07fa01fa589c85510a60fec1fe8b129703215442986df03222e027a8c42d02493d3e1fb83f919b601fc29c88529e9b1e0c4134f4b85860f227a4c20514653d1e1e282c107953d160d586869e870b740ec82869e832dcc1e482f51a3d3cfe11086de9e7b0c344084f3b8d223ce678486c29e6f20f4066833b008d33a62b98ce912453cd6422884307d20f9c2908ec69e671b14798c835069506c60d881cc9e5f107c1e14f2d84421e3c3c6836106ca063403f4ac383fe2b0a6e1c6ad1b853cae1f58f298ef62112792c699064620e2790c6930f723c843754f23807e3c92790c7b910c6153c791803f10ca3c840d486930ede3b6444989170d86153c793c43f09353c965698f189e471ee4349876f101612d43614f2185c6339a78fc3db06993c7633587f310f13c6e35786b112b13c662a78f1783522aaa78ac0d9064a0d325b1c5b10b6606445b14ad18d362b4236bc6d70db214f2789c4811d193c4600c801b00853c3e3248b9a9e1b1f5c382472d8e5a1df2785c56317393c2622e85ac9c6702b40538e329e0f19244314f05840a323a781c5850bed3c062e88dd89ca7035c2d84e298c7218945404df39ca637cc517840f1c513bfe77e83a69c5338a443389a312ce275c1ed832117de3aac30d861d15a60ea476a8b6f03462aaa77ec1d305520a22714c96713ae38a44334efb8552082a77cc1d7041538a61ed832117de21147558e2907521dd40b78e3e9d0303940934e2783460b845554df39ca62d3c6f98e269c530f6c1908bef0bd60ea2712c76f101537ce1ed832107122fbc4228eab1d020d2c76a8d150eb61dd43af81fb1c4a0e9c43287b91be5389668a832107b63a044308ed917ea38a447285eb1c49389e1ed8321138e262c4fd83891b9e37045f788451a2a14a445189410efa389c71ec3a70e622192713cbef07b6211429483891a2a105c20a8d970c92389c71e4ef78c2e18646cb4ef58296051c0754ef3860a10ca778c38317b53bbe34e88389ddb0b3c1ff4eeb899a113c2454ee98c4a16c2773c0e51c093b96344868f0ab2160a771c205186939a64318c370f722a3a729c3211d7228c44eb89a3145e103c1e788671daa21945b787af0f661ee45168a2b0d5a394c514878b1cd21d4a729c3cf06422ffc1d383a903fe081c0d18e529dc324842b94edf8cba19646f14edd8232040276dc039007a26ec102825a9db302b405588109daf02c405a83c10d153b5620a8ed38f8221925adc79f16b53b46701820513dd3b3e0c3868e99231a9c3c58033006a1b8a5f8cc91016202d45f8868e9d9b18e42d84ecb8d36303a764c63910ad3b1e2b98ec580da249a567cacf17e93aee23787711b992e263528b889d730e245a78eb91d753b0e4508aab126a19342c28ad31d8311a475fc6110b3d3af62ed8db29d770e2419089c7131627ec20783cf07ae2ffc1a683a9074e2dbc43281fb034602ec0b582e1011e2284555888911da23241448db1029d3ae62078eb7879e369275ac5d90c7238c2759c0e50b453abe2ef8eae9d63191c5574eaf8c4a38c2557c5d9155d3ab61ef88469cbf0cdc72f4eab87ba3aa63bb88449d4f0b6c172825c9d4b0adc4224ea38eda2112750c60f18652dc62498b709d3f17746d94e9d8d3e08c4376437189521a94387870706e2171a74dc5ad1d33114474bc52d091533a64838ad3040633a274ac899113d3a4e0fc8df49d2316142cf4e8f869a035c2da4e8d8baa16b2745c69315293a2616c825c9d0f18bc2d84e398baa38c20f0c1e11c71203e2b9880e9c53228c47683db064238a273fc38717b538a658a8e291cfd3a1624285b29d070c243bb880c9d0300a401583509be709fc3d787c1051223b445189f71be627ca73fc3ad03f60a2273ec04b1bb2131c22f849e9b370f3c6cd4e7b8d222e0a6b0cd610c1539e62ae85109cc7398c3014e778f061b7273ac2c10ea539ce19c883c9ce31c3435287950dbd39be2b88761101539b619b8e6b8d6a20f2734c27f074d399e19b8af49ccb) (ReplayFast.packedGroup 6 0x25441f2897d19222b927cec015002600442228035006200cc7ce86e30eb61e544be884515620f341b3896c9f3b1a9c4c486910dce00540098011028a11144af8957006a00c401280331f3a25b41b383cd202226543e1886510c6303c64d84130822153c49b88a71fea25f442288470eda1dac3078bf50b6a18744bc5011a02a21fc808501580ee01d420f8425084e10147bc80a29f3b051435389890d223e72809c32510714046222801310e621d47b687e703764036127837c9f3b00540098011127a19fc7ce87af0f862654806900f90fe21ca806c01500260044204841f084a109c4b880a3079e0c8433583a715e61cc4558897ca01711147134f9d867e00540098011127a1114376822f17ce389e1ba837d022a0e6a5f3c40910ca265420f8971079e2f9c5ff4cc7888a20f25e0c6910dd519fe222837f071219fa572c9890f62203228bccc715c905160098011002a145c4a883850289145e222803100660e4c1b24145802a00440098bc1129a11140188033028a0f341b3895107ca0f841f183cf12fa32444c4869b1c4e008c3d885170dd9389e3ca8f9c8a2f00540088013129a262434d893712be255c03a80250dd6389c28b800d03b6076439d8ddf0e8220e43ad8bf50a923e7448c88a7004613dc0ca85e70be205947348b8f1329145e12885172013237411b4e27888a01dc00982d305c60a8c4328f2f1329145e4af802511ce2b4c7a18dde828b005400880131782253412886b912ae00d401280330a2e1d6c37186e51f3a1a44353871d004626244ba8e270ec21d8c3d8897d0dd61bb424a8497028a24dc7fa895105ba222c11b88dd11aa222410583250695222e171900a85bb076c0e8834a828b09444af802505ba40248068145111608da806c40b20170b5c2195009845e111419381d1074e2ffc204896d07260dd20a2c95f12ae009411b88dd028a238216ec95f12ae009414282dd046e23744708ad3028b222404781451f070ca420683a88a2f0054008801317822534128895f005e00940198f83004621144be8c9113121ec434d880b101a1ce439d86ed06020c1418581d9045e08dc1398b2d0a2e0e5c1c988e9113e253c4a88c071e852f0601a80331781393e3538e4e9f07005400980111f063e72803c589107140162649003898a150c2ba500192da3ffe222803100663fc27fec76f1ff13fee22f8ac49ff311b45e988330b45389e00a80130022389a7fbc5a50b9e03a27fac445006200cc7f9c3f506cd3fc61e683669c4f1d7c3b78e2712b21a9c4c04fef8c26211a7f6c5850c2616826d0c3e11b413fae21083c29fd30f841a58fe7855e10ca7f2c5d70b653f8e14e83ca9fc3235c1054fdf8a9e1baa7eec2f30ea53f6e14e842107953f663098bde9faf0f942194e2d840238b26f2c3e31bc93f563078bde9fa71a4c4a64fd190fa33c27e7c65116fa171c2ec84931c3225d27e6c95f12ae3f2e4338b6f1cb13f264448f189f8f174c2d74fc587ca2f6a454c5cd11513f0e3d98b029f831d946ac4fbf8f92229a7dec905112a013c07284709f771de46e68fb98a4a210a7dbc0bb02993ed61f58ea89f4b17542d74fa1806a00bc2c085d909d53e7e35386e2898712fc26185d100993e7601a80330e361b9247fc89111fd3e5e2c28f9697831c445e04f5d8c36210a572cae512f13bee5b68e3e9c2f110427b4cc18b8e17542584bb580a2049a572c5cf129d19fe6aa896c888b3d7419a832d00ee01d4222867f15ca0ffc42b467f866a0cb47ae807700ea00c401785c91f3e259408a8fa307fe04ec33f8856888b00c40178fb512ca11142e48115176a3e8a222c44515cb3e944bc833512e2004c0088015065a25447ae887d1f3a2652222cfa512f2004400a80131eba18a449585850c1e0cb44a8859f066a25c418f8839088a3e845728cc10046255c01283cf17fe385c0eb86bf132a2b3467888d308123adc77d83a69f6b3e944bc80150026004419689511eba3e7c0728fb3802a004c008860f0c5230a44954fb1809625d20b9c43902e610ca7d7c87d10e13dfe25e85a69ecb039c2d04f5d80220054009897d1efe3d7442283db1ec92b9600a801100262b944a7832d12a203647d0833512e20c7c1e7834c9f5b0f6c4224f9f802a004c0088035006217242e78f9e95cb3e8400a801300220cb44a8833512e20c7c01a8031079e3eb42d98ae49f5b004c0088015065a254419a8971079e3e8418f85e115cb2b944bc4f5b9eb6181a7d5c38b1c6a25927d4c9910bae331a7d2c0150026004401a80310b6a183c31c8fa512f93e9e2ea8cc69f4b3d744214fa38bb617027aec0150026004466080231076389e01a80331eb9330600a801300223304713888112f93e761e78e169c97081c1f0834a9c4f330401a8031002a004c0088e271322331c34085b49c4f3e8c7d08f9d132a00540098011063e3dfc4af8957004a103c1ea8c9b16c2392c5b783a9074e10d40ba861b15a6389a7d1cf9d132a0054009801110ce103c7bf4fa1870a3d927cfc5b313213e7643f8cc09eeb0a743a94c3f987e2642660ccc11eea26547c4c65b10e13dd600a8013002220ec4af8035004a00cc7ba89810dc21b8c38d870d0eb61e0c3ca893d129a26244be8bfd0d361f0c39c884510860f9c4318233181e21941f4851b1e453dd67ba8015002600441bf831f065a)))) (q (q (ReplayFast.packedGroup 6 0x373c4b6839509ce253c3b9877b05660adc4c6897d04be3e3c21d843312f2047c2078fb318462652273c0150026004449e892b00ee30fc4b88d010262260437382ed2042257c4ab8035005e00941ca894f1c8207f47c789790b0a168c2cf80e301b614a45698bf5159a34244aa85d91ede124c27184e70b021c8a7b7c13113021a4c4af895717261134119825309e22aac20684329a13012c8114c3f92e2340409889810d26408400a801300221b046e7896d187e0c9c11888390b0a34247d34dcf8262373c4c04c3f92e204c44c0869305da00540098011072a253c61f8e0d9f1e2642680c13113021a4c62f896d161e267436181fd1ffe04c44c08015002600441768395129e1a4c01a8031108a25f461f8f6f132130fe098898112be255c012858508de119c41c8329111a227c30a817d828e070c071817c80ef004400a8013125604c44c0893d0d2601dc61f8409083e3ddc20d89950a7e0c6468089511ef61d6c0098011002a254449e82ed20420e6c59c898d10ce219432387af1b6a25e42bd8e0d10553406098898112be255c00a8013004a00447fa897d10ce219432587cf1556229c680877b0ef22fd481ec3e9207718644234d0182622604349895f004a21144ce86c310860fa42928ad2987f004403a86e7201a059400a8013187e34044a84c3f80220054009892b088a3fd461f4d01867e340281cc1311302257c01285272017119c1af8bf49a031b9c2228013201634041274c3f878a25f41e688470c1e184c61f500d888a004c04e811b201940ce3258866a063046c1be4fa793223e9c4aa40e187da03841a950279e42008a7eecfdd049d35566aa896ca04b046c1bb4fdd85f63f7280fc5850c26167a7bec205195220d45884d09972612dc12d4be78ad62b3e180882a88c7118434b86c686bf255c012832506462b32176c445006200cc1768975159e407a176c46305da265401a802f06be2dfe2ec84e686bf04c44c08445002a004c0088493094a12a45f3894d06ea08bc5c942ed802a004c008846306be008c176893d026226045bf8493172e3df25bfc30d0262260401a802f002a004c00884e50ad6204c79e875d0f5e1ee44ac8b7f13090d7e1af89710026004400a8d5512a20f3c1908131130240c44bc9021088a2b3c4aa9025204e0ddc1ba8d7f069a25a407282411a122592813c9710026004400a8d5512a20f3c2318131130240840178033081226a44b4827d060210ca812c463006a00bc813435f88c61114018801500260044019902506be25445678fa112a9409e2bc84a509c93dde20e841b01452b3e2318015002600448188979204204c44c0802f006611b4567896904f2091413e894d06021a4c5e98b1103fe081c7de80e5069225947bb9026a04b0f342229033204a265420f887b06ee21cc43a81bb1ed940960098011002a3fd44a884630262260481889792042257c4ab802f004a00cc7d08975159e25a413c824504fa261411783010d261bb481287cd172610cc58887cf129e125420981ff11563c54446503789262e4a81ac6510c0540ce2228031006601dc03a8365080d40a65a8857488c71114018803308c6407a684c1110145118e8108015002600440988981206225e44ab80251a12263470689690e3e1c544ba894d08da1a4c3618b11056e07fc7de80df01ca039c81485230a52118c2648acd112a0132814c95f12ae00945698bf5112e2b340269023892a13127dec95f12ae00942d185a7106e36f42948de517e93836098898112be255c00a8013004a00441028acf12aa1c4c4a68c5f1c8211bc2339023064a0c8c566888d1c1a0d4c1f083e3113d3836098898108ce11bc102895f12ae00940728fbd1c1a0acc12f502382622604102895f12ae00941a78da101ca3832567c131130208144af8957004a11b45888dff1b9a20cc41a86990d2e14a42d18de51b422b3a684d021002a004c0088131130211144018d09127a1c8c102830d1dc635fc12c8959126e08bc3568375083a106c0518f9b8fd634fa684c803204200540098011206225e40988445204625343908d0920520dd409889810d2608bc12086ed19ce1ebc4ca887903763e6a684c0150022004c4019023129a04c44c08077006200bc01984091f3a09cc117837319ce265420f897106420f3c5ed843512ca06fc6845023888a01dc0178033204540c60098011002a35547c3cf8712a140be20988dea05b21ec43a4d55888a3552815c7db0ea140a62228376a04f11146d1502186fe1114018803320414096222802f006609f413c83011b463dde018802f08120dcc7bb8436a04709146728f9d04e540861c2901f86ca25b280ec69d0d3e223280dc6032033159c3a8501786a60c8c128820aa023066c0ce88669f3b0bbc18d4f8190f2205443a4cc7822a176c5be4c91883e21e25f3c425084e028a572c1cd0d1919fe17c824e826304c44c286a5198d0516117837c826300540098011028a24f433f8445006a00c401780330dce3e74011830d15ca1d6c37186e50d221a9c393898909661ec43b088110dd61bb42b58543092608bc11984e319220f341b3895117ce0dd41be8131073532464af8957087610cc0cd8abe95cb00540098011028a24f47ce8023061a2b9440687b112b232447c04ae5802a004c0088145127a3e74011830d088a00c401983cd06ce) (q (ReplayFast.packedGroup 6 0x2474611885706b2136c2da8c73031a2aec4c243598c72308c42b8b7f131a25c42f08c670b6a06341ac4c678a72122a611cb7f0cee26225bfc011131a251c31c8971123a16b422e8b7f16f62aec0118c0d12b12dfe00889710c7216b429c898d091611742d889470eb6011c02080ff031a254442b8ac309d21b0c6e68693127a1c5c4a64ac38cf626224c6c98d132b00446b4498d8c723d64008863912e2262448e8b5b031a19dc42b49898022010c02385c69303004441d8045008e117426d86c30e0e3f4a18dc0110d72200c31c8971008a0264020891d10ae0f3416789850cfa2aec56e895104560c6c0c68937130216d44d484db04ee24f24c2c2cf0f4e338424085ad0b6a178c1acc359020125c631c885b12e23d6218dc2c7063526062d88971879a0c7c06b835912a225b61c2834c92cb1ebc385495f8ede2c3a4abc2bf0541165e00885968f3b1e7442a492b8a8a3c5a33ec92b002224743c98cd90022247433e8aba925700443c28023008a011c4b0892b0f5e1ee428b894c925700443ad8785004601140218c3d167e24f233ec3fd0b8b21f442b45978f5e1ee44e2894c8a2f1ab438544e790fa214a222c46f08ce2b0a1afc2e31f9100c6349803500620bb41af4031961e2674018435f9b5a2aac12c82b315a50bb61198dfd0dd904c60df868a806b080c018c1fd158900be008804500860c7c1908bd9126d00960ff8323069d00561908d92802703947be4011802a004c00880250b9200bc4b68031072a145a018cd55005f0094017837f0b923eaa017c0250b9200d4018802f002a004c00882ed0b96173c4aa8965022a04ec09889850952171433e84e2826304c44c080150026004401282ed0b9e25942e48e35072e24f41028d010b363902176c011002a004c70640258262260400a801300224084176802512ca0e541cb8951127a081461189890d2a3dec3b48fa90262260436384e70b2e039c81c883880eb1ab43f68f74806708bc051402580ea261417690210262260400a801300220d7c4b68393127a2dfc7fa8971125626340128995006621f4011830d0eba10cc4ac840905771fa44394025931a0bb41af896d088a070c0e08b7f1fea25c449582bb204200540098011026226041c9893d00ea257c4ab8025081e2dbc432843305b60c34555889315a6252c3b387d0931b0bb41af896d088a070c0e08b7f1fea25c449582bb204200540098011026226041c9893d00ea257c4ab802518ce26542078b6f10ca10cc16d8893061a2aac4a587d115a630544c64c6785da0d7c4b68b7f1fea25c44959021002a004c0088393127a00cc43e8023061a30f46338432931b2dfc00a801300223dc2222c2ed06be25b45bf8ff512e224ac8108015002600441c9893d086a10ec207830d132a2634019cb7f06be25b4222803100660d9c03a89850fbe40547b6c87b10e52dfe1af896d088a00c40198ff116fd3b164918df98096400c6ec4b7f80ea261400a8013002225f4098898118322dfc4ac42bb802a004c008813113020aec4be8c3f8ef60f9c42242bb802a004c00882ed06be25b41c9893d060e4084098898100ea26147fa897112560aec21989590812103c4ca87e910fa21ca611c075130a2dfe2228ae286bf004400a801306be3e324bcc715172125a63568f9086bf039409889812042303c19f811d05da0d7c128839a89cf04c44c0895f004a0d3c1a9883707c6168c237900a86bf01d44c2902112d203940988981006a00bc00a801300220d7c1a781ff09ce11b44aa871709522dfa273c1311302168c7de8d1280eb0bb4810813113020054009801100ea09441cb8393129e2544273897901ca303c1af834f0022005400982ed00ea0e4c4a88397129e139c4bc81311302408412880e5181e0d7c6f28fc50d26257c4ab802503fe37e46118fbd0d85308e098898112be00942378891125e3e5c310435f81ca04c44c0895f004a20dc2d1846f08da119c1af889517ea01440e1812a981f0f84103835292eb12c42e344e7802a004c00882ed00ea0e4c7c340a3860e080c12c407788da328a03ac03500620054009801100ee01d44c886250b6901d60988981002a004c0088077198e253c49e807516fa3f3c2ec8fb080eb04c44c0801500260044176902100ee308c4ca8651198e0e6c2738ff512fa3c844c6894f127a1a4c373895f00ea0094084836b06da046c61f81cd014625d42368b1100962f4c6ec82b7024e1de481480e31d89028e09889810d26005400980110bb23e842c085bd0d1a124c2528825181e028c17f829d12b1373e6d985c70bba12c2680c1311302081462f8e4106a60d3c15c83e3207130fe8068131088a00540098c3f0fb6308261fc131088a005400980a30fba3082611c07709ce00540098011127a1b9c20f8663201a21d443c87af1eda008c0988981002a004c008887d12fa1dbc61e44e780ee179c00a8013002224f4176902112e2308c4b68395129e30fc2738994987f24ac2078c9b086a1f3c0e08fcc89cf0054009801105da24f403b8c2312da0e544a7813113023e3c4bc80750cc6139c2ec897500963f3c1b5811b10ea058c3408606984725c40988d7f1301139e09889810d26198c2de85c109260dac68186ea80ef01dc4b884e712570f3c80044e7802a004c008893d125601dc4b88d010eb604c44c082ed2042) (ReplayFast.packedGroup 6 0x30dc32390430bb2414a690ced72046403265ec0b50166024c04a8795105620c443d880098a31b3462889fd0782139458d8a0098a30f0434886a513ea1a9c4fc87b10dd6124c36686ab0d5224742728a0110a604642e186770b8d300e0e08434936304641be4749997a2812272c3c109c91cbe0b083c889cb02d4058872f0d0e024404980950e5e01cc27286a70d52144430189ed0d4a1aac48e85c918a227545f585850c261a9c4fc86a513ea20ec34880b50166168406b80e513ba167c7f7884317aa149c1e682b90eb627f41b386d1044220ac4ec87af1d3a1bac21f888689cb17243978093012202543a486ad0d6a1acc48e89b106fe13947228c0313d231444ea80e51fda27b457389e106423c7a628c5dd021e25d2601c095012602442728e4500e21d2435a822b18061acc48e872f0b6a03246284cc18c2e210a628c6b30d5a3302601c9f10e921ab44fa8691016a02cc057807308ba40e436186c709b61d6c3b7820513fa2764601882a89cb17243a486b30d6a24740398d2109ca16d461cc5d52071139635986b5123a27c435689f51a421cbc41f883b01260244038806f012a01cc4f4904509ca089c61c44e59a421cbc41f883b01260244038806f012a13940fc8c3986ce0f342028ae71fde27b2272c691016a02cc057895f0d8a2c444fe875b09c926c64f886ad13ea1acc35a891d10761a4405a80b3015e31444d88d2106ca07e44af86c50d8e27f43ad845d0b6a27a458884e593ca1c7c2728c391055348639780930122025406b80cb01ee181c4f48fed13d926c6397883b0126024404a89b1135a27a406b80cb1fda402a628c9f10d5a27d435986b5123a02dc395872f10761a44049809100e20254722822b18a21dbc3bc877b13fa41544ec824f071226d410286c705da1174690905708ce27a42da80c906f1415e4ae80a5113e266482b8231111934861f68d2106a5415e4cc80a512ba227c5fa888d11ca0c8c14581e2a0ab247405980af012a09f438f90538962414608c85c698a31ab44fa86b30d6a247405b872f0d22266405980af014a024c048895d012a210c36286c318be081c0ff845d0a4a2764139822f0de210fc5668bf50c3a18644f489ed0b6a032c303474993e21a44828472f8d22196c3978c5113e21d24356905193f20d54826c7650d891d26059865b140a1cbc62889f113ea3c844fe80b50c8e218c3d7886717361f0c4fc8749209719dc4164749881220ec3488999014a25743ad87491086211436186c5079a05ec15a85250786365c4f04c51940a191c62888628e5f412c4fe872f13ca196c50286470d22025443187af209a16b44f48c5113e22f4c3b289f90d5a1ad435984b1123a413e08c85c298a31a943538c50a09b02d4059807320721b3c369882aa097196c806ca050c8e32f2397d00d13f2196c50286470126024404a865113da1cbc71889f10eca3cea397c9f913d2161430988430bea1cbc431500d8cb62814323883b016a02bc04980730d5a1a9c35a86b313ea27c448e8f2113fa412c82284e309d616ec38f824f2019412e32d8a050c8e20fc038806f0b62032c07b84071732219a824c16113c1411e3098842a08b114c2474cbd997a218a821c0b50162191c343504182c2182a81fc0d7025540e6229848a98cf114c63350238cb63b5a810c3e5069939461918e50a02b0e44025812699530e24654500d96d60df2805c60713d9400e07e85b0a0031b1c41a834e9fff11543a84ff987ea0cbc1e14ff58eba1ce261dc5cb18753a5e5548e969fe30de433f83769fa7063c5e38fcf803e040a7e6c29f0ead3ec61b28361031a3ec27e4c32f06c23ef61f883f300fd3ece19886ab06ca0d8436f86e1031a14e47d8c2cf00fd2b5e35a8743059a2b5c5854fab88421fc443c4ed385b23b4a7d4c843108e1dd41ef8bf49f4f117c2ce8353069a0adc0ea832515893e8635586e29f2f14ec0c8807e9b77162c6dd4f9182fe058a7c7c7e10cb215a27c6c5f51e06219c2a681a1017605ac17388a111562aac464888d1c2605347c3c32710713dde7bb863f16f62b0c1fb88549eef215c42983f915853dc64c083fd10ad3dbe2c085df0d093d562e985bc9ea71c547a7c2430e093cde3bc8be29e5b18947ac4f1790ca2dbc80882db15553c462e58ff89dbf03f41b14e35805a00ac3654e1b80da250c3be4e0d8d7a3cc24a7c9d50032006c00b894e9c0f1ec45204de389b62f1a589cd4f123900460088b129af300447a74d7580223d4a6b7c0111dbd35b60088f1096b700445ad4d6980223d52692c0111a4935560088f2c970300445c04b6380222d8a694c0111e6d337e0088cde9a03004470d4ceb8022381a66dc0111bc533660088d7499a700446b74c23802235e204cc01101312f360088d6c812f004404b40438022010a4e6c0111399026e008809a808b004402240478022011a4e2c01113892dfe0088cda8f4b00443d24b7b80223362585c01119d52b7e0088d2895bb00446694ad980222f32561c01116f52aee0088ade931b0044585407f802201fa4c2c01115b126060088aba92e3004456e4359832206141e3431b8022011c020891d12e21d6c31c898d128e2dfc4c283590636008c4c085b509ca31cc4108856863700444c68947008e26145bf835912e21d6c020831b13022b0c272498580222dfc4c6863912e2))) (q (ReplayFast.packedGroup 6 0x28045f889e107aa024403789e900e621fc4fe875f0ede27e44f88c5b0dc607e460589dd179e0cb410d8b1298b701cc23f8cb4989717a439c4c1780de318c4f44bf180e6327a5ccc6190c2e2b4a4f2c7ff0ea5024603789e90ba62fc2037c0910bb601ba0a0c3e9027f187442340af87ce2114159843a80e3186c234859e80df279450282770122163c05a80b1015e01c403783c10d0e191c09f8867022a0e5409d84071a162e6209fc58f016202bc0a08c4b027d27964f28090913b0c1444e4b8786ee36141bd49e58bb602d405883c113b3196c34349d58dba1b8c1368726933317d442184ed0eb61d424aec6bb08e524762048bae910f0f9c754485181ca0d4a052c777108a0ac4406409584360d9a049c411170d02464ea885113e20e3c2e782771402266405280930122257404a88870c8e196c3288a0513da184c2c285a10b3e218c2338f8c910f173c76b83c104ee280405a80b10126024404a86870bb2279423689d9140a305c3bc877b1ec6221c588891d203e27b248ec277140202c41e080b50d0e17644f2846d0ef21dec443876513f21dbc4cc80a512ba181c30181430a1a316c45485a30c3a210441b85870b12227c44681cf03a624741d6904898b709dc50080a512ba038c03688a3124e23648148dd90412073c0ea891d107205842ca8c5a910f20cc34b8699110e168a60bc46d17a63c4442288430d961a5c34c861b056a221a4ecc5cf04ee280443f89fd0ede3ff45e9884510861a5c34c83e70c36221a428c9d50b9e0f0413b8a01133202d405880a5012602444ae809510a2176434386470cb6194450289ed0c2616142d080e30b3e3fbc4218f030bea218c43385191971214642889e4911f01b449c485193aa163c44788510122024c04a8c171d2627644f683c104ee28047b189dd00e6181c41e832f19753d8e2e78999014a25741f28b9f17be2ac4234861d1f4d276613b8a010b0a184c2e780730b4203944ee859f1fde210c22e846908be0ae4371888703f208844ec804b04b6077478fc1db10713a4e2e782771402266405280930122257404a86470cb619447498a049daf173c1e082771402266405a80b1014a024c048895d012a2fc434590230bb2191c3288a0513ca3a4e4f686130b0a1684071859f1fde210c78185f510c6219c2348cb9857206842a68f62911f0f344ea83c104ee280403980b50162024c048807100de025465c888f1fde211c4f6861d0c36194434385d913ca3a4c4ee8c7b08093a4e2e78999014a25747d38b9e911f0f344474dd18eb6223e13b888e99730e3c4ea4c178eb609dc5008073108a0f541f289e118f62772608c3d510892fae1868d7690a327541bf838b072227744ec8221182113961f3843286ab15142a9880a84ef01cc05a80b10126024404a8851182e220443e89fd04ee281432386870b92176c2e985d913aa27a44f28beb13e213944f686490c960d54426878b13f21ecc4328cb917310d561aa885a983f1ecc64d4355871e01cc4cc80a512ba0f341aa89dd07ea27842078ed5086a37442194beb982e22044fe887d140a02c442880b504ee191c34385c90bb627542ec89e50ba627a41c78999014a25742368c1f17d60f345cf89dd07ea27842078ed516de10d4219819d1ba3070c1858ec2983f11b44ea875b109a3c4436580d701ca07e460f89dc99573e5462a4c518a1a180a60bcc170eb62fc40398c5113e2176c2e985d913aa27a44f28f1101ca2d4c4ee4c51a046281460b80b50162214434586471ba130e63888aa298370c3421d4c1790a2214a5f5c85110b51d2634c820889cb02c442880b504ee191c3438beb10a209dc3238a0513fa1d244fc87b309ca1d6c42689f910ca326c2048b9913c232ac1e1827f0e7a27d6276860289cb27e43d980b110a202d434380730126024404a885b079a326c27289e08e93214472b8a0500e201bc3a489e107fe103c43287b9196227d23a4c8511cae0f343c580b1016a191c34380730126024404a84e587ea39141c28355182d09de502807304ee103c64f89e086ab173c0728b9f1d260d4a13bc867140902ce1fa8c1a80e713945008c5113e202cc4f4827713ea1ab44fc835500e627942368bf111023b5a039c35504ee27d40398c510166411405a80af09d61bdc271435584ee27d43568c5113e20d5434886c504ee27d435689f909ca280462883c113e21d6c3ae8b1b13f909de62889f1016627a461c827709ca28041e086910bb227945e9875b10a6139c3a44c3984ee13945008c3917e2196c3a4c8810e912f6e1b280c915b92e7e1c58bdb01ca2e7a13bc64718a227c437380b313d21a4404a827713ca2c4469085c70b7a0d5435a86b302322472690c457096130e61e080b501621a1a13bc3c10bb2410a133c2b3086502ce62883c100e634842299039187216c478f86b5123a03240598b1684570df41338376816731444f88095012602441e08c390b6234842298f1f0d6a247407b8e450d221ab44fa845d0d8e08144ec8071045601cc81c80b3015e124c2668b93045e09da78fc9f91a42117478f8d2108ba31444f884e514020f0434886c30eb62c6a78fcc5113e23b5e60689fc987301cc6288c391a430f0465ec5d30b591d263a489fc98a31a9435384e51402314465e89fd07821a9435586a9123a1a9c4fc84e514020254690887d140a) (q (ReplayFast.packedGroup 6 0x447e2f090c90b6144763078b60a2371fcc3fa906c9f63088c7d886e29af735ec2e350b98cae42e288cc7dd062a20aa88bc333066225827dfc7cb1f7d44561228378a227184c2fc5111904a20741684fd78c0e180c0ac850500fd39561f28fd7086a2ac45ef82b31e2e05d472a4d2387ee348a2e2c6390b89443e1c9832d1f61442e1c78a1683631a3c0d88684a20b2b64882910aa21b0f341e78b8f14a1442e42a88530c8235d2884c2150dc1441e42b8853220b1e6c6ba4ef784ce2b4c78b4b999daa2e6477b91038f7e3c1a77bc4171d563bdc4538fa897333b54755886716de192c4538aab17323ea2880c29b003143fe31c84e6a1fb1fd443950fb849608f4393482390461a225dcc70f177143e642d90f787f243d61fb807ea1e70fdc5bf4f7791023dda5e8c86516de2f42133c2b904cd3f9e15a8fe695af1ebc64d406f80de2b5a7cbc06f1f2d3ec60378fb09f9301bc7e44f7780de3dda7d9c06f1f65004603780109af301bc6bc4d7580de35d26b7c06f1add35b60378d6c96b701bc5ad4d6980de35a2692c06f1a4935560378d54970301bc5c04b6380de2d8a66fc06f19bd34060378d0099d701bc6754cd980de3362669c06f19a5308e0378c22979b01bc5e6401980de006200bc06f002d006e037801a9af701bc6bd4b7f80de2dfa3d2c06f0f4933760378cdc96f701bc5bd4b0b80de2c2a56fc06f15bd31ce0378c72933701bc4cd4ad980de2b62561c06f15852aee0378aba960f01bc583498d80de263202ac06f00a9015e037805695ff01bc57f407f80de01fa4c2c06f13092606037898092e301bc4b850f1840e2c3c15c834aa1df1c4c3f084a7894e1c22876c06f19b6005c00d8019008e1c22626c397189943ae03786310c5a01fa826c6952099433619a8b3d0cb6174c08c811b10f216f42b2906d219a0bdc1e5818302c943a61cb8da2a1cf0e0c78a50e590fe33c2871c06f1aea2154870c2cd06cd437e4448ad30646368286ec87320b20df286dc06f04423cfc37085391f614366037865b19e221c42118aff0b793ef60378fbca1af0b2c0c88404924b0b3c1668368916b22d446642359242248c49288a715a608d406e888ca1ab01bc4c087529c7701bc00d8e3aa0b701bc1bc870720b61c12869c56121a318345998603219f061483a50cd88420f0c17b88789a5706f469550cb8b6216d42ef848aa19301bc31b863b00fd19f60378017003619f2863c7570ea20bdc15050c580de006400b801b126d43063a890c10ea9430e45a88bca1831ad485fc2f505413dc60378f7110a514ee03784851c621b743708bc50a760b3403f50bd8aba115428750bb8042142415150b980de141403f862b216f054c3034b238e2e2c8a85ac2151ae542ce3fa8878a0eb06cc83a48218d1220843434f8f895e15ec7c750b1830e0732857c75f148142b60de909ea1571c343824cb38b9632ca854c40916e9429e0c38686a14b0bbc41550a3894a16f2850c7c31481427e0da8606a13b0f547f7509b9822291284cc427084a391284bc3e7061610ca84ac57108d612fa849cf4311ca2fd27dbc5f90bea068c7db50918fca21c2847c71f10614236189882ca1171a545e950899aae2902843c117012d3e460d980cf1f2142167908a42a1070af418c5081849a1c1283fc1df0511356e34a8d5aa0fb14bc288507b949e081451050798c1a180c0c28162a0ef29543b78a4ea0eb033c0b1507380de21d482d8870a0e31dbc5ef8a3ca0df2f7c521506d80de005c6b64e079486381c51f4ac78b0e07fc563506b84820dd2834c18d080d418e2129062a0cf19ac832c7ef10e1418e3f88872a0c3201c219505f85fa1fea82ec06f0032006c00b897ca0b706e457f505985f6336a82bc11b0b81336e0378cdaa0ab1dbc62f4d5d8e5635727abc7691ead274619c89d08ff301bc0c0807e8fef1fdc05087f899d302b46744e7d8b9a39f25cfc5cf173d00d60158034888b00ac2224dad807a36b2629c83b18a536de4c18db69feb1a547fa4fc587063f126d0c3811b4135ae2b38d6a9ea71f8c7a9492b815a24aa78cc03f1e3135c63588d709f9b1ad47e64f2f8fd2145a633c5d31d99067e19a8f2e8183067c06041e1855a078205ac55d01691b4e3698c6692af079c4ab4f1b8d5a3c6a829c06f0032005c00d894c97732ee4824c06f002e006c00c89c4970b01bc5c24cdb8032336a821c2250dc5408e1f2838310a1407e22e86e4a01b007410d8adca017035c2d34ffd867620f27d3c0d9069d3e3664386029ec70cd420f83749e530cb408a839506f1040600e81009daf0c8458f4ea981fa0e641b24e93856a0ac412c4dd983ce089a47fc3f510b50fbe47f83ee97072e0c2714dd1853e1d4a6c2c23d06e9041600e81049a2710d421d82d9061d32ee00e8cba9a17243424d4cbb83ca2b7265ccd130b3d01ce34c8072996b1d744054c63879a0d8a62dc7cf10ca0b8c4f443dd87ba3ca260bc6930d852fc600f8100962712f40954a0585660ae421d4a0185620c3a4fec39506c127e6209886693e3091439449e98d261bb24f0c7650d2a30641e0c6c5079a07e41b042778ee62fd205ac455096102c63c2885280e70744362406f84ee28045f889e107aa01bc5028dd100e62112037c06f13d22fc44f083c1016a02c42e9868713bb191c5a7409182ea10d2039cc1704ee) (ReplayFast.packedGroup 6 0xd8a6b0c9c915eb463c0da91f30c0614b42288d609393272420191e923562bd46a4860523f2198400d51c3951a2a6c34a91c2a3f3100c24684db0c1605844ca51e995ea18148f451f5802e008a8f4d1e90806102422e91f4a3d725644a38c0d004547a62018d4908ba2adc00d80171f8341744ac8fc1128d2bd64e484030812108430586030762216c22e91ca9393100c6a48af523d610a42018d49156e27248f48608a3d7100c6a4840908ba47ac8fad1cb0c0547ae2018ab723bb182c4e4c01b002e27242474af5813a100c30591dd23d6136c57a91f4a3ef060c83a51f58b8641d40c1885aa3d321b442951dd8806180c8f486550c8e117420491dca3e7032c8ec51e985de0bf48f4845d105a102443691caa3e3352c42251ef94c6172c53851ed9afe28c28f5c48d0922007c4e451e989b214cc24851b380f601f42024af5899a113c24646058c0a42b400c8af523d247ac8d951e98d561b648f451db87ca28f28d9caf5231e0ec442d8605190e180c32390ad00321084204845d23652bd630290ad00322bd436c8b8500320bd435591daa3c7352c8f18a8a95eb2bd48f5c6b523bd2bd604e8af5004200748c7816323b201ec6b0d1d509152bd6302802115ea358435586d923ca47a400c815f037a18246438505053e12243a9870f0e321ffa8f4c33b05f2479e14c81f6a3cb108421180189ac32bd4302845d0806358430151e395321d7454e4d61837a00642108d6110b60ec430551dd90ce475e5468a9b181a2a7a6b0c4091f9a472a57ac021003a2bd4367848f080601ec6b0860295eb18148eb84cd09b62bd436c91dd190e477c00c81bd23be00640dc85bea3c3292c7788a0aa3bf0bf417a8752a3bb180c0de8019170a0bd48edc33703ed2bd6010848f080601ec57a51d78042122403d852d15eb2bd46a4c1bd036a182257ac01d1a91181657a860523ae136c04f801d1eb616c48ecc18102c5475e733809f15ea008400e848b00f6058c7ad51d589b616c25d2c321174946de19b883c8c0b008430284fd0aba157c8db8488a3a729c434d8a6e8c0b2bd4330809f00420074302816300f612248e8c4db239f13342de51cd95422a645fe8a92a397191c8d9c86723912bd619d8af5236546e63638d5d1482081451651b39eb60ec442d91b30abe3f3422e91b9215247228d9d1b30c0613f401090a3091547266af8aa0a38f2a1c3e18a84a37300843338ab709fa15748dc51c590fe1a128d9d1bb2365470e8e18a46a383470455051c39466317454651c194662a346b38f7b148d46fe54f91bd95222ff454b4ca7994e2a1c34d8a84a3771aac64f51b9891646de26d85bca36b2a5c5178a891e0a290a8d9c4031a8146c654e8a99186a2a2a8d7c36106ce0e6408151ad8d2a1b1a8d5c6090762216a8d4c4d909b61a128d3c5df0b79469654e8a99181a2a2a2cbc5970f721ecc78d894ca347026404d883f10be200c3fe84b30f5e189443186470c0614142c188830d0946862908e3ea33f026c04c82a312b201f43d9851116b2180a8cec6250bbe160477490b10d0d409e8138946979b01fc2828bcca33706e40d983caa3332a4c3098a7aa32f1a948cac5c30b82158c6905193834e04a28c8c2330f8f1f1c37651438032450a563c46d182a2c4457085a7158e167a3cec3fb0f393fce1978ff2a31f3d6c643860aa31b1f6c3ee906ca31720b441382eb057a1c6c18c51898e36436a8c3c83b06c946163528711042a2c228c1c3330662456a8c0c5d7200545fe2de85c1095e044c836517d8e161c243528728a2f71dbc60851798d4a1c443824d91828e36426d2c38d1b493f9607e8fe4a24312a489051778cda19ac66d4bb98d4a2ee28b4c10d0735455e19c833706352ba62138ae89a5706dc19a83cb1a560b0415150998cda19ac84c824d22ae20ec19b915b0e15455e126837d22ae16ec6b850998672005c12689b09a7f196c8b48d3f10e21f7c84c5169803a41448b48425084e44d28b4d051067221e438089b09a7f34fc43c911b19c6456c2e34d3f884a109c4358d3f226a45a404d86af1af60dcc38551699ada44c284ccb8d10ea45a46c08409083e10942139099218a34fc00b893d1d6e008a8bac337012d45ce06b8f58a2e304741cd516f822a176c2df8cf110e2109c57f4f6d8fce3db2851c5d5214545b64798d12a2d709041be5169884a109c00d516784820dea8b2c71709462ad28b1c65f1f5d4566828866d22b135ee00d84ab1af545863af8ab0894f1fcc253515f82220dea8aec75f1f59456e2568046a237046c88d5159a0a219ac00b5157a0620df44d8911b2246375402151558b9e172c5065031884e40c28a9c3e5086945462578cdd083610748985145a28245128a7d0590e0d30e63528c38a29b2ca48a5c119224545263ae8c3ca28f2a3453487290ba619dc33a8a77105a1d6c5e95145837a159c17e9143802e006c4b051418ace06f417e80189c3b070c70e513f8fda1fac836513d91ae227a89dc66d02361c042e351398a1a431a699cd33078544de196839319c944d625684af002e011a69fc24b0d6200643f98d3e831306240e65133865a0e4c88a5131a1da412437b85c6a25f1d7c406512d849a33ac2e3512b8fde21e2894c32d072641aa893c07f090e16b2892c07b030e160c34351238d621abc0214b2787222c9a890c7170e11))))) (q (q (q (ReplayFast.packedGroup 6 0x4a2e331860323a248528f0d1e114694a2689e8208a50f168c0bc859ea4930c3451449c5a09235c44e240c98192010a743ce870cee214a7a2c1632202159c3044d7da49235f432b92530c0e136c26c8f449afb19446be525fa04e141492c87530522497a813c75105ee1d5a6bed2490c0635f42014e8b802e409a63cca8d1d1631e2813d05d20a600648139142a50b0a4404c9283847607da93fc01724fd4a0692c8098a4ff41748298019128e008c3b78c16a4fb08440fb527b813a1ffc0a95279813a1ffa93bd2450e4145d619c9174a4e7198c9395275a3c621148d2527390f2499c3015271843a0d82937c6510b7949b6441868b03560732935c64723ae49a691b8862a4cf1584643526587b60eb2931c5c30192265292cc6b522021d4a0a9c15302ba496403f5261836605741be81ed012d45a61be837522d2010a92fc07f054203d404c525d8b8620f408c86b50085496e30192570c1549666f580969d0f463c7439257836e47ca8fcd1f910c549562e98b7ca48f103c527519da006180c923919ca4a73a6424585370c0549462078a56a49f103c529524d840a2912925c01702c549263128bc2a48f027c643524589b6133491a5243840a46b291fcb17108e2fa46685237a46e1ee43d98a8ea46f2a443e18a968c0b0cbc91b43bb877648fc302524185ea0bbc168523f88a6327a919c2970ead0eee1dd8625246531e65468a9f18f22a8291ec71b0e3e122a91dc83d067a0cec4ca5239963a1dac3e58db6a46f0cec11452358cc616f26a1c32f1a8548ce1dd8605178648c63678c9ea45f477c14b87530eae142c3ff522d837241b2680cabb07ee3402915c7b1187948a609a868c877b007c28683bc8c0b194430252278c5601fa904d2072412210a912c6610031488e19883331329487e5258a771be628e28a2ca71228a29da903cbef14862f5452051d5970a1c2a6f1c36706c20e5408146059bc6114430283baa39f0c847785145963a29ba888c18f03220d9a860c393240d378e1dd862507762f1c6f191cea15b07dc04c509f872a481a7adcbd512b13cee0dc81b5012e0ce406a4b1796c2293a4e4c5bf20ea183248ec6910e16329a437c3370672026a302c01f077b18340c281b502c50eee204860513922c5c48e86cf23be0ef423f90ad10de0eec90e922090df0eec43787531ad70ee441e43bb8c0e0eec5a243bd9392247436791df162e18142048d6b1e7606f490e83bd08f248821decf3b037a2c5c4e4891d0d9e477c6b58605081248541de4f3b9ad6272448e86cf23be2c5c302840918a22b9c301909f0136258490a870f0e32414c59c80229ad724743678b17139235ac437875307722d126b5cb17139218146288ae72181350e7de8366923b3cec6a190ad162e24746b5921d139218142048f5b08ee48827add0ad08123a641dec3bd0ace006c8ee4f3b8cc624726b5c41b162d24766a190ad162e2724302845d18a22b9c7eb86070c0602644a3809b052e0ec474c885b09b641746b58961123a1d4c34886ad20a63c840118f3b1edd247648e89609ad718144e48b1715ce314404c809b215a181c1d8885b20ba011c26d8fd7052e0114301845d1e5e414c3498d6b0e9621c479dcf3b0d8e1dbc0fc9111004535ae6288099215a026c02280471e5e414c349845d0ea61f6463c80229a872c5c4e484090806180c1de886f175e45121dec755077a182a58bcb171eb611fc30290ad13921b3c8ef8d431ad610248ea91dd802e48828eacf5b215a272458b86cf0c0a11fc3318d43a3be10a46a190c18086011c5994f5b93922c5c36791df0c0a3d6c6b581bd002e006c32384090cc6487a7adc9c9162e1b3c8ef860518a2352426d84cd213e350c74bc0430b7d350e6a180169a9348549118488962f2c5c30289c91a9242b46be90c1003e005c7ad856723e6475474b50c18c8e18144e48d49215a430420491dd08ee487a8eece990c16058c03d80792072431a860c6051392352485686551af93a5e74b90c1091535f630186071d3247cc8ea4b178c0a27246a482fd1afa2aa474b809909b613342d880c9162d324e52c8c93148d35262018d491afa47743018d6b0ace4114860c07d2181477620191dca44701f48634d7d85fa35f4860522196ea258290fc86712c1487600b855f2081486e5738af50c05486658e8a5106420f6c71e8faca41729649058aa0939319444e452178ffa4122907d20f14ad387e70f8a46a42b14b42288488a3fb17048fe85bca42729443dc8a54a423295c550920f94623ae4522520d90ca2964905ca9b153e45745234963865a2f6c1bc40018002258a904ca530ebe29528e5ca9b0ebe2a7a623c321188d451e19083cf1de13f0653b8a59148e28741908fc4939327243678605107a181c30180d315e927264e48605231e058457a86030762216c856840908ba472c2108ab700363f0257acc8708a2026a4e4c9c9215a102457a885b231e214c8f981831d0e058c83a84db003e034c74c848b0c06335c323886d08520bf417c82ef107a2cfc3488867228d481e1968364a0f741ec51a50a18ba648026b0d0a1147d2bd66b089c9081211748e58af4a40b006c00b8994a40747cc8c752018b8247fe2de906d23fb04642558046a09719d48254f058eca3c128fdca9923f31f0c5494d618cc635828f4ca53149e303452a51ab8732) (q (ReplayFast.packedGroup 6 0xedc40a8825244a08ec17f4ab7a38a191c1248ab723d61b6422e91c3194e218c95a8d610d8e081451587c31459470609691c51b92398c8cf833b077647041e18299244947068d191c1247a01f436c812d238a37243058159080d470655b91eb0db247141248ca72382191c22e9216a38b04b48cf833b23d60eec92986030c0e136c26c840302be056434391c50399485e65392b523723c6c36351c5907a16c40f892a2a34709248f58ab7025a467c1dd845d24d6468a55bd19f23d604b41dd929102be471490b871f1d322adc00c87e7053208ec18a82fea42f47ac12492450e4947168f5824924ed468e19d845d238a468a8f5d2310259468e30186070a5a056403f519f849204b490d86471b9241044a689590cc632144b0518f825a3f5c1fb885a9ffb19447eb4249849204b4683c6ad193d165e19e802312c2165c43142499a0e04b47fe871324a63a6473186d90e2a41048c7848b00fa08b4124518f88ba467a7fecd07025a463c0b091a30d623ff28e2c29307860f341fb9274a34711748f542498cc20cec35891e704920062683c12d07761b3c386918f02c249cc41e833b1a0d467e4a88947127a490c4ac4f1ba49a28c2683c0990136025c90b4c31953a1ecc55042b19a222f543af817b101a1cec39e82b10d4230c25e1d16115212bd614f83ca8db304b41dd832f0db22bd429b85ab21d63ef46838d4295eb1b642e986d90b6204b447f83bb15ea2f0c78d8713233d3c6e1dd812d0db223fc5e185b115ea03dc22e91c51d321ca49298e630caa194c95b8955128e25f40118961234630344ac8f1b0ea14ade19786b1042608fc8f351c58b622bd407b80ff065e11742408fbd00fe0f0c14b829323d52f0e2d88af51786467e74c9034978716c45e180f701fe0cbc26c8481238a3ef403f83c3052e0a4c4ac921b129a25843238c8497872bd407b80ff065e1c842408fbd00fe0f0c14b82931d16195490d4af581ee03fc19784871f7a01fc1e182970526256490d86470caa25848cf886300461f0c386894c8db304b41dd8af50a6e2f0c5e38fbd16e6058436c52b5a38e218a959c0990136025c93f51e7a3ce0062958c7af10c6450a57ac12d07762bd481a51c58caa4712957c7d917994ab67e6809b25331d4481387fe8db31b6419784831f7a2dcc0ac8de295eb0cbc29684031f7a1b641e18b731a8605843fc829705262bd2745c0990136025c7455293849a0dd2946c0c91fe14a163dc86f2a3ef027c8f951578c16398c650514589263b2a7c5ce8714ad04b609692850c4a2f1a7a2c7b919353a1e4238e0b87aa0f9451a4d7d908e210c668875f1a7b2d8452a44cd9b3e012c0e242a19496103c8a2412d854204b442d84cd251a3a1c3018c870aba47da150c2a11afa04b442d84cd0d9e0eec69e9157107919a6705883c854335f4334812d10b6133436782a10e363d1442d901925313cb613f8f8a8543214c42d84cd11021c9a096c12d05423cb46be92930e324a32955c38d1461497e2d3925f108d4aa63e18ecb17fa218c01f92a785c64a962a781a91cb14a8e1ba812f06f94a862078a48a53f05d421d529b90c6219c92787c30ce94a4e150812d0cd23cb494952038ac612c2796d2031e594a4e949928da42a40d292fc3cd01ae0d9a925cab1146947768588688a317000494b517594aa37cc521510194a637cc52050af819e010a6a4d0af148533665298bfd14a119de9278bfd0ceb103c52842a1825a0a82175ca591542472c60842a1813e321c731412d9afa1b3c6a48669025a1b648ba901923161d4c92c82eb0542181c33a85b124be431420791dc8ceb19dc33a910085430a8466c829124950bae80c92590ea6450c4b0925f05d60a442d8904b19b249860ab8606a3171ebc3ee90c51936450a8bacd7d0d9e45d441e5101a3161d4a40bc6570c0e054c0d58815102e1a2a6a4cd7d025a1c6436792151a921d443ab87db1cc6440292dc6510c0d43ee07d85b0a03703ec88f50198a16406a69ecd3d242a35249468757066e338c93081bb0c1119e6285901886230e14523412d8cd2220c94d8d7d0d9e0eec18887111a7a19e42438cb1107a160c8ba83370672273409685e1073519e669e84891a924a342998ce30cae06b434543118cd2220c94d925b1afa1b6436783bb0e4e3d142438d4124f6160c94e812d0b52178487d86790622006482e8017218a39148a1840f1206246c01b926d870a3952188d0270c02064c03f829106220b4287dc8830c0e1a2c0bf926c825b16c434790b1026a03c4096837b21f6011294ec32d07260d8294dc66925254a6625891f6a52f345471f51f78ca2174c8fb4f45a42a12246a487510eae409c03d801d1e8a027c3ff44cd89b6133494ac65123ed4a4e4419292a3ef181c8fb85bea52719448d4527b9a82195c93d8606a50b136c266926e9a83142c6a050ad8ea6416485687fea4b735f42008cb108020cb48d986691afa1b64367929309121c9c860925b031a03dc285840505824a144f2529388020cb426d84cd24b94a46303860b0cce321a947c3a70342053a945cc1b14553e361d683a905be0a22334d28f0cd2181c1dd8d7d1f1a06cc682809f251612142588b329f1b19a404f8f8ca51f4a2c32a860723e63cb28aecb53066e008c4be893712b245744a842a180f2055c04c82a0a51b48546a490270031) (ReplayFast.packedGroup 6 0x28845298cd90f86486476588630926153c24a8647035216f46d685c9064a171c58f8109022a02fc80a8a0a891b2a3c2079218878f09b43668c9e877748dc43243b3a1d6181a1acc667212109b6096835904da1a9c37183bb078e12346b283b31576395c1fc807f0a0a410495643b38d4e0b2c91783b31cad1236353871b102a26843a943c79a02214a136c35904da327c35486ab12c218a43288ae684db09b42cb83590c5248dc30086ab0d52123432384aa863b107420d801884db0d6409686e30b2e48dc18e8215043e09b455d885310b60fe403f83c70c0a10241d888690c0d18164e6860196b22b9a1e3d21b0a0219ec36b431d86b204b437183bb0b2e48dc3fb87271342180410c81e51576216c1fc831d00fe15f429e84fd109e0f1a300c6e30776089416585fd8c52216a2cbcf7706b112364ac8c8512990f1e19d83cb05fe057c00c43bf867a1cba1ddc8ff04462aea1acc12d078e0efc353848d06b235944b090930cf20eec8ef81bd22851236353833b1f9a0a7c30285050a161d4c10c807f0ffe05648ef848c86b30efc35383c706b219e494c85fd0a1a0eec8ef81bd20a6487400c8cf300450eee33c92990a1a18042fe8505091a0eec2cb4359825a0f1c1df8f9f0d4e359484992ad208a1414285829f04321d4c7eb807f0ffe477c1ac5093867a05845d08ae70c1a48bc8ef85050a1601fc8f58016a08b04b46b2809b01321ffc3a9829723853596286845b0ea2159494c46059f9a0a7c0fb850b0ea60bec3ff43bf878e0efc55086050d521aac4b08a9515361a6c8e58a9f17aa359430784ed208118161ce8605148e04b4371822114662a6c54a8a9f0f621a6c8e5899314062f546888d650e763a0c376817b0a36424a302ca9b152a2a7c3d8869b2396264c5018bd51a223ed46b2873b02f6146c45188ed1e862b421dfc3c7077e327c302832f20890efe1e383bf0c0a20ec822d2370956213c5d044ab8d561aa482243bf878e48dc302884f09561c741e3812d107a1b8c10f826b04c60efc5ddd1c10c0d0efe19e833b0fee05640af83bf00fe0bfc90b85011776006a90dc6070c060564280807ea42f026c4ba4c6ba382180a4faca9918da2a724dcd05d12fa141c5dd473d8ebe2f5439e84df8c1e27d2255c3c709be12ac41d89b90c0a2e860b08ae71e8e47024dcc6ab0d5220ec26d804506f91816323926889570f1c25584dfa46e213a255c4ab078e137c112833b13420f0c1e581831741137e4d092370596213c63544ab825a1b8a248c4a108b50fce34584df0d110f1e096871b09220fcc64086a720563dd48a1815f083a123437189a1078e08921f9c4ab09221a9c38d812d13721b8c111821b0cca191c3538f752056006c00b9221081218140ac83f316e526e635389b919fe1d4a8f5c1b9031e03528e2c7af1bd53dd63ee8f74a3873f5c8e0c627244d12ae38c84aaa34702d42e34975803641b44ba502b8a1640aa8cfc6250b593a8e1f58ea28923194424844ab993e1aa435584ab211341448444491892204b48c7c625197943d6283801aa15b44446f1508989b6171a822c4db008e171a74bcd811d2d40665b983c905ea0a8a7d5d2a916393bae13388449d2f21946b08e97163a27cc4df89831caa2a4a74bc9f71386261c72a8a989033136c41e449189221c6481a80b515ce20642e34d79a02248e25d0c2cb080d1246313862b00fe0a9c30787190e3612444c789cb13fe29d45498a9914622a84533869b0f8647e42e58ecb23223a7458e8495092e3c6420988891c223b0c06e85a089231c64313862b00fe12447de832f044620f41b386a90d5603242e384ab816a2e8402344918e32189c315807f0c1e356c05a8847127a12ac2048490895712ac42383cd18d512ae306816105260a3c02384ab0491356e2e389c98232206626d8c9e878f0b2c1e344db8d521aac021449189222f7c523449190322192124c01b02be1832096c2490a6e35e409686510c56100c24884db1dd6272412485371af204b48228c9e825b48c409684510ca20924227860d030a41d42e34d3199e21a0491a4313862634c249ecbdf148117fe6a1832f057e24f21d9d233052e17fc2858d5b1e8e0ecc1e34e63808e3a5a6f6c2c10ead35e631282489ab70cec14983ca99f7159c3fe46538ca6195c00d4ba3a112355c6e68a2c95ef37b41ba4af5a48e356c928482390461a1a55bc5291089279642d847b21e924f67de83c2849309242289034904b090417f48199ac21f0c1f28a928db3398c80c90270035181695792b1179914b619d8cfa877714b4300848d2032191c1d983cb052e0a7403f818d0c0a0eec90e4605929a008c62b896087670cf41d9809913c9165e32392990c02165c1e242498ca20922296c60b076e1d5a246c33b15e90eee0dd80d484931234124812d0776117457386030c0e3f5c8c7852d0a16057c14b88250c0a48f436c83c30676026493f46d9852e057c5738af705961b6485686b51d151b660af8fab24fd181641286d9091a04b47eb82970c0e057c301850b04920eec22e8723127a0f0c5d1860510320b4249ecae715ee0b2c49e86b5184635cc00c493d92a2251c4a68ac912792096096848d1fae0a5c57383bb104a0f0c19d8988904b12340968af7168912368d1919f23d604b41dd91c51b92182c73191c1156e1c7c246885b1af2))) (q (ReplayFast.packedGroup 6 0x3d0c27b8afa927b08d46c08ca70e4a2af44dc8a87148228b449e91b907ca0814307845d06a6035c7d249b9957a08d439289b90f863b2c43184930c8e469a55fcbe909be2c0255ec2351b022af44dc87c3193608d46c08abd13723a5c55f831f066a2c7c91f8af50b26292a55fc2351b022af44dc8bfd045e3a5c2048e26957b329c5438a41145a29c449e91b907ca0814503c59d06a526e651f8c01150919de08481288cd3046425080468c6b455450785d114b518ce03e8fb0891b29242e58a4a878f443c8d9929c854b0e341c78a0684db29443e18a52846b19a41528597046a1a9c3c5826d0dc629640fc867717fe291a11ac669091a2a7c54a82a50b2e2a6c3d8869b046a1c741e382210c661d6c5ad8635137240d2319c5fd0dc635d431990350ca202d484446cd81ee16d21e3c669046a1c745348251152a2a6c34d848d153e273c4c98a47062231b45688495078e29645ff8d8706420f3c0e8834d111602fc4449008846b19a42468a9f152a2a6c3d88a33061a08d46938669091a2a7c54a87b114660c343668a590e4e12cc34d89cf14060a942fe83cd1aea145479e919118da36942a18573081a2af2366c669091a2a7c693826c846b19a42468a9f14660c341c6872709662a5454d869b0f62273c4c98a03054a291c79e880d18da2b4429185430eb61d8c13685fd14b20f346c383211d6e3abc224834d081a15cc11a8a768cef1b3457746698b2e0a9433b878b0d4e1b8c3348abf042a087c8638abb1cae141403f81831576496a55fc597054a19dc3c586a70dc619a455f4aef84462aec72b4abf8f161a9c2fe82cb0d9a46dc11246cd85961e2c353821b1aea141486346778cd212341dd929b0cee48dc36649cd9936292a366c6750c8e1b3233bc9cd0ced275664d8a34939b19a424683bb249e19d434d871d25424a6c91b85e703521bac376803f092e0b8c72c8ed913f519de24686690e4e12cc91b910122ea218c76c83bb193606a433b867505c626ac510869b0dd60c3479e854f101a148c55f49b989da1ce2334c2a504da2d6c31a8159091a1e2c91b8bf710c5123615287950c522c6a152c597091a0a945508a9f137219a4110832d07264a7433383cd1a222a6a334c3c7091a0a949058a4715421a9c52c85971f5a1d6c6b2866893730a941e3848d152a1c9c4dc886914662a8452c8a9f139e264c5018a4706420e241ed834d1d5e487c07380df108a2fbc3ba85951dde38ba4dcca3315422a7c54a8a9b239648aa40ac61d0c362fd239ec6510bb216fa333c2210d4e355437142a58cce0a94246873c821b0434021473d90d248dc64d46cd96a639ec8444667854a0f1c246873d0ccd13562e384d50b810a961e3848d054a1cf4353883d063e103c366473d8d4e165c52b8a5514a21ee44318647107a0cdc19c893718a231fc6b246cd90ca38846e583db1f5a1d6c40a42b18ff216d2152c3c7091a1fdc366871d056248dc432840910c6191c4dc82a50eb61cf24dcc83b09560464115473d90ca105c20a88630c8e179c39e89cb13fe2a741aa8e588e7b3eb44228a4314820e8439e42a5907a0ce419b871d0b2e1b8c4ea821f04c609ac4e682a506f60bfc08d89b912ea481c28389bd8c1e40d2158d2370bce25bc4d589df14ae292452a8a530ebe218c405920d0ae215bc0d482b105be3962366c72722ea484488086cd1be628fc2ec8651120f16f42498c6c8d9b44048ba9161146912361e3848d0d4e1b345a98aa10e361e0c2cb8a33148e29641ed83210d4e1b8c1c48aee8d9b1b3424688698d4e2d4a302c893124e181240acf2d074d1b361e3848d0f061a9c81587190e36165c3664679834e19e2397c3db0daf0c841d346cd8bce1b344e589ff1526295c5188a67148a103c1c48cc714361744025886510ce2dbc3e78e592022464a366c5e70d9a27cc5158a61147e29441ed83210712331c50a85d11de22fbc7d683d70a52462a366c6a70d9a194464d87af0ea2143405a90510b8e046c92c80428d9b1a9c3668a3514420e24524886310ca06a44ef89ab0bce331c50585d100961b5472c8b51092e131a36ac2331d111b363d789bc8cf306740944605898a131c28f8574891b12341e3860515422a6c1968a950d361c64534871b146629644e789931406200c35c86cd16a60dfc1ca86a90d5628744b083d50ba2012c05b8119108a211c8c885290eda19e43e286d5086a07040e188de8dab102420689b11556224c117890715a6249c3788141200a125423a46798d362d94375822f092e12541be8dad0812300a302c3c70c0a2a4c33c8a988da318948c04679a4a22c72302c48d078e199c38d8605151e19e4366c32d16a61aa435586d1251a461a33cc37f072a19d450a8c9b07aa304421a81c304ce2dbc6bc46058c0a261c4e189f7065a2d4c35486ab12b204647f8837f072a33449278a17108a211c2198435038614a477b466794a2294c302c7c31d96218c24986470c0342245a945978daa04b2246c3c70e361c642f3848d1406264c54a8a5915422a6c5198a4706420f6c1c4834d163e2fbc7d68dc10b2a34542948e3e891b179c24689ff15263eac54c448d8bce12344ed8a411f5628fa246c5e70b2e2fbc7d68529091a18044eb8fab145918061ed8321081e37041c48b1d10ca219c5b78b411a2a27dc4e18efa8b2f25bc4ef8a4914a2) (q (ReplayFast.packedGroup 6 0x372e5b0848c999f0ccc77d495196c224da108c647046a00c438f82110eb61e247d8839f04d62a2a1cfc75b1bc509ae5498a67199e29d2108c235042200c4323826b147a2a2c1248bdf0c1e2b9c3038d41128e057c822426b8c8e09aa108c0310422163c32382490bce18945a38d4115ce3f5c0af82a7201241144a680371206254448d897d0d262ac41c28bdf0ef238fc1cf80909597219420483ca84931acc286902b1eea0922108c64700621c7c10891c314de29842e58a9308da0a5c18b8acb1b962b9c4a686b5067608f493e4dcb852e2b2c307859f1066404a108c64700621c7c13591c30d26191c12888030bce0a5c18b8acb1b962b9c82086b504220cec6f581f7215b1ebc849c22f13d1411635a8f750031372e14b8acb0c1e41141538251131e272c4ff8a6714ea29142e58b1108da372c1c281ff0b3e0f3441b8dbd19723794778889517ea42460268523099141168098bdf1471404e5f98dcb85a20efc0fc821116222552135c12d04d609c62bf8dca84d7404c13582711f9140261f88317201141064a880371206246c4be8991070a39ea817c6810b79404e7de91c320130a5c10e82d0974335d442b4b5f81c60492332c161067a2e845af83cb0cca0a7400b4c238d6a0cec6114fb99caa33ce2088cf29f6343ac7eb44918d6614342484fab815202ac21c41538c0e314436685b502a64762503ca070d8d3e963c2885a9c77005c71d4f9f8a861baa796cd7510b53c7e5cd8d9710cd3bee06583669def365c756c61d1d5900c6328823500622af43924eef9f7a0cbc1e283c302b2374a75bcd9919e53a5e06181249d131e1c0968dca9cf7316c6cc8141187e0cac4518ad316de23cc555830f033a10e255ec5810bb22df408d918d1cf61e2440e8abc9cf716f42e084a50942046492c8e629bc7210c3078fd69bb314a43614dd3852e01fa6e5c7870a0a189c29e409187d202444234d998ef23ee460b4d79807e00f4378432b8d26316c43081a913d21bac01e832a9acb18a444080b09a03141429e44e5860e139209fc3ed027d0e7e430841103521bac195c54f1cb100c611a8725194e00c41cf8a870656340462c8d558bbe467a62cc45d18b204b2680ca2d151e2a1c6538d01169e294c433832f07ea10247fc8b6902b205846f18d27857e3762680ca71153227dc4e189871736219c43187cf1c8e2d34679c141205d0cae1cf8a8f046a2a1c0188ca70e4a2fdc54c8a2d0656191c2ea89b9a3a2467a195c647067e0cac1c88e9f142d0cae2598a71169a316c723898713ee179c0a089b900da2dbc48b832b001a08c424d86f0969b11bc3bc86c286572dbc0a08987138627dc4488ad317ea2aac6de9011034e20e421a83d5198e0cac50b80bd0b9e04924dcc9c313ee21844dc4abb9936293a1cfc031046a0e7c5158a85169a33cc5498abb10cd33ce4c189bf13e641346ae8be91832080c292817b17ea218c43384131f7d2d365428ca70bce2d345498bf78c5222048834abb881219d419683f51ff22da40b08159158623fc55d862f057e42b25a6c765130627cc8268d5d17d2306415a81fd0a4a05ec451806d11da247c49e8b010e7e1f2c1ea8286927b152c70b439f806208d4653872509661f0c49e839f10c6275c4d184498f8627a47658b1d0a9e10440d4808f11562384488823708923c7a58dd04d1aba2fa460c8ecb18b62c7415a852502f63c8a1cfcca709661f0c19f85e713d2218c765839f1636326c7bb89de96372c740d4854f046208cc01e87c31e3222ac47389111936112458d8838873f2c7476587c313d208c41198863067e191c2f3839f157e27fa1cfc1a90a9e00f478c88ab11ce24442248839073e2c6e58d806b050e374a224c54f0892126a1cfc39d073e30649284b1b91f2239c58d493d846a28a42f3893c95eb177c312919d0b5924f64dd89ef0f86329c4318ecb23224a9458e47678016126a018c235194e200c49e883f0ece27dc4e18987150e2a3c5208a2d1ef608141c4875b025a2d34538820507121b1c2338f7b0a4e0bb457a87cd0062104c5fb40318712229c49d877f00ce43c4192803097ef099c3bf893b1282229c451901107c610d257ac20507121b1c23382ed1d3a1bac376886310ca153c0d48f191b5a38448094767846a24f465387250ece28ac51f8a851ef608141c4875b0ed204b45a68a6f147e28ac1c48a85040a2bd25a6c62f0b6a216c06b8b4c95eb260c4df89f317ee1f2457a88670826366407383e306a52bd63e487cb0bce218457a9011086a0f3431486fa97ef2fdc4314cd9835630060bf81cc97ef191c31488810b0217643424af5937e27cc72c47678f8624f411a872510c6191c3b3862f19be181c40e812d0b5a16d42f18e5a8ecf2ff458e82e30f86218c765854f007a360465385e715ea2cd43b389db143e28e478c8e9d081e305447388f91c2220e458dc8f5001613dc39c87410ed23d0a3b3c2e30352153c01e8f570ece275c51288a7011e30545fa88e101ce009411b47679eae0b8c2a78ed1081e3dec102876695eb2c742048ecb09262ff411787c310c6191c92385bd066a0dd42ee839a95df18947b74abda3821a124dcc8630dd64a94432493d846a329c2f38e97127a27fc5498a8b1532494451891f923f629145fe8ecb1e360e742088f571ef6153c3b3cf190d8e1d9c47388f9087e) (ReplayFast.packedGroup 6 0x292c51c832107b636645f783dd10ce39246cb88e702f205bc1a881ff1f19304e3498b9b0b9611b4588802b1b322f4c7198d7910ce1dec4a68ef714692c5e4b989af13c6292452d8a371b320f7409f8f1e903b27cc4c18a61150a29bc5498a3f0b963cac09f886310ce0b9c3298bf5128a1f44332c5510a8e32ca329cf37106601c21cfc81d1516218c43387af0812308c33289470d6614344d287510eb20a74329839e903b1cac38f825110061a4c40e898f139627fc5338a7504d629142e5846d1622081c0ff8cb90a521dfc49d89411b7a404a40ec6930e3e094440185e71b32316c5cd8867103a2cd46bc8b1713ce28e479583e5070a2f365ef84131c7e2c6e047817522d92c5e59a86930b9611b45888bd31c660adc75b494d827e07fc5fa8dbd1072207e1a385a2903b296c51b89e3135e25cc7958eb684e3077c138881d24a2219a40ec27103be08d440f881d0cea219a40fd24710cd207640f827103be00c438f881d162e01fc0b48b9b10c6219c3e7894d169e292a4a6c6930b9611b4588802b1b322f4c7198d790ef6365c4a64b17854e2e6c43188670f9e2d3c4a6ca4b12de26ac4ef8eb6903f09c40ef80310e3e2d3c524481d8afe3a22138c0310422077c11a881d04e2218c43387af0812308c777807b179a1acc332894c903b218c43387af0812308c777807b179a1acc332894684e3077c3498c5910ce10241388eee8657169c2cf80e7182508463c4900883bf08d4018871f04a2179c0ef8ca7042227bc4dd8a85238e297c5438bfd1d962c74171854f1e3212540d488ab11f22cb460481d9046d084610881df046a0caa1d9c3f1043a0cbc1b0432b994e31648c7421183be08d42f3821113de26ec5429041150d084611a81df194e00c438f85e707660844195898f139627fc5498a9914ce29d452b826b17fa3b2c58e8b1108da30542e5876920890cae6538251100642dc40e833f216e329c128881f209a30645f482b50655207e85b8ca714c62c445e982b7217108460ef8235194e00c438f8251100608444c789cb13fe2a4c54c8a6714ea09ac5fe8ecb163a2c442368c150b961da48484211a16e084440ec81d1636298c5208bd31e562c5a108d0b7067e179c108861d103e2c6e3b28e3517a6278c58d8a60903f2d3432391c115ce27dc4c38a6316222f4c15b889f11ae08240e7921b12b108465f4884714c60f3458881f904210ece6538803054e0ecc40f898f139627fc5498a9914ce29d452b8b110b9611b460a8bfd1d962c74822c2e303a2153c79190451c91207e1538ca704a2200c2f3881f054e179c85cc33f194e094491f832b216f29bc53889e712ee2c6a195c32b1c6a2f4c4f18a611636298a195c61d169a1d9442089f7130e2a3c5318a5317ea227c1958c5b1622239446b8efd04120c9c1d3509185c607447918f19208b384494343b38bce0ecc4e589ff15262a64820cbfd1d9639ee9538b1c87670a9c65382510bce0ecc40fc81d103e2c5c42286c51c6a1b0c0bd83430a4a20e42c989e71c7d2c5e3b28779108227dc4c38a6314e247bc236861d173e2b4c44b8923009a401240fca3f1482276c1958b1c903b2fa44238a6314e247bc5208b1108da0d242d343b380f2191c12885e7065e0fc410e82110c1e2b9c8d7429181361442108cbe913ee270c4c38a8f14c629c48f7846d0b4e035c1b4837f1cf5077e0ef8adf0f12207c40e864723821a2c0bf860683bf077c10882910c8e08d458b812d04e2470403f904524c2251a0efc291025a0844395864700621c7c12888030562077c4c789cb1526299c53a8a570d262c4413582b707660cfc77dc32103fe32e441c8dbd0a5224ec3bf43b384d629d45338a930d262c4415b89ff131e1cac40185e704e23bec03f852902d236e2158d0eb0766180c28282b083bf0844148803104a2077c58b812d0c8e09c48e0807f24c2191c2f39045100641044a641df852208440ef8030a08b42dc815c6b520563dd67ba8018a0274a1c4514b1780421acc89c41df867e04b4323871f04a209c48e0807f18a22c5c9308647025a09c403f81692382314439590351a82181c85c8143081e30441ea8c3f19361de41d583a90f5e0b840ef828924b223b448d890311453dd63ee9258962f05a43238a49149625bc4ef8a5108da1a4c6cc86c7182e0adc45188d90412073c930893685230844323823500620a445458a4f13de25fc153872b1006205c5368b17147a2fbc7d6813f0c36386a58bca4f162e31447ba8c9b238a251a58bc60f162d0a461088647046a0a4440bc07d0c4a2d1c628881723e6432a148c291042200c403c86470e3e181c3018fd7a0ea468a7bac21d0c0e032c8604291854e084439580310e3e0944401860f0522333c65cc98f13962a4c5338a75148a1a4c2e5846d1622167c0ff85890b0e22346de8cb9127e22542d3877f01ca42426e5c04d0991333e3078e8685a31acc28689a48523179c01882510e3e0844153833f1df6087418b8bf3199e0b4435982912056372c00d4efb931e272c4ff8a9314ce29d452b86930b9611b4588859f106e3dac0e881d313d221842a987cf075e068c72c4ccf843a0c5c32385e717e60b4414a829112a2333c306850b002e372e0ca8dcb1bc72d845284dcb9b962d845254dcb9bc61a4c6bc8c5b1b9611b47198e5906562dba6f1cb611491)))) (q (q (ReplayFast.packedGroup 6 0x64c6538449246e179c2fe8a8f0eba33d22fec23500621c842f285fd0e4609442598193194e112491b805304e2372c3ae8b83193615f487b8a528bfb00c411a872304a21c842598193194e112491b85e70bfa1d6c63e8a8f19eb303440588630a3e15142b987391242246470b4c7d8eb608d401887210e4609442598193194e372c2244b6d847a09ca2fec5fd04e1277616582c704e5064e4ee8193079a100c138823500621c842f385e518fa1d6c4c089711aca372c5b64c7d846a00c439085e513ba064c1e68c77080609c42f3812d185643dc6aa8c7d16db27cc4df8a3f14de19d4528838506420d340738c9b10ce2dbc5b64c7d972e124c94a49dd832631dc2018271046a00c43908a9114861a4c62c85e518fa21344c08971039629544ee868898fb0f3461590f714aa103c1908b4f0752191c700419398ee100c138803119ea31e40e5885b0eb631f46e58a3f0cea29441c283cf06420d3406b8df70325372e11a80310e42179439180531a01359607d8ee89a031ee4405856b17071a4c3dc8c59170533d62f389fb138e290c1c28c7902d231f452a840f079e0c8464d8b4f16de0ea45b6864702862d1c5394c7d80f23ff263cc98110b531de314827098e70e1451f4c4599362942615c57d1a0126e642d91ab01f22602201c271046a00c439084030e45112691b89fb138e2a4454b844910c5100e20185d90ca226e2201c5d90ca2258431490350806331c5fb883d072616f462284570d6e07ac56e4bf78bb219444b086290c0e40d424885051aea3cb43c989810ff2055c1b382131cc51bbe2248c8489b326947d84271846a09c45468a950d262a840188a9f12be31e43b789931406179c26c8a47040e211442183ed068614947cc8e3e89b308d401887210ca209c45468aa1153e1dbc39188831822136452c8c7d0ddd2bd61a386c6958f315c5494abd94da173c509474b80da188649886208da30a7c0fb43f38d6a07da138c031110608d4390872307e61d2c32384d9157a09c462b8a8884e3163c12885e704e2315c54e42719e4227ec4c589c714860e1443187cd0f9e366472a8c3f04e113662ef86250da23ba42d680ff09b206c23a5c625235235521f9c651006208d41f9874b157b2a445428a93156628fa3a5c3f30062220c11a87210e962a2c51e8bdf0bb2183c55e474b87e608d401887210e96220c2ec8abd8d0a134626885bc8e97183c3a54817870a28223a5c6930bce35e43a58a9d13fe1ee45cb8ce710ca4a9c431474b9e4241ba1f9c031110608d43908723102e2a445428a9318e2183c1f986ef95ce0cbc2ec874b0c0e1bbc0ac8fbd235d205e0188883046a1c8440b8ac715162af45274ac7902e00c444182350e421cf47908a55157b2d8430783f28e7b2a747a28a5687e717641f9868509a21cf47c8860692c333d4911494d94162d8450d48178062220c11a87210e4617643a586ef1f7a4a723a5c21d0426470490d8ae71d151bbe313857d0d091b365398f2114e91546639885280631944018440197be183c2d743bfa2ae3f5c30342b182a62fd2124c2311d3a2e4c2a8849a82a736f43778acc806300c411a8a8d152a1a4c0a98249056218a452c83cd077e291c188832113520d3451980d718b243c42da8a470e3e29a453b85cb1aca296419089cf1326280c54d88390b2a2b1a1dfcbf702a50ac67bb81528493054c4408c2a82a700c411a8a8d152a2a8412483cd18322a6c15891b3077e100442388450c1e1d6c6288603025a445c0a985b50d9a1ebc3a7874b06ba258484981f685632a841e68c1915360ac440b82cf2385205e55083cd18322a6c6288ae712c240ac0af8606856331dc550424980622a8411a824914b230443ad8d67077e04b440b82b0877f08d40188a8d15422964608877b0ef2359c1ea8a950d26273c4c98a030bce29dc0a08bf5113e230c46b8abd0e4a29a412885cb08da2c441df894d04110efe004832703a60e9c1d6840d029d092611a80310492372c11a8031077e2a846b3884502f60f9c5588a47152a37ac2c7823500622a3454a86931326280c2f38af51c7e3cdc5344deb877e2a841ce8a8d0d26264c50185e714ee186c5fa88e512323a2454d8a8d0d2628cc8c88dea9d1329dc5508d67151a1c7c5e98a689bd72a8430d8a9b1ace2a3434991c908ce164c58f86c503aa0a1c39d873f0f8a13da6e5cae718a2258414f833b0a5a0f240da815915be40aa124caa10c1e0efc5b0824914b10efe6f58aa0849318ac8e08adf1b960a5c12487db0fba0efc8a1896102be392619d83c89bd7359c4214dcb852e09246f583bf12c136fe17a83c49b0b07e41a94cb99b7e20e2609c01d020509ae4728f42806319441358030979b225c6e5439f879e0e14219426b8c52220466f41df82ea344a018c26b03be00c438f8235179a08d41cf4bd78ef61b1415a8844979b4ad46098ca7179a29845478bd714dd2f36653886310ce2e6c3e187cf13ee270c4c38a6314e22f345e94c13a3f6218a5e6c77b1d6d2c5e19b8d8484d709ac11a80310e3e0e7a40ecb4f14690e7e31290351d32463a138c3e5179909ae39581df046a00c438f8251100609c440e839f04d62a2c5368a4f147a0f6c1908ef1198e284a135c72b103a1a4c58b898f1396299c53a826b14ae291458882b71df52c5e3958b171736304c4d989e712ee) (q (ReplayFast.packedGroup 6 0x1b8a613cbff148123ae5ad885b0dc60b2c1ff486f8442430240cc42510f11c860c1807e8ddf39145ff90c4822f045c018862910fa337a310c433086a0b540cb88ea89ab14946ec44ab947a1a4c51f4359843a4a72156c3cf1485045e1ac8117055a1c9c25984ab153a263c4e589ff1526295c5188a990f621a6c1c6830d1e7a203463691910a461d8c2a185731242248c4538ad3081a05ca255c359055a1c9c390811709aa18843908359055a045c2cb84ab137a4824608860f0eb6180c303856120be4164377883d0dc60cdc650807904491bbe41d86a90d5645a2310c03106b2045c15686210e4d13562ec8d0109aa258461388188c43340426a8cef184e06e42128d6c8957294452a8a2114a60ac63d8875f18790ab601887210b2e0d6408b886f137a18843d7871d055a2a744c789cb13fe2a4c52b8a67153229d434d849120be39bc6368493092a171c8688d3109da181c5f0874120ea1d8c142816905610efe2b2856108b6026a156c359022e21bc4de84ab107a0c7c39085970c421c745a98339198e457421e8d370c1e180c30383bf09da050c0b48d0b07aa30441d68529055a1bbc6888735050a27ec4c589c7056229ca377c6ef1481342e5288a5514a631ae3af8be0937b027c04e87fa8957045c390871d006221bc2558491137921be390811706b200c44378a9d15262a643d8869b14ae21c443c84090dd6124c2e392350d02181c0a180cf188e12ac4bacb5314891886312862090df1c8438e803110e221e44378c6b12ea06d43908597022e0d64685860692eb1c8438e803110de10944ba4d0b8c1e34da635c721022e12ac4decd21184e171a437c031137a027c050883d10de0dbc6bd49bd80621c8438e86ab095602848ac91fd016a1a043014117806231ac3f887210d4e0d646a08727137a045a635c0310e421a9c4de8c6b1a1621e2635c0310e421a9c1ac8d410b2e21e42048c7d0eb62d4c6088a55144228d41f28da4937b1fbc28589bd18d535963408b7c9a831c8438e86a70b2e35948e08c511a8212c48e08c510b8e20f406883370085309e0678c270c1a14bc30344918aca434a08bc5970d4e124426a883d20da06cc08b80430c1a07a43a186e29acb087c6ed4d63894a48d269bc8430eb61b8c110920897c31a6c6b14b8397c21b8a4dec50b13491c864de8a9315161a4c01883591a6e2e0c3904d0b95d2342a5c1ca930bb248d424986eb0f5e21e45c18d0b884a41724dec3591aca478c6538deb1a1635f427689bc9bd72a44542917b14a135960188d3706b21c846f587f123a2124426a811b1ac937ae0188d371bd621e26b2d0c51aca30426f5c3590e4200c45c184d5084a41b26e5c843108e0f5483b4d65802e00647b089469a6f0d6468087209a17211466887390f62304452a4d01894a34da67ac6070b6a06d48f94c7d8d4e477c3a989570dc5136628584d886b300c463e83589957006400d894698b3107c7c043598cc60d6462c4c938ed2267263ec87f006131de6bf8a24888b35fc5164359888a13541ac8f810fce48b262cc663088a0d647c087e7170625d2615c42510e530066088a4e9707198c0dc81b5170618325fbc67900960c3a5c1c4d5234525c62108c2301312176608924a8db30f6c4d446218c0e47cc2da44d18d66143436c44458cc621c2138c7bd13d20b5c40642358ee22fd4012834f1b7a1b042d1419381be1112018c23503262a3454a8031153e1c84259827115361d743d88c0d1016147c5c18c6c84e3064c11a8a8d152a1a4c01889cf140609c439084d10eb626040b48621148e31646aa8a7706be0c94803462184e208d4018872103262a3454a86930e4631645fb44d1998e134226eca59079e324a0c9c271046a00c43908193150a2a243dc89bb13de179c26e8a8710c63b2c73d8ad089bb2a2454286290f72326c52784dd0f263ff226ec629025a30ac87c4449906e37921afc69306bd100e4b8885686bf2c3c22286c2832700c411a85e706be1d6c22489bf1522064c6539237151e1b0c405880d1fea30dc432851f16a23b4c70b88f91255064e2018449032600c411a872104e20d7c4c08169147e28544c189bf13e61d6c41f85e709ba29bc2ef8ee91cb619445a344dd871603942e784dd106620d465544dd8d8a1b0c1038620889308d401887230e4212cc138840306be18a43ad825109ba48dc63e8449246e2172224c6930891217642e8069182e202c5cb8b838a862cd62b9843f1a16248226ec031046a1c84138840303260d7c3ad898102d213742598b8310bb1ee459a8b0f182e3b644058b97040e147c42e4b838d2620fc2f389fb1316271c50c8c59161e305c6aa820714e6173c310c46f088a01b43108ae089bb290c710896b13b612cc5c18a390bbe355426e8d0097071a4c3628c17101a202c5cb846f055e21762a18ec686bf064c2018271046a00c439182510e4204b45c18ca7246e31dc1af8a9110ba2a3a224c4b308910d7e91b84b31aaa31f442d83cd06bd1bbe50b8a71239e294a1afc449246e2cd476c8d79172e339c600838b05ba3c543778b9f08ce39a41af83ba98fb290c42e8a408ddf1bbc5384c018dde285a268c62909a12e0e11a80310e4231dc0c984d1825a124461586510bb249ec3038c0109a21a1a42ecff5186e13b442e45fd82c2026a0c9c031046a1c8c12887210966) (ReplayFast.packedGroup 6 0x1fa92acfab113a2b4c1e88432a4a70f44569524d88aa41e2925ce45167e38ea7adc01700323d6a90bc3cd1b493ba61f391929d5f29c45368c1914e911162228a409aab292483d869516212bbe38b921689b329945e98a88877b215c26c8852825b0ef4096865510fe2bba699c12913a5129e12284a6968f34cc3064ab98546067a4e0c7df0e261c22412c425048e0cdc1be462f872e014c8c7431593b63b444eb4163862a2092096c655077a2d1c2ef812d01963ba2096c12d0caa2d1c1de8eaf0c5e189455c8c5102c6355422e89c119b600640238f2f256527060d98b3c82c702743f8816301321ad44e050e19f2e43824b8ca8b172a2a4a0b1c09d12e2058a4e0c07b00f227043d6850d2501442638e910882ff10948b5412d877a189432a85df168e3abc31786030f463554643812d013e15dc2ae868709d205fc0e681331dd135566aa83bc957f2afc5444d338aba11546994feb937a06d443c4fa184363e82147c28f1fd54916211815f1e8d490e352883ca47b3cb46ba90e0a34f1ac438250d395321a5454550939482290c776cd111489376e8368b3c8cef088c6ed46638d4e469a1dec663077a189430180b5212512ee24984bb0ced09f618b821d04f933d69188a44960f1aac10c86de8b2f1d9442e44d999c23bb21decb0709b2198c1de86251a0a1ab455c860719ea06d42cb920c877b2c1c3318d0509b20ef4929862519e913663f486ad0cc6488c26c8aeb21a50a4633180a1095e414414851e5951629147bd8a30960f198c92a8b472126033c0d984af095a2c1c0238d3723ca33ba91ccd81069948d654e8c3d146148ce60c8a529803478c91991f119a22c046005233953a2a647fa8a8a8c5f21f43175231988e295a18dc33b063534de69b85111a6601ec83a521784861c2287ac42521f90a4683c90f5242e0a42917c6a70a75489e74c87551d321b4c3ac4f4f8fda3d3a912d1e708aa47aa911c4212165488604e8097067a459a5e4cbc9003148762b185670e05459e8b383caa43729dc54f8a9b151a2fec534521985e60bdc38251f5a3ea29ca3c4c2970f121d4a8fcd04d23f137be6f78a8c8997132c3434d4780f6351a90bc5610aba30ba908c293079148368f58b8515fe1c12904c2fd0ff9481e3d98ff4808b01140238706a3fb006c00c8988a3f337c4531514fa29e27128fac7b314e147ae38390590e05479e2b0855d0e05476638285650e0d37666ec8a60a3a32b7c3aa51aba356286a8e4c69b0e75471635486ab01312f0e51f8bc3151d2b9e35486ab01350a3e5738299051e486c04c51b9949e294452c8a551e42295a8dbc6a7052e35a43ab51afa34e1b74298807ea357285450c8f21142546a68088434a34f1b8416686dca3472a7c3b78a8ca10b28fc5238a45210a28f28cfc07b00f21eb266fccdf14dd46764c389c313ee237a8c9c97f137627bc46f5191845a35ca8c7c315048209ea6dfca9315161a4c588483190760df218ccdbf07910bc6418882705e20c628c6ca310026299a8c5c7651481461e08d906ca0fb0c5413d4e6b867639aa2c8c591069934ce306907d0c0d19de33b85c6909b1d6c4268d32a0d70cd420d906a9ec33d845214bb1822a2ec28c2c40904fe3fe2366c6cd14dd1ea603d80790f5145be371812d0dbd2f6666d906d066a2f628b3cf470545457621188749fb70c14406497192e20cf40b08fda92e31fc414e89710d6614343ac515990ce218c20487af18451b363668a769cef1a9c73b51578eba48aa7c0c83917e63e0289cc39722cd44c67788a1ca24b3bc45094955802e006c00c89549a7717942c08d3aa22f2fd444f8acd11ae037c1a683510702082a889c40d188d43c63b98207161d3ea67558fa8996f172c65b5099884a426280ac5d1202934ae0de8d2a80df0cec03750eb8b0a444a745c8031d1526c619c89b0a1c721c4336904905ea1d648ef8531170a42f4385479d91021e745bd9106846b1dcc11a4ce99c6a33a279ac0ad1e693c5e0558f169ed700ac7b55019865e406284cc7f52131434e83691309a57027469550d1831e4492867c07d21c501be14f806e9e830cbc7a045ff80fa17fa866c33b23cd43160109184a1771a6c8c8467d803219f285cc66321a142de20f90cc92e31fc44b84e8b8dce3a2a85ac32124c9424e2e9926e877b0ef46284c2f8d6230ba848c65b22dd41be35590b49ca30e247284ceb849a33aa669c6b519a534063558d00927b146449e5045814242ea70bc5191c2d3f4e2d58fd29f2f0b3c7cb5041815202ac21d4e0f8f16383a815c7bd11161bb2809c7bb1555403621390c4a01302ec7c64f998d4e1e2c36e8f990dbd401e65388389ffb21346978d749faf14c43d34fb384424a727d8c21b1f653e6690a8957a04e255c3ab4013870e004a366c6cd14d93e4641882f11001040e065818102053e0618f883715e20d8a7b0ca3d0eba290278fcc3d143d3bee8ba8a9e9def2a743dc8aa09ddf2a243dc8a8c9d6f027c93c4d518d563542745d2370f622a6a744c01923e914ae2aa852b0b0539ee198900c935b03244d64e0188da29a2655c017195537de2e085bd016a34da6f5cd61148d376653187c314d135b68e38a8c99bf29c43e18a768c5f18bc66f4d6585961b8a6a0d0351aca34de30190cf0c19064e07381929a17239477e4d018f4208643714ca18446))) (q (q (ReplayFast.packedGroup 6 0x336c5ec8937157e2cfc1c2802f079e20e4377834d1fd21c1c06f89288273161458f4041a40a450c08b89ed0b0a48cc1288cad0036006400b804120da2f6449b8abf070a00bc1e78ef10b42253c06b83971ee604e2919d2052286045c4f6801b0032005c919905da0ba49144c8861317b22542922d2051bb6450a919d205228648462048fd0925322148294851925214a45fa861f056e2142902d06d0036006466d80170c8a2b6e204840f15b624da8fec5810e3e13a2383c6910032006c00b804719b63cbc38389590e221a544a351e7805e20e28e2c6390161470e2e28639059e139a86ac58109c532b62e48019240919ce3398cac931301e414b90d4802b161400a46458036006400b88670c8e26220c8c1910c8933f631b8cfca1d72b0c837c0ff18cd3e5e19690da8087044c0878bc9008537b62dd81bb23d5350607185a0936320dc1c5834c808b30e425682450e221a948ec91791362011419b8ce320de461a644c6850d1a062e0c581cc88a33e5c0c886b30dc614dc2288ded00fd257623f85b51f2e1b8a399c5851fde210c2cf82b902ee149c5fa889100da22e448589430e66257407483451912350441c495d801602f44ae47338b0a167c293846d08be1df464480e9017a02ec41c873321d532262cf852715c23224566515b801602ec8758f03132b152c27c45fd979e354463d899508fe17f471550c787a6494a85cd0bd0ea141e6877906ca0eb293c9198a569acf359c550506994f22a043b28a7ca0cb3fb42d1903594ce11b4545502f8cb61a1280bcf4720d20f1218dd0f706360f127d4ca55149e2e5c5284fa7867648427aed27100fd09de3b882769e6b3cc45884e89844601fa731c24516450c6e19e831a955b125424b8aac9c032c3c4068073055e094c9444df790aa214c1fb8b7a9a6f045419a839507ea23fc42a8f2906c60d8433880ef03ca34da6b1c8391e4a0d4c1928acd07c62fd26a0cf690d421df2644cf25064632243be4511a3ce144269bc5bf0942398a698c65b0b7900c608b803099e3084c11e827899df0e2c1928fa6995f41340ff8f570d2a2fa460c84d506860fb441c889f1b7638fa635c55b0ace1a32629c0bd02ee2b12613c63d1ae92f0e19783631f9203fc166807e96fb07cc41d8c530ea614c43ac4b338b7a170c335866d01a2010c83687f118a519563f787e9096117f63538d690dc6088c10d90c70a5e01fa168c8811edd04b653b8e011519045e08b8655025a419408b812d0caa32bc32a8cf10f523ea40dc81b516fa2ccc30685d9016904b608b812d0a160b4432a8d4085a3142c3f78655160a470c30682d10bf904b609681168923006c744412d8caa137c248812d02363ea255fd06d19b6492a26fc7f1103112466828425251904b632a8b7d166617643408c510961045e32a812d09be045c24888708c03183c6be4117825a045c32a8cf123fa3ea226fc12d0caa0572148c76b0eda227a0aec41f10e904b655f883f022e195443f812d02860a4426f8a5319a205747f58fa9092231ac6778681081240d4422855d23c62e943008a4089bf2f0c0964291957e045c613812d028621fc32a82911fd63ea42488cef081231ac34090350aba137c52a83d5188e47c43008a4289bf1d7c60884de98d719546b18df689bf137c5284291825a057632a829102ba3ea2613c12d022e2f0e32a815f17863ea24acc01b002e00644ac4c058eea3d72600cf3515f92afe08b8655157e33c443891fd1f52107c2484abf822e195443f887d15322a7455f8a930d361ec40968feb20ba2f0c3758493217213b46024bc38caa107c64885610aca34c481a4abf90fa045c32a8abf025a0a4482e815da3fa06cc0ae8b3319c6456a5ddc3cf1bce445a55fc11710fa195464883350fe641740af92451775045e32a81170f5333c417e887089bf1d7c32a8bd509be2f82147c7f510e104b632a8607168e40ba08bc12d10fa21fc04e80a10caa331c212881921661ebc17d89b1051e34dc83c924d09da321c6988b330c0e41d43d48c05022e29cc52a8a9714322afc1ea8601239e290a08bcc050caa045c60086010dca2f0c0fc8c6b184d301632a8b330212331c52b8a1b071e301460083cf0c022912147c4250caa206417d89b105ee1ebc8598cc7025a21f443f8335033e3d8c1be83cd06fe042460292a514e627ec54b898b14320a3c55f87650ed61db48e2814116a6227c521839b11ae405a952c87f10fa04b432a8425216620643d782f7033e0f3417d8f6306fe0cd41be8109180a26c466392a514e2029450b814113ee261c1bf884523e21dbc3ba91c5113e2d4c46b8a410736405e77880e5202d4a9e191820b06a530166638655025a29d454c8a9d14362a4c2e7869b0dd6124c2de85d914ce2fec5458601148a2e7c0728c04851f1954422828f10854a9632a8bd51a220a3e30783cd051d4a563f38c2aa27744ec81852918f3220aa148c09f095e0a4427e90b88e071a943868702984f309c52951fd837206d45a38b329f53005c8fe48159d5620547d4528d9a0a1fa4356842720914a065b28a989eb7006c7ad527f829e0eb293ec0ef10dd49ee11086e4a4f30afc15149139226236293bc30b0ec620328bcc24522f149d622e9286a4e71da4937cfe70d8949ae0fc926581ae3fca855c6a5215534de0508d37104a0262930c98d043e) (ReplayFast.packedGroup 6 0x1abc35880968ab701ec6708f2c87ff12b46a6415d831a0b2c1ae83fe819f0cd420f815d10e6159c4de87fb21ba0bdc0cf83cb07f2033c0b2418b98d6156c0c551aba3562872919c7771ecd48963f787f1002d2456521891514793de606b886e95b308fc591455195b218e42a88ecc9edb3de47b692950e0d48163579224a3fb103c52640d581aa025a7b6cf6d0cbe40b2711ce23147947ae43981bd10e12ee652c8321148d21ee43d8852922b28dc5fd8a3888f3152c14388ed122a023c325893c877f025c00b8bb908f20efa8f3ca2d0eca28a28bec69f1072076c3785067945e288460f8a2ca0c7299453192a11a891bee31c86faa0330ff480c4cc3a0ce418c661801699171a94645433386620ccc04b514fa29e0fec1fe8b5b22bd453e43e914a81f303e48a742f191022dec17888590afe35d28afcb7b09cd453e1ca8362a297215442b87a116f53fee07980968cbf197c7fd4e899d120d8219ec33d012d450e0dd8016a24f091438a8ce5222a452c82d5111872e457a884c8a70fbb23bc68940ed825204ac05c80ec8fb71f6c3ee80169ac7303c1a7802506a60c941f18f5e98bf0e04102869318be1b1c607834f0a4e119c41b8d62846b173c072838b0ee644242d18b9f106e08d2884c0e5071600943608cef06a605ec7af4f9f8f763e7c4054465911211945695107865e0f22882c7530ac21d5a85fce5b078941b67de835b0b6214dc2d94fe388363f8a82ec30d04b1414e04f80a108512ad655a91148683076c34986110c2a380444f8f5f165a1b1c94483430681380687887731c010d060ed9289068240ac11b504f868e1692824cc6d14f9406667088549ff719b400b40f581ea025a2e6c5850b9a3fb42cf807101c6036c7fd4e49853e39227b9c7cf082a21927add0bd0ea936be34e8dae9e5f121488444a3894611dc2704f0d8d5e12b4767c5bd0cb23b1e2e18ded0b79391686491269c7706b43434d738dbe1b74111848700fd33ee07f863b0b611ff66b98cfb0ffa15942de4ddb9432173c5394d8f96f61a147b888530a6a1e9a6accd590b92170c2de86470376196432d8d8f002e448c73087af1bb6173c4318a769bb7218c50e4d8f8b9235648274d65a43a47aa6acc4a90c69343671a897e99b71fac662c7ed002d32fe38291d90ff932ae0de8cbe89af29e453e8c3514fd026e358883c8133135c3844097812e026c04c801698d3210c5504be98c2629da5ecc7870afe209a22dc4ad08b508d60bd82349777091438a89c4970329dc3098a828fc71f8c3f0801695cb35bc2e34adb9556224c569894b0ef236643e88843157f148457e49c58d5a3c324e0c3951b4526468178b3d0cb618ec08d8ae492fb179402991fc92b33b3c0d8418b83161a124aac1ff001200941a581771b1d129e2128427094e005a4a7c117129e1d4c3a890bf00fa42f24a7c1170f1a1e3c85e90bf0eb1251e08b82f523be1d643c690bc9237218c1738866920737dc5ad863f07f2215a43dc53717011ea6403843a8e0f109c00b43d790ae18fc69241858b5a16c429c87f8808f0cbc1fa885510ae2c945ad87a1030a444410d9018806f196c3d4402f87f62152011ca5f0eba298a00ccd0d14d9005e00b80190036011c3838e3b07ae414c9029143005e008c01b8cab0d4a27148a787af0e1e12444be8c3d0eb6139c43e863916f618f442a84891ac912461eb9053003648148a180170032011c0178023022e27b466d8f2f20da3d6c3098abe806f1c1c71d80190036005c02383d720a6336c90291431e5e256401780230eba1a5424886c50406303448d8903061a30f457e87af0f6a147c824917d107612cc01b81731d8d00de66d906d158100be9029143022e27b400c801b002e011c1eb905319b63cbc24887071c7632b44e087df12aa1c0c48e8947006e25f443d802f1c8a441c882860f198a2642017c87b005e2c34102834b13220f3456c40378e0e38ec66d92052286006400d8017008e0f5c82989c112aa1f7c3818947209220ec797891d0e12045c4f689591236240c01b8adb17d241343b28f3718323914307817b0c2607e410181fd1ab20f345fa889f132211841b38acd1b76460406b8839129e030c80a4adb8e1a3c144a346458c361dac42143d78036006400b906d19b60f5c8a18adb0c89254602586048c8b0f5c3229142926f2e6c3e6854f0de519f641a8323064a22346d688ab0f9e1bb21ebd06d0036006400b811713da0f5c2c28abe89231c1c1c68e3a87af006c00c8017022e27b482e801b0032005c1eb89470d2612448f38e448923006c00c801707ae251c3838e3b0dde1d6c33e8b0f12b207e458f831f2456124443d910722222b0a377c87d09ce309c42a43d797b2006400d801712a225f465687071c76376c4c8811713da161435c891b120600dc49b838d10fa31a472286ef1ee600bc1eb81fb08ba20e42cf869d0c222eea634c7071c760e34836801b0032336c00b879d065a008c1be830d081210cc63483cd164a25627b9c0190036005c6ed899112a225f408b89ed0b0a3914377802f03f220e4348869b0dc61e2c4ac49518032006c00b8ddb1322045c4f6861317b2006c00b801912a131a66d287b118d230f255fcb3d132124a60ff8dbb10711c1e00c801b002e1c1c92289908e0f48148a1811713da161491982510036006400b803720da)) (q (ReplayFast.packedGroup 6 0x176408b8a4d0f3a453c4b08a551b1e293c8e1802f07f6433c3ae8a4b059a215c1b080d70b0a183c2d0880b0b9e15ac9148a0a83172924562879d229e293c43e865b10e23f448069091084e417c0c585d323d211b45254ac590fa196c43887af1fa2292408b8a4d14a625bc4ef89ab146a43d452a92771cde4034848842714a2417c505869b18da062c24a85d3149616145868be506460c9430a8ac4a1eb21f47b6500da1ea197c5c5900d10e9459626a8d828aa7154c16d88a6a2b73ca475e82411add44362c285f70bea456c0a6808d09f142f610f8b7aa16f19740898d38a0a318746a04b1b96363faa3eec1750fb93fae6cc8c5b11bd3f8e3b983e1040e3cca7cfc7c11dcb10444324ec38c8e16ec4b288628e671ccc7f64ec1864a037c1a74cb9906620dc65c4eb390fa330a232ce130d8a1b0c0ff84649c031abc35880c89b1335a46b9453b8baa14ea6bdc1bb227d155e2c185570cb216f26a8c4b50972167a629c06b1c01033e08b80ce989f03dc8b44c4d8d263e7a5d8c02918a52cce19f923895ff03dc92e4ae7836e3faa4d6c33313592b762e58ec0866f0cdc5d849d182b648824e0c331249903e619680f885a318e4168466d822e42da26dc3351fc50efe19689c086731fa46274191a2ca03da0b2c1171b1103de19b8164812f03dc04b415582aa025a0adc15b012d046608c809681e303c404b40ef81de025a0b0c161012d034e0698096819b033404b40d181a2025a065c0cb012d059619c8096816f02dc04b401f803e059200ec01d02c903ce19680f30cda19ac5c283be81e70cb40798191077f0ddc4e884db16a506462138b8481e72c4c73d832d013e028407984a5211241441df8add0442093a079c0f302322b9c5a940f39626028404f822f1cf60cb41bb8d7b0b8e44b420f8493016a155c57f8ff110de42c4196822106c20f3473d809710de03cc08b914f2366064420283c709121a2c16087550c6621fc34886f115222a4c6888a8e96270cb44e081151e52109c2128d7b22ee44b46a8824f24fa025a4a3c4a50bba16fa32ace0b1fdd062e43e818b1f5d15062e78eb28a3328fc5378a15221a473c5284215842a09cc13a871d00ad0a262b581cb837e1a1a020cd690f161e0c3ad8a9d1526195453a8ec30082173c2e58a1b14ce072c5189235061a1ebc77b894f081215020e5c1cb00a63132020c78b152619547618157150229d42c28783153a27fc4e5875b051218449418ec10b3e2bf4409880b14ce117451883050f5e3bdc3dd87b90e3a253c32d8519162601040ca88931272193a020c6a70082251c2de4b138aee129427045198b0a18442cf85190be9253e4ba8ef685131e2c3c18a9d1526195453a8ec302ae35a40b4875b1dca0a24406894f081225d632d8d02929f1e2c3c18a9d0eb620343d785418f161a9c32d8c9114ae0e7c4ba42898eb61e0c3c58d6902d2055c54e8ee513fe272c4c7830b114623b42a087bb113a1e2c0ab8a810b0a196c637878b0f062a746818409061a28c4185830502ae2a04395917d0512253c52b814916660eaa4a7c7af192115063c58783153a27fc4e5898f1ad205a435c875b02ae2a04185889f0a822274405856b00da249c48f85850e562c4c32381a30ae6253c0e586870c1e167c85e85f8929f1e2c3c18a9d061a28c4185830514360e3c4a74b138f161e0c54e89ff1396263c6b481690d721d6c0ab8a810616227c2a0880b0ad601b4493891f061a28c477285850f1a1cac2b9865b24b6183c34381bf0396286c1c78b12a4b716142cf85f5217b117c27c4541901624242c2856f06aa15042a186eb0d3e1a742fd8473111a02ec2d14ee5953a2a044ff89cb131e2a8477b924b1e1e496c4064ec38f1629d43c18a9d02ae2a044ff89cb131e35a40b4875b0b923b0c5508ef724963c3c405880d08264a0c44e4ec38bb21e2c3c18a9d14ea17240ab8a8113fe272c4c78d6902d21d6c5338ec11dca196c7614ee58f5e1fc43f7880b101a005c2b7819511393b0e3c5815715021e0c54e85c914ce3b042c289ff1396263c6b481690f1a1d6c43c85db14360e3c7619235101620342b7889d03822c4e7728a4501ca2c4c7594ee58442443a761c78b14360e3c3c18409153a3b940e08439086a0c347614ee58f161e0c54e87bb0f7a286c20489ff1396263c6b481691556227456984331fce2fac761cec314613b062c28ec09d871e2c20f8b3394ae0f3c5228221078d253e3c58a1b13fe272c4c78d6902d23b0c0ce81a7024a035c072886f148919562e981571ad21e343c587830d4e2f14242847f1dca20f45999271096219544a74ee59106061e31d8f59030e3b924a7c94f0cd644aa4a7c1570f1a1a9c85e894f03e61d62941c5850c22147c2cf46d7879e1b5a553c053154d49c619e8b44a427218c5a79212a4b7104c44e5253837e10ea926c21b03ed2f3e5e78d4f012d46668cc8a6ea4972a8477b88649ce739cc7368096a48b274458b8096a38308549414c518b82171c2ec84b082af39b43c791c102ae025c3288c5082af1e3c8e08d6902ae496a90ec61b07ca3ee44538a05119621440e2433d86760cf28ecc5d91759448e41988430b261b0a86ec83b06f207c47f84d4d81fa427a635c8570c8634923fdc08b011a1f42087c10f22451bde3fd86f7021e170a4ded20d23b248741b9912c8ff7) (ReplayFast.packedGroup 6 0x7240d781ad00fe14dc275826504de0dea09ec83f0062359c6a5887f16364a942c085c90b9e1a340e4929480a720fc0188d67022e40f4834403196364a945a381b5194e352c41f805300621c7c7ef906923ce27e481e8d6480a72c6c9528d4b0b022d1c0da8ca70eb620fc02991e7254204f47ef8d650826404443284390f5e2b3a09ec1b500a620fc9508b1b254a352c2c08b47194e1d6c1f48141108e4aa4307861902ea177c834843b060220ac3d788630dd6191c249860324ce1382029c053071e04f494a405384a22d1c04981b5194e12446a588031af23f7c3ee841300a64ab494a806700b60fa40e191088fbb2d1c0498ba70922352c4018fab0122099c56992ad11e240444184053872e09443ee918b16364a940298d4a8fbb06d46538b471fbe35e40498ba70922352c40183e517be41049368413255a229c03387dc827b2c6c9528d4b06fe0e148c5805380a633c42c085e51a7613ac22780ef021a04f26b6c65921452fde32e90569637429441f8d671636104c433864b20d22fdc663929497ef42940da883f1ace2c6c20988651ada1dec5a38b1d071e02445fb4b1b968e20fc8528d67012606d465391cf1af21244956805b07d2050442392a90c3241a472c86510ba636cc8078b1b252942966a5908f90fe439401b8f850e0d41d637882e50dd541ce20991a8a09741cc2de4b1b8ba221040da9041194e2d1c6bc8ba71a96200c8e788630f86471c433877b08262fdc58d81c302f22efa76fc3951dbd403e25981b5071e0e1494a918b1b66403c7f24bf7968e06d4653838f239e35e42e88ba70922352c40189f7150e2b4c7f58c5b11e2104c0e0886717ee10e2807cf0b154914de03d857f0a6e06c27c7c76d190a2c747918eca9acb06d46538b471af22e9c24892ad255642ec5434d1ba1923dba655c581211d2f9e30c8d1a968f06d4958488f90fe332c32f887090630c3c21c4701911e1932248c7790ed62a1a0dac7011a9620fc0da8491201e359a248c831095a03dc0da8b4702360df412291e70dfa338c24884930e024acc07b811b06fa08bc1bb837f1a961d6c41f8be7252a0efc8c583e5081e274483a4be78ba2012c12e8be7098d2d1e24881b5106212b407b84af09264acc6a58ceb002e0df41ba82d30212359408a837f0e2a4a548f385d1009640542638129034a148c5a88b46892306d441884ad01ee12bc24992b31a961244675801706fa0dd416981091aca04541bf8715252a479c2e8804b202a131c5b788670252148c33c8b4782e24ab2248c831095a03dc0da811b06fa09148f38ce3016e4acc43386470922056c7c74491906212b407b81b502360df412291e706ee0dfc5b78195247e02444208529256906d641884af0e02352c41f840919561244213841d1ace06d438a86fd23ce4a84825830324fa210421941b5906220fc2578cab0922109c6b381b5037a046c20484ad01ee4acc5a382450496479c05b8f8f81aa035c08d85c10b92065475e85d3252a4aa480a810b117e3fb45b78867126619325a3c831107e12bc6558491036a06f408d84ad0e021c143588b470b823cec83485c901ae174c95b4cab906210243808d4b0eb620fc04e82d3049a109420d82ef1ace32ac7c7904b9a961c5441f92a10e02024493e8b6f108214a48d492ac9f1f12bc6b290a510521a0c2e04cab907e10948548d6690631d6c6a58701106232ac6b7cc2f02320dcc357870a995732ac2e385c30cb2412c177801690631c046b785c71062196432e84909adf352c3808ac123ce4acc41f92a1185e477494a85d10096042408d811902521abc3858e61045e35bc248825d21423e3c21892a90a0e3fbc8344ac18e2a09143844831849a20c473047019a961f8c08d865d0b8e12b407b883f1a961f7c6b387e302361ebc432870115814ae60258d9ea56f3fb495452b3a5664a9295ac43306064ab2852c7e3214a005a959cd4b07ff1c4c2548c2d2566046c1ff52b3895217642e144d3848a43bc0c8871319ca44540dc80170fc60bbc8c78aef09a620aa958ca850eca2a3a1ffc7e307fe04626b2c4ad095e046c5e48118956b0e5c55a410f8b8616f4089810f1ac9010e25684af00852ad608a8ab5255f445425680f6a55b4ab4543877b23394ab63b6876523254aae3b2877b13ee3fac54752a994e21d9453652a594c61d9452f52a1a5560e348f3518ba31628f294aca170eca284a43bc65f10ed4a3694681b300394a3685781b3003d49f66be90ab247d49762e984af0b79496e18b908ea49b2fd413b82070d9548e629b848a9fbf2e6c3e68fde9637316c58d51c591024712914d05b06e92f3603585290a4211946e68bcca44311b42e588330d8e2f4c102820703fe36f444a8bf50a52148c2d384c901ca01328eec5db1549473e3e68b3093f3192c4fc51778d2620e44af834310893e4e35f8f92a2d3184c6e550cf8812011282fc64708b139ce3568e72a01b070421c4f6d99d60df265ccd53012d2b167cb886f1f620ef635480968317160c04f855923b906260ff8cb91e4900be43e8f6d14a6062c017887d031218e475a83bc831321f40c5865b2122282c529802f146a176408b8a4d1496161456285cf01ca168430784e710ae1a245ad81c703112b160c58a53005e28d408b8a4d1496161443e83bd0c1e2f948488a0a805f21f432d88710f5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13460158fad0ede0f6c42385291f6a34444b683211122228c6fd88c911b223b441c820b08ea031c268441583c200ac7d6876f07b6211c2948fb51a2225b4190813f102a228c46188e511b211d420a834d0712082c00484d183a64a3a20ac13f07b6211c7d683210b2a037c41c814f034227aa0f0c3db024220fc40188470c1e3eb4294875b1f6a34444b68321067e0e74605835106fe0e2c01481791b022244451889f119222e447688770b2a037c41c89eb081207844e7920b1506134407b8ce5203a2a520f0c415082e078493f49eb8e5e2e944f581e08a330f6c0908803108e3eb42948fb51a2225b41908fef0c3229dc4bb89b31122228c44f88b911da3ae40e38c0b06a20e1e1c58876838f0f6c42386191f5a14a44b683211df2454a090c96d07b60c8419f839d022e071c7d688470a520e145a08b15069a345415b88911146232445c88d911da04841c38d1108ea050c05d8c1b029e3fbc2f78ef5136620e408e8c0704a238bc34e8d3f0a31306e045840d12533bf4397438794fe3fbc53941218642071c1c28b4107b6211c68a896d1f5a14a458a82b700da250c44f858f1c7e04844e383ad12521df2090c3db108e0e1468a896d06422d047d68529162a0adc2c78e3f114623b446c889111720d34688887708ea17bc1c388390242306c603447587b60c841d490b505be3bf21c3cfad070a2c5415b83db108e34541908b410a5225b444888b9114623b41a6858f1a2221dc3b78e3f11b201b448585ef1072301c0eb915b1b2211d401c8386a2b70f6c1c28fad162a0adc4238d1506422d04294896d112222e445188ed069a163c688887711b2301c56988dd0d3a0c346cd843b0816047c6cf51539bf620e28a0ca730ede29b21d6c96d07b63eb44238619075a0a4273fcfef13651cd67d6858f0eda0f6c60c88470c1e14a44b6832116822c541a68d151d1e38fc06b829108ba36c42d888d70b9217841d680070072267c1c3820a875b14a44b683db064239fc77c8838838f45041ed88471f5a14a443f880312da0c841c28bff10722d041a68d15168e38340eb8691113e386c3958b1f0d421cd401b83a7075a102405d888d137e1f7c38681c69cff1a8c3b68e7ea2830f6c4238fad0a5225b4190913d070a2ffc5a0834d1a2a0adc2ca8e3f113e26cc77c513d90fe1a1632d85d30d09442634d86931f861e0c536861314f143ce2f08a129cff36c439a8e7e9df317bc6dd81d3216939fe6c883ac92530f6c190838517fe38344944dfb856e44f460349eb8116053a4b6c3db064227ac06b896c93d727ac4f383db108e183c2d885b508ba17242ea8e3293d72fbc19083db0c263bc44e98cc713d5301e35e8ef8936b12142ef85b2870f0e1c1ed8321069a035c73f8f15136a301c71789b3137600fc26289af090a177c2004443888637ea86ecfb70b4943661968f290cfe368a866cd4f012d42961e6929ca0af173c50e504380ea005a809c3891465402e6ba900b06cd152624d85490a9e17d2635c6991f0d0ba63da8cb485070c14445840b0f6e0a0c1744403880643cc6354aed90760c7c57644038806214a807c11506fa093400b90098bb62fda801c0f10b653e3e3b58f8e9f8729f43098a70909b102442649e58b6216b407d898113c93e1619786b520da025c1b34f07865e2f3c14f89851c913bde3a987570ac2143a752c3c3083a371620d8016894f129c89b4d658d4a3cfa6a5c09706c5340635786b1012d332620981c122a532ae53f87b314f930ae7458a948d9f1b3c2d947b195262a743d88a9897973bdc5494bb1866a04546d18ff121ba0a7c18e89472282157c3ac4ba78fae1d4a5bac5ef07592d8e23386c68477028411d90cc968f0fac7528f3096371c5c5e54acf882237124aec9f9114e3efc78345ab86ca088c5b185b306c611fc199436586ca16ac1b4487781d600248044873a432420c4154643867a490a2d5c83b12ba0cca1fdcb7f07f616aa1dec6ab077916ae3218b7f16b6088c2d5836710760ccc438c47f0dc516ae5bf82230c862d6c2d586e31a020ef2418c07d0f3e410a3f3cb750b8d1f7618f8b448fa7174c51c47338cbe457400b468f8d520462346cbf10202498a2e6ca9d1f862a6219bc33722b5124630c889e88e71ef4809442185fa48b2176c87310e2108432f426fa2c647ac6158016838f420443b41b58c26173209eca1101ca29aa029c6af023100de58d8b47036a329c5d384911a96200c41f80311ace045c8348053038e479c9508d79027a00dc13792a90c2616142e78fef16c2167c2d0883905722fd403688c3128a242c7db8441176211cc0ea8e9d0eca0bb42a687d28d0b412c59e426f907e00c46b38b1b254a352c2c0887f0bbe09bc307902e84df2c6c95285df107e00c46b38d4b10fe436491f403780a604f40da8ca7168e20fc6bc80311ace045c8348b1b254a2e9c6a58803252a00dc29b92a90bc609ba29bc6130e6504f62488081010602149564037907e00c46b38d4b0b9209bc954887f0cb600dc7c2813d002d09be41f81c7254200c46b38b1b254a352c3ad858110fe09bc8c583e517be183c342868f0cbe06fc3f38265087509be137860f200509be423923f079a0cbc76f4265860220b20e3cb1b254a176441f80311ace352c58d92a50e3e21fc2c08cc90cbe1d6c41387e5002e496c655868d038e) (q (ReplayFast.packedGroup 6 0x274c36c8229014e02a4259812b025202e4040808300ba021402d805f0246275c08491331b6e0cfc4cb895b02162cfc45e88c1045e235470989011726126c006843f04121b1a056c0a7015a11b4264481593de40fc437470587261c7456246d98246275c11485c90db2274c2e785d113ce278c5fb8d6d002e44a437ec4091f551b6609189d70d430e4c19b46439db21ebc09189d7014e02b43d987b913ee27cc12286ad0e162e442498717098e278a248c123066e275a20cc9f71d66280a18ac71d1f2d0a6e07e8ea9043a447a114c37f0246275c1c7838513a60cdc4ed41578e5e03da091c38d02ae0204041805d010a016c02f81231b6e02ac05380a9062a08a44ff825d045e0a6c3d787c313ee410421c86db079a0f5420489db13be0cb45b98c2306fa42bc3598c7a8713142400b429b82ae0c5411489ff10ca102405580a704ba08bc14d89e70832274c2e7838888333ca436d89da871302ac053825d045e02a437e812901ca04244ed832d06f90a6e053815710c6191c0548db513a60a6c094810916950a6e040808300ba021402d805f024636dc05580a702ae09744318647045e380c0fc85c90ba216f42e089e309261284252811b0dd63b2c07b8119195a1a444fb829b03ed0c560ab808101060174042805b00be048c6db89fb0f723b62114c2290f3a276a114c251067e380c18a81f9110208a41c489d30dfa035c0728c6713cd0e263ca815710be048c2ed8115071238cc8cb8df4845308a44e985c90f2a055c42f8123022a0e248cb86e31b663c2c8ee43898f2a160438c8bad1b4e383c7c842298ba2173c4f18eb513cd055e1c6815713f6280c05580a9087210248724157940602ac056822913fe0e244ed81570d42001c24889ef045e277c4fb86a7083e0cd4408881306fa1ebc3ad87530ea2324414e855f22850e2619f822913fe0204041805d010a016c02f81231b6e02ac05380a9015a0e347018afd04ba410421c876f04620f54106841911ee234a114ca03015a21f41c69041079a2cbc42a41578102020c02e808500b6017c09190551b6d048e40a89db0712048c41d80ab014e02b40ab89fb1da2380c0fc881310220974820875b0f5e08bc1e786e30e16277c227864282af20544ed838902ae1c3411486d90e0908a640a89db071208a4382c9ff0db70f948204229902a094409181e902ae1c3441d8da90db6220443d4157902a276c091805d010a017c041805b0102055c8ce825123263c144ff870503d208a240ac32d02451cd689188388e5f11dc2d6438982460e2419689da8247048c0fc838d1c05124605580ad0921048e09189db0712490c76846d98db227ec382c38900ba021402f808300b602047389193040a380a36cc3891da21a9436c46fd814e02a41c8812a89231d7c4094123871a124406b8123014e02a409589d30dfa27f2248c38d0e09048e1c680ab014e02a438280d70922278c12e8123045e3ca2091c9d31ab22ca408481228923172c2e884908e0b0d9c37ec3cd20811be601b88428db302ac0568e0303f22ddc36f46a18156029c1c4825c8ce71ab43c18ba682af19cc4fd81570d5a02ac053838d1db209743d7822f0e0919ce1c681570156029c12e822f1389055e0ab83890bde276a160c2c116f5055e0ab8251062a17be1968ae28a33046c89f44d18d5a12b438585bd1af6170a248c9e701fa274a0abc1570e1a27ec35680ab014e32c44ed838904ba08bc4b28ed888eb1ab4385913f06f1055e128870f00b2278c37c86fd09261ab423a85c90b9617444f389d3107a12b47cd849116fa07a40ab916e892303c408690030b6219cc7d14475814e02b4263444b954247ec4b843ad94b2001c52341fb824e066409541c7838e186430b88a2838f211c42183e90ef2228a0d0c07f21922de2063c7a50f32406a003c121018e001c1ed832120260d345ff8a3303f6370436c89cf005605bc4b68fad108e14a40bc88911c3624bc1d681a10c3e1a8488b40078242031c19f8251038e0c440034415982e2a521c3cc1703c311742d741c78242031c1ed833f108e0c4468a40c7818e0f6c423833f1b0207840e340c787b6211c12880c7070a3452063cfad07b6211c2948bff005625b41908dfb1072103c1ed884717fe1cbc5d281d30bde031a1a8cceb0e0906865ff802b1f5a0f6c4238529056e25b45fa8321075a20e46de8e3e818f2ffc7d682b707b6211c294896d0056228c476889f11ae22444648321041630647c680c7029e022c0d08928838f3454003c32112da2ffc01583db108e3eb42948dfb10720adc45188ed069a165471f81c70bde001c4d987351f1907865ff8fad056e0f6c4238529005605bc4b683210db2103c1c48d151c7a386a0e3cbff1f5a0adc1ed88470a5200ac4b681c7092105be4b683db06423eb44238d111f6a14a420a858f02de18640f08c0b06a200a444888a3117223b41c341e182de0f6c09088031a223ed44238fad0a5225b430c802b114623b423a814b0bde236444888b9082a163c3b783211072301c1288eb9139e404c5468e2f069a112c22180d710ee26d46528a6882df10542c783db108e3eb42948fb512da0784015816f07124a5a0b7c1e11f5a1dbc1ed88471f6a34440b744158a3204844018fad0ede3ed41ed8d11108e078420a8a771d7205be268816f216a11d40e98fe111d1) (ReplayFast.packedGroup 6 0x2cf492e911b0236206400b4039810e00e401d803f0112268c1c685d3007a267c02989af202a174406b8c610989014e04385d317ee04844df84a908b22ca46b68647002e093443187af0e1635c4029403d810e174c5fb89a3024226fc5db8643007a04542568ceb002e1a9407b8f2906fa269c4de841b0e1a37cc4d5403d810e00f401c8edb04b6269c0fc8d4c811304844df808701722edc4cf8089134e44cc89b8409175e35ba05cc121137e02e489989a70112267c1cb92ae811302244d78385007200ec01f85d1098a049c22e80d7010e174c63385af1faa272a05cc089135e217c09089bf010e00e401d803f022a267c1c785d1098e049c2b580d7095a12bc08d85bb0b72319c08c8c89002e1ac47a98882811304844df8717048a021c59484a9051e2c8a043c121137e00e401d89b30172021c4d1825d133e173c1c781270112035c4d3824510de0e4c1969133226e26ec08d81af135e12a4557912108ea19643f19208851f30b4029425d810e268c4d98121137e0f6c4d781af13761c4455a41af8b9600e401f8e18810f0e344d98121137e00f401c825b03f2021c4d38edb0112267c62089c71ce2272c7ec8cc7136d022601c803b0b9e3a02043c0b9139e021c4d58039007a096c0fc8121137e26cc01f8c41081e271c43288670f5e191c55789af0b96131423689bb0d4a1c0c3868122810f016c01c803d04b607e412e82af0172273c4d98121137e0224043803b12a606bc1df8d59133e049c09480e301ae3fcc4e5842f0862219c42288471fde14a438041af824226fc01e80390812106c20e8017188212bc4e387e31ade1f9a05cc121137e02e421389ae817302e44d1838d051e269c19689b3035e02e44d18117136e161409089bf007a00e42e5825b03f2167c2d0845d08da035c4dd86a50dc6453c1b3875b1092272a147c0b9024226fc19f8d3e817326cc09089bf007200fc32d8aaf135e172c05c87111c3226ea05cc9b3051e269c09089bf0db212b432d8aaf135e02e44cf838b0db502e632d85db0b8202e408687f50486469a36dc5cb007200ec74046d9824226fc32d8aaf135e172c01c803b0b7a176c4cf838b1d010a3e09089bf051e109e32d8aae87b71c5c25485dd021d0a3e4d981af022e26dc2c289af0b960f6c2cf41af822e26dc09089bf0c1e184c4e5865b10fa3f44429828f171a2e8400b8535035e1a2a1edc121137e11742368c9d13750486213899f07b6273c0909090884f0f6c4e786d921ca04841ed89cf0db2047408b89b7084e107c21289ab0cbe005c57989cb07aa15ec64485d31cfd1b661ed89cf138e048401f8c6d1986270a1edc6db07b6190e32c8ebc87b7190c1ed89a28c871b6c08a85db1d7a2fdc323801716d644e21edc3db071a190a1edc6db0b921b641ed87970c8e36ca3cbc121007a2ff443189c30f5e1ee44e385810e323d321edc5c90dce00f44d785cb1366331c6da8bb717ee19645ce801709623f942d68bc5134e183c31c801f1396211c5fe83db1386136c4d546d9807a00fc36c46db807a00fc4cf86db13460e443cb89a70c8617242e885cf135e26cc36c8cfb1d6a12147188e45139616cc3078223077a2e0a321c121007a00e401f825d0c861bd45c986f30602271c4e189bb0f5e1e0c414882d0e3220523cbc99f0722048401e8039007600fc3cb825b040a26ec12e86430dea35e437981270602271c4e186910f5e03943c189b3165620b440ac9af0ad6131a3cbc99f0b9e26cc2e889af0b920cfc01e803f172626ec75a84851c62272c2d98bc50c1e2fbc6bc868d17e226ac3488d288db7267c01e803f0f2e269c5c98815137617242e885cf135e26cc38e922f0db520561c5803d007200ec01f8b931376190c37a8127138e270c072871b0d4e1e0c4d98b2b135e325473b47978f2e0e3c01e8039007600fc5c981271ef226ea3cbc03d007e17442e789af13661c1436c47338f2e34ba37ec6a916a5048609089a7177a35e2090c6fd139e1b9c01e803f070a2e4c4dd8d790de61a4434d87af138620f419a80f7135604841e7804115522bb237ec03d007e190c4e388810db600fc01e8b9313761a9c4e58007193e26aa008c22100221b92370ce37043e2dfa36dc6f513851b665c989ba8c8700f401f928489231aac354900288330cb41229137072644cc82d8e0106c508a614f829702b60544281807e82ab027c752412ba0e2210a091c6e1089e2c2205cc65f22fd02b630d8d82804f016c0138e9500a102ae02d80270072237a054c0ff1a85029e2ea84851789021643f8083911e332c3f2873281030ef42da405f82aa01fa02ed11f01f6391202dc229015602a405689db0256410421c83cf0812277c19a805b0246275c05380a906ea0df41cb80b880b7017402d89fa80bb02b44ed822920820f3c4ef86db1eee27fa02dc08101060174042805b00be048c4eb82451b6e08bc05689db045204ac36d89ff0c862b4420c418585860612095c5c9015a08a409589d30b9e17444f389e31ada2fdc00b849113be0cd420d89db20821b6c1e689ff217e3b32248c0ad13b608a41e79040825708a409189d7022a402475e8659002e1bf489c40b9821234ca056c12313ae0e4c24886d90246275c11480a70152274c40a89d30db20cfc11480a7010202a402d885513c602b4095812901da02e4861810a90ab))) (q (ReplayFast.packedGroup 6 0x204c3b78c33152532b64458cac98670c34102838104a2183c4088afd0eb614a43b9905d1bfa30cc656c98325160d4c16e817104722cb41ed4ca59b0e294210fc719090a177c2c08ca109d6087c02a4ca18bbe432471846a39066474c2cf85a1088611a413d86a30d3e2a3a64ac2671fce2c3a644c21f1c6d320630c89f698c327e478786da98bf29040728a1698a70c2c919482d8ea6420c4164c2d922a29024f1c02d005216924acd0990cbd24e605d816b029913be76a89c683172564299818a850320e439c873b064e13d4277828113c5166e720859b136d246e0ad83c48e5b27e448d879687e708f41f9467f8cfe0712369c8df0d8d19fe2dc88ce89cb15cc036892689231b4c41e4401837a2e12198c1e5049d025619880948607239c3cb42c583064a32145c7e711a509ee06f80e713c509e6659880517a5095e24284911655095601b8ab0843710c447941e387ca0d4c79880d70d8e1174200418184f20b1413d408d8606022e1c68a83082613944bd8141011a022c30d847511720a3c4879011086a0f545268431079a10e418088650f5e219c0d3864711d228ec420858f04a2078c0c08a110cf2049402582570b3a24e452e86cb107216045578a7914f61c64884882a83030cbc2ed8115077e0e5479485bf22a20d8433f821b0301078e2ca8ebd024a2842045c38d082613944bd814111d2219c808843507aa2934499825d11ca191c21c88650116210c3968833106e223475e8a110cf2095c12a81e30e620a2a396c97b08ea22e40368943051e243c21888030b4224e435d872d107124e63238835017a2294074800d03b607545938a5d09361bc45578a7a9267191430d8a7d10861de453c864d8d4e327a181c38d02822a0c4bd8aa70c8e1934495893912660c0c049841111a2244453d84e5087201b40e2861b155e210c52e85231cf92a9e1c68141150625ec5a7886710c6246c52686db138a28ec553806b0c8a29f44d58c8114f12a9e541897b125227bc1f38a79108a1db46408a7c938b05045ef89c5156118be08a85e50e3e34ec3178aa70392309e252801683030cbc1b183611a4e441c0aa81030302007400f80ee98371efc3cb4c0b851e227a603cf71184e34925fac70117df2cb411b49d9836207344ec888297a3154c12e47e19c2a116459487130fc237b25e6d0eb0df52ef66a990cc975f03dc08c8ff0975b106c72f4ba783a60832370c43112821e02053c71d1c72029c5ad86e0974b19ac8514ba18d4e362204dc33101352e661968ede9707025c2d8484b909643ec4c0439991f21e5a1b2c0fd073208841b24b7d8c1e3d625bbc7af22f12dae04788f3061d2d2e2e090d11db92d0607b836d01a92cfe03c9291058a26322d5c0fd072a175c2d54ac58e361c1e1c98ac4884b109438349918ba626424eec23d13b92cbe07f83bd194201fa591c6db1dc105760ae86e2962b2ea43f19081002d207638c8e368a3703dc1bc42d7903a291a155cda51451001600287b906aa218a002cc3705ae2ce40d486d9123e1e5c3dc8be123922114421817b0556146c2f4828f000a13da16bc7b9101a0b5c5fe4aed8f723b4c4064adb8f5e45e491b4aab866a2aac00b473384420e4c3998fc8882b10545464ad39f7a0c62566c52515592ad615a8aad82f62152555c41d22cd280e54689e9152927fe8dd927113a127ee3de8fda87e70a7c1f949f78eda1dac12e49f3821a17024f7cc3f028209724f5c8150e01279e6878a6e93c71f9c12e41c78db6097202dc05b038d277e02d8dfa93b7016c70d40398072016c91049d78072016c5e649d380b6468229bc03900b614da4e7c05b1f1d272e02d924c938f00e402d8fca92bb00e402d895c88e700e402d8472938b016c01c921c88cb016c01c84648aa7016c01c85529387016c01c8fea88f300e402d8478937f016c62949bd80b6431a1a0c03900b60d0211ac03900b608d213bc05b04ed255602d89549377016c01c8e2c936f00e402d8c5e936700e402d8aac935f016c01c8d62935700e402d8ada836b00e402d81b48cfb016c01c867c934f016c01c926c934700e402d8f5e90a3016c428499f80b600e465749518072016c4a8499780b64a224b8c03924a90a4602d829092db00e46c6496580b636e244ec03900b622720a9c03902a5064e02d803903251d2e02d874a86bf016c01c835e92b700e402d8fb892a700e47b5492b80b600e472c49298072016c679460580b600e4302432b80b600e4195490180b600e45e848f78072016c6c848e980b600e472a48df80723da245ec03900b63efa455c05b00722e621f7c05b07dd229e02d803921bd228e01c8dba914300e478b40358072016c01a489f807224aa449c05b1e31224602d8f22911f00e4708488d807236f2444c0391c25221602d80391c5d21de02d80391b2d215602d8e3e801f00e400748498072222240cc03900b6367240ac03911191f9e01c8acc8f2f00e402d8aaa8e0300e402d88aa8db7016c01c88a68db300e402d88928b7300e402d88a0811f00e402d808e88eb016c448443180b6228a036c05b00d90f6e02d889e851f016c569425d80b62fd212dc05b1b5906be01c8884824343247ac40b99f363312044cc3714f9021e32c865d002d014e32c925c807f1a94387853a807b117465e403b87ea171201cc039139e04844df80870cb6) (q (ReplayFast.packedGroup 6 0x24aa68ac1a905c70b8c49548278b021c64413422994fa29e434a875d181a0d34362845d03263a3c535405f853a0a5c114801709fe411402f4ccb8f72341c53d4cc5a1522a0a5d3ca791e6e25ec53e80370df230648268bd315692d765ae8b8286bb0d742d848b9871a0e3c5138a11065a0a6a19bc8b9071e0cdc5084af38ede332c6f848d98d263f7c4e148b9870a28ea35ec0871d79164e0428a828adb0a7432f42ed89aa2ab2174c71d245d07ee1e183cb07f24a320cbc2c50785033e43e8eb305da033c43a87f50cbd053e1ce80071502053c20491fd1fa22a0a0a7c3cf070a10d4190834d02e207ec6cd84331fd22ffc4bd83a7188e074c0cb80bb05aa18840a788c71192235c23a85b9041615b417441fb879e0e741c281fb150647f427dcc9b169e2dbc21a843320220b6c495420f80ce07120fdc65b14fe001c0fd8a80841b204440682b70a460a3a0fdd02d15e61092045ca110b1e07e404581fb07ca2ac452e8b9f0eb61c6480f408b8d7224cc50881410b1e07e44bd8a3b09f60f3415a83d504ba10c452688d9065e083c1068ba706ce075c0818b8f168a2a0c046808b14fa22f4431854b0e8113ee35c880303f225ec42388450eb60adc6eb825d051e10c44ed8a7b121a248c46c869b041e083400681d503a23a7437888390f8a164c6fc849a891f25ec15b847511720a3c491825d12321b0435c883f20d21af43b2858f14fe265c44682510b3e168c41c860f017a33143f3811d1bf210f402a8a5d0bb216044b48a7b09f6124c24c90d5091e01ec0d8887f011913ee2268b950a9a13ea687c69f10290cde1bf838d066e289a499c61b16c224cc5264cf38c9a29f2665c76f2246163c4bd85cb00e221142368f1117a60ad42cf928706921a642a3899690d30f5408b885f000e34448bd8a3b14fa21a46634abf87aa25ec186838d108e151c2c78eab157e32bc42a4cc794f2045c5464cc58b464a1c07446d186761b42656cbdf14e932063f190aa86e70dcc82d4b818eae1d4c75b856120b12c863558f2e830f01ec2e98186837706ec71d4a078b5a16c424080f500fd0a0641c832905010ee687e865e83e720f443c875307721d4c3a88c7d03e602d423f80d10b8d22a63498b9320ea2fd212bc5e304ad225e212887485e31e54738870d04460bc22cac52713b5131626286170c2625dc14744c592f629ac30d828e896f151c5138a6b0c3a186c4bd883f0eb621043af87770ede16542628fc3051e0f6c53c91990d4e237446b84b70b32225c51d82210dc61174110839310de035c2d188330dda0cdc1178962912f0d2c7988323205608dc37644c58b2a29ac30e897b0c361ddc1ed88d7051e225c3b78a790ebe3f0c353875b0a8e289c3888d65147630e473184b720460d4c2498a5d009a1674262459594d618744bd861b0eee0f6c46b876f0a8e083c4ef820b064640842ca88388b33201c0cd8472896f29e451385cb0b32297438e8f3f14764a9c1a6419b8866066c21d434394d6408c53585cf01ca168430e897b0c363ed41ed88d70b460d0c00684670a8e082a1a1c0e50b9e168430e861b07163ed412e83e5069a3c540ea87e683f729ac07285cb03f616842d1845f068620d47e2434394d618741c5897b107207541a183250fce214442241fb92f629ac07288a914f20e2c41988370b0e16244d88d19069e0fac0fd8a7f140e11a425b89bb0e36289a25bc1f912f6117423486e507b601b43ad8783102a247c53e81d30e761cfc2a68e1683f729ac072838b106e0d3c0fc89b107d634642c48587106625ec4548a790b96301450389bb051e0f6c22e8593144e205442181d10eb61b943888a7b0de21bb425b81fb08e5281e53580e50b96168c41b8fc49153172c23685a31152187401c46d58daa184c30e897b13ed1b564bb8c8114d519ce35286730fae21ca2a3c38d061a2c8455f8caf0daa10cc84b8439079a21041f283d5051e30f457e88cd12461ebc2a38573195a40440e08b81140e331451c8a4b065a0e54648819f083e0dd4179865e998b184c52689758cb6324236ac38d061a32bc55f8b210c1e25d47418f3d187a0974147856b10822334491843b037e066c0e28cc710c61b545c08613198a15bc52e865b0bb21a1a662ccc50db5331e491889f0a8a33161718c1d0ae51b561c6830d195e25d461e88410876066c55f8b211d060a3c46681c5037e44bc7e1825d1e7a20fc4318b810ad61024307865b0d0e34142ec919914b615bc02586d50db532be1f4929e92eb10241c68abf061a2c84657841312ea2e0255fc775157d32be1738409195e1b6c443825c995f20fc3dd87bf0f6a46645c08fc30cb63412656c30d038a32b41728c1c995b20142a388450db60f9c12e4c33838a10ea60ec3911bc1281e507861314210e06656875b18662a1410283810c1e32bc5498c1d14de220442c83cd1e62281a60ec85b079a3cc41a986c701ae3072657c52907020814307898307ca1dec1a58f3106a60c8c19286c701ae05e44d1845d07b629bc2d7881508c217545304cad9866183c5428cad040a0e047988f7a995b2a141e683e515263dec7d28ca698672a14102838104a2260c548830d186614847f1905d04be32b40bd806d121632bc7bd8dcd106a1a5c25e8f9308e132be1288381040a14847f1905d195a2acc3ad8ea1152530ce548830d150a) (ReplayFast.packedGroup 6 0x3c8411483cd108e0ac442a841302f21e5c36d88fb11de1f346218a3b07e20a646949158853329ac0548a7b12f608a41e68847187e366442a81690c1e20fc03f84070ba62d72114c0a914f63c8453f83370356297462d8693239e366461f84fb149a1ae4018833514d625ec1148847108a183c15888550eb610242098169195e14b41e283c30f2e1b6c180829700be23ec477807f0f9a15fc128853d0e4a11ec415815b0fb508a6790833718b61a4c8e78d99187e29ac4bd83e907ca270c1ed84311476104c80888b711e63b7c21c8a11061e174402580ec81b313ec52680a90d72341c01840a989f6293435c8a6b150238a47bb8a7f015228ec1c28fe301b20f3414c8a7b1a0e29f465582290eba303443192070d2a1cec7cf832308f10a6654084fb149a03641fc80a914d63ddc53f8e2901122e5c24985d31b6a1a347ac40d989f629345358a811eee29fc714833510b61d6c06c8c0d182e0a6453e40d989f629345408a6b1c5202a451d80d91eee216c764833508ba1afc2218c790ba62f12221ca7f14fa32ac4268d4481b329ac42d875b1eee29fc1c281ab14ba3f8c35c897b1e66118c36286cb07c620d434a869908d60f6c1a78a7d102a31e406c8443142102a627d8a4d14d62a047bb8a7f1c520cd40d58a5d0d720fd447f8edf0eb6284426b8a27061a30f46bb8cab03f231e43c880a889af0fd41c9929d178607e43c884d689f706ac52e8a6b12f6053c51d88b9065a2d3c2b384fb079a0f541e88edf150238a450885d10f461e4c469825d08d61bec53f82770ae21b0c3658afd0e911bee37d91c50eb6355c53e47a3a022069c8b981248f27103c5b78c9b0db622f476a8a7d238a29fa27dc40f09f51cbe16d89c68acf053c51d832d14d622e420781ab07a610d40df81c3142217841ca829b00b23122221c07b0bc203ec2d789e509150b467bb8a4d029e315a158ceeb01222adc42a41ab98f629ec53582d114fe0ac453c86930356110c2b3863921fe2a0c7a28a4d10b63c4c87b4567956a2a02221ca7914f629fc044844315021dbc7908271150631344348a4d19221ebc9128c3d13d206540398bf48887177c53d8a7f14f206ac22190c902ae43fc3678a8310b61ad47a28a4d11fe43dc1fc829f1f9a12044c28b810ac216bc0fb831d0ffe040411682c52271110e03e807908862a047148c791e5a0fdc699444381123c845418869149a0cd4648841f052e1ebc3f782c5070f05144f441ab94f229fc22181ab0f260b3c1618a811e42159a0d5c44314f229fc2ef80892192055c1c38a810f5a3c8467e8a8310d22934648841f244a1d140d583ca870f43243ad85df0f2226041c386cf8e5e281a1c3c6cf070d1e8622e8c168d9f1fe40c680ff1c9234ca221ca7f0bbe1e8c31c815708862de43d34443859e0b0c8e18a830886198e8fe8b38888732641e142b198f629ec1688a7f14d60ac43ad84430f421e3c16782c3150229f40028567950621a40cf8a4c8887328453542b19942121453d85df05b2289c1c682b108861b8c41d86ab0d521b3c238c0c9154e3fc2221c5df03f2088c51d8eb51d0a2a0406b8b6685630b6451384850cc629f475a82b115010b6638e8c8885a331ec53d8a6b05a229e438c84851cee29f434d85810bbe138424980890dd63b2c3d78a8310fe20bc41382c91a350b460448a6b05a22a0419b880318f629ec2ef84b312f61a4c55a8567108a211c3bd87790c1e21547b7809102ea32bc43f82d915063f7c20991fd081e1c04047890911e6344c221820504a628ec4f4882910c24562221c1e30d8e11c4005800d114a110a2b3c08914d60b445408c7b14f61a4c55a84b312f60f341ea83e907ce0f945268a3b05da210c3ad877904ba01b448585670d8e11c4005800d115e110a2b3c3351dbe2844395808905a22a0419b86930b02177c4bd81f906c24a741b38a2700aa03fc2b384eb21aa31642498a83172a1bc483a8fdf04a626ac209900c8acf11dc2408f850acd2ad635c897b14fa1be48268c1909aa2ad2018ca79187e29e44bd8a7d00621be460c8acd1aad225e43e8b8b112d31ee535808908b12a9e0788097073520a63978b828f9b211c6cc8c3f0c3e0c3c65746d584b60b745fa467b853a1a9c58545b7917228ea044c6470cb62a0c0448a7f169e30dc4318a4d199629f214ccae314f507ee414867b105502260448a810cb62a0c32c8087198a191c4318867082647f40fd8a3b17be2ac430787cd0b6e0b1414e829914fa00dc08c88bd1c561b52162c3351d4a0b141e547cd8cb62a0c0448a8114762ac43ad8cc5010e191c43391fd066a196469d916b06fa0ddc1cd822f049a0bcc2ed8a7b1d4a170c5fe8d471eb629f20fdccc5010e196c54180891502191c431886723fa0cd420986592252289c0fd837d06ee09341798a7b1d4a1f341f8835b02422a9c53541fb810e196c54180891502191c431886723fa34ec2dd85b703f631ec3598afe83f729f43e18a7b1cc20ffc6588691174e2972044c08903f6315e3ce8a3a83f702240a78f771499022632d8a830c8e34fc53f865b1506021c6628647066a315c1be81fb053a022262bc24d18ae29ea662c65b198920be2c08719105d34fe5a78a4c9a7733fc32d8a829a6728ec0a78a4c9a5f0fd44dc45679ba63bda0dec2fd037a159c00b4d2983521a4c62d8d259fbe)))) (q (q (ReplayFast.packedGroup 6 0x1d6c3ae88ff14fa0a5c5bd40b383f208743628b7b016504c606c8a7b00360224540813114f245ec7908a4d15060e4c64890ad1ec504c606c8a7b011204c452e85d90e3a25840a2839321b5051600d80890d4e0ac42de41318442006c0188a81066e163c2e581310eb612dc3af8b6114fa2934353832f0dc6117492f413195020884852884481b302245578a5d01b22a0409880a914f104c600d8af30061036600d803101122abc52e85cb015229e42368bfb14fa1ab406c860f0c7e2dec31e8c07043a1a0480591830b790366018801b17f629f47b8887d1506036447f885b149a47f41e68b4f193613bc0d187af1c9a0eaa06cc03100362fec53e875b0f2237c40fc910e815308843528c9d0e221b7c29c910e811b1b145e98fe709c900ee63588390e020ca440a401b81b229fc00d8a83010a29341ea887f066e02245b0860f0076102421284350af604c201dca7f00362a0c43f808910e9006e53f803b14fa006c52e83ff14f61a6c0498b1d190a3f7c045c4131255006e00d8a2701b20b4419a803b14fa217c53f80310b96023429f8b6f16a21f2420488630a9e3b2c2638a7b0096403c508401b81b20cdc168833514fe00c40a0801b14f2163c044871b1d7a051450891550116408c51d839304424a747cb8bdb079a365420480a8828b006c53c80d914fe00c40448ebd1422173c168808b0e66408c51d403b94fe006c53c803b14f61e0c353872b01b20cdc018897b028205145aa8a3b17be2ac430d89db15620acc1f28b470126066c7ef89c4828b29fc00d8a79007629ec168833501260bb4204841307121ebc3ed88631256046c0a2893687130cd453f801b14f200ec3c186a70ea2308c33d824f06fa046408d838885db036400d8a790d4e25ec4d38b5314750b4606c803102820cdc2c78a4d23fa0f54054403b8f061a9c3eb870d17761c0c339857f2171009e01b8c10803729fc06c803105da25ec49983b31422006c53d83ff14ba11b401388330d2a168c53e80db177622247628a26804f29fc00d8a7b07fe297406c82ed006224cc0a082d10d722c445e98ba7091e2eec0fe8a26803703641768031126605041688a3b0d72022434984430926009c52e8ba716222f4c203875b091e27a40e781fd0f5e289c2e3811b02321acc3a885090036477c89440278d260ecc50880d905da00c44998a7f066e05044bd84b30076217c61f89ef1fbe024c01344438d260ecc50880d905da00c44998a7f066e0504168897b172641d42038a5d0076217c61f89ef1fbe009e49486db011a219c0138678880f2c445e981d1091d0ece0448ebc85db0b4451d8a7f006202242e485cf0b96284452e8f29022a0ffc11785bf206e29ea168c03101120b442e78ebd14210b4606c83e5066e00c44bd8bdf108a187430d877b04ba38340c48253911a20e419289a302cb2bd42d140d995020b4453f40a9886a2114219884704ce1314450403b8b022a0c43f85d90b2640bc88e8a4c806300ec51d8a6b0152053c52680310cda2a0a01dca6b015200c4541808901b229fc129803b149a21a454091c310fa174c6c7403b84a629e453580a901b229fc0188a83011225ec01d8a810ede31c442283e719220594176425394d602a406c8a7f00622a0c044914f150221a4526832f04a629ec2e985bd168a0ac6249904884a7036453f8a6b015200c4541914f150221a452681ab865e490a06cca6b015200c406c85931499036653580a900622a0c3ce8a8110fe02244bd83d516c20ac4204887481530e142db403187661b9c0548253061a06ac52e8803006229e47cf840723fa0cd406c8b45195503660d58a5d0152094c18683b30dce3e7c2038413006229e453580891e7a30f42b5856f0eb61c045968d9f009628442f085ab147603645408e2910b61a1c1e69252880f05cc4338b6f0872067436d870111962cb426643b3815229ec3dc886310ca02a453d87b904a606ac52e841308223cf42b7892a84a702a4535803114f2289c1298a3b0e0e21bc1c9871101fe29ec59c91fd07660bc62e98e4484a702a40188a79067e053c52680d915020a6453d8b390826094a14cc6a5193d094e7cf81ab100629ac04487b910c624ac2e98db518ce14fc5a540d98152053c526803114f20f946888cf2815329ac04480a91b6a2842054ca7f14d600c453c80a9144e2b1451d814f149a3ddc54083e5035629744bd85d117be211415885290822104c06c885110aa187c36d8a05056e24b45a883531212038608f8d1c81b30f9403381c301c23464689832311e2235410540a994fe00c453c81ab14ba29ac12880a9147616ac5088299150203641f48253108d0a667bb82f1238a47f453d8b1d14f9094e0e18179045317445df40d98356297453f80a914760cb40188a6b12f603644238843079a0f9c76f8a110ba2012c11483db00da242449390291a3908a629185271e0103660d58a5d065a29ac4bd80d9108a0f341f38aad1dbe274c2928f011421036642085290562215430f8413140a0c1c15b80d8815306ac52e803114f225ec0a78a4d1eee2a045ef8ab111d21d6c2948411082602a442a861f0402281418380d9926235dc46881c481530f944bd8caf02f240841a98e51106a0c940fc82531bae29ec4d986f08063036405483370356297461f86b9006213ec526897b14f61a4c6cc91cf18b6) (q (ReplayFast.packedGroup 6 0x27411d47a1872633c23c9c6ab23811e463568f9a8eb30e4c7cb43978d5a3d3a0dec39703791d363208f1284df21f413747498d562702304c6b115b110063f18560837b04540de42c5a1d2100416246038c06006a1bdc609003506060c88717222a06048c79078837b091488a837b107603dc2568dd5037a171a306c60d003506061228191163606047ce8ce48e0f36041c78a090dfe164a381c71f0e3a421237fc1151d7a4774043824122720b1417a82fd107603dc22a87588b270e3c5048ebd0c8e196c1888deb10c5158638a8b911076449a12bc257090a178c5e287a48ab30e1452242f78aca416440082fd06f90b1608a839706f10af641d86b1049a1582151c6a90d560462115cac7153907d63d085ac83e3025c5c192390b65065e52b91ed1515045e08b86ad21c505fe43f87d91f110286023841f066a045c0bf809d01420df441282f3049a0f0c1e58c210306007a050c17f0142107c08b82c505ee25d20bfc335022e107c0bf81970e9207d441e41ef994e1cec5168a871ef629020cbd1670e9a065a0bfc047083e0cd408b837d02fe091411e9167010a2b9c6108593003d07b65458387152505fe19a841f06fa20f40f8824f0dfe197c6484047883e0cd44e4837d008e07bc0cf82f302fe490c127417f93920cd420f837d008e07bc0cf82f31a3e0a8c03e8079057a05fc3838b8e82ff0cd420f837d0e0608ac93086a913fe005c3f28c910ab220aa023c335083e27241be804703da0bcc1db9166808f021419a841f079627241be804702fe1c1e1228ae70e0e34d400b4047810a272419a841f07960df408b8793008e1e440508f1d049d1e4e19a8ae722762baa3c8c335083e0df482c89748e07093c3ef87030e1a32442b18d2b21d91d368b382a300f24a323a4d19b008f0f0c02383ca8e8b0cf448d43878f5e0e1a02fc75300be1d42392c335083e19ec383c65f10f11bee32f8d048da31b644a546cf871e28720b1c29d0836058a33fc7df1f1119ce2e7859f0b42038c4d1466b8c8e01e466a924125361d6c54a8aa114662a6c561922b153d07ae2d9836708a607ac08c431d848a0644352922882b7327c19a831d01aa056c00b841b06ee0df48b582f31d4a174c836839a863b0cd40f8831d06f9198e441818a8047008c532461f822e006a2f0c17308722dbc4fc867e8b6f079c93c428786060a1a135c26b0de9140e3a88aa90a062f1403f459380f2060c55c456d8d6a1b422b3c3351a9e39ac08c43b1876203522b0c6af02320df22a3cb7f0d9d14b63ab87530ac23a92292c3851c9513ee3db8fda89df08147bd8ca9069605dc13b44d78d6a3742266c52712c9131e11b81d9001a3022262c25107362bda25bc3e315aa439c085448f866a327c57186b10d5e274408c912d06f904de08a83351b66171c25691511b460df467181371682056c675447b865a35d407c8f5c88870e541968d7501f23a221fdc697093d02061fd84870101101e5ed822a87670efc21281150cd6251a1c4c8331f290d0e0fc8c8e85db309c2de42b18d5221c20a7c325102904f637686f30d3a126a059c5b9126902260cf856d1921011e0c1801c806344ec00b401b8166006c01880471476053c52688030b1e022420f80cf15020f9475e8a11027a26c41a140b381660ac453d40b38166022455742b181661764541801b01121ee46418089003600c40598a8305da3af450885cf106a0ac459c42ed8bb21702059c2ed008e28ec00d803112f629740a280b285db006c018804714760e142c78bdf096e2ac20a2c5cb070a019c1f18de501ce0d4c41b8323064a168c2d0846d08be05d43f3843b11a60c3410540b3806229742e5801b008e28ec0a78a4d066a2a0c1c2858f12f60b4453c814505da0dd41be8109022a28441cd813d024a01140e08a7b066e0ac405943378f7220d419183251f3e26cc37542ed92f600c400d8047147629741688a79028a2a0c0a78a4d0812107420d8d4513da29f43538b391f3629ea168c3851fc604c2158c031008e28ec1c2858f02120454508813d1ea23bc20a2c01b008e28ec0a78a4d066a2a0c401822f168a29f46558b65248629ea059ca5d0036011c51d814f149a0cd45418031070a25ec6a28fe914fa02cc098c5cb08da00e42a085a3192e037c4eb874a81672d1453c4047806202cc513801b0b1e0cb40238a81157e151c5268bd514fa2eac018801b144e163c2a38bd514fa2afc526808912f629ec0988a83192248948188bf3083e067c3a2852d0e9a3f72098cc530f7230140a0886510c63e7c6058f3c808f02cc513801b05a22a0c09882b114f2011c1768a7b0f7230f43ad88ff0d02051464f42ed856232c453c42b18166289c16881311506006c40182b114f62eac53e8cab22910ac60598a2705a204c41fa8a83065a006c3dc8b97187a124c3ad875d056223fc6fb8a7d220e055431f8681003e2bfa168c0b3144e006c0448eb3229e225c53e8a7922ae29ea098ca4d071a006c1868a8323fa13bc06cd011087102ce018858f0112036409880b30442453c196839310de3af494e8bdb031a0fd41bb8fcf20a63142059c13101b229ec00d8a7901660b443ae8a7d00363acc3318a8285a3036453d8a790d2600c42c780891d7a31d41c9832d12c62f6c1178cbb048240dc57240b381b229ec349813107ea02cc94e42b18036) (ReplayFast.packedGroup 6 0x145413f8dde879705841e5427f84fe43dc1e147638ec61d8412e486b8562025a37eccb10dfa2eba40ec4ed0c051fd60b086a9107916de88383190b6d1fbe04e85b702a91f4e1fa8ff916d2040c1b183670726349a3e3c79711f21a5457d8c09088e3b2a360c8bd10c90e0e07283831bca3154012825d0d8222342d141b78cae198400b4167836e059a3cdc60324ae006a392cdc9190e47dc30346fb8d621abc07845e38bc62de2273c6b12475093e45183da83db423c3ad811703da1bbc127425781b61fe2127d1e30cb6137a0f6d08f04ae045c37d81ed0df6478c32f861f049e3244574907709ce1c943b7909d14e51c9684e8a6c849f197c37d91e319860cb43f7922510d640c408d83770726093c0108c508df71d6c37741ed8cbe095c8478117065a478c5458a9d152607b404f84e714ea1a4c736883d0d6604642e391d90926299c13c86ea89cf39b423d41ed8cbe109400b8879023607b215dc4250fe6256415d43b990fa0ee219cc01914e5095e08b832d04ae00c45c6842484af095c435886d084a0aee2578d6f0b8d095e08b832d0063256478e8879216600c208bc047022e1abc15d825715d2139c3ad833908aa1424730801689cf1c9412b8a45008e304442284e7146a0f3437d829d033d095e33f8725148a0aec023861f1a92210c3098a392126095c705472584de0aee15d8a1f0cfe290c02387af0fea1fa432f8a410e4a21f443a84090f363d8461e479ba42e452a392ca1f061a44bc52242bb822e011c25682bb008e045c3578aa28577011c33f87250fd21c4451e82bb14851c9602381170d5e1c94122870a8e4b045c25680468cff165c0234117808e045c521859790fe19fa1dcc3b910e9045e0238117147a03dc92144e7808e107c2128a350fe6458c84d4117822e0aee32d8a410d72200c0238aaf122a2cf488d865b0d72200c0238faf04ae1e6c5224117808e187c3f48117148a31c48bd8613146a28e412bc65b00a62bac9118016822f1fa443e9163022e0aea023c0471d66095a023c047147a095c0bf8a43148a1dbc30f8c710c2628e4422866d1c15095e0238a3d0c3e290412b8a3709ce291401b88430c1e184c51c8d5d0bbe3c22273c04721ea28fc51e84ab1486381c7b089e90d8a07441388851187a082446988db046d095e0238a3d0b2e095c87a84e68b2f011c04284e7948228fc51e8a431c0e3d844058c6d096a303212bca410b2e2912023ca3f12d6187c35c8047100605fc52084e7146a21fc87a8a450b26382c3928a39043e28dc42386170c3230443b68291051e24244788923212228242e887990aea34743e2804b04ae02aa3e2c69b11161f1a3ccc69b0f8a2cc212bc30f0335087e12b821f19421e6440e4725948a382c7f7861e89cf0214023c4e7146a011c2738a350e0f107c19a8725244a353c4ff44e789ce291430f83d50e0e3fbc51c47079486139c52283d51dda290432d84df0ba62cf473388b889cf1c1c5218a3f10fa240c8a58eb31482139c3ad8b5b02d20634633869b0c3e28d44b58a390b0a0a02273ceb31482187c43e8903146a452c1e6896b21fe139c51c860f0fa60e3c8488a088fa716141418b1f064e0ca45688c6d0fa608dc46e884909ea12642fa85f903462fd23e9c30d1e7a1eac0cd85431aa22c8a383c7af1c0e1a9c383887d0f16457c73a8b248f1f0f9c1474707948a1e3c3238e0714861ebc43c84090e4a28d4705870720c230423c7ce070d4e1ebc30f878f0cb621e47d78a450fa628e45d284248fa7184c2c289988f1f381c3d787d30f1e1a9c3a880b51a611e3e3e98e070c3e1d6c020878f1ad21e3432d88d1208e28e2468d0c90242155c85347d39c0e1ebc30f88d10eb6010442186130fa5234635387530ea2196c2e98879242a35ac63e48b98cbe046c8ff479b9c1647c2269cb8519010c76389832d11720de41ba90ef06de06e435286af1c02005c4d683630836134c18e879b236522e6358824b245115162a2928312551eae406852310210c761c98bbb063a134c492807f0f560ff420c42ed8bb2021c17642f99e520be41df48af8c4a180a428c06710a11ff63fe87f68a071acc28140038646000a2fec6a70bf9225e41a8f92910b42444c848718b0a4192305c07d2479017e26b805e86df0dac1b740058ebe0012067c41f019d179e03c91b6803b179c00e401f8bce007a289c5e70a25143e2f3850e82cf179c0b3401b8c16006a303c607003505860b0801a8a0f141c00d462d8c5a006a318c631003505660ac801a82bf057c00d45018a02006a32bc65700351946328801a8c5718ac00d46298c52006a313c62700351896312801a8a17142c00d46618cc2006a27ec4fd00351436286801a8a0b141400d48698c264432428c063137d1ff635887fc89772d2442844b9897212ea426cb491109092600682488007000c4aa420d805608320c5cfd30315119671a84648bbb00b44d741458bba34da030c061028921061c18cc8905f0e147f148258b9e41422a8c8810aa106862ef81a086e71c6c930436f86de0dca114c391045109ee014827a8e671c643994801872a43623ffc02b13751fe601689a28fbf00ac4cb47d9805a25b223dc08721410fce1ca847a86770cec1f940cf9eee033a253c717094d0c561c983148f9b1abc6ea40b98d5a02e23d6c02b13bd1e8e19a8ea48477))) (q (q (ReplayFast.packedGroup 6 0x6a43d9845288ef26b45ad44558a662352201cb7b1296088c9324023880620e40118b11068e3812229cf9f00c249dc0e344038d8a081c0ff83fd02ce298c5e98a7082cf30dc6a287b306aa06a40b343fd89b229ca1fbcc1302063d0209ac55b07ea216c04083f7026a1a1c29a85830aaa25521fbcfcf182624921bcca471b5639c21b5c75b16b61cec0b4831b9e86239412e430f81ee2d1217aca510cea311c5a7814311a1053e191814e85e73fa418742878292444a123c49909e211320d7c40b1de5003e0eb81af001e2124186894308e620343d58780806300c44ac82bb01ee21e4256911b0b8d02ce059864e84330f8c13b42178ee22f8a0fbc493115104ce64f86b10265055e2de85c1095a139c0864133993e123c357841b083a046489a85c681f7141400d80f193ae057c3ed408187ee174c2a8863918ce174c5fb85ad01f62a943218115089e005c07b80f1048e4a8c17a80811d6a01748cb821903ed020607d81150c72174c2d68aa5089e03dc5fb8643002e319c07882472546106c6d982c501ae02040ab813307f9055e5ce87290df6483207dcc6701ae18e42e985ad17ee020472d90b101f63ad47158487092203dc3438b450c8e021c32c8157042e061490984dd148d085e352824d12da0e6c1bc83750b7624ba0abc41b063503ee63385d317ee42c404086390b5a03ec10b8d6d02ae11dc00b82c90c8e035c1fe81331dba046403c828724250b2626585bc850f12a430486b1232230ba099cb290266170210bc08118ce174c5fb90b101f618e42d680d709221a1c3238087010211741fe85b510c61ebc913921305e62b8c3e680f6830b0e3c40b40fb98ce396c31c85d30b5a2fdc19a80fb193e124422990390d0e01ec04381011dba1a3420d84db1eda1ada099c647242503ee31c85df0b5a11dc2408ecd1d6a055c87b885b042e0dac07d80f108060a1c4f6818502aa0b3416485770cc2180c3438455026a04cc2748b6d0e45085e2d684770902085c72d82868a6705645ad44038df6327a0c2c85b030a1e8a1feca47062213721fbc87d0d090dae20185e3109643e21acc65105ff3a6c3014287a1ee0cf44f68f4b10b5085e72d8217031a0fdc0808546842f31e472480790a8d059e1438b028103059c6ba86412302059c10b8080852707543ef42179aea21f437785351109080e3b4820281031e74040415d953e103c52a408182ce35d4320808107fa0fd42e9815d0b5a2fdc22e8533039a475c34386470b6907ae2198435038227fa0b3c63914fe17140b381eb01fa085a0f5c16703d6085a146c01b1b92181a10bc6390bbe16c20f5c0ff02ce1d3403f85d5107e18e45e68e8d105211dc10b833306c21ff42af815517ee0d646b68017048e0a340fb81eb10b60b2417f836b0cd617020aac2931f4e055400e455f8c721d3403f85d50abe1e6c39285ac8abf0a4c7d381550f46336400e857711b5144e41b85f882cf18e40b3445b88b612b4289855f0b7929fe8378c788407080c36245b5969e47a2248c5330aad059e196885b092232f20aec32d177a319a0adc32d0baa353c65c8aff023212940ad80d502ce1702040cd7507ea1e7c243808102ba16d253ecb5d00fd29ee82585c083d717545948d0103d50bbe196821305dd29e61c78a0c94d70cb467291151a021c5c1b74a5d871a28ca526c5ef14290bbe11e8b1706f209cc0dc82ef085128ee6b38ab11541289e19f834d06a6310c5dc81f9067628ca508c6930f762cc24d0ca331342309479e4a07879a43dc21984350a2a27fe0e1889c93e7361437149ef8b0a15024f6c7a700fe2dfc2d8818d10b524be90491d48e4311d449742cf90a6215c16786030c0e2be439049e58042334c582807b0a1d1c7e38d927a89ef1cfc39d87c909ed09d613982750e3e015a4efc83b0d6a1acc6a549d782b2226c669816091371434359875085d31ac444d40a785d2029a1e4c83b0d6605841e449d38d4a32323f8c29d0fe21d4a4cbc5db010e265c4f949a3a04e005c32b86028bcf142c2f389a293a31f0460d49858d5a1fac4c249c98ea21e24282807e938b1b0c3658699056a1f7a4e0c10f008617024dfc50b0c0526ee3528ba8935f01fc4d6c1590c0d268e06589998a16198430149978bb63c324c8c5050c052616285875092f7417c61b453b867e3602053c03f014d05be54b816f14a50b660508a56819330ac54f40a78baa2c844da871d0a761aa406485c10c8e49a40538b21136a1c7429d86a901921214746860f05b22cf463442d9890a3a343ad82d9219125b68bc920900892556314860290db1764436494b8c1e30a43144947a526461c1bb493584420e4c4b1486d8e3a21b42e182a319f20462499c4251fa112c675e821f0ba63d645fb8e2b0b7a42c4258857b0d0d24c62a78eca925b196410f85d31eb216b47158b9d1cce498a492c1610c0d246e00b87e31cc124560ed8c6f0de9242e7c3815288b71abc22d46278d4a1c3458a40cb8c4e18ac03f401f803e032a484c15f0cae181a46dc6610d0d235631488fe88ab115473c48d18c8e181a238c0f708e122e65db92031b6914be1ca8fb1100100c615d80308a231834303852f0a210f2e19e8017179248641e5488b9336195c58a4875848a32fa3fac335193e46ec3fa8319155606dc844860d094a02d2436c6ab19990a1e16f828684ff) (ReplayFast.packedGroup 6 0xb6c548839f0bde290a131c0810046114c204841308220fcc131864d14ca29cc544849909bb218c5a8854f1965126636c8927093213664958862893329cc544846d0b0a2b742ba8cb309264774248c33514e628643e985411485098e20483351a462dec539883f0f5e308c248878b0d4e19ec72b88ff0ea20f3487b8a43242a27cc696883109fe393c0728263002e444450c44918f5e29943958a8908da199404781ab12821a4c60b8b110eb60adc3bf8add0ca2226c49244538102008c32683f314e6114c43243f3866a0e341c78385145e286452183f507e618f44dc445394ca2a24332872b107e0fe41b587af05a61f3c16d82e5010e2a442198137079a286460e8a2f048a1e443e680170f46107414f874488931a9c3c585e70c520ff44d1850521ed0fe64fc83b58ca218a409a86070a0a056487b8c7886d711b404781ab1282305c64a877f15ba271a0d5c6d10fa1008e040802303562a6c5318a9714a647bc538924f10ce21947cf83bb16de0dac56d8a2d071a0c346d2843902e60f44808919d0b7211a42a288cf1e0207121b5c987150e11b41da8a2d071a0c3406c836a876b2a1c23688650f5e261c12281bd22160dac80884391012201c6598bd3092624721b5cb6f1f3e271c3cb858515ba4a1c4b841ab804602040d5836b076a264c52c8a7714d2172c1fc92771cde112454a869b0f321bac5b28493092a08bc2298409081a102c3cb828f00c2291c19683bf06fa0dd450e810906fe038c0e1812488a729dc4c9845314ba28cc1868e9d02e6054c12e44539326477450e8935071e07ac1e78a468893020401181ab06d60ed41fc8a6914ee39bc93b85cb14b2264c37382fd14ba28cc1868f3d0ade1124206840b0e021e5c59689bd051e367c21d817102ea3dfa1fcc3b514d2008c0d5836b010229dc52c8c2b1d161ed43db82fd14ba28cc1868449081210342dc8701119e2cb46cf804b143a0efc1fc44499b3632c452343fd8c52216a1fcce1f00c20f3c61943b5804606ac1da836a85fb1a943889179008a0bf443a43b5a0c602041da43b78c2a35021dac7b3139a172c93b8e6f1a8a218c64d8f9f081206a44b783b520ce3cf42b7889f1256114c1478585146a18541df85a101c6282a1dac6471a8a06a420487b31d7a011433a869b239e2d94495822f126a0eda1b5ca9f02ba219491b87af22f232c48ba41ab804602040d5921b20c61ecc6a2924717f627320d5c02301022a7c4c58a6514aa29cc0ae8a890b96219c2368695235a07e41fe8c1519361da439887cb035616144ae928704b906ae64d86470c52271c3038195034647cc62383ab075e387c1e6831f06cd04d63288954804702042248023130e2a6c53191ef14e204d454383b50b0a2b744fc8f9f035629041c28061220616e4380889d233a233c1f0843b038a0b462a08ef104ff117c0a741ab81020ed44fc840311fe06ac3ad8b5b246e39a40b4880d0c92227209ac081004629c42248a631536261c41f81351482018441782d115ba27e4881828f1f3e1e5a09ac081004629c453191ef026a161461d8e050c1e035c47f8ff30eb607e46f84023889202041b5802304fe291c4c98a7714d201841da858515ba0cd41fc927707b6490c54a8c6d163e12540a7415590b62dec31f815487f30a6461543b58ca20ed213fc4490f66008c1b5808109220fe44318647066a35147cf8299081206a453083b50d363f7c5b28c610b0a20e413f81db17ea248423bc5731e790fe60408c370c8e0ed414c83b78b962c6461b86490b0a35140d487b31cde49dc7cf845312ba28fc12e8b6518da2c7c30a81db17ea354479e43b58c5211dc42d86030c0e43dc1fc83b5076e48540af84fd0a02490c00b89250d561e4c39391ae89231ecc4318647053229bc636842f8926356a011c08124360dac224839d01021ecc00c842f0b0a124451b8a5f0d2a218c01186471d7a4552248c5cb15ba30b458c8c370c92114a217c081073a11241b580190f6620fc32886290c0613b42178ff514bd10be32887b30b9630b45fd8e6f24ee30dc6a2838500c225fc229825d0e9606a475e8b5111762b845098811021603942178124803300645368a390d2a1b1410381ff02cd0dae224839d01020cbc09a8491093229dc53485cb15ba100c47f9243132630ac54a92770d360dac5b2449987ea1ecc24c8fb31446132e186910310c6192c3d58f3d1f3e2c8a24cc4990f66172c56e8b19080630dc47f864b0c921d6c5ad880d02d2227224cc7b307ea02047d98a25061a20346a2875b081223fc1df8b7316f6040c2ff44918102486c224848f865e02046a2840908ab0efc3e94135865e0fd404086510c52235430186070a6211543d3860b059a040c1b085db026911260408a9f0892123c1ce8a9f14e61614521849114ca27e454b898b05322a448de8b1f1d96024c0ed8325136512465328a730b962a5c54486950045123e0408a730892161453285cb152e123c20188ff0eb606ac91b8a91077646148e4448f94ca172c544846d1c0a49ac8d6444994ca02045398a97073a20fc32886290c06181c0ac815f091e290c1c2844916b6216c87b83b509fa490c00b8a91077649a4169869b239e06a4495444994ca29cc2e58a9713162a2423686951eae062460a832b004611243a5448f94ca235422a875b21162a22229cc371a8a)) (q (ReplayFast.packedGroup 6 0x264c54a84150d262e544f4875b0ee61dc45888495028609740fc81d1111a381406b827b1fe6291a060c08114ee172c4c980c109ce161470292871756291c4e5854101be237c50e8b110dfe3d22060c651018102ae040812d151a29dc53486650156102417380f9152a1a4c13c8493066a47746918a1d0fa60dac4f78a468287172c0309287148e161446a40f98f5e020453b85cb13261cac37386ad17561f541f98a47128a139c03089ca815729a40408a77151a199409685cb01f22a5420a87bd0d261dcc3b88807100a09e4264849323ba28741c781730872070405540f9810229dc33287af0b96264c37386ad07e6139c2c28e05250e2eac52383111396037c48688df04722c441a48432809f008c040819d009e1024209840f082203e410b8a4b1f3225bc52481e710c6050c37387270dfe282c1c7826315ba19243cb829f13aa018419b80e5113a08341a7429f865a0e4c110840684c704d4286830e8287218c35c872b107e294402280d314422b743248c3d0b721c0404788cf165a25040a182b90f01079e353878b0f5e1ee43a8875314a248540228e4f057e079c6588224842f008c32680f8841f100c47f41438d7229443888a21071a0c3461e8d9f0f5610ec3c0804b041d03e60278411081e104c0ce802301020aac07c8a4b149e2924246846d053e050c0698a5081f3104420784130812020410b80f90c6a172c52f83350dfe04541df8a231b020df451b830d040a377207cc4090826103c208821701020cd46918b7b01f20dac43182631632192452f8a370e021b6436d814309ce0e1449384670986053c6f2429f88da28440a184d884c7020419a8d2316f603e41b5826316322b741bd8a3d10c6440c19b80610c8e464c75e83e12249085e04083351a462dec07c8a39070a085c356835716160a7c14e85c90c6a021c6d9421794da20bc52d897714de279c8e789e9066e085c3cb86db09de0a3c5fa83e305b90d5e3f687eb128e005c807839b02362fe214fca6d066a348c5bd80f9147220bc52d897706d6440c43185b90db6191c4608ebd053e283c34984b7042e0972155c023033a013c208840f08261cac04087b90f7e21844e886db118a23e414f8357149e25bc5248a51091a11b406985850555034e3288629026a181c7368ae30a1a034a1abc081004606740278413081e1ee43df89d1053e21841bd83571a0e29821bdcd0715090d5e2e588f9118a104420986db081e1024395846d066a348c1b5858516320aae2738e05250e24e413b85fb1b8e2f4a14fca4b1a0e29ba07cc33507ea1f4c07c8c7884c711b40a18b5904c5050e2c28b1909ce218c94386490db6227413b880c809f06740118081009e2194353878b0f5e1ee43a88753242a393c36e81f9057e079c5bd8e57193e050c528872704422ffc7104143a486274c1ab8224809f013c43240d989ca2042060c6290d5a03044c4826281831fb43f5801702be0dec282874321f1013e0ce802301021ee4060804f150a07ac06c89f907f219443148a4f0c0e050c62385ef147907ae1c6838f053e28a206cc19d13a2020401180c1009e297c3dc8a8512fe1f043df87af08d612b425780d9149e271c56e89bd055607ac14fc6ff142503664bf88670c8e04dc5098a070f460a7414f8017083a1d12027c7b90102013c4fc8651026a14348088ebd01ee18d41fd80d9071e29340c240d98872000406c43fb95c6298206cc7bf0f7208e4487890d01b108e6404880719660fec5e940d9912a036423685cb1012201c18684c917a63c4402680db1111013e3e087bf0b72233c36d89d10f721ebc0408453009e0e341c78385138e10dc53c86ff1445013e3808b2d11321b6c24c89731492271c2c28c6b047213f431a85cf0dfe013c6208a2289fb161427389bd12e210d430a81710b41114e2dc88cf0db6020427e838d071e0e1422988670c8e10dc530813714f110de2c285cb08da2b747029287005209dc0e2889d138a10da27ec6d9124e1b6c24c897314c21ab41f9858510ce191c09b8635141a139c0f584c302f63502261c2770985139e2c2846f1d7d130e2b9889d102512662e5846d138e161458c8add250e0a3c13b8fe71be111ae542872b1cba27c428b4453866a18a41f986ad142a31cc6978a2a81831ee452d8a6d14de0304525846b08a60e341c7816c88d72d3c0d18c470bde28e2229c7c10f7e1ee44e887011132244422985710ee2085c2358afd0d2e127c261445392ee26f46d281eb02db289437f8a0e81831ebc3dc8a6f0d5a0fcc4c48b7b073a296c4bb87c10f7e1cac41f83f910ce27442dc87010db6191c47c88c1165a244409b8635141e0e3c22988330d321a5c11c849f212a07ac27c80c102f605b42fc40c1871e23ec462862304ee0a3c44e8fb70bf220bc05188130182271425e812688a70e3c4bb821703d6114c0b483e3130223fc51c445384ee49bc14743f393120cd413186570cc2005c14e841b16150dae32882638c522554282850d21ee01fc49281591c910676011808104c629540ce878b1f321a9c64d87af0ea61d4490a8e4f03f20afc5ff8b7b1486395c110835724861c9a0cec023033a0e341c78a2f0dfe28620cec83f0102008c395826314aa05745328a7316de326c4338a8907e60dac4fc819d0c5204d421a85050a1a0ab479680f70e8e20f21f9cc9b1ee6) (ReplayFast.packedGroup 6 0x54c034847681b31eac06c42278f2e1b6c147827708de305a10cc7c10f7e274436d88c5015611bc3088e65127216920c9c5851072053c233844d0d8e17a4827415383b608da097c6db09de2fd4039821905b900660118081003203e60978a9b14ee2a7c5468a590eba1a540a980f91772291c18883cf23ae1b140c9834c81f30cfc5468a9f153612cc8eb80f9196a11742b58ced22921c5c5194153953e2a6c25987af18561ed40f38a33151a2a7c54d86950eba264c8eb86c508ce11bc0fe815315f9079e25481e682a715cc0a9892083cf2bbc0b9c087155d04be09784b302e6079c1138a53249e2d3c75883ba844f1d743d9822683cf29540f38c9a841b28643508a2e83cf48dc52a8eb1169d05ce8fa89cc825f37bc55d4019804612cc0408019153629dc54f8a8d0eba1a540978a471ef6475c519846f026e30ac54a880b0dd6313459a412f8032008c2598081067e04bc07cca95153e30ac54d8a8d0d2a1d7436291d71406074442891490dd6313410489131e4d006601184b3010203e41068ca7246e006419c8f61070a22c40b981e7150e2a3c5cb8493042e477450b42178ee21dcc2e78235070620dc5f241e791621d74431886503ce3e7c542841304a21bb47ef892b0e022fd42c28b1f001a053a0b9d237194e2a245488173237e21940c4809304a23f7c2098bf48033020401180f9041a0e742598019042d059e1918bf48033059c1289237194e006411c8a87151e290436289e903fe09c43618b97189a119c24d823711c6245a11cd237194e08e4542880b10c62ce4576889f11ce1cec93b8f430dd908e691b822790ca3e7c209880b181a2d442378b22842f0e7491b8ca7152e29cc5448a4315220e144318189182e3d5c39d8739012611e2106c5d9073a12cc254813702ce0ce47b08d8102e6079c5438a2d0ee61dc4186820520ba097c1178049041a1ebc79e856b09c6117436390010d321a5c13d420d950e1c2448e870b0d8e1bdc62f85dc83cf1ecc3ae87611a8a3e7c924841310222d445914173952e2a2451787690d2a08140c48ec10d8e1fe407385dc82cf46d46c0801902ce2a1c5208a2d174620bc7bd82051d76119c41a869904f60d3a0b3c7b31e3e2034185924902ab06240b341378952176430487171e1a04642e140f980461764040832f07ea04bc07c875b11fe23540aa8df681f30204011812f246e03e465384b30102123c5388a87151e1b0c4058b97189a11bc59a412f87ea0cbc09b8ce102e63fcc1b083f7025e2eca0b9c13719c20fd419785b7059a1fbc03f8fd70afa14e409a8ced003a1c5c11340f987ea0cbc01185d901f21d6c47f88d51bee04dc0aac67102aa327c2de84570d6d03e65448a970d2a008c04080f90fee48dc54881430836107439c8ecb010e005c27684930aee15a20a1c32f08a903e601180f9026f23fc6fb8671155d03e667080f915120d0c54b40f987ea0cbc0408ff306c20e541fb40d388ce053a060cc351b2607540b34019803229c2055c9210985013e41c881f1621008e0118081009e29dc53485cb0156030420480d302e604dc0a18f9901f21c9c2c286ff143a0a7c2a08a4682871a9c3c58a7708920fd487b8585148e150450e81430dba1bfc39341438bb61a9c90a847d0ea2409c94c8fcd021a021c2b285be826f020453b8a690b9605cc09b8f9914b203e4388858515ba28cc2d192871962291c9218bff01be03dc21e87fe826f020453b8a690b9605cc3c5844900ea0fd42c28087148e150409b8a1c81a7008c05586a70f16013c54f8a6908ba393c36e81f901a607e4353845d0dba1c4452e8a33061a2fac12c825f143a08bc25e85db09a2268419992428183008c05586b90102013c53b8a9f14d2172c4c9872b107e03040b983cd1b4a28cc0a18a9503ce296407c85850b463de4523831117722ffc1438d8701be36bc7f4800e81f31a9c3c580810c5204d432880f90c0e48540c188ea83cf020453b85cb02e60f346d28a3308920fd42c28a470a82067637f8a1c828729dc53485cb02e60f346d28a3302861c447cc41738f16395c1fe860f1d21050e3c58a7714d2112403a8585192e183c72b88ff079a291c6d28b9f146628748628711132d030601180ab0d4e1e2c0278a9f14d2117472786dd03f20304069c7270442291c5ff8c9f14b1030622e8e4f03f2020453b84690f161ae44c9872b107e03044e98a5914ba28cc1868da504be05cc1e884bd0dc2204a060c6a70f16020453b85cb08ba393c4e981f914ba28cc1868da504be0f3425e8e5708062682055c081009e29dc54f8a690b96264c0118a8d025a02ac52c80c1081a102c0698a95082a28443ad86db04ee01849438a470b0a03e2069c0ab009e02040968a8d14ee2a7c53485cb1326008c06984e70b0a381494385ef148e2ee44e580df11be2c32060c04f01562964040812d151a29dc54f8a690b96264c01180c1152a10543498b11033a2e544f4849503a2050c3ad899301f2054c523806104ed06763ad86930b96264c4038279073e125452380f902871614943890b04ed03e631481350a0a3cb2060c04f01562964040812d151a29dc54f8a690b96264c011872b01a6139c2c292870bde291c5dc839f079e2ffc4e583051a160e9a055c081009e04b453b8a9f004602ac07c8081025a2a340608a6881f32a3454f8a690b96))))) (q (q (q (ReplayFast.packedGroup 6 0x49dc79e82190ad6150c2c284e324ea03620a1d237028605120eec44310021e7c2418fa082872ce4431924f00a3191c4834011812a006401180810e3a0044028878b0d4e098c707886d0286255c25084a519ae143a028c6b905fa014453b8a9b152a29645dc8a47079e2c7c7788585143a05763288ebc80a312cc0a2813d246e2ce4431924f0352191c34d8ebd0dda3f7c02882e2828b48dc622413d953e05741dd412794de28fc7788a1481a7176438784a90d4a3b3a04ac0190c9a034c00c80230bb2083419a92430966020404a8127132629dc54f8a9b152a28cc0648a470b0a0c3493b8f3d18da150c24980d923ba18545f28a1c824f0cd42599237024e077459c8863220610240d4813d045e389a09ec13d122e104436c4127a46e0cd454b8a2f15223b2c432849308124774262409581a6006401185d9041a0cd492184b30102025453b8a9f1466032461e875b028a415c107409587ea0cfc1ce8081246e049c0ee8b3910c6102432383bf16d2040c04a8b530d1e17020eec4cb1455049e91b8a9714e628bc548858510c6191c324864b163e245485d8ecb011e1b6445289170ecd034e00c80230bb2083419a92430d7212cc04080d3021601460c2805114ee2a6c54a80c9148e28742c2869b0a822f9458f86eb0c220c8c192843f0fb10146128923700a2049c59c91030826104436c8917027a2fd400681dd09361baa093ca6f151e260c51f8a150b0a173c07285a10c2a184461b8f9f12ba1d8c12e864912420c2c4074051952e2a440288a4282170cd4874841b0d790146539858504a23214049895d13f23c3c32385b9112a3af446080511bb628640728b1f064a042c093423590c619243258b1f06462ff40498bf4841b19440cecc9f054617020a1c85b217a1b7a008c71d10de08847d9818d1ffa2d6c00841358f5615ca069c3f51f6502364fc8f0f1f3e2fd200cc08d01a6008c00c8081071a0e3c0b98135033a297209ac0b9026a1ee40a18c9b0327288437f8a0a82e7061437f8d808287213c0a1413583262852046c0230032020406985d9096602340b98a77151a02e454a813514062e54249820d043319442de420d845e21445ca869314b2264c2c28c6b10722ee41948f29143a19cc30a8341061a3cf409bc54301b104d60b98023003202e454a808d151a020453b80d30bb212cc09a85850f7a1a4c52c8993041a31ac41c8a47065204dc0ca8219143a0efc17c8428843310342e781c109ce325421c8435100e0c341e987df161d04d632881350b8214340d5ce6d023102e605c81ab0fda021a0b9c08d004600640698173248e219459c87af01722a120b9c5d902e6326c4318647035631bc7d441ab8172146469c417381023e7c2ec87af0f721efc05c8a511162390c33a817313f2274427e85cf0bc2285418681938dfe28aa0b9ca51169e191c314813505ea170428682791c4102e63568172811b008c00c808101a60ed40c9899314ee2a342c280b9152a1a4c10c8b95092608d452391dd143a173c10b8be50356139c626880b101a1854873842b0119086654a8a8d14ee0ed42598235148e08363de86930b0a264c41c8189064a04dc0d58a1d0dfe28cc18689b7068a066a0d5c585042e2f9430a835e826f1eec2c28473016601ac424861508ce17dc0b585a48173064c546808114ee264c011801901a612a43568bab026e291c519820520ba08bc38587af017230f485b82171439064e00c83b500460204069872b0966440c4fc8f9f0e02226448881ab066a064c5368a851dde2ce409e8409045e050c1ba837d147a042408a8a130736173c07282511769064e4588f9f220627e436d89210e022cb43cb84b30432218c432840902860a7c2c281930d26083467341938b0a191c488849d03250a7e458870112222cb44f38a6f14721bb45cb812f1e4e31740a942199162440c7cf89f90e0224443cb88f9073a12cc3dc8e43093a161414f821900d218542fb85f502d613e423385a4853f16144588647046a064e51f819311123b0475e86bf0a82285211ac143083a106c176420d80d608d441c41ab8032008c3568bab066a05cc3d7884f06ad05ce2548e6102e5034e0698385071a0e3c1068a4281a72a2454f80230032034c0ae8b6f14aa02042ec872b169e191c5578a91035627e48088135086a170428682ad04f3354c08c41ab8d2621943e78a73131620fc4e387970b0a23f46c38c6b1072290c18f83291092119c60b86c704ce07e43bf851509ce35d44fe8dda81a700640118081076a034c29f864910c6219c5cd87af08122a4470481e702860cd406ec39b128d034e069808114e600641da85851512008c25988630c8e192c43284090822050c3808a43165a24445578a910d262e544f488391e4e2b240a940d395120204539898b0032008c25983f903562a443e787970e021b6c46580d31bb61bfc5178bb1072a290c102859a81a724441fc8a73076a1614544898b09ce09e4517824901a64a1c30a84670b42037440a40d39512262c069828f023a26740e28a0484f3226453983b50b0a094437f805114323874069ca890d2629cc4c59165051e32542048143092220e40698a428357008c00c87af15121cac3738bab03ce06ac5218a2f040a37f212cc439140210d2035c6db044e01ac0554239921609720c8c6ad0e2e09140c89228846b) (q (ReplayFast.packedGroup 6 0x4204ac2791632025209ac27904923c9409a883884df1c04132cdaf1a1e20e2015c02b0dd5092641a84e70a4a3c9434b80cf84f60e241a740738022007c08b8eb3019e00bc1908209194e09bc3d790f50c3e020441c88b10b0a3f444998a7114da29bc19c8a73081214fc1388b6500e62064623401f803e08d62e4801110fa196c53d417d8c2a0f4c0be40f3872608840798f2912c5007e00f914f0021080e23387f90fce0c2c1e8819b0155007e008887d003e301c31f8f70803f0044377875b0f3a21f430f80812032007c017826f0f5e080c4bf8a8914da2a1c2c28209194e2a1414088390e72202c6368069250e0ca419384f5096a1f62104c26f07721fcc21242038f5e0cfc30f82030b0a31ac11a880d0c3e2c642738585067e30f41858209145a09240fc87df2182185457842498d8a37c465384a714c5082661a8d93181a08241948467051508d630f8b190b0a31ac54b8695050220e403386150652168433986c501ae28640fc909e84071ebc30f897714e229cc6c58c35196a30347fa873b187a49dc27d851f09ea13cc14282090fbe23dc46983d30db63e0c3f3401f8dde21f430f83f5065e215c5bd82c321c23fe48838423003a007a0c9c693111a254c49d8b0f0d8e11bc3bf4147849207f458840b18b0a02c204ac0951eae1a540c4888d10720c943fc85a3068e46b20a2c5890b0e097401a890d111a2c4412440e787de10c48b640d98f8a1b6a05fc695040502c62d089391e05025660a829e80a3104c208822680573c9c60b4029805a00a4015900112d5006644d8e72802300640288011012a2a343ce8a47010229dc0738a5917720f3c6bf91310dfe28ca028c011003202c402885cb017e039c06c85cf012a1e743c2872b1102200c4fc814501263c3c3cb88e7028e0e140c9840f02c9064e5a185cf149e0f5c3498193079a08d4102820f96c619f20a3ca35146e275420781730b021ebc13285e08163004400c80bf1eee014404a879d0e56200c06c89f9028a024c7878c610f2e239c058840f02ca05cc0a3416586420f3c77f8bfe828f239c58c8585147a12ac2738c95107226f483f825d028e0eaa058c5850f3a22045278a3501623c94273820e828b19d45288a3f1202219416d839e81b3220431480b0817f00440a2801880a3014404ac78511020364150405181021e7451c83850e5629b40288a6f13ce3ddc525840f06420f3c5ff8b4f1b0e325462383a7069a07fc05f85f302d61882028c0810f3a28e404a8bbb18ee292a00cc08100a229dc008888102ca1e5415085851eee2a6c00c8bb905562c7c54a42ab80a200440b28f7714b200641bc42398b0a012c70e82ab1e02167c684852104710aae234845f047108d62c8883882cb02040288a7700222a6c54680e70f3a296434a899306222ee45238839031204f660a8f571bce223412e4135864a1fe40b240e9840a161434a8d9306460c947ab86c704f21fe2028c011110203a43ca82a100a23ddc04081350032161415585cb027a326c11a42ab8b0a2c6494d8235081e326c6f5813d070a0c846c38c471fd217ac351423594a6294451a826d163a2c7c5fe8409063e08bc11a837d022a1312150c62910a504d600880e900a23ddc04082a081d3039c09a80e90102006415582a0855b18bc50a42ab8b0a329c15585c90b9e0ab41598a411b0e294a159c7c31d96326c2498aa514150ab66528a3e85571614653883911620ab41558a410642294a155c7c3163a27541559246855b2a3c63988b1150a19d41318a50855727e415582ad117a3b92156c95d055709e4273829f9eae097213cc5850c2a3d92107c60f16f6252c2cf82a708ce09ea09ac135002103a600880811eee04d400c83ff100609e42c2820f01d22a1c5278a3d248e326c1e783211b0e1cdc1d340e98b0a0a7c64d84450d2a1f2c6c380e8853f3554529420f837a061431a820f149e28f450983cf17b9083e4fc8b190b0a139c14f840f10ca1ebc4bc86911b0e083c520429f946a29247738a0a84f325dc5388a6d149628e434a840f139a1f243e58d8717fe311c0ff881884c716144fc84e7041f31ac5b788650d2a1f2c45e88390e021e5c1948815137a119c21992871aae0acc12e41dd88da37e20a1c643201d03a62c28a3d1482388c50f8a37182a257441c846d0b9638144598921250e02f46fc80e882230dfc0c28d81222a044420040d98f3a1e144408f770d4e2c94429814319ae03645bd41458f0a1f5c35687530287220405882c107ad04f63d788271bb104d644086290ca20b3a073cf770021036616591050eae114428740958d5a1f5c3c2888100ea1e245bd885921ee15fc5ec8715105901463ca88810e1a1a9443d8c8a804729c434a8a6c80331e74008c019004612cc04080950022034c02886a704c62d4c90f8d811df6161406c8993152a28cc52c8bb9148e0c341e7834d1b0e039c06f869f0d3a2134424828708e61eaa06cc0d90f722ce488189d51be628842088c61061a3cf4490813481b329446f98a3e80a3008c00c80d3002202542ec808101b2487c6c08efb00a22a6c54a8a3314b203245dc8a471dae0c341e7834d0b0e162407387ab1099014691b9101028a014443140d98022025401185d9003212cc040832d248604f40ee80550286264c53b8a9b152a28cc0648a1d0d360c342e786eb0926) (ReplayFast.packedGroup 6 0x21fc0bf81171532020c00a8a56801300440098803005600244bf8a8b151a013452f85cb00ee043c509407780222a2c52f85cb000e293c09f8a8512fe200c07288710ca201dc0748be500e2183c65381858c0e05660ac8adf01e103a600880e507162a2c4bf8837136231541f5825d111a073c0e88bfd150e276c421860f055d01de30d8469196d01c61c585cb027e01c45f285411072117c1918325029e1f9c1ed83eb09762112026c02b00120132027c1f92045013602685cf142600442ec8a8b022a3f6409e404d80222a2c4bf8803009a047429b81b4809b0044545813f12fe200c50980e51fda012430780cb10861be42d382a70e561652024c6510bb216043438cd90c0d0026401801300560124027804d0d2622c400480770b9218d42e58a6911621a4c0744009827e00240c48f2506be14ec1c58039006e1bfc506404d930629842e5846d009a20cc34c86971c0a194c795827a809f0044401898f14ce40d45498693009b172c588820503fe081c027883700722234034889512420cac802817b1de20132024c013005601240c2838503ee2a543498993000e06245a68f2b027e296412e888d10720c943fc810b1e921b1a0fbc385002622c479582d5012a04741568a2a830b00445508a930d260e140c48185107216140dac6511d3d06163498fdf0bca06140d5c11513f204f20d2c18900ed06160ab825103ee25f20abc0110d26263c5188f1b041d01260158013002201245508993143a0e2c2e78156809301240c288b11e56055c2e78a15012b1a4c7ef8d9912b501260088803143600442e78a9307161a4c2ec84b31fbe025439580490022173c1c581890d2603944c7883922ca168c1928467029e212449f88dd121e3c9c5c9907502a63dec62182b90efd0256008844b1532124c04a821882af3cac09f818900ee20cc41a8693015a1aec1508a1480ef3cac09f8b4d04a60972015c0110026200c522896b148e00ac51b85cb00ee04740874077947e28dc25591cf147a2c440c28011148a28dc62d846d182e1de415b896b100601dc128892902820a3c4e188f12022096203bc0111412291451b85cb08da25ac50f807703fa3c046fc81b51242194436d9011097100ae00980110bb228fc2558a47147a25ac522802b01d3045409e861310861dec7ef89f90282270a015c5d9148e03a401580498b0a086409e84a1035500ae0088a47141217642c08a3f095628f4522802b04a21c0c0c285cf10723f7c62d8d99104a04cc22e84eb09c201242498b9322fa2fd433c81a510cd04ce3638c17056e0a4a074c011147a28fc5228c5b1b3212ac4b580371ac21be4587884510ca218c375861d056a2242015c0111412173c2558a45107228fc7ef8a3d1b321764259896b1b02287c4128e4704ba270c48681952022051c01587db01d2095c74b87f881d3305c2cf875b0c26226c0d5813c805700442558a45147e3f7c51e80371ac200aa009c011002629d451c82b3000e04ca009c011002603a40ab8385059a172c70482c114ce297c4b98a2305ab08140c48f2b027e3eec760825d0ff21b4a166c157070a03a40098e0905820aac00382cd059f341c52742cd82ae0e140098e0901d20b0415580071c120b046838a4920f6382c79a42ab80222a2c533903503120aaa160c7d70e2a0e5c1748996855700445188f1b1efa37345888dff08c63cc429482b904f5055e00982c1002229144b58013023a200c087c53702b903a60088013055603a42e485cb1c12299c52f91ef006e1a547bd8a230e2a043c0219047027903a600982ab070a09540088a99037a03a209ec6510b8103a60088a8b131e176c518813d01d2295c32881568583172c7048a36857f001c52542b3802229d41f28eae855f180c28689248557004452280370556411c51b82098ca22aba009c01107fe18d4157801312ee29b453a899f000e29c4099cd071495004e1ff81331776341c0088013149e001c54540138412001c5108a0b00262922104c011231a286a099c01107fe04cc545803723b62112099c133006e082450b908b1419082601b838b108a0fac1f682090c8a1be400082a185420972099c011131e2a6450d838b01ca04f452b88710ca204ca157c01107fe18d43738803148a28f451c8a09146e11b432982ab17761ab43eb8a1f00ee3c046fc84930a86248428b8e61185e2434572849f087a0462155c011147a291401b8e2317a50a860728025111a168c44b82a08553004412a8a8a854320e44128323064a1fe209ec695031204f46c3429f8b0a401a145c2f906623ca2142cd0110790a0e307860682ab1d747ab8154850306dc11ac9bf0c0e057c00b4209950e298c62f8f1083af293c5258bd31491052644486c2818329cc2e58a6480ef282450f8077146d02063d98c35181a481c6a28c371606364c0e982df05520e9423c40739482387c7b08c35101a0abc060402f986e481c323881c802308d41408010803f1fc432f401180223acc04080110c3e161400f811710fa01cc481802f0642452c1e683851de220e413c8b1906960d340eb80df24220522040c011003e045c43e807312063acc017832122960f3430f8209070a02044bb8a6f14e629c458f82830b1a162c499828715a214fc36a4209841200420a4c3a902920e9c21a8433038a0b5446588e50fce36c40b24281a1ea))) (q (ReplayFast.packedGroup 6 0x263c12281bd17ee286c66d85d10e1612dc2499095051d02060088a8b1532481c61b85f10101037600880cf151600a4401801900061ca45188ee315321ab42e980531d8e1ab45fb8cdb06a1033e0018019005203a455980cf0e2e177c06e897b150d03a600880cf0e2e000c2ef802912f62a6406ec6ad00a612a476340cf8052006488180cf17ce3ed455992490256476c0cd86171f3e464a067c011151600a400c8a311dc602e454c40bb930a410a05bc00714a901d60088a5724a20c841e78c9b169e0e7c83982db0aa623bc1794029805201d2051c631050101d6001820900bf19442e9862505fd00be04a885480530064014802f1512000c2e9805f055100be014802f153e004400c8bbb1536264c55080030b1e267a017c02f0052006400380a31e562f9c4c58a5507ca2ac447489f923e21d6c3bc8409082201d41478797048a0cd429f918706f9028e00185d304aa017e38a8f0d0fae370c1cb82e9226a021c84385c0805f00a400c800300be004454e801113f21c542e980531e1a00bc0518a670c8e19244e085c1143604242e88ad50176033c3cb8465064a16346778f15016e20e40fc83cf047e434c2b68a56819f0b4c8c340bb87c202ea02fc0290032000c0088a9d0e2a017c2e9802f14ce028c32385bd138217042498a1b0212174456a80c10a4e148c25f40a38e2a218c43387af08122b044bc82e917ee0af489a402f8e2a177c2c084a30c1200bc0f3405f80221da45dd8a988053004400c802915162a3402f8ab080c3019c10083071b420d4c21d8325038a22d4075405f80222a2454580370fae1ab4395875b145225fc0018007149e017c5f387530ea2476c5ef88e90c1e185c20489db066a2814100830700c2405c12f83531d3216bc08f90f28053004400c800300522a845588011154228cc79589931f762f9c1ed820507ca078c706834b0d8e053c23085df14d100a600c80291562028a05dc2a7040e303c8648f3101ae078436440ad93f202b2051c011005200640018a9d14623c6c8f286cb0d2220d4869845d19521f5c06b81970f1243247e340298032028c3bc877b000e2f9c0148431051e097447988cd11860f9447489f9081210443cb853f0c92218c2a680bb1442344c19a81c5023a037205dc20518860d2c49c88370bf5028e00880190006163c4c78a9d14623c6c0cb839d0176028c04640bb80d2149c294851d0d8e400441986990d2e3edc2fc88c701762052051c01114621d6c153876904ce028c1168a99081208bc2b686ad0fae145c7ff8c4e811b00444fc898f011a03041f18e0d18860d2c36380bd02d605c441b83230a2610d42fb8441082219244f540c1802227e44c7896504ba02b645e8ee512b90236008898f011a02560bc817b06a502363908622805f2ca484387e2803300445238a3d148a00643b78c710c1e21140bd808d1c1600bc6838a40811b00444b58a450c2e30fc7cf89f9051e0052026cc710ede21140bd91030c2e0134039c25d1f3e27e436d404d856a0c24365881304be12f467440198022290c5238a3d12d6291461f801904a22eec5208e23006e1be48268c1909aa05ec12e87df123200340ea81d3107213dc2f6873e803300445238a3d12d62914001858f0032210c4228e0b009a00e43488c9e809b00440bd8a451c1630fc521896b0c2e09742e9805317ee1f8c00b82d3049a106c4ae87cd189e279452040198022291451e8a4300061d6c01b87650fae013400c40618b021c4c439404d948e1b9c4fc85d300a62fdc00b82d300ea24042078a34807305ec36284d5056a215200ac79713a22d4471240138b0a0992001c0110006004c51c8a6d14ea2acc53940138022000c009897f151628f454491db070a005454288470c36184c30e861f198e23a4777809318a600ae494828f1fbe2d4449b88dd0d3e3cf411b401580222a2c00382cf0551004e0018013002a187c08b83851fb2004430f8585153a2a4c34990f11b0e20e409a8a57063e173c50d865b083e04541c38c90802b00448428385116200545598f2b153e02545484015802242141c288b103122f2c54e8aa11526218c4f488650d26024c7ef8413125604bc046825102ad004e0018015022e0e1400980110c3e161454e882f026a172c2138a66802b000c00a802b00270e140098ab301823f64104402b80220054550801100060e1454e802b153220bc4c7804d0172299c2e5806117a600e41248130809b00440018385153a263c10b8a1b017206f453385cb055500ae60f8154802b0044522800314861dbc6089123146a341c5218073148d004e795801300520692009c83510661a6434b80ad019d002630786130ca23a7c02440038026002451c8a6d13ce00540158a6f1472000c2e48635002229d44bb8007133e3cac5258a711fbe01dc0d589c2800728e41c28011100625dc51c8a7514de296c0038a4b133e29c47ef8f2b1b3201dc4e18c9f1cd61acc05b804d1082000a03bc16917ce0fb456f8651108e03c4141404d80da097449387e70aea118424a84be802b002451c801314da29bc00a802b94ee05fc1594015802229d44bb899f14e2001c52585d9002a086409e8e6b0cd100560088a7518b625dc7958d9917ce318412e4009802a002430f817f00260a7c08b83210142293a00ac009002a187c309817f0df1005600880090c3e) (q (ReplayFast.packedGroup 6 0x94e12b82a1053e0aa40038e0b14a225bc5248a4b04da294c12988450d36186c3b686eb092e256a154c25705420a7c0128783000e094c30780b4854319440aa813500520c841e78ef11d7a053214fc257053e28e451a800916c10a7e12b828300123a1a05ac6511332180c05a850d0b8e046c7ba8118853b001c52c42938c2616145f2853685070afc09a427b8c6201fa132c81b0d0d095e2e986250ca2086475e8603009202d2008c0110ab108ae008822a84ab00448dc425380223e2a127c0110cc509260088cac847f00448cf423b8022276211bc011089508d600885cc84670044950422d8022435a10dc0111861085e0088bca841f00443d84207802246aa102c011249507fe008887083ef004481a41f5802227d20f7c0112501078e00890d283c300448e641df802246c20e8c0111b7d073e0089230836b004467a41ab802248d20d2c0112109066e008920e832f00443664189802225320c2c0110e79060e00883c682f300448fd4177802246920b8c01123c505ae00882ea82d300449284167802246ca0b2c011131d058e008888282af004454c4155802229120a6c011143504d60088a748263004454e412f80222a4a095c0111541047e0088a6681f70044202409580222a2a03bc011146100a60088a56804b00440128a8b147a00a40038a4f0cda000a014c011004a2a2c51e8029150a01dc5448007149e3ed44bf80030b1e2a34777800510c62a1c323812b1f3e2ac4307877501e222bc42a82350c0e1434657809502c249240fc86b5047501de0128a3d055200440128a8b147a001c5278bdf156214a4307872b0006174c8ed880312fe01dc4ed82b71ca60d4a040c8631896210a02dc01124a22c74040402f8c5a1e1c07d40258052000c2c78025022e00bc02d812f0cda047a097c011000600a40128117005e016c45886930c3e2a7432d85d3167a16f424989f5172a41d44a787bb081206e433684df2402295c91881cf1032361a08fc0071162047c52a405b804a44f4001402f80222a4c0988011152605fc12a4025802200a4001858f005e0944012805b210a22c4098811f021e2a7a08fc6931e561dbc638917712be211426a81ff02f6093c556405b8022009401780290006016c458811f148e001c51d8bdf14b2183c09781591212181c3ed866102c6005a097cab10ef2001c52c83e50d262f5c5f383db0ba6078c0ff88a310720d1c5138bf708f61f6c0b1411f90060944087cc5b1b321a4c5eb810f2022104c048821b04b1043e3498fdf18b6236404783e911e6077c423405b804a00a454a8029147e0f944c180030b1e001c60c8f2b15622f7c5288a8f0eb61de4307805b10aa24240ac80fb02d21f6c30389c900fe198441d8dc51e8d016e0148a3f1006000c2e98f2b13062ac43bc8be708ea232402d894907b60a3c1f28e0d1832001c0f181ff134e228c8398411107236dc192814f0c92218c3fd814d0e5a13c42fd40e981d20f7c81d40e987ba1a4c7ef8d99138621dc81940dd8c1e07d2012c01100522a4c3498aa1148a263c01782510006316c7ef808d004a2a745e58b3919ce218c0d48167025d0096008872b148a200c01280dd0c4a19440c2807481bb004439586931fbe316c522898f13f21c0404788a311da20e40408325115226cc0748a66804b0044349898f064607fc012852506962c3c3638177099902360088aa123f6112c431805f8926191c7aa402f81ba017c001802f023e28ca017c05f01ba00a479588b1011a000c2c7810f02623c8462d8d99145e08145ef80f1005d04c65598a90821f00a479588b1000e000c087811f144201dc1f2907311b1047e2e9820503c5043e515838117bd0376008808d00be00a4001908512d6291c51f8a1f1b32391c62d80dd146a174c07480f10c4a0d62078cc61207a0972074c0110ba60cd45fb8d6d0fb6005c26d841b053a0f0c2b38d4f1a8e060c09e850f23a1037602f8a47005212ac51f8fdf18b6287c723896b011a1cac1ce8e0b13aa103c83980911355023602f80290006163c0468037194e3dec4b3899f1459023601b8029148e28fc5208a1f1ac227a443181ef046608c460b899d108a2c0443283a108f1017e008802915261a4c5508f1b146229144c780030b1e47947208c5b1fbe023402f8a9d17962e5459c8ce710c610fc0d4867d025d017e008872b152628c478d8e410a4e1a4c7ef8c5b0eb629142c7880300be295c06e89f90c4a1944078860681bb1b644a1877f07c20c1c5028c0f00c2047c12f405f8022263c02f8dc112c902360088a931c82149c3498aa11fbe316c8fd8a9910c62194649875d035202344954029806200a2039c01100e502ee32d845880e7361c16c405f87b226a2014c011003200a402f8aa115662a3202fc0dd01d2000c039862500be006400380ba81bb017c06e802881d3000c2c78019005201cc02f8ab312fe200c6f780111006478c421880b0a423ed455691f08177293c48480bb0eb62ac202fc073000603a4259805e81d700445458803153246942e69207186e351416f854b127a06a41cc40e9802201cc1048a668103004452b925102c901ce0148019220602045f38fb5019e03a44bf807281d300a404080dd95660062067c775198102060088029019e440c00c80031516299c06e8081105e3e7c4fc87010f2e22fc2e980110d5a) (ReplayFast.packedGroup 6 0x46c28d4079813a0e6c08d824b01ee0ddc79d810700f601e424482250dc902760fd86a517221ebc867886480b3197404e870d0d4a38242ed81c90226265c2df90c5024601640f2813b215604140c782650d11027e313802480c31c3435285d31e1a018432e85c1035a421c04f81e91079027e38686a51bae09bc4104061a4861c344dd8bc90fc6174c78686a5019a03440908f590b8219bc59f405b8d36210c39c85e919090156021802500aa197402d812b148e0f94423860f0c2612c453b405d9fde29da02dc043015e031c02d896b02aa28fc51b8a390c262b7442383e7029d016e0638043039e031c0578055032a016c021805d02ca047c09a85850b962b7413c8f0f01263184380825d07c20b44804814c80bb027c7ec806122e2017204fc09d013e009438d833502361074558837706fa1d6c11e826115ca2e7437240c7836a0152057c0550bb22fda02ec09d023610745c340558086009402a812b148e0f94423860f0c2609ac53b405580b6010c02a805d12d6055451f8a37012602bc51c8fef15ba0f9c07840af947e00940638deb1482017e431805f1d950176021802500ba04bc1f288470c1e184c1358a6e80bb02bc02a805b0086009408e8165023e01dc04989f918c2232c02e81350b962b7413c825d07c20c1c100843b1aee071202ec33500ba031c0bc815710ca1024262411d900604745f38f0f029618d40008293144a018452d824907ca024c4fc89510c2e439c3cb8495114d052e5ef80f58c1e09aa063c5d30f061f6c06384d70242391428180f4823b047402e814a829f024c07840c78d4e1f6c3c4405d8bb601740638335176e36d408a826b168a0bdc04380e18cde19c484640af80aa010c01280af037e073a057c05500b6010c01280af02ca047c787809313f2318438088bf021605342e881bf096e04d42c28add0a82097422f83e1029e3bc2057c0250d72200c08581d90c6a3c3c0008293141e296c124884107ca2ac404986170db603c44828921015e0adc2ba80e106a5076601281bf8ba609ac31b863b06e60a8c8ca405580b60e740218025043e01544b58155147e28e40afc6130b0a211c42183e707d2024c78789f901e21e5c293851d118a437202ac5d9004a087c38c858100b6010c0af81cf037e0e6c02a84e9094a128400b8bad175d06fe0ec8251043e12cc35c81bf026a05340ab85850b9e039434d8be51072184419183250b46024c78789f90fb22fd421f86f4837f3f642c08719043e17640df41d98bb21c642c086a70f06095c3ed91190ea220ac00b855d04d213a20dfc97717ce2f7c558809318c2183c30b875b13ee09745388a05223206fc043868682bf009410f804302be073e0978fd914dd057e012805b02be0cd408a91d9002e106c1be822f05f619ec0f0415f804a010c317811d043e052e7ec806192ee28941f288470c2e024c4fc806101e1016e150805b032a010c0af81d902ca05540978169064236bc5ff86d7039e3dcc78781d3029627aa0ecc15f0086009435c880304a625ac0ec8a3e84a7001c0afc05b0086200c0148a3502be094c0dac5d317ed016e02181b50256016c0aa427f9b8201da02dc12f00523dcc787805b13f20c0a137c63b131906d666781b484af1c6426041b58086009435c8803036a25ac5238155147e28d40ecc40f16c2024430b81cb853e30420dac1d90086072c0b2812f005205a419081b5050e3c3c7b98b4f0be6052c13741cb8396010c4018257004a09ae49684b084af001c129c96f1496123414942438d36273c04041cb804a087c02181cb02aa28d484e8a3883f73f0409541cb8396076614e812a839700942ec804302be001c190821f0e3216040978169026a0f3c2c2839f086a0c040df8687163e055c3c187db03f5057e012821f00e300a432a8a4a809f191c0e54043804a01c4027804280eb090c83e404f8e1a1a943288ba91116013c0af89090a2218ac3eb87831391013e38686a509a60f2a021c2a100e2010c0aa8a35004a189c0ca8e0b13aa103c3978432808701c4012870d0d4a200c021804f029a00a403a83cf064209447788b33026a035c3128f58809f01c401286a50e1a010c32882090c4e2fdc08d85d30b8e0a0c25680071416013c58440438bb63b3c021813c8117210c39c860f103901c6129825701162a5453b86510256291c1f2899317be183c303815915361a6c75e8009143a29a407289b100e1022e0458a3f04ae28e4129802505523584520869b0ca205544b5814101262194431840908260cd475e892b098a152c2a787390e821bd414881d917dd022e15582570ca2022c4c1812f151e29bc1f2826b14c22f7c422861d05223af450a812704fe2e7a135c12f00122f7a045c2ab04a609ac0bc81570d360ab408f88630dd6125c049808b16390ab6156802484d70aac129839d04ae009435c8803056a0af43288ebd027e18d40008bdf1562024c4d3860f0c36180c27682bf0d361f0c7518c8513ee1d04448826a857f285c4ed82b720450af62ec8025041a094a15accdf23a60f941568a5b10c6473c04982b3a0e624aa156c5d904190aae012825305531e0c0ac86a70ca2181c306862b019614344e48297067a1ebc565425384a60a861d6812a84a7095c01286b910060a84705825312d628e451f8a35081e02445b088450c360a7e1338b1d13b5)))) (q (q (ReplayFast.packedGroup 6 0x35b414a850f0ea900ae00f8025116200ac4588a511442293c6cc804398b6391c0784025804a04bc0958003012a1a4c7ef80291ee6174c67d804104a24a741e6816901f641cc59c8433054e2daa020c003043a084c8648a7c807f31c43b780dc804b174c012801f000e0944458802b152a2a343498bd707aa2d8430786190c2e16b422e86c70fbe0c9c63581d316e900ae1ea8b611822103c21984350c32185c133828f11410096128800e803f174c31285b10ca22fdc8f986068033000c1458d4c801f0954528896f14b2293c401810e800f0cfc001c007001e287c00f80031a0e006200fc007022e291c0218a4302aa0b5c4ea8e0b10c2369200cc043000e290c08b81551a92387c61e400f8006001c08b8019000e045c523800322f200fc03c4007800e000c00f800700060e140128299001d007e018812a801f000c021802903362ddc64d400787ca003c003801f0006211c309803114ed007e00f802b001d00fe8bc8c3919ba011200fc007013e003a003c385004a007c01f8043000e2ac48b0804100e219348e540418006296452989590576341201fc01f070a00940218083153d007e007801f00570f941c288470c323ed45a490731f3e033200fc0431316217c0b18385004a000c01f83e5108e183c00388e914aa10242e98f59066a050c0c585ac801f00ac00183e5070a00943528007001e458464f800314a60574571831f23c1003e1c283e500862d24003802b0c3e009454f8a7314aa23a419a801f001e05742048a2f14ca0e6c50c837701ca042480a402b80060e1401282990b1e187c1f28043108e001c4228b4914aa29643ba87770ebe23a49278ae310aa0c7c68b401f8c3e000c0218d0705f9003e00180d10049000e001802b008e187c04e81350b0a01541c280250082330c32d800f079a0f3c014841f066a32441e2819f225648940a881b3052e1d3c62885c10b8e01fc22786830d0214f2007c003008600ac09780470c3e027409a858500aa196c1c28025001e00a420f83351922007c9129031023608bc37686f3106a124c77885c30bb60532007c043000600ac098812f008e187c04e81350b0a01543958165070a009435c83211b0e2ffc1438daf1de20d340a680df0dfe09fc0074055825e000c0238043041e07d40f786e900e500ae0018047013a187c0e7802b0006011c1f2809d070a187c06788470c2601544bb8fb51562107c05083350cb6004443c92252062046c091409f80863f64539409d8006011c1c2802500e2010c04e812f00520f3c190834d01ae196c2e985bd0b66124c23f830f03e902760158003008e0f941c2802500e2010c423860f108a38e48b0865b167a174c3ad8bf702de0a8c91281f28057000c02383850139000e00183110086291c0958ab12396001c0638a5880231ea42cc8175051d000e021809f00061ae4015812f042e04d4431804302622ce40b483350c8e1024008814d022a176c1be8b710b7d00460aa80430262004459c84110352173c07280af016e018418583e11ece0adc1a940b78b9e06a42a287ab101610ac2938b9e815f379413c88351a4901860d4816500da0a3c44889430f2e31b43c083548057018404f80af008625ac51f8a431c4228e46298b39082230140a0802a815f027c05b810b1f6a04044c18a6f145623a41f29073180a02bc186892913a22d4440841019f6a1ee459c83e517be2ac45a48529020224a40a08b511fbe3cf4089410b84a202dc04f80030d72001c7da811d130629bc52883e5180a0504085812707b6285419188d70416408a08ecfb504a22ce41f28bdf15622d242948101125205047ef81138f5a3cc205bc04307ca027c539898b1522000c35c800711d205047ec8bdf1562295404990730812057430d8335143202dc81184bb10c60adc36d893113b5027e021809f002204bc0988217004a2ce443181690c8e174c32685bd092607d204fc043013e06945218a3f000a290459c840f0c9a28d2080c3e520e63e7c3dc80f1020221541868cae820303c442a8d17106a0c8c3768fdf17e9027e1c280250086058c2e9809f022604040c38e4500fa155c09d409f8ba60e14012804302c6027c0c38e4500fa155c08e813b9faa06c2080ce39136a063c5f8810108e1048e5b885c6822700940218db50c8e044c091821710c5044e6da8bb70ac6175c08a88b9232e2e740108112824700940218e390c1e218c42383e51c4104760218db5176e191c2b19213066a0b12089c0430e4e36a2088c651019626444d741078c8e022a082c417206503de4ca886881a32e2467f8370819b440c06781c6818f193401240b78f5e48dc33d86a716160a0414b80ca815f3ed4602813f051d029e2e9820c813f1754053401f841e340c3538041003d02760128083808602dc038c7070141010e021807106fe0e140888d81022e0cd42b0831100f32b5c51a4071808601860b983850b25016611e821480ab3fbc02a40438086165c021867f00e205fc0ab861f025e1a6c030805880e3010c43f80830cfe187c030800700e1018689e804280b304d42c2807280ab0a0c51c4043804a0154030809f00b201e4021839b0cba1c344cd833d00f710748124079804a015404f8043083a0112021c02500aa010c030809f00b21c3432e8aaf00e202744cd839b00f601e43ad885d02aa04d48a3814c80f7) (q (ReplayFast.packedGroup 6 0x3cf493b813680b7000c32d85d912c22d1202ac0070c3e16140978165012a1a4c2738c6b03da20e460b8c4d0652080a009c0030cb617644b08b3d174a16f467d84930942068403e8013136a12141de80970c662cbc1b682c30e91004e04a86930dd61094681401180ca00240008011002604d40418035800e04bc04a81f703da305a009c0030bb6196c07e8b3d1fca46042de8121089e18dc199810d09160a6c8708727160d00460318008800302440328073006a18d400080090c3e01e406780710022184c2c28fef0b4235f40c48de31086038c06d82b907b61f740094011800602440328073006a18d400080090c3e01e4067807114de292c52d8a0f1822221c5b083d501e6004430c81af00aa016c79e825d0ade1b6a048c06500e601c4041c0030d421c9c29740738006002401a80710cb617644b080f30012196c0328071006a187c02d80730106002430f80cf006a29bc4bb8a4b18220f541868b611d56004421d860f05123cf2041c03500ca002430f807994e6184c69e40738c262d146be4071806a0194004861f1b96184c5258a6d22f629ca01ac065001201c403980350006174c59e8cfb1c8a01f42ab80791afa183c0dd823a80f317f40014035800601c41b28065230200d4300407380e201942428e390006183c86486771af901c604180090c3e01946e586190c2e183c03880790122001c039409180060cb44588a51149e282c52490770d2631344af89fb108a2f5c0fc83cd04ba4a741b386db1442035c0e0822880f3019403c8008810701946e5860f001201c42ef865b167a046c7468f5921620b2203cc00714aa01ce0f68c1080e346040014065a11e0022031c3b30005017609c813480b7289484e8a20808f000c19682210e0a1d644378fb307262f6c0b3818d1b2a01fc21283170fca15e49484045a312000a015cb130005009629b8a0e8033187c60890471495003e00180fd1a9a2e64165911e801300240958169001e04ac0978b1d007e055a004c00f001200640128a59008e1a9c5b0860f0c2629dc608875b006a000c2d58221062a21bc37185a9049d009600c8009004a260c52888ab1521009600c8009001e1ae4012840f1672262c022402592de295459c80cf18a6104407840198012003c00c8a9514b20f5402e800307aa264c40186b9158a28cc5b086170c3230442d5821f143a29a40258055004a276c14787c50f321e5a012c307056e097a00cc009001e00645288025213a29ba012c0f516c1006600480250032018c00180250012003c562802b0033103c00c8c1116c23c3c58e81051ee6099c294919c805700244b7826d14a6288402d876d0ed642ec07840259006002400786b90e5600ac031840f07aa00647f78c1116c225dc0124063801225bc0af8a4a8057003c395880300121ae478789f901261b644a1802b008a304403180650ef900ae00187830d4e2cac59d8803144229242d58a0b0ba2012c30284930ba62fdc2de8cfb04d61f6c04380e11c8900260078009005600fc0b5406994de173c50a401f99b21a2a004c00f003e00ac52c8a77152a00fc54d83d51326057450e88451d5a2d844fb800914d201543cc80d880ab1034601402b801e00ac528867507aa260c01f8a8f108a00644fb886520e622f2015c00f007e003c35c929b00561a6c5fe8b1d1fbe3452015d24f14a6261c0154045881e00aa01ac0030ba633ec5d08045006a1c9a023ca95153e472c54d80c9108621148e48be10d360e8c2f68838808b121c03e86a70f1a06840018c651ae500d600184851c7200d44da403f8d4e00ee5a98002806b31fc597402b96722d8400c8c11163a0096133852913b500662078090801f003c04a812f0d26006409a812b005205947b98fdf02d2061464d8179004a305c23381f7004e1614082803a804f057401580490c562b7a012c007012a04bc64d8179163a2ce45a786931fbe3dcc09a816504ce00942c2810518c231ac41c8797116624ec19488490efe119c03484e709aa3fda012c007012a04bc133875b026a05940ae892b005602d40a681c10346069c08f86350c1e04a40e88c3b009620dc0c981d3075d003e00c800f150a2a34527897f248e29b459c8b610122186c0e5400f8032003c54a8a77132629640138b610eb600dc3b7860f0c262a7c0ae80490169003e00c800f1306294433a8a6f07aa2d84048861b07ba2d3c64d907317a210ca007c6931b3222c462d8fdf001e03a40128037006a484c1ea82b2806b03a46cc80250eb600ac88e80b4805717645fb8219027a1f6c25284a124b20462007c0070d263f7c62d8bd71162366400c8a4b001e03c4494814102ba219c4e383db0862051450581c1034e244441c85cf024a051c05e88a4804f1a4c5a688430c2600963498bd71086211460b83df155a119c12e9123121500660128027012a01dc0148019003e000c0a685d3025e1a4c095816519f6316c7ef81050e0200ac4018b4f1936191c3d781790b7a170456f84930de208c445188390652096c21e8119006a047c2e88950806b1ad46f481a0805704ac097821719ee2e52013c003004a22c42e98cfb17ee006400f802b152a29645468a33143a00fc3498e47153e2d8460880270c1e186430b875b0fb616c42d683db00da11744938e4103fa228c41c8329006a10f404b82470aea3c0453481a10902) (ReplayFast.packedGroup 6 0x1acc0658b7d1085004e0518013012e329c03f803d95122a145468005150d004e051803d194e004c040c08100ff174c03f4081994e2a3454391c7010101fe421860f1e71004e0008ca70146011401a906b036e004c6638a87238e022a01ec0a304a2000403f88430c2e1864422803d150a2a3478789f901263ba201ec8430c32185c307803d01d5037e1c7810e814700dc04bc001008a00d40088c9f0ace1acc06f837701960ec203fc045012e00bc0ac807300fe0c64051404d809a2892079c0450d5a1fa426b80cc81e329bc53b800514e103be5448a910ef6270a076c0450eb605c40888297008614b4073c6b50791001e00380e680070a1400140eb800e2712074c71f00050396597800281c3056c00140df93be000a06ecfb30005036637e800281a7001c0f640d183e2000a066cbcf0005032e65c8002818f340400140c18e66000a05ccf07000502de7fd8002816b33ec00140a9800e03b204fd1070005027600387de81373e0400140978422000a041cd43000501e6899800280eb44dc00140739f7a000a032c00711e9016600388ac80af0d6c001405586d2000a023c36300050116197800280870fc400140418446000a01dc213000500d61c98002804729bc4fc80228057184c30b8977144a29b40218a6e80470fa446c40219a1a29b401180388037000c197821102b2032c00d82810a0a2b4a00cc6510c05004600182130675003e041898a8003000c000837f0022187c00782a5065a00ac00c822110de3ecc0c1818d079a03ec1638059168a442c01080351a2201e201ac00310de3ecc0c68fcf02ce08840c1871b0e3e011c244402190d6000a00cc02b0002003c008861f0082008401a80790ede006201ac00300560084000800f00820cb41bf89e11b96442c307803b1a9e277c65c8167219500ae0078001071e053200cc01900210086001801102fe00dc000800f0082442c34a832d06fe004a007c0110056004430f80010136008401a800f22d2011201ac0010136003c022801102fe08cc01090470c3d004e00183c110890046000837f00260a940088003065a01ca008c0110027000c000837f01361b3c196805500ca08844378fb30152059c0c6803501f63f3c163801300ae12241398667045e2ff488540138006000404d806500aa0dfc110832d17b61b3c00983150d4e365456d884e80cb000c000809b0026027489b913320a6108403a80030002026c009809d226e44cc829842103cd0156001800101360dfc02a822110de1c147d98183056203fc02b809713ba03ea02ac0030002026c009809d226e44cc0328054813b0e3c103409b8d42000a03eca250722283a013c7eb0a162692009c003065a009c000837f00260a94039cda305f2414c66a811516ae01f2009c003002644dc899805580ea414c21040278002009c01482a4808b0e34512402980060be435e402780060004013838f0d420532013c00300520cb4000837f0d42009c38d80451f6608844378e7b126a1aa4151816703060634120924515ca01fc38f90531a42133c13e40278006000435086cf0052009c000838f1416427450740278006001c00086a1006a094402a802714f2027c1c781eb0126282c0b6869308da194c5a7840f07aa05048e781331256068c1d44027804e176488591450431015600186a10b9218d410c802709263b2c8854041871e284a014c00106fe00a201ac38f142900a6001832d0536174c5fb8cfb00820d8407d831704ea08f4120847a80430e3403b401180060004152880105f20efc010905319aa04546e74001800200c402a8029002204ac0b48131025600fc6a28156805301540958029002204c401a811f1daa000437380732206041404788e119362d3c3d7864700ea3af403b814d061a4ae203ac0030726091489981bd0f9a015c1778118806b000402d803480e701540088131025601cc0754011813a200c02a812b0052059400086e7012a05a4008811f19362d3c3d7809b026a07dc2e5807515ba04142c2826318764a1c0ab89010bd61ab417282db05c225e421983af00ee3a4c41a80c117a501d60008055005204ac0b48011023e026c09a85cb169e326c00187af023e05740a68057015e01dc38a8393158244dc89980750f4206e489a40af809619e475389c68137000c02a8029025600445a786470002174c2de84ad013607c202ac055013b016c000405580e6015404e809f806e211466883d5149e1a540eb409d8006000403980371086174c30785b1065a0a1204cc12d1abd0246001809b0ba616b40f8863708b5020e59b8d0c80fb000c1df8f2904962e140778f3a80e7018c00040558002034c01a8427000100d60088055006a03e2038c003065a0e4c38b8ce522660dbc7008c6310890196001832d07261c5c5358ce5218244cc12281910832414c90481b9030208b404c835c80c717bc001405b9962000a02ac00100060cb48a6883c806b02e40004013800609141c9831c80230ffc0004009a29a1f82000c0010022053403280290012004c02a80030262047c2e8812f026a00d40b2861f065a03cc03b8b45041e055c34d927704710156001865b025e174c2de849303ea137c5fb8d5308f5004e0008011029a01940988029025e002430f84b3002604d42e7817d00aa000c0978131096605940798077061a016c107815703ea))) (q (q (ReplayFast.packedGroup 6 0x1c0018077002e002409a814d071e173c70e804b0029006e001800700ee005c0048135005205341c7812b0b9e27e4209886510ce02bc00ac209023d001e00b80030256002409a8029029a00440ab8acf012a30540f1838f0b9e0594000839d04a200545b7886724e6001c36d88ef04ba070c12c400782ca07040d38b5f000d005e001812b001204d4014814d0022055c5678095182a078c2e7816500020e74097823702f22ff47ef8c85163a224c0d488e7002e02fc74e88911e86223c07187c715f617a42d040178006002400881e3025604bc7ef8157159e321458e81a9011e238411b889311f22ff40bc815300ba131a008c003001204d4014814d0256173c04a8165002204c47cf801713f2161488184e70db61e5c00784b3076e02aa00cc6150b41005e0008045000600a40a68095001204d42e7838f0022005c356811100860a5c01387a2802f04c40958165025e085c3498ce71fbe08141178851081201440e180e3024a04241be40118006002409a8029029a0e3c2e7809502ca0004401803b0b0a139c008812f0d5a1f5c4b4811f03ee4a1c00b8077194637e424989230e1600cc1474017800600445dd812e8023000c00481350052053404a85cf000200ec2738585025627e4395838f073a1a4c62d8fdf011e1b643cb883911c2245c48f801100ee051c0328585001602f406180c509f216840ff81250bf6183c2ec8581009d00461288001008a00d4835801102a601ec0438b930fb6005c249857b0b8e15a428481188027074c23c400f8006002409a8585005205342e7809502ca07dc0ff928701b609dc0a440098006000400480130032003c0bb845d0c3e02ec04840198026000c0048131025600640ab81710436351400a81aa8033018c009c003012a0024009866d0001004e097813100020e7409582171f3e2ce45cb8ce710c61024449822f10a2239c7a18235008a159c1be400980020214001812b0026014c2e9800100122fdc01187e3002e4324126841b0625005620480748027006c0008085011a000e0008003002a0282007c61f008a1ab407987e9019a08fc61180b908460072001c0290042000c007802d002a1be40098613005d004e00980150df2008430780290412194400c852b0c0e058c00f402f80fa29dc536804d14e500b600980030002011401a824500f201d4835807b0812005c25787911ade00dc3d7886500e20262010c015006e000c4228d0d0df205ec01086170c260f9c53b8a71004b02b412e4021802a00dc01480130006356468686f9108a008430d817b004a0f9c12e88e5051e248c30788030412006404c84ed005a284c5148a8714be37e42ce90150452066421686c0805b00a4000839d23f200b434a873f1602074c5f6402d942e28b40ee8a62804b005400986f90c1e000438a86510032242490287e305d22492001c015006e210c3078013000201140018f5880473d6406385d3016a014c014800117ee246c58a8017039a12b46758823083603447618ce2802b00046838013802a00040508023002a187c00980290e56009415288b1005a210c42286170c32184c5398a0f14da29bc51283e7189a305c57e8271051e0f6c60084bd0f2e22dc2e881c1015100b60149141005a376c3b78054804b000403f80d30029008e84780158026008c01b8ca7004a00f48f8884302f622c45eb86c309aa0a3c12e8919005648dc93483bb005e24f420984111602005454b402b94662a5454f922b1535009601180370026009401c802b108500e60128023194e00dc040402f805e02b45474025804600dc01280290072210c3078845194e1944024802117a6298c6ec808a808f00a403640258046329c01b88431162009401ccca7006e2a145468a87238e041c6424025908a163c01c402380521cac0118207008e00940cb85cf0059009601280478046000402281110ca203b402182971086039c307852d0502006403782ae8047006c39580131162011c0158843108e0ae4034802d14ee008c5364069802600a4015884710860ae445883e900aa01a4017806da0ae29da034c02900d101560148abc805700ac5f44047800200ee0ac811100860a5c04f402f93f2236200dc001003600962e980b5000200a40228e6d01c2353c068401b808a00bc0ac80730632027c140829704f5004e000801b0142004c00d861f0e5605fc0128613007600b62c2861300020e74423859f07d20f9c0168fed1086149c0368475123e23247db844101ed00ee0148ddb0b9e31c450940258026006c0bf861f000225dc539914114da279c53780cf18e21864138884517ae31341e6825d0db6065491280888037004c128801b006e329c012880301e200f48f888430d8a0fa41f3861b013a075439a4025803600dc009825100520004022803500f641ac00b8845079a22c437c80250c1e184c0db86030c0e141c08181610076015200dc029003622c41038013032e173c0008045006a01ec83580170a7e011c30985851fde210c74888250572468c29389f904ba03bc7cf86da808f00d483582810c1e03b442140258052028c507401b8036200c0098251005200040228035012e22c401280a31fda3fbc06b83cd008d028e53b8a6d01be29ba04bc001006a41ac022807b00520bb431a401b80360002009c0a30026025c0508000812f000403fc045107a) (ReplayFast.packedGroup 4 0x1a6c58e8fdf08261b6c3cb89f71086211430d878e801b003c001803f002200a450e814115362a5434d858f008e264c000839d0026184c2c28fed1086026c58f80db13ee0a4401a8059121a28cc00681d522fa076c59385488023163c40180030002004c00186b90c2616147f7904713c60ae40a080110b9e3a44293802513b500460148a150022285a009c045193e46ec35482a302c2035405b87a50026036402b87f4802703040748bc7051900463e18010801f001c0018001001e29bc53b8cdf23a6218c3758647085d003e00180290002087c2e9800e8023024c121400f816a09ac3d282f10c6e01040418fd301c9001e01f8003800e00c4003800100060282004c5850b9e0eda001c003012a001c0088131025e004c00480d3189900260018007002204c4014814d001204d42e780170c3e217c04a816500020e7436d8797002a003c03384b300d5005e04a80d304e100562dc80b3044e232430a80b0802700040ca922512e900460008085000f000c04a8001073a04ac0088157159e001c09881df043605dc11a9207186e49dc0094007800602540048135005205340088157182a173c0b28803000e01dc05f801704ba038c00a85850031005e401801b002e000c0958009026a00440ab8acf012a22f436d84dd07fe047a00ac0291006)) (q (ReplayFast.packedGroup 3 0x1a6c5fe8ecb163a3f7c209808f0db21c044708917001e161458f81db00b2054c00580db0186405424d400f8006003401f801300010036001805b000a04bc095800702ae05e402f40058006016c0068003007e005400291cb005600444224005800600fc1dd9269246e005c00c80051316003a00cc4110282000c01f8001152e261c60280a511222f0464f4015800600fc0068001073a006400a8993152a472c54d8a9f0192210c8e480a715a2033c0528619063500560068003007e005400cc0f114e500560068003007e49a432385d30029005e5478a911a2210ac8974015800606740004011879a0372007cacf0282) (ReplayFast.packedGroup 2 0x2000c00380a08007001402d8002800b00140978029029a003409a812b00061ae4000839d0126002c09882170456081401f815703ea07bc34d92770a9e224c47388f91e86377c3a08061088e0024604400b800a04bc0958003001a04d4014814d012600041ce803f02ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2431407 : (runProg 6 (evenMask 217) (s2431407,get4 s2431407 0) p2431407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h48 h52 h58 h59 h60 h61 h64 h91 h105 h107 h112 h122 h125 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2431407 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z856,Z4012,Z856,Z856⟩,(R Z1529 u96 96),Z2317⟩,⟨⟨(R u7 Z285 7),(R u112 Z3304 112),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1013,Z4138,Z1013,Z1013⟩,Z1730,(R u112 Z2473 112)⟩,⟨⟨Z468,Z3606,Z468,Z468⟩,Z1163,Z1883,Z2639⟩,⟨⟨(R u70 Z664 70),Z3926,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1386 32),(R u112 Z2054 112),Z2778⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2899,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z4034,Z886,Z886⟩,Z1575,(R Z2353 u48 48)⟩,⟨⟨(R u71 Z313 71),Z3376,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z4167,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u107 Z1774 107),(R u57 Z2505 57)⟩,⟨⟨Z540,Z3689,Z540,Z540⟩,(R u57 Z1223 57),(R u6 Z1920 6),(R Z2694 u124 124)⟩,⟨⟨(R u7 Z700 7),Z3944,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1430,(R (R Z2140 u58 58) u170 170),Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3178,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z929 91),Z4058,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u1 Z1647 1),Z2372⟩,⟨⟨(R u1 Z379 1),Z3427,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1091 70),(R Z1821 u164 164),Z2560⟩,⟨⟨Z579,Z3816,Z579,Z579⟩,Z1271,(R u7 Z1962 7),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u32 Z745 32),Z3968,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1475,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z2815⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3231,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z979,Z4107,Z979,Z979⟩,Z1696,(R u107 Z2419 107)⟩,⟨⟨Z433,Z3505,Z433,Z433⟩,(R u7 Z1126 7),Z1846,(R Z2591 u122 122)⟩,⟨⟨Z625,Z3902,Z625,Z625⟩,(R Z1317 u122 122),(R u71 Z2000 71),Z2756⟩,⟨⟨(R u1 Z811 1),Z3988,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1492 32),(R u112 Z2262 112),Z2838⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2869,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,Z4016,Z866,Z866⟩,Z1534,(R Z2326 u125 125)⟩,⟨⟨(R u7 Z294 7),Z3319,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1027 u5 5),Z4149,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1741,(R u112 Z2484 112)⟩,⟨⟨Z474,Z3635,Z474,Z474⟩,Z1176,Z1890,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z673 70),Z3930,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u60 Z1390 60),(R u57 Z2074 57),Z2783⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2907,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z895,Z4041,Z895,Z895⟩,(R Z1584 u96 96),(R u112 Z2358 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3384,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1063 6),(R u107 Z1780 107),(R u121 Z2522 121)⟩,⟨⟨(R Z552 u140 140),Z3742,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u57 Z1235 57),(R u6 Z1925 6),(R Z2699 u124 124)⟩,⟨⟨(R u7 Z706 7),Z3948,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1451 u61 61) u157 157),Z2158,Z2803⟩⟩,⟨⟨⟨Z141,(R (R (R Z3183 u58 58) u61 61) u190 190),Z141,Z141⟩,⟨Z937,Z4078,Z937,Z937⟩,(R u1 Z1655 1),Z2396⟩,⟨⟨(R u65 Z396 65),Z3446,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1099 70),(R (R Z1825 u52 52) u164 164),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z596,Z3824,Z596,Z596⟩,Z1286,(R u7 Z1971 7),Z2733⟩,⟨⟨(R u112 Z772 112),Z3972,(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1479 u125 125),Z2223,Z2820⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z989,Z4112,Z989,Z989⟩,Z1704,Z2424⟩,⟨⟨Z442,Z3521,Z442,Z442⟩,(R Z1132 u151 151),Z1850,Z2610⟩,⟨⟨Z633,Z3906,Z633,Z633⟩,(R Z1321 u122 122),Z2005,Z2760⟩,⟨⟨(R u65 Z826 65),Z3994,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1497 32),Z2278,Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z4023,Z872,Z872⟩,(R u32 Z1543 32),Z2334⟩,⟨⟨(R u71 Z301 71),Z3327,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1034,Z4154,Z1034,Z1034⟩,Z1745,Z2488⟩,⟨⟨(R u91 Z506 91),Z3645,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1190,(R Z1901 u69 69),Z2677⟩,⟨⟨(R u70 Z679 70),Z3936,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u60 Z1395 60),Z2121,Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2911,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,Z4046,Z902,Z902⟩,(R u32 Z1601 32),Z2362⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3390,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1071 6),Z1795,(R u121 Z2529 121)⟩,⟨⟨Z563,Z3749,Z563,Z563⟩,(R u121 Z1251 121),(R u70 Z1941 70),Z2704⟩,⟨⟨(R u71 Z721 71),Z3956,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1457,(R (R Z2166 u105 105) u122 122),Z2807⟩⟩,⟨⟨⟨Z164,Z3204,Z164,Z164⟩,⟨Z951,Z4084,Z951,Z951⟩,(R u65 Z1673 65),(R u112 (R u107 Z2409 107) 112)⟩,⟨⟨(R u65 Z408 65),Z3475,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1105,Z1831,Z2571⟩,⟨⟨Z609,Z3868,Z609,Z609⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1977 7),(R Z2747 u125 125)⟩,⟨⟨(R u1 Z795 1),Z3978,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1483 32),(R u60 Z2243 60),Z2829⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3258 u123 123) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z995,Z4118,Z995,Z995⟩,Z1715,(R u112 Z2464 112)⟩,⟨⟨Z451,Z3546,Z451,Z451⟩,(R u71 Z1146 71),Z1863,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z644 6),Z3912,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1362 91),Z2023,Z2765⟩,⟨⟨(R u65 Z834 65),Z4002,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1512,Z2287,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2892,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z4028,Z878,Z878⟩,(R Z1560 u27 27),Z2339⟩,⟨⟨(R u71 Z309 71),Z3353,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1041,Z4160,Z1041,Z1041⟩,Z1758,(R u57 Z2497 57)⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3661,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,(R Z1210 u96 96),(R u6 Z1912 6),Z2685⟩,⟨⟨(R u7 Z691 7),Z3940,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1415,Z2130,Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z924 u27 27),Z4052,(R Z924 u27 27),(R Z924 u27 27)⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),(R u112 Z2367 112)⟩,⟨⟨(R u1 Z370 1),Z3417,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1077 6),Z1804,Z2541⟩,⟨⟨Z574,Z3757,Z574,Z574⟩,(R u121 (R u91 Z1258 91) 121),(R u70 Z1950 70),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u71 Z729 71),Z3962,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1465,(R u107 Z2205 107),Z2811⟩⟩,⟨⟨⟨Z190,(R Z3208 u125 125),Z190,Z190⟩,⟨(R (R Z973 u52 52) u148 148),Z4089,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u65 Z1685 65),(R u112 (R u107 Z2413 107) 112)⟩,⟨⟨Z424,Z3495,Z424,Z424⟩,(R u7 Z1118 7),Z1837,Z2583⟩,⟨⟨Z616,Z3898,Z616,Z616⟩,Z1301,(R u71 Z1993 71),(R Z2752 u125 125)⟩,⟨⟨(R u1 Z804 1),Z3982,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1487,(R u112 (R u107 Z2254 107) 112),Z2834⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3263 u123 123) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1001,Z4133,Z1001,Z1001⟩,Z1722,(R u112 Z2468 112)⟩,⟨⟨Z459,Z3557,Z459,Z459⟩,(R u71 Z1153 71),(R Z1875 u5 5),Z2626⟩,⟨⟨(R u6 Z651 6),Z3918,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R u91 Z1372 91) u123 123),Z2043,Z2770⟩,⟨⟨Z845,Z4006,Z845,Z845⟩,Z1517,(R (R Z2301 u61 61) u173 173),Z2854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2859,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z858,Z4013,Z858,Z858⟩,(R Z1530 u96 96),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 Z286 7),(R (R Z3312 u96 96) u124 124),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1019,Z4139,Z1019,Z1019⟩,Z1731,(R u112 Z2478 112)⟩,⟨⟨Z469,Z3613,Z469,Z469⟩,(R u32 Z1168 32),Z1884,(R Z2641 u123 123)⟩,⟨⟨(R u70 Z667 70),Z3927,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1387 32),Z2060,Z2780⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2902,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z4036,Z889,Z889⟩,Z1576,(R Z2355 u48 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3378,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1053 u69 69),Z1775,(R u57 Z2506 57)⟩,⟨⟨(R Z548 u140 140),Z3690,(R Z548 u140 140),(R Z548 u140 140)⟩,(R u57 Z1225 57),(R u6 Z1921 6),(R Z2695 u124 124)⟩,⟨⟨(R u7 Z701 7),Z3945,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1433,(R (R Z2141 u58 58) u170 170),Z2800⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z931,Z4059,Z931,Z931⟩,(R u1 Z1649 1),Z2374⟩,⟨⟨(R u1 Z382 1),Z3441,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1093 70),(R (R Z1822 u52 52) u164 164),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z580,Z3817,Z580,Z580⟩,Z1274,(R u7 Z1965 7),Z2729⟩,⟨⟨(R u32 Z751 32),Z3969,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1476 u125 125),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z2817⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z981,Z4108,Z981,Z981⟩,Z1698,(R u107 Z2420 107)⟩,⟨⟨Z434,Z3506,Z434,Z434⟩,(R u7 Z1127 7),Z1847,(R Z2592 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3903,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1318 u122 122),(R u71 Z2002 71),Z2757⟩,⟨⟨(R Z814 u145 145),Z3991,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u32 Z1493 32),Z2264,Z2839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,Z4018,Z868,Z868⟩,(R u32 Z1536 32),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 Z295 7),Z3320,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1028 u5 5),Z4151,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1742,(R u112 Z2485 112)⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3641,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,(R u32 Z1178 32),Z1892,(R Z2646 u123 123)⟩,⟨⟨(R u70 Z674 70),Z3931,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u60 Z1391 60),(R u57 Z2081 57),Z2784⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2908,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z896,Z4042,Z896,Z896⟩,(R u32 Z1589 32),(R u112 Z2359 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3385,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1065 6),(R u107 Z1783 107),(R u121 Z2523 121)⟩,⟨⟨(R Z553 u140 140),Z3743,(R Z553 u140 140),(R Z553 u140 140)⟩,(R Z1237 u27 27),(R u70 Z1935 70),Z2700⟩,⟨⟨(R u71 Z714 71),Z3951,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1452 u61 61) u157 157),Z2161,Z2804⟩⟩,⟨⟨⟨Z161,Z3198,Z161,Z161⟩,⟨(R u91 Z939 91),Z4079,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u1 Z1656 1),Z2398⟩,⟨⟨(R u65 Z399 65),Z3469,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1100 70),Z1826,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z599,Z3825,Z599,Z599⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1973 7),Z2738⟩,⟨⟨(R u112 Z778 112),Z3975,(R u112 Z778 112),(R u112 Z778 112)⟩,(R Z1480 u125 125),(R u60 Z2237 60),Z2821⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3246,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z990,Z4114,Z990,Z990⟩,Z1705,(R u107 Z2425 107)⟩,⟨⟨Z443,Z3522,Z443,Z443⟩,(R u71 Z1139 71),Z1851,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z638 6),Z3907,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1354 91),Z2011,Z2761⟩,⟨⟨(R u65 Z828 65),Z3997,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1499,Z2280,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z4025,Z873,Z873⟩,(R u32 Z1544 32),Z2335⟩,⟨⟨(R u71 Z302 71),Z3328,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1035,Z4156,Z1035,Z1035⟩,Z1746,(R u57 Z2490 57)⟩,⟨⟨(R u107 Z507 107),Z3647,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1193,(R Z1902 u69 69),Z2679⟩,⟨⟨Z682,Z3937,Z682,Z682⟩,(R u91 Z1403 91),Z2122,Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2926 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z905,Z4047,Z905,Z905⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2363⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3412,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1073 6),Z1799,(R u121 Z2531 121)⟩,⟨⟨Z564,Z3753,Z564,Z564⟩,(R u121 Z1252 121),(R u70 Z1944 70),Z2706⟩,⟨⟨(R u71 Z723 71),Z3957,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1459,(R (R Z2167 u105 105) u122 122),Z2808⟩⟩,⟨⟨⟨Z187,(R (R Z3205 u122 122) u125 125),Z187,Z187⟩,⟨Z952,Z4085,Z952,Z952⟩,(R u65 Z1676 65),(R u112 Z2410 112)⟩,⟨⟨(R u65 Z411 65),Z3488,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1110,Z1832,Z2573⟩,⟨⟨Z610,Z3895,Z610,Z610⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1978 7),(R Z2748 u125 125)⟩,⟨⟨(R u1 Z798 1),Z3979,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1484 32),(R u112 (R u107 Z2250 107) 112),Z2830⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3259 u123 123) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z998,Z4119,Z998,Z998⟩,Z1716,(R u112 Z2465 112)⟩,⟨⟨Z453,Z3550,Z453,Z453⟩,(R u71 Z1148 71),Z1866,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z647 6),Z3915,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1365 91),(R Z2033 u48 48),Z2766⟩,⟨⟨(R u65 Z835 65),Z4003,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1513,Z2289,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2893,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z4030,Z880,Z880⟩,(R u91 Z1571 91),Z2346⟩,⟨⟨(R u71 Z310 71),Z3372,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1043,Z4161,Z1043,Z1043⟩,(R Z1768 u43 43),(R u57 Z2499 57)⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3663,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,(R Z1213 u96 96),(R u6 Z1914 6),Z2686⟩,⟨⟨(R u7 Z694 7),Z3941,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1427 u96 96) u124 124),Z2132,Z2793⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z2943 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z4054,Z925,Z925⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),(R u112 Z2368 112)⟩,⟨⟨(R u1 Z373 1),Z3422,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1079 u150 150),Z1806,Z2547⟩,⟨⟨Z575,Z3810,Z575,Z575⟩,(R u121 Z1260 121),(R u70 Z1951 70),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u71 Z730 71),Z3965,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1466,(R u107 Z2214 107),Z2812⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3209 u122 122) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z975 u52 52) u148 148),Z4102,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R Z1687 u105 105),(R u112 (R u107 Z2414 107) 112)⟩,⟨⟨Z425,Z3498,Z425,Z425⟩,(R u7 Z1120 7),Z1839,Z2586⟩,⟨⟨Z618,Z3899,Z618,Z618⟩,Z1307,(R u71 Z1994 71),Z2753⟩,⟨⟨(R u1 Z806 1),Z3983,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1488,(R u112 (R u107 Z2256 107) 112),Z2835⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3292,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1002,Z4134,Z1002,Z1002⟩,Z1724,(R u112 Z2469 112)⟩,⟨⟨Z460,Z3559,Z460,Z460⟩,(R u71 Z1155 71),(R Z1876 u5 5),Z2627⟩,⟨⟨(R u6 Z653 6),Z3921,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R u91 Z1373 91) u123 123),(R u112 Z2045 112),Z2771⟩,⟨⟨Z847,Z4007,Z847,Z847⟩,Z1525,(R (R Z2302 u61 61) u173 173),Z2855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2862,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z860,Z4014,Z860,Z860⟩,(R Z1531 u96 96),(R Z2324 u105 105)⟩,⟨⟨(R u7 Z287 7),Z3317,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1022,Z4147,Z1022,Z1022⟩,Z1733,(R u112 Z2482 112)⟩,⟨⟨Z472,Z3632,Z472,Z472⟩,(R u32 Z1172 32),Z1886,(R Z2642 u123 123)⟩,⟨⟨(R u70 Z668 70),Z3928,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u60 (R u32 Z1388 32) 60),(R u57 Z2070 57),Z2781⟩⟩,⟨⟨⟨Z35,Z2903,Z35,Z35⟩,⟨Z892,Z4037,Z892,Z892⟩,(R u91 Z1578 91),(R u112 Z2356 112)⟩,⟨⟨Z315,Z3380,Z315,Z315⟩,(R Z1055 u69 69),(R u107 Z1777 107),(R u121 Z2516 121)⟩,⟨⟨(R Z550 u140 140),Z3691,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u57 Z1226 57),(R u6 Z1923 6),(R Z2697 u124 124)⟩,⟨⟨(R u7 Z703 7),Z3946,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1439,(R (R Z2142 u58 58) u170 170),Z2801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z933 91),Z4061,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u1 Z1650 1),Z2380⟩,⟨⟨(R u1 Z385 1),Z3443,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1095 70),(R (R Z1823 u52 52) u164 164),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z586,Z3818,Z586,Z586⟩,Z1275,(R u7 Z1967 7),Z2730⟩,⟨⟨(R Z761 u48 48),Z3970,(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1477 u125 125),(R (R u107 Z2221 107) u123 123),Z2818⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z983,Z4109,Z983,Z983⟩,Z1699,(R u107 Z2421 107)⟩,⟨⟨Z437,Z3517,Z437,Z437⟩,(R u7 Z1129 7),Z1848,(R Z2593 u122 122)⟩,⟨⟨(R Z628 u69 69),Z3904,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1319 u122 122),(R u71 Z2003 71),Z2758⟩,⟨⟨(R u65 Z821 65),Z3992,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1494 32),(R u112 Z2267 112),Z2840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z870,Z4020,Z870,Z870⟩,(R u32 Z1537 32),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 Z296 7),Z3321,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1031,Z4152,Z1031,Z1031⟩,Z1743,(R u112 Z2486 112)⟩,⟨⟨(R u91 Z503 91),Z3642,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u32 Z1181 32),Z1895,Z2674⟩,⟨⟨(R u70 Z676 70),Z3932,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u60 (R u32 Z1393 32) 60),(R u57 Z2083 57),Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2909,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z897,Z4043,Z897,Z897⟩,(R u32 Z1590 32),Z2360⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3386,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1067 6),(R u107 Z1786 107),(R u121 Z2525 121)⟩,⟨⟨Z554,Z3745,Z554,Z554⟩,(R u121 (R u91 Z1246 91) 121),(R u70 Z1938 70),Z2701⟩,⟨⟨(R u71 Z717 71),Z3952,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2164 u105 105) u122 122),Z2805⟩⟩,⟨⟨⟨Z162,Z3199,Z162,Z162⟩,⟨(R u91 Z942 91),Z4081,(R u91 Z942 91),(R u91 Z942 91)⟩,(R Z1661 u161 161),(R (R Z2404 u43 43) u48 48)⟩,⟨⟨(R u65 Z402 65),Z3470,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1102 70),Z1828,Z2568⟩,⟨⟨(R Z601 u5 5),Z3854,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1974 7),Z2739⟩,⟨⟨(R Z786 u96 96),Z3976,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1481,Z2238,Z2823⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3247,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z992,Z4116,Z992,Z992⟩,Z1707,(R u107 Z2427 107)⟩,⟨⟨Z446,Z3524,Z446,Z446⟩,(R u71 Z1142 71),Z1852,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z641 6),Z3908,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1356 91),Z2014,Z2762⟩,⟨⟨(R u65 Z830 65),Z3998,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,Z2281,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2890,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z4026,Z875,Z875⟩,Z1549,Z2336⟩,⟨⟨(R u71 Z303 71),Z3351,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1037,Z4157,Z1037,Z1037⟩,Z1749,(R u57 Z2493 57)⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3649,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,Z1196,Z1905,Z2680⟩,⟨⟨Z686,Z3938,Z686,Z686⟩,(R u91 Z1404 91),Z2124,Z2790⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2927 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z911,Z4049,Z911,Z911⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2365⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3413,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1074 6),Z1800,(R u121 Z2532 121)⟩,⟨⟨Z565,Z3754,Z565,Z565⟩,(R u121 (R u91 Z1255 91) 121),(R u70 Z1947 70),Z2707⟩,⟨⟨(R u71 Z726 71),Z3958,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1460,(R (R Z2168 u105 105) u122 122),Z2809⟩⟩,⟨⟨⟨Z188,(R (R Z3206 u122 122) u125 125),Z188,Z188⟩,⟨Z957,Z4086,Z957,Z957⟩,(R u65 Z1679 65),(R u112 Z2411 112)⟩,⟨⟨(R Z417 u105 105),Z3489,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u7 Z1113 7),Z1833,Z2579⟩,⟨⟨Z612,Z3896,Z612,Z612⟩,Z1296,(R u71 Z1988 71),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z800 1),Z3980,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1485 32),(R u107 Z2251 107),Z2832⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3260 u123 123) u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z999,Z4121,Z999,Z999⟩,Z1718,(R u112 Z2466 112)⟩,⟨⟨Z454,Z3553,Z454,Z454⟩,(R u71 Z1150 71),Z1869,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u6 Z648 6),Z3916,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R u91 Z1370 91) u123 123),(R Z2035 u48 48),Z2767⟩,⟨⟨(R u65 Z837 65),Z4004,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1514,(R (R Z2297 u61 61) u173 173),Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2896,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z4031,Z882,Z882⟩,(R u91 Z1572 91),Z2348⟩,⟨⟨(R u71 Z311 71),Z3373,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1045,Z4163,Z1045,Z1045⟩,(R Z1771 u43 43),(R u57 Z2502 57)⟩,⟨⟨Z527,Z3668,Z527,Z527⟩,(R Z1215 u96 96),(R u6 Z1915 6),Z2689⟩,⟨⟨(R u7 Z695 7),Z3942,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1428,Z2135,Z2794⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z926 91),Z4056,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1640,(R u112 Z2369 112)⟩,⟨⟨(R u1 Z376 1),Z3424,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1086 70),Z1812,Z2548⟩,⟨⟨Z577,Z3811,Z577,Z577⟩,(R u121 Z1261 121),Z1952,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u71 Z732 71),Z3966,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1468,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z2813⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3210 u122 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R (R Z976 u52 52) u148 148),Z4104,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1693,(R u112 (R u107 Z2415 107) 112)⟩,⟨⟨Z428,Z3500,Z428,Z428⟩,(R u7 Z1122 7),Z1841,(R Z2588 u122 122)⟩,⟨⟨Z619,Z3900,Z619,Z619⟩,Z1312,(R u71 Z1997 71),Z2754⟩,⟨⟨(R u1 Z808 1),Z3984,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1490,(R u107 Z2258 107),Z2836⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u112 Z3293 112),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1003,Z4135,Z1003,Z1003⟩,Z1725,(R u112 Z2470 112)⟩,⟨⟨Z463,Z3560,Z463,Z463⟩,(R u71 Z1156 71),Z1880,Z2630⟩,⟨⟨(R Z656 u142 142),Z3922,(R Z656 u142 142),(R Z656 u142 142)⟩,(R (R u91 Z1374 91) u123 123),(R u112 Z2048 112),Z2776⟩,⟨⟨Z849,Z4008,Z849,Z849⟩,Z1526,Z2304,Z2856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2863,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z863,Z4015,Z863,Z863⟩,(R Z1533 u96 96),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 Z292 7),Z3318,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1025 u5 5),Z4148,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1736,(R u112 Z2483 112)⟩,⟨⟨Z473,Z3633,Z473,Z473⟩,(R u32 Z1174 32),Z1889,(R Z2644 u123 123)⟩,⟨⟨(R u70 Z670 70),Z3929,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,(R u57 Z2072 57),Z2782⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2906,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,Z4039,Z894,Z894⟩,(R u91 Z1579 91),(R u112 Z2357 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3382,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1057,Z1778,(R u121 Z2519 121)⟩,⟨⟨(R Z551 u140 140),Z3696,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u57 Z1234 57),(R u6 Z1924 6),(R Z2698 u124 124)⟩,⟨⟨(R u7 Z704 7),Z3947,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1450 u61 61) u157 157),(R (R Z2143 u58 58) u170 170),Z2802⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z935 91),Z4062,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u1 Z1653 1),Z2382⟩,⟨⟨(R u1 Z386 1),Z3445,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1097 70),(R (R Z1824 u52 52) u164 164),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z590,Z3823,Z590,Z590⟩,Z1277,(R u7 Z1968 7),Z2732⟩,⟨⟨(R u112 Z769 112),Z3971,(R u112 Z769 112),(R u112 Z769 112)⟩,(R Z1478 u125 125),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2819⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z986,Z4111,Z986,Z986⟩,Z1701,Z2422⟩,⟨⟨Z440,Z3519,Z440,Z440⟩,(R u7 Z1130 7),Z1849,Z2594⟩,⟨⟨(R Z630 u69 69),Z3905,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1320 u122 122),(R u71 Z2004 71),Z2759⟩,⟨⟨(R u65 Z824 65),Z3993,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1496 32),Z2276,Z2841⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2883 u64 64) u184 184),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z871,Z4021,Z871,Z871⟩,(R u32 Z1538 32),Z2329⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3322,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1032,Z4153,Z1032,Z1032⟩,Z1744,(R u112 Z2487 112)⟩,⟨⟨(R u107 Z504 107),Z3644,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1186,(R Z1900 u69 69),Z2676⟩,⟨⟨(R u70 Z677 70),Z3935,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u60 (R u32 Z1394 32) 60),Z2117,Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2910,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z4044,Z898,Z898⟩,(R u32 Z1595 32),Z2361⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3388,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1069 6),(R u107 Z1789 107),(R u121 Z2528 121)⟩,⟨⟨Z556,Z3746,Z556,Z556⟩,(R u121 Z1249 121),(R u70 Z1940 70),Z2703⟩,⟨⟨(R u71 Z720 71),Z3955,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1454 u61 61) u157 157),(R Z2165 u105 105),Z2806⟩⟩,⟨⟨⟨Z163,Z3200,Z163,Z163⟩,⟨Z947,Z4083,Z947,Z947⟩,(R u65 Z1670 65),(R (R Z2407 u43 43) u48 48)⟩,⟨⟨(R u65 Z405 65),Z3472,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1103 70),Z1829,Z2570⟩,⟨⟨(R Z602 u5 5),Z3866,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1976 7),Z2742⟩,⟨⟨Z792,Z3977,Z792,Z792⟩,(R u32 Z1482 32),(R u60 Z2239 60),Z2824⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3257,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z994,Z4117,Z994,Z994⟩,Z1710,(R u112 Z2463 112)⟩,⟨⟨Z450,Z3545,Z450,Z450⟩,(R u71 Z1144 71),Z1860,(R (R Z2617 u52 52) u179 179)⟩,⟨⟨(R u6 Z642 6),Z3911,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1360 91),Z2017,Z2764⟩,⟨⟨(R u65 Z832 65),Z4001,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1506,Z2283,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2891,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z4027,Z876,Z876⟩,Z1550,Z2337⟩,⟨⟨(R u71 Z308 71),Z3352,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1039,Z4158,Z1039,Z1039⟩,Z1752,(R u57 Z2496 57)⟩,⟨⟨(R u107 Z513 107),Z3651,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1202,(R u6 Z1909 6),Z2683⟩,⟨⟨(R u7 Z688 7),Z3939,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1409 91),Z2126,Z2791⟩⟩,⟨⟨⟨Z88,(R u57 Z2928 57),Z88,Z88⟩,⟨(R Z919 u27 27),Z4051,(R Z919 u27 27),(R Z919 u27 27)⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),(R u112 Z2366 112)⟩,⟨⟨Z368,Z3415,Z368,Z368⟩,(R u6 Z1076 6),Z1803,Z2537⟩,⟨⟨Z569,Z3756,Z569,Z569⟩,(R u121 (R u91 Z1257 91) 121),(R u70 Z1949 70),Z2713⟩,⟨⟨(R u71 Z727 71),Z3961,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1462,(R u107 Z2203 107),Z2810⟩⟩,⟨⟨⟨Z189,(R (R Z3207 u122 122) u125 125),Z189,Z189⟩,⟨Z963,Z4088,Z963,Z963⟩,(R u65 Z1682 65),(R u112 Z2412 112)⟩,⟨⟨Z421,Z3491,Z421,Z421⟩,(R u7 Z1116 7),Z1834,Z2580⟩,⟨⟨Z613,Z3897,Z613,Z613⟩,Z1300,(R u71 Z1991 71),(R Z2751 u125 125)⟩,⟨⟨(R u1 Z802 1),Z3981,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1486,(R u107 Z2253 107),Z2833⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3261 u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1000,Z4122,Z1000,Z1000⟩,Z1721,(R u112 Z2467 112)⟩,⟨⟨Z457,Z3555,Z457,Z457⟩,(R u71 Z1152 71),(R Z1874 u5 5),Z2623⟩,⟨⟨(R u6 Z650 6),Z3917,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u91 Z1371 91) u123 123),(R u112 Z2042 112),Z2768⟩,⟨⟨Z840,Z4005,Z840,Z840⟩,Z1516,(R (R Z2299 u61 61) u173 173),Z2853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2897,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z4032,Z884,Z884⟩,(R u91 Z1573 91),(R Z2351 u48 48)⟩,⟨⟨(R u71 Z312 71),Z3375,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1048,Z4164,Z1048,Z1048⟩,(R Z1772 u43 43),(R u57 Z2503 57)⟩,⟨⟨Z538,Z3670,Z538,Z538⟩,Z1216,(R u6 Z1918 6),Z2692⟩,⟨⟨(R u7 Z697 7),Z3943,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1429,(R (R Z2138 u58 58) u170 170),Z2796⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3158,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z4057,Z928,Z928⟩,(R u1 Z1644 1),(R u112 Z2371 112)⟩,⟨⟨(R u1 Z377 1),Z3425,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1089 70),(R (R Z1820 u52 52) u164 164),Z2551⟩,⟨⟨Z578,Z3813,Z578,Z578⟩,Z1269,Z1958,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z739,Z3967,Z739,Z739⟩,Z1471,(R u107 (R Z2218 u105 105) 107),Z2814⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3211,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z977 u52 52) u148 148),Z4106,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1695,(R u112 Z2416 112)⟩,⟨⟨Z431,Z3501,Z431,Z431⟩,(R u7 Z1124 7),Z1842,(R Z2589 u122 122)⟩,⟨⟨Z622,Z3901,Z622,Z622⟩,Z1316,(R u71 Z1999 71),Z2755⟩,⟨⟨(R u1 Z809 1),Z3987,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1491,(R u112 Z2260 112),Z2837⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u112 Z3298 112),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1004,Z4136,Z1004,Z1004⟩,Z1727,(R u112 Z2471 112)⟩,⟨⟨Z466,Z3602,Z466,Z466⟩,Z1158,Z1881,Z2633⟩,⟨⟨(R u70 Z661 70),Z3925,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1375,(R u112 Z2051 112),Z2777⟩,⟨⟨Z854,Z4011,Z854,Z854⟩,(R Z1528 u96 96),Z2311,Z2857⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2431407 ok2431407)
