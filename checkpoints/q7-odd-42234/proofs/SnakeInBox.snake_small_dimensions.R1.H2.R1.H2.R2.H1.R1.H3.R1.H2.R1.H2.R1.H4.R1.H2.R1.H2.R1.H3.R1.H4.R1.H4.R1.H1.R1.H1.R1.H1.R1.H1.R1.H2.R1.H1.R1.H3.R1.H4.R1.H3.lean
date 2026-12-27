import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2472424 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 139104127639781) (lf 548869) (lf 548869)) (node (lf 99517413499043) (lf 3293515) (lf 99517413499043) (lf 99517413499043)) (lf 16980091053) (lf 136904298930329)) (node (node (lf 1302673) (lf 132507057856689) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 3539315) (lf 129204361732267) (lf 129204361732267)) (lf 125908377182403) (lf 9298167940976811278492)) (node (node (lf 1253527) (lf 901214) (lf 1253527) (lf 1253527)) (node (lf 11879702697) (lf 15436144742) (lf 11879702697) (lf 11879702697)) (lf 6241787981) (lf 15504007331)) (node (node (lf 14832345237) (lf 3490077) (lf 14832345237) (lf 14832345237)) (node (lf 12416622745) (lf 128654940913716) (lf 12416622745) (lf 12416622745)) (lf 1728659) (lf 15638257893))) (node (node (node (lf 1597603) (lf 9298226494919463764140) (lf 1597603) (lf 1597603)) (node (lf 10846892702916925472774) (lf 3178841) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12819341497) (lf 121510733439179)) (node (node (lf 1319057) (lf 2056403) (lf 1319057) (lf 1319057)) (node (lf 4094009387) (lf 139269) (lf 4094009387) (lf 4094009387)) (lf 15503777987) (lf 14967070879)) (node (node (lf 84122774184073) (lf 3162371) (lf 84122774184073) (lf 84122774184073)) (node (lf 12148170915) (lf 12483436602) (lf 12148170915) (lf 12148170915)) (lf 8707854109071898132676) (lf 13134568226422339960868)) (node (node (lf 14966579355) (lf 3309863) (lf 14966579355) (lf 14966579355)) (node (lf 16711622809) (lf 126458065109076) (lf 16711622809) (lf 16711622809)) (lf 12544200349672429617172) (lf 16175145129))) (node (node (node (lf 1237127) (lf 110620845065368920025317422) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 3375461) (lf 26940786663433) (lf 26940786663433)) (lf 1153025970829459632) (lf 53332555816989)) (node (node (lf 29138736029715) (lf 140754200363192) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906349229) (lf 15301640197) (lf 15906349229) (lf 15906349229)) (lf 1044953874766020804) (lf 123710025212065)) (node (node (lf 10404224882845128286226) (lf 3178761) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608782356) (lf 16644186232) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14966972615) (lf 61029808365607)) (node (node (lf 15100813465) (lf 3375413) (lf 15100813465) (lf 15100813465)) (node (lf 103916399648923) (lf 136354475212896) (lf 103916399648923) (lf 103916399648923)) (lf 14967005335) (lf 130307900137643))) (node (node (node (lf 1417361) (lf 62129856946225) (lf 1417361) (lf 1417361)) (node (lf 128105521225897) (lf 3309933) (lf 128105521225897) (lf 128105521225897)) (lf 15235342531) (lf 123709890977949)) (node (node (lf 117110136283283) (lf 1711436585126035516) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 10201653272) (lf 16040468655) (lf 16040468655)) (lf 120410282221763) (lf 6913040483)) (node (node (lf 1946378261) (lf 3326223) (lf 1946378261) (lf 1946378261)) (node (lf 12819259543) (lf 102265856147496) (lf 12819259543) (lf 12819259543)) (lf 132506252353741) (lf 1071984270166769830)) (node (node (lf 15235080355) (lf 3244351) (lf 15235080355) (lf 15235080355)) (node (lf 68723570860061) (lf 138555109113976) (lf 68723570860061) (lf 68723570860061)) (lf 16711885013) (lf 59930565189709)))) (node (node (node (node (lf 286739) (lf 139104127639725) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 3211601) (lf 125905692598437) (lf 125905692598437)) (lf 9298010295745849426076) (lf 52233044189211)) (node (node (lf 1433735) (lf 132506789224625) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 3219847) (lf 102816082649251) (lf 102816082649251)) (lf 125908377247941) (lf 6510338139)) (node (node (lf 1302679) (lf 7382745150) (lf 1302679) (lf 1302679)) (node (lf 132503030833321) (lf 16107233392) (lf 132503030833321) (lf 132503030833321)) (lf 7315628109) (lf 1876069)) (node (node (lf 4228128799) (lf 3211553) (lf 4228128799) (lf 4228128799)) (node (lf 2039993) (lf 116560715481146) (lf 2039993) (lf 2039993)) (lf 48933972369477) (lf 132506789404841))) (node (node (node (lf 172037) (lf 7584211051) (lf 172037) (lf 172037)) (node (lf 127004935774371) (lf 3440987) (lf 127004935774371) (lf 127004935774371)) (lf 12819308705) (lf 122610245001371)) (node (node (lf 1812111379) (lf 1728691) (lf 1812111379) (lf 1812111379)) (node (lf 7315234853) (lf 10201636888) (lf 7315234853) (lf 7315234853)) (lf 15637995717) (lf 53332690051153)) (node (node (lf 6789122479188201341064) (lf 3227907) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466515) (lf 14630920282) (lf 1466515) (lf 1466515)) (lf 6375989323) (lf 130307497681093)) (node (node (lf 1318945) (lf 3457321) (lf 1318945) (lf 1318945)) (node (lf 34638710399003) (lf 138552693194836) (lf 34638710399003) (lf 34638710399003)) (lf 121510599237781) (lf 61030211084363))) (node (node (node (lf 9739988966106397196292) (lf 132507192058063) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 31338833158153) (lf 3506533) (lf 31338833158153) (lf 31338833158153)) (lf 1153024871049330848) (lf 68725718605853)) (node (node (lf 46732801122323) (lf 1153058409375531192) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719399) (lf 15704342533) (lf 3288719399) (lf 3288719399)) (lf 1044953874766020744) (lf 123710025113761)) (node (node (lf 102814874558611) (lf 3326217) (lf 102814874558611) (lf 102814874558611)) (node (lf 99517816152213) (lf 98966247473176) (lf 99517816152213) (lf 99517816152213)) (lf 1712209) (lf 13208364209916567142438)) (node (node (lf 2885984291) (lf 3506485) (lf 2885984291) (lf 2885984291)) (node (lf 102816351084699) (lf 131956697071716) (lf 102816351084699) (lf 102816351084699)) (lf 118761350283414) (lf 9224444023324234498250))) (node (node (node (lf 1679493) (lf 13577312605488510992432) (lf 1679493) (lf 1679493)) (node (lf 8560118005452542083208) (lf 3342703) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 46734412128323) (lf 139103053766861)) (node (node (lf 117110136348821) (lf 139105067180221) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226791) (lf 12080701492) (lf 12819226791) (lf 12819226791)) (lf 129206509461699) (lf 7181492323)) (node (node (lf 4093878293) (lf 3162391) (lf 4093878293) (lf 4093878293)) (node (lf 104465954128022) (lf 125355600674856) (lf 104465954128022) (lf 104465954128022)) (lf 6107603027) (lf 66527500755045)) (node (node (lf 1351717) (lf 3547567) (lf 1351717) (lf 1351717)) (lf 12685107381) (lf 15101272217) (lf 68727060930661)))) (node (node (node (node (lf 1204357) (lf 139104396091597) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 3277139) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1432179320012783646) (lf 12765570287955625000986)) (node (node (lf 1695919) (lf 9445818464107209818288) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 3441021) (lf 837765199746654370) (lf 837765199746654370)) (lf 13893165251) (lf 6376087583)) (node (node (lf 31338296188949) (lf 141304224686305) (lf 31338296188949) (lf 31338296188949)) (node (lf 1466419) (lf 16912539772) (lf 1466419) (lf 1466419)) (lf 14832738507) (lf 59930162520101)) (node (node (lf 6375858207) (lf 3424547) (lf 6375858207) (lf 6375858207)) (node (lf 12416622761) (lf 126456320278586) (lf 12416622761) (lf 12416622761)) (lf 46734814781461) (lf 136905372803301))) (node (node (node (lf 1220741) (lf 7584210991) (lf 1220741) (lf 1220741)) (node (lf 11745419427) (lf 3375457) (lf 11745419427) (lf 11745419427)) (lf 17248542881) (lf 9224371956933029675162)) (node (node (lf 3422773267) (lf 8121024600) (lf 3422773267) (lf 3422773267)) (node (lf 11611234469) (lf 12080685108) (lf 11611234469) (lf 11611234469)) (lf 14027382921) (lf 12986944728738600517712)) (node (node (lf 7969822190145161576584) (lf 3326211) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538930286643) (lf 15302008932) (lf 33538930286643) (lf 33538930286643)) (lf 7449862223) (lf 130307497435301)) (node (node (lf 10625473221738958618640) (lf 3195179) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 34638576050203) (lf 128657491050586) (lf 34638576050203) (lf 34638576050203)) (lf 990910679573217428) (lf 58830516477995))) (node (node (node (lf 237585) (lf 1080995317913796814) (lf 237585) (lf 237585)) (node (lf 89464347790445215167578120) (lf 3424615) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 6644342851) (lf 68725987057741)) (node (node (lf 46732801187861) (lf 16846250203) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243499) (lf 16643981317) (lf 4228243499) (lf 4228243499)) (lf 58829979623499) (lf 141302345474209)) (node (node (lf 120407194820755) (lf 3260685) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163571364) (lf 123155503644696) (lf 846777897163571364) (lf 846777897163571364)) (lf 12396644407632502292496) (lf 131407277777095)) (node (node (lf 6644129827) (lf 3227961) (lf 6644129827) (lf 6644129827)) (node (lf 9224227824150619963546) (lf 131956831289446) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 66526963769429) (lf 9224435015574619766954))) (node (node (node (lf 918828892453732484) (lf 13577312604388730732592) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827026571307) (lf 3457393) (lf 58827026571307) (lf 58827026571307)) (lf 11953868503918561476612) (lf 123709890928797)) (node (node (lf 7822230220957683957892) (lf 139104127525053) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450033) (lf 14228185172) (lf 1450033) (lf 1450033)) (lf 1053955576194228418) (lf 7181459491)) (node (node (lf 10805813403) (lf 3408153) (lf 10805813403) (lf 10805813403)) (node (lf 1515577) (lf 136350717116456) (lf 1515577) (lf 1515577)) (lf 6107586579) (lf 66527500754985)) (node (node (lf 29140078370853) (lf 3342661) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665325) (lf 15101272277) (lf 68727060930605)))) (node (node (node (node (lf 1335431) (lf 9298240007368016167116) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 3424597) (lf 1368103) (lf 1368103)) (lf 1564847) (lf 122610379350227)) (node (node (lf 270353) (lf 811059) (lf 270353) (lf 270353)) (node (lf 1053944579064422562) (lf 3383707) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15503843527) (lf 123710025195679)) (node (node (lf 84628054252200188107210772) (lf 17249018097) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3959840803) (lf 11275477032) (lf 3959840803) (lf 3959840803)) (lf 15906513101) (lf 13134568226422340206660)) (node (node (lf 12819112095) (lf 3227941) (lf 12819112095) (lf 12819112095)) (node (lf 136901614280873) (lf 138550948364346) (lf 136901614280873) (lf 136901614280873)) (lf 12544200349672429731908) (lf 136904835899561))) (node (node (node (lf 188423) (lf 7449960527) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 3514795) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12685025441) (lf 1810525)) (node (node (lf 14161191059) (lf 66527433523256) (lf 14161191059) (lf 14161191059)) (node (lf 12685025453) (lf 14630469637) (lf 12685025453) (lf 12685025453)) (lf 15638077637) (lf 12986944727638820388896)) (node (node (lf 32437539397651) (lf 3482023) (lf 32437539397651) (lf 32437539397651)) (node (lf 33538661834773) (lf 15704662122) (lf 33538661834773) (lf 33538661834773)) (lf 16040730831) (lf 1062975421309026468)) (node (node (lf 123705863954585) (lf 3457325) (lf 123705863954585) (lf 123705863954585)) (node (lf 11584825526706189451290) (lf 125359358771296) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 14564352151) (lf 138004750246123))) (node (node (node (lf 630813) (lf 1076488969238724782) (lf 630813) (lf 630813)) (node (lf 97318121824421) (lf 3359083) (lf 97318121824421) (lf 97318121824421)) (lf 13356277955) (lf 105180088500219139439820828)) (node (node (lf 99516071190675) (lf 2072701) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 139271) (lf 7449600047) (lf 7449600047)) (lf 12175328513094859710530) (lf 9445746397716005126304)) (node (node (lf 981871590655615122) (lf 3211535) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163456660) (lf 131951596797976) (lf 846777897163456660) (lf 846777897163456660)) (lf 16174948559) (lf 131407143297191)) (node (node (lf 12013838499) (lf 3440955) (lf 12013838499) (lf 12013838499)) (node (lf 33539064504365) (lf 136355146301546) (lf 33539064504365) (lf 33539064504365)) (lf 1549304248486494232) (lf 68727060930667))) (node (node (node (lf 253959) (lf 141303419363561) (lf 253959) (lf 253959)) (node (lf 58827831861283) (lf 3391859) (lf 58827831861283) (lf 58827831861283)) (lf 14295802051) (lf 139103053717661)) (node (node (lf 10268893331) (lf 9445872513899808129212) (lf 10268893331) (lf 10268893331)) (node (lf 11216124826914795126800) (lf 15033491552) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 5167996997) (lf 15369789635)) (node (node (lf 10805813397) (lf 3195163) (lf 10805813397) (lf 10805813397)) (node (lf 66524279021593) (lf 119858847760436) (lf 66524279021593) (lf 66524279021593)) (lf 14295916739) (lf 66528037642281)) (node (node (lf 88255274378863047984037892) (lf 3162443) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021021) (lf 14564368537) (lf 132507057873125))))) (node (node (node (node (node (lf 155655) (lf 130307900350669) (lf 155655) (lf 155655)) (node (lf 125905692565667) (lf 3342667) (lf 125905692565667) (lf 125905692565667)) (lf 16980091037) (lf 16711884953)) (node (node (lf 1433745) (lf 141303419347121) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 3252619) (lf 102815948431523) (lf 102815948431523)) (lf 14295867589) (lf 9298154428528259072156)) (node (node (lf 10671546515) (lf 901182) (lf 10671546515) (lf 10671546515)) (node (lf 132503030849705) (lf 15704342535) (lf 132503030849705) (lf 132503030849705)) (lf 7315529805) (lf 15772442819)) (node (node (lf 14832607389) (lf 3522845) (lf 14832607389) (lf 14832607389)) (node (lf 16711622837) (lf 131953475846196) (lf 16711622837) (lf 16711622837)) (lf 14698569923) (lf 128108608659625))) (node (node (node (lf 873787397950718084) (lf 9298240007367613317292) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10847144907794593103878) (lf 3277145) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12819341489) (lf 121510733439131)) (node (node (lf 1450129) (lf 2056371) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 1187845) (lf 7315234859) (lf 7315234859)) (lf 15503843527) (lf 1008928926708908190)) (node (node (lf 101715094462613) (lf 3187075) (lf 101715094462613) (lf 101715094462613)) (node (lf 12148170899) (lf 14227767313) (lf 12148170899) (lf 12148170899)) (lf 1695823) (lf 130307766132963)) (node (node (lf 12819095703) (lf 3326247) (lf 12819095703) (lf 12819095703)) (node (lf 136901614182553) (lf 128657088397396) (lf 136901614182553) (lf 136901614182553)) (lf 121510330785989) (lf 16712016041))) (node (node (node (lf 1368199) (lf 132507192090855) (lf 1368199) (lf 1368199)) (node (lf 31338833174537) (lf 3391845) (lf 31338833174537) (lf 31338833174537)) (lf 1153025970829459616) (lf 68725718605909)) (node (node (lf 46730922074131) (lf 140754200232120) (lf 46730922074131) (lf 46730922074131)) (node (lf 8707709976289488486564) (lf 15301910628) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 972891882010476680) (lf 123710025179345)) (node (node (lf 10404368998033204142098) (lf 3211529) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363446580124630417428) (lf 16912449553) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040714439) (lf 13208364209916567371846)) (node (node (lf 8264866511433774596240) (lf 3391797) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 103916399583387) (lf 138553498501216) (lf 103916399583387) (lf 103916399583387)) (lf 14966907031) (lf 131407411962059))) (node (node (node (lf 1679505) (lf 62129856913489) (lf 1679505) (lf 1679505)) (node (lf 6789194545579406164104) (lf 3342701) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14161633475) (lf 121510733455565)) (node (node (lf 99516339658901) (lf 141304224768237) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745452199) (lf 11274616839) (lf 11745452199) (lf 11745452199)) (lf 129206375243971) (lf 7181475939)) (node (node (lf 6241361947) (lf 3178773) (lf 6241361947) (lf 6241361947)) (node (lf 12013854871) (lf 116559507521576) (lf 12013854871) (lf 12013854871)) (lf 16175079633) (lf 1071983720075411622)) (node (node (lf 12013887651) (lf 3277119) (lf 12013887651) (lf 12013887651)) (lf 68723570810925) (lf 14564368537) (lf 59930565189677)))) (node (node (node (node (lf 548883) (lf 139104396091621) (lf 548883) (lf 548883)) (node (lf 125906229469349) (lf 3244369) (lf 125906229469349) (lf 125906229469349)) (lf 1564735) (lf 51133398278171)) (node (node (lf 1695879) (lf 9445818464107210014928) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 3375485) (lf 129204361715875) (lf 129204361715875)) (lf 8412670172895966150788) (lf 6510338127)) (node (node (lf 1253401) (lf 141304224751857) (lf 1253401) (lf 1253401)) (node (lf 16174686381) (lf 16643981319) (lf 16174686381) (lf 16174686381)) (lf 100344827939109294114947140) (lf 59930430972003)) (node (node (lf 6375612447) (lf 3244321) (lf 6375612447) (lf 6375612447)) (node (lf 12416524441) (lf 119859250413626) (lf 12416524441) (lf 12416524441)) (lf 48933972369429) (lf 16712016103))) (node (node (node (lf 303109) (lf 7584211047) (lf 303109) (lf 303109)) (node (lf 11745435815) (lf 3277149) (lf 11745435815) (lf 11745435815)) (lf 17248542905) (lf 120410684874907)) (node (node (lf 3422724115) (lf 137454121795762) (lf 3422724115) (lf 3422724115)) (node (lf 7315365933) (lf 11274616837) (lf 7315365933) (lf 7315365933)) (lf 13356277897) (lf 53332690051105)) (node (node (lf 7969714099905612644488) (lf 3260675) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550824099) (lf 15033171985) (lf 12550824099) (lf 12550824099)) (lf 7449731147) (lf 130307766132933)) (node (node (lf 53328528793629) (lf 3506473) (lf 53328528793629) (lf 53328528793629)) (node (lf 33539064487979) (lf 123159932829786) (lf 33539064487979) (lf 33539064487979)) (lf 119311307415701) (lf 59930565173291))) (node (node (node (lf 9740061023700435124228) (lf 132507192058031) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57728185999397) (lf 3539301) (lf 57728185999397) (lf 57728185999397)) (lf 1597507) (lf 53332555767885)) (node (node (lf 29139004497941) (lf 16980599019) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 15704563818) (lf 4228259887) (lf 4228259887)) (lf 1044953874766004360) (lf 141302345490593)) (node (node (lf 120407060603027) (lf 3178765) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916265447573) (lf 102264782405656) (lf 103916265447573) (lf 103916265447573)) (lf 53331750412365) (lf 13208364209366475784230)) (node (node (lf 6644080675) (lf 3522869) (lf 6644080675) (lf 6644080675)) (node (lf 7010609527555859234970) (lf 136354743648356) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 122060287819926) (lf 9224444023324234498218))) (node (node (node (lf 1417373) (lf 111225344864161882050265136) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123400) (lf 3375473) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55530505150531) (lf 139103053766813)) (node (node (lf 6641530511650192507012) (lf 139105067049149) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452263) (lf 12482723847) (lf 16040452263) (lf 16040452263)) (lf 129207314800843) (lf 6913024067)) (node (node (lf 6241361941) (lf 3227927) (lf 6241361941) (lf 6241361941)) (node (lf 101167016493206) (lf 126455112319016) (lf 101167016493206) (lf 101167016493206)) (lf 5704933443) (lf 57731273498665)) (node (node (lf 29139809902627) (lf 3178821) (lf 29139809902627) (lf 29139809902627)) (lf 12685107373) (lf 2040025) (lf 62129722662989)))) (node (node (node (node (lf 1335429) (lf 139104396091565) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 3342675) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1564859) (lf 12765570287955624935450)) (node (node (lf 927837191354318982) (lf 9445818464106941382832) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 3473789) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1630403) (lf 12913153249393756454942)) (node (node (lf 48929945329673) (lf 17249050865) (lf 48929945329673) (lf 48929945329673)) (node (lf 3959857203) (lf 10200743953) (lf 3959857203) (lf 3959857203)) (lf 15906480331) (lf 59930430971941)) (node (node (lf 86441664369572614550798358) (lf 3457315) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416622745) (lf 128655343566906) (lf 12416622745) (lf 12416622745)) (lf 51133264076869) (lf 16175145189))) (node (node (node (lf 1351813) (lf 7449960551) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 3408225) (lf 127005338427555) (lf 127005338427555)) (lf 12685090993) (lf 9224371956933029609626)) (node (node (lf 5570256915) (lf 8121024568) (lf 5570256915) (lf 5570256915)) (node (lf 12684992683) (lf 12483338298) (lf 12684992683) (lf 12684992683)) (lf 15638143175) (lf 12986944728738600517664)) (node (node (lf 7969822190145161560200) (lf 3350935) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339638579237) (lf 15435874321) (lf 31339638579237) (lf 31339638579237)) (lf 14027448523) (lf 1062977070778040516)) (node (node (lf 10625756950164884652048) (lf 3244331) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11584834534455804051498) (lf 131956025983066) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 972894631594852500) (lf 13355938164705535475786))) (node (node (node (lf 368657) (lf 1080995317913796782) (lf 368657) (lf 368657)) (node (lf 89464347826474012186542088) (lf 3457383) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 5033746499) (lf 68725987057693)) (node (node (lf 83417800140907063963435012) (lf 16846250171) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468971) (lf 16644087928) (lf 7449468971) (lf 7449468971)) (lf 58829979639883) (lf 9445746397716005191888)) (node (node (lf 120409073901723) (lf 3293453) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163571348) (lf 125354526933016) (lf 846777897163571348) (lf 846777897163571348)) (lf 12396716465226540220432) (lf 131407277777063)) (node (node (lf 87650737709102135901454371) (lf 3277113) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 9224218816401005428890) (lf 136354877866086) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 53332287332377) (lf 9224444022773874507946))) (node (node (node (lf 253969) (lf 141303419363565) (lf 253969) (lf 253969)) (node (lf 32438613270563) (lf 3482023) (lf 32438613270563) (lf 32438613270563)) (lf 11953940561512599404548) (lf 139103322218701)) (node (node (lf 7822230220957885309060) (lf 1153060609606910172) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62125695688745) (lf 14630469639) (lf 62125695688745) (lf 62125695688745)) (lf 1053962173263995074) (lf 106993846205060452603936802)) (node (node (lf 10537361557) (lf 3424537) (lf 10537361557) (lf 10537361557)) (node (lf 31339638497305) (lf 138549740404776) (lf 31339638497305) (lf 31339638497305)) (lf 12470404363979179180050) (lf 66528037642341)) (node (node (lf 55528357437477) (lf 3211591) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665309) (lf 136904298930389) (lf 68726792429645)))) (node (node (node (node (lf 1597575) (lf 9298240007368016167084) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 3473749) (lf 56627600613411) (lf 56627600613411)) (lf 1564831) (lf 122610379350219)) (node (node (lf 401425) (lf 679987) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 1105925) (lf 1417261) (lf 1417261)) (lf 1892551) (lf 15101321423)) (node (node (lf 84628054252196339615170568) (lf 17249018081) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3959840787) (lf 12080021521) (lf 3959840787) (lf 3959840787)) (lf 14832738501) (lf 13134568226422340206628)) (node (node (lf 14966595743) (lf 3309861) (lf 14966595743) (lf 14966595743)) (node (lf 136901614280857) (lf 119860995244116) (lf 136901614280857) (lf 136901614280857)) (lf 12544200349672429731860) (lf 15638241449))) (node (node (node (lf 319495) (lf 7449960495) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 3195235) (lf 1384489) (lf 1384489)) (lf 17248526513) (lf 53332555817045)) (node (node (lf 10403111059) (lf 141303956185305) (lf 10403111059) (lf 10403111059)) (node (lf 15906250925) (lf 14630821978) (lf 15906250925) (lf 15906250925)) (lf 15638143173) (lf 123710025212121)) (node (node (lf 50031738724379) (lf 3514795) (lf 50031738724379) (lf 50031738724379)) (node (lf 29140480991253) (lf 16107044881) (lf 29140480991253) (lf 29140480991253)) (lf 13893198023) (lf 1062977070777794724)) (node (node (lf 15100813471) (lf 3211569) (lf 15100813471) (lf 15100813471)) (node (lf 11584834533905444192282) (lf 126458870415456) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14967054535) (lf 131407546245323))) (node (node (node (lf 630829) (lf 1974385) (lf 630829) (lf 630829)) (node (lf 97318121808009) (lf 3391851) (lf 97318121808009) (lf 97318121808009)) (lf 13624713411) (lf 123709890978005)) (node (node (lf 117108257235091) (lf 208915598770268) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702699) (lf 1187847) (lf 11879702699) (lf 11879702699)) (lf 113813212455107) (lf 9445746397715736690848)) (node (node (lf 981886983952629915) (lf 3244303) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416606359) (lf 136349643374616) (lf 12416606359) (lf 12416606359)) (lf 132506252353743) (lf 1071984270166999238)) (node (node (lf 15235063971) (lf 3506491) (lf 15235063971) (lf 15235063971)) (node (lf 33539064504349) (lf 138554169589866) (lf 33539064504349) (lf 33539064504349)) (lf 1549304248956297240) (lf 62129722712141))) (node (node (node (lf 385055) (lf 132507192074417) (lf 385055) (lf 385055)) (node (lf 10994520702001000833058) (lf 3424627) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15369543875) (lf 9298167940976811344076)) (node (node (lf 10268893331) (lf 1139548160517701820) (lf 10268893331) (lf 10268893331)) (node (lf 11216124826914660876304) (lf 15301640199) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 6241755211) (lf 15369789603)) (node (node (lf 12684894365) (lf 3244315) (lf 12684894365) (lf 12684894365)) (node (lf 1405189058262794264) (lf 123157382692916) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 14295916691) (lf 13282196226605860044900)) (node (node (lf 95119098552483) (lf 3195211) (lf 95119098552483) (lf 95119098552483)) (lf 12685058221) (lf 136903762026649) (lf 139104396091627))))) (node (node (node (node (node (lf 286727) (lf 130307900350637) (lf 286727) (lf 286727)) (node (lf 125906229436579) (lf 3457357) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971885) (lf 1794139)) (node (node (lf 1695889) (lf 132507057660081) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 3449251) (lf 129204227498147) (lf 129204227498147)) (lf 15369609413) (lf 9298167940976408625308)) (node (node (lf 10671546515) (lf 770110) (lf 10671546515) (lf 10671546515)) (node (lf 16174686383) (lf 15704580202) (lf 16174686383) (lf 16174686383)) (lf 6241755205) (lf 15772442787)) (node (node (lf 8117414157133615939732) (lf 3408159) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1515689) (lf 136351522422836) (lf 1515689) (lf 1515689)) (lf 14698569875) (lf 136905372803303))) (node (node (node (lf 1089541) (lf 1957999) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 3359067) (lf 96218610196643) (lf 96218610196643)) (lf 12819341473) (lf 121510733373595)) (node (node (lf 1712273) (lf 1859795) (lf 1712273) (lf 1712273)) (node (lf 7315267629) (lf 1187973) (lf 7315267629) (lf 7315267629)) (lf 14027382981) (lf 1843297)) (node (node (lf 119307817394327) (lf 3195139) (lf 119307817394327) (lf 119307817394327)) (node (lf 1532083) (lf 14228267092) (lf 1532083) (lf 1532083)) (lf 6376005711) (lf 128108474425541)) (node (node (lf 14966579351) (lf 3408169) (lf 14966579351) (lf 14966579351)) (node (lf 1531963) (lf 131955623329876) (lf 1531963) (lf 1531963)) (lf 121510330785941) (lf 9150666052579048063144))) (node (node (node (lf 1630343) (lf 132507192090831) (lf 1630343) (lf 1630343)) (node (lf 31339370061861) (lf 3424613) (lf 31339370061861) (lf 31339370061861)) (lf 1153025970829394080) (lf 51133398294557)) (node (node (lf 29139004465171) (lf 136904768684216) (lf 29139004465171) (lf 29139004465171)) (node (lf 1433647) (lf 15435874309) (lf 1433647) (lf 1433647)) (lf 1044949476048404616) (lf 123710025179297)) (node (node (lf 102815008792731) (lf 3227913) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464594523139899412) (lf 16912621692) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040845519) (lf 13208364209916567371814)) (node (node (lf 1335331) (lf 3424565) (lf 1335331) (lf 1335331)) (node (lf 105015911276715) (lf 126459138850916) (lf 105015911276715) (lf 105015911276715)) (lf 122060287918278) (lf 131407411765419))) (node (node (node (lf 1286277) (lf 62129856716849) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034123428) (lf 3285391) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8338874188302428700867) (lf 139103053766869)) (node (node (lf 117108525703317) (lf 141304224768221) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226795) (lf 11275395112) (lf 12819226795) (lf 12819226795)) (lf 129207314784459) (lf 6778806339)) (node (node (lf 2214830101) (lf 3227925) (lf 2214830101) (lf 2214830101)) (node (lf 12819161239) (lf 119858042454056) (lf 12819161239) (lf 12819161239)) (lf 8855446076609906966672) (lf 1908841)) (node (node (lf 15235113123) (lf 3309887) (lf 15235113123) (lf 15235113123)) (lf 68723570810909) (lf 1843417) (lf 68726792478797)))) (node (node (node (node (lf 548899) (lf 132507057823949) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 3342673) (lf 125906229502117) (lf 125906229502117)) (lf 4228341807) (lf 52232909905995)) (node (node (lf 1433759) (lf 9445818464107210014896) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 3391869) (lf 129205167055019) (lf 129205167055019)) (lf 1630279) (lf 6510338079)) (node (node (lf 48932092846103) (lf 141304224751841) (lf 48932092846103) (lf 48932092846103)) (node (lf 16174686377) (lf 16644104312) (lf 16174686377) (lf 16174686377)) (lf 14027432139) (lf 57731139264581)) (node (node (lf 4228112411) (lf 3277089) (lf 4228112411) (lf 4228112411)) (node (lf 16711622825) (lf 123157785346106) (lf 16711622825) (lf 16711622825)) (lf 51132995625029) (lf 136904835915945))) (node (node (node (lf 565253) (lf 62129856897071) (lf 565253) (lf 565253)) (node (lf 127005338443943) (lf 3318163) (lf 127005338443943) (lf 127005338443943)) (lf 12819243169) (lf 9224371956933029675210)) (node (node (lf 5570207763) (lf 2039929) (lf 5570207763) (lf 5570207763)) (node (lf 90673421238059478307651620) (lf 11275378728) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14564335815) (lf 53332690018385)) (node (node (lf 7969822190145161576596) (lf 3285391) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550824083) (lf 15033573472) (lf 12550824083) (lf 12550824083)) (lf 6375989319) (lf 130307766132901)) (node (node (lf 53328528793625) (lf 3522857) (lf 53328528793625) (lf 53328528793625)) (node (lf 34638576115755) (lf 125358956118106) (lf 34638576115755) (lf 34638576115755)) (lf 121510330671253) (lf 61030076801099))) (node (node (node (lf 11342651529) (lf 131407411994831) (lf 11342651529) (lf 11342651529)) (node (lf 89462576903014139050622984) (lf 3359079) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4765294659) (lf 68725987057749)) (node (node (lf 46731190542357) (lf 16980599003) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 16107044869) (lf 7449485359) (lf 7449485359)) (lf 1663051) (lf 123709890961569)) (node (node (lf 120409073885339) (lf 3195149) (lf 120409073885339) (lf 120409073885339)) (node (lf 103915996881045) (lf 116558433779736) (lf 103915996881045) (lf 103915996881045)) (lf 62128917192783) (lf 128108608643271)) (node (node (lf 2886000675) (lf 3178809) (lf 2886000675) (lf 2886000675)) (node (lf 9224227824150620029098) (lf 138553766936676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 122059885166742) (lf 8781713157805590528170))) (node (node (node (lf 1679517) (lf 13577312605488510795824) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034107016) (lf 3408241) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042021443) (lf 123709890928845)) (node (node (lf 7822122132367603810436) (lf 141304224653533) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040583343) (lf 12483354682) (lf 16040583343) (lf 16040583343)) (lf 129207314768067) (lf 6913024035)) (node (node (lf 6241624093) (lf 3277079) (lf 6241624093) (lf 6241624093)) (node (lf 104465954029718) (lf 128654135607336) (lf 104465954029718) (lf 104465954029718)) (lf 5704933395) (lf 66528037642343)) (node (node (lf 55528088969251) (lf 3195205) (lf 55528088969251) (lf 55528088969251)) (lf 12685107357) (lf 1777817) (lf 62129722662957)))) (node (node (node (node (lf 1597573) (lf 139104127590605) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 3375445) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12819325103) (lf 12765561280206010400794)) (node (node (lf 1187857) (lf 9445818463007429755056) (lf 1187857) (lf 1187857)) (node (lf 1053944579064430763) (lf 3506557) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15503777987) (lf 15101321435)) (node (node (lf 48930482233353) (lf 17249050849) (lf 48930482233353) (lf 48930482233353)) (node (lf 3557187619) (lf 10201735192) (lf 3557187619) (lf 3557187619)) (lf 14027432133) (lf 57731139018789)) (node (node (lf 10805829787) (lf 3522851) (lf 10805829787) (lf 10805829787)) (node (lf 16711622837) (lf 131953878499386) (lf 16711622837) (lf 16711622837)) (lf 51133264076821) (lf 132506789388457))) (node (node (node (lf 1613957) (lf 61030076833871) (lf 1613957) (lf 1613957)) (node (lf 15503515811) (lf 3440993) (lf 15503515811) (lf 15503515811)) (lf 12685090977) (lf 9224362949183415074970)) (node (node (lf 10134659219) (lf 8120893496) (lf 10134659219) (lf 10134659219)) (node (lf 15906218155) (lf 14227767301) (lf 15906218155) (lf 15906218155)) (lf 14564253833) (lf 12986944728738600452128)) (node (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (node (lf 31339638579221) (lf 15436226662) (lf 31339638579221) (lf 31339638579221)) (lf 14027448519) (lf 1062977070778040484)) (node (node (lf 10805829789) (lf 3260715) (lf 10805829789) (lf 10805829789)) (node (lf 11584834534455804051482) (lf 136354072559706) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 990909030104334484) (lf 13355938164705535475754))) (node (node (node (lf 630801) (lf 1080995317913600174) (lf 630801) (lf 630801)) (node (lf 89464347826477860678582280) (lf 3539303) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 5570617411) (lf 68725718556749)) (node (node (lf 83418980732527781374738436) (lf 16846119099) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243495) (lf 16912449541) (lf 4228243495) (lf 4228243495)) (lf 58829979607107) (lf 8302034753247350751392)) (node (node (lf 120409073868947) (lf 3326221) (lf 120409073868947) (lf 120409073868947)) (node (lf 828761849185206420) (lf 126454038577176) (lf 828761849185206420) (lf 828761849185206420)) (lf 14027448525) (lf 131407143526599)) (node (node (lf 11208532131) (lf 3359035) (lf 11208532131) (lf 11208532131)) (node (lf 9224227823600260169882) (lf 138553901154406) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 66526426865689) (lf 1941613))) (node (node (node (lf 385041) (lf 132507192107217) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 3539313) (lf 58827831877675) (lf 58827831877675)) (lf 11953940565910645915652) (lf 139103322218653)) (node (node (lf 1237015) (lf 1153060609606910140) (lf 1237015) (lf 1237015)) (node (lf 62125695672361) (lf 14630838362) (lf 62125695672361) (lf 62125695672361)) (lf 1679437) (lf 15504023779)) (node (node (lf 12684861595) (lf 3490073) (lf 12684861595) (lf 12684861595)) (node (lf 66524279119913) (lf 102266661453876) (lf 66524279119913) (lf 66524279119913)) (lf 1745107) (lf 62129454227497)) (node (node (lf 55528894308389) (lf 3227975) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021045) (lf 123709622493337) (lf 68726792429613)))) (node (node (node (node (lf 1335443) (lf 8855504637150434525356) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 3490133) (lf 56628003282983) (lf 56628003282983)) (lf 12819325103) (lf 138003676373211)) (node (node (lf 663569) (lf 203416228479026) (lf 663569) (lf 663569)) (node (lf 3288703019) (lf 1089543) (lf 3288703019) (lf 3288703019)) (lf 13893165251) (lf 15101321375)) (node (node (lf 84628054252200188107210760) (lf 17248952545) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1482931) (lf 12080783412) (lf 1482931) (lf 1482931)) (lf 15906480325) (lf 13134550210374361710628)) (node (node (lf 10671579287) (lf 3211559) (lf 10671579287) (lf 10671579287)) (node (lf 12416524441) (lf 123159530176596) (lf 12416524441) (lf 12416524441)) (lf 12544182333624451366932) (lf 16712081641))) (node (node (node (lf 581639) (lf 7449927759) (lf 581639) (lf 581639)) (node (lf 31338833174565) (lf 3309923) (lf 31338833174565) (lf 31338833174565)) (lf 17248526497) (lf 53332555817037)) (node (node (lf 7748434236364146507923) (lf 141303956185273) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992677) (lf 15033171973) (lf 12684992677) (lf 12684992677)) (lf 15638143185) (lf 123710025212113)) (node (node (lf 50031738740763) (lf 3547567) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339638464533) (lf 16107315312) (lf 31339638464533) (lf 31339638464533)) (lf 14966972619) (lf 1892455)) (node (node (lf 10805813401) (lf 3244337) (lf 10805813401) (lf 10805813401)) (node (lf 105016045559987) (lf 128657893703776) (lf 105016045559987) (lf 105016045559987)) (lf 14967054487) (lf 131407546245291))) (node (node (node (lf 9887797121271134814212) (lf 62129856946281) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289445) (lf 3441003) (lf 128104984289445) (lf 128104984289445)) (lf 15235326147) (lf 123709890977997)) (node (node (lf 99516339626131) (lf 208915598770236) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 1187975) (lf 11879702695) (lf 11879702695)) (lf 120410416455883) (lf 9445746396616225063072)) (node (node (lf 1286173) (lf 3260687) (lf 1286173) (lf 1286173)) (node (lf 12819308711) (lf 138548666662936) (lf 12819308711) (lf 12819308711)) (lf 15101206733) (lf 1071984270166999206)) (node (node (lf 11476983971) (lf 3522875) (lf 11476983971) (lf 11476983971)) (node (lf 68723570860085) (lf 136355548954736) (lf 68723570860085) (lf 68723570860085)) (lf 15101272277) (lf 62129722712109))) (node (node (node (lf 647199) (lf 141303419347177) (lf 647199) (lf 647199)) (node (lf 10994736874783114616866) (lf 3473779) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111747289283) (lf 8265136760400524181660)) (node (node (lf 10671562903) (lf 1153060608667254972) (lf 10671562903) (lf 10671562903)) (node (lf 11879702701) (lf 15301927012) (lf 11879702701) (lf 11879702701)) (lf 7315497035) (lf 15772475619)) (node (node (lf 14832378013) (lf 3277083) (lf 14832378013) (lf 14832378013)) (node (lf 1515701) (lf 125356405981236) (lf 1515701) (lf 1515701)) (lf 1794259) (lf 132506789404901)) (node (node (lf 99517145063587) (lf 3244363) (lf 99517145063587) (lf 99517145063587)) (lf 12685058205) (lf 16711950553) (lf 132507057873101))))) (node (node (node (node (node (lf 548871) (lf 139104127639757) (lf 548871) (lf 548871)) (node (lf 99517413531813) (lf 3178833) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971869) (lf 52233044189259)) (node (node (lf 1302663) (lf 141303419314353) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 3187075) (lf 129205167038635) (lf 129205167038635)) (lf 15369674949) (lf 1826911)) (node (node (lf 1237139) (lf 7382745150) (lf 1237139) (lf 1237139)) (node (lf 11879686313) (lf 16107044871) (lf 11879686313) (lf 11879686313)) (lf 7315497029) (lf 8634112179769926238370)) (node (node (lf 1302559) (lf 3178785) (lf 1302559) (lf 1302559)) (node (lf 1515673) (lf 138550545711156) (lf 1515673) (lf 1515673)) (lf 1744981) (lf 16175145191))) (node (node (node (lf 73733) (lf 62129856929895) (lf 73733) (lf 73733)) (node (lf 11342766243) (lf 3391835) (lf 11342766243) (lf 11342766243)) (lf 17248542909) (lf 122610245066907)) (node (node (lf 1204243) (lf 1859763) (lf 1204243) (lf 1204243)) (node (lf 4094009381) (lf 10200743941) (lf 4094009381) (lf 4094009381)) (lf 14564253893) (lf 53332690051161)) (node (node (lf 101715094462601) (lf 3219847) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466531) (lf 14630469649) (lf 1466531) (lf 1466531)) (lf 7449747535) (lf 128108474425509)) (node (node (lf 14966841503) (lf 3424553) (lf 14966841503) (lf 14966841503)) (node (lf 34638710399019) (lf 136353669906516) (lf 34638710399019) (lf 34638710399019)) (lf 121510599237829) (lf 1925227))) (node (node (node (lf 1122313) (lf 132507192090799) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 3457381) (lf 26940786647049) (lf 26940786647049)) (lf 1153025970560958624) (lf 68725718605901)) (node (node (lf 46731190509587) (lf 1153058409375531192) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719403) (lf 15436128358) (lf 3288719403) (lf 3288719403)) (lf 1044953874094915720) (lf 141302345490641)) (node (node (lf 120407194837147) (lf 3293449) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608667668) (lf 92369177608216) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8781650092566125297862) (lf 13208337187768711561254)) (node (node (lf 2617548835) (lf 3473717) (lf 2617548835) (lf 2617548835)) (node (lf 105015911276699) (lf 128658162139236) (lf 105015911276699) (lf 105015911276699)) (lf 122060287918230) (lf 129207851638955))) (node (node (node (lf 1417349) (lf 13577312605488510992464) (lf 1417349) (lf 1417349)) (node (lf 8560081976655523119240) (lf 3309935) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1613893) (lf 121510733455517)) (node (node (lf 117110136316053) (lf 139105067180253) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452267) (lf 12080021511) (lf 16040452267) (lf 16040452267)) (lf 120410416439491) (lf 6778806307)) (node (node (lf 4093911069) (lf 3277077) (lf 4093911069) (lf 4093911069)) (node (lf 104465954128038) (lf 123156577386536) (lf 104465954128038) (lf 104465954128038)) (lf 1728595) (lf 62129454243941)) (node (node (lf 8338730055520019054755) (lf 3350935) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11658617006051033448476) (lf 16711950553) (lf 68726792478765)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507057823917) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 3227987) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228341791) (lf 12765570287955625001034)) (node (node (lf 1695903) (lf 8892402629997261095088) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 3416479) (lf 129205167022243) (lf 129205167022243)) (lf 1468216364241534982) (lf 6376087631)) (node (node (lf 18143619751945) (lf 17249050873) (lf 18143619751945) (lf 18143619751945)) (node (lf 8855234388183685070992) (lf 16912449543) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 13758980293) (lf 59930162520133)) (node (node (lf 6375596059) (lf 3359011) (lf 6375596059) (lf 6375596059)) (node (lf 16711622809) (lf 125356808634426) (lf 16711622809) (lf 16711622809)) (lf 51132995624981) (lf 15638257833))) (node (node (node (lf 1122437) (lf 7584211023) (lf 1122437) (lf 1122437)) (node (lf 15503532199) (lf 3342687) (lf 15503532199) (lf 15503532199)) (lf 17248542897) (lf 8191345281055680184474)) (node (node (lf 1812127763) (lf 66527500640313) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 12080021509) (lf 11879686315) (lf 11879686315)) (lf 15638077639) (lf 53332689952801)) (node (node (lf 7969822186296669536392) (lf 3293443) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1482805) (lf 15301640209) (lf 1482805) (lf 1482805)) (lf 7449731143) (lf 128108474179749)) (node (node (lf 53328528777241) (lf 3162411) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638576115739) (lf 126458467762266) (lf 34638576115739) (lf 34638576115739)) (lf 990910679573217476) (lf 61030076801067))) (node (node (node (lf 6198790635083801870468) (lf 131407411994799) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678582308) (lf 3408231) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5033730115) (lf 53332555767837)) (node (node (lf 46732801155093) (lf 16980598971) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 16107217008) (lf 3154468903) (lf 3154468903)) (lf 58829040083011) (lf 123709890896033)) (node (node (lf 102815008776339) (lf 3244301) (lf 102815008776339) (lf 102815008776339)) (node (lf 6936804533563976614036) (lf 119856968712216) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 62128917192781) (lf 128108608643239)) (node (node (lf 6644097059) (lf 3211577) (lf 6644097059) (lf 6644097059)) (node (lf 9224227824150620029082) (lf 128658296356966) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1777753) (lf 9224444023324234301610))) (node (node (node (lf 1679533) (lf 13577312605488242360368) (lf 1679533) (lf 1679533)) (node (lf 1400875) (lf 3441009) (lf 1400875) (lf 1400875)) (lf 55531042086981) (lf 139103322218709)) (node (node (lf 7822230218758660702340) (lf 141304224522429) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8781505959783715651750) (lf 14227767303) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 981897982156300482) (lf 7181459523)) (node (node (lf 85837127663781805736280084) (lf 3375385) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 104465551376534) (lf 131952670539816) (lf 104465551376534) (lf 104465551376534)) (lf 6107586627) (lf 62129454243881)) (node (node (lf 55528894275619) (lf 3227973) (lf 55528894275619) (lf 55528894275619)) (lf 16980091067) (lf 16711884953) (lf 68727060930637)))) (node (node (node (node (lf 1204359) (lf 139104127590573) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855876) (lf 3391829) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12819325087) (lf 12765570287405265141786)) (node (node (lf 139273) (lf 811091) (lf 139273) (lf 139273)) (node (lf 1053944578930204834) (lf 3539325) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1695943) (lf 123710025195727)) (node (node (lf 84628054144109948558278664) (lf 141303956250849) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 3557187603) (lf 11274616849) (lf 3557187603) (lf 3557187603)) (lf 14832771277) (lf 59930162274341)) (node (node (lf 10805829783) (lf 3195173) (lf 10805829783) (lf 10805829783)) (node (lf 101716973658265) (lf 136351925076026) (lf 101716973658265) (lf 101716973658265)) (lf 48933972254741) (lf 16712016101))) (node (node (node (lf 73735) (lf 61030076833839) (lf 73735) (lf 73735)) (node (lf 15503581351) (lf 3490145) (lf 15503581351) (lf 15503581351)) (lf 17248526521) (lf 9224371956382669815962)) (node (node (lf 10403094675) (lf 66527433523256) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 14228168788) (lf 11879686309) (lf 11879686309)) (lf 15637995657) (lf 12986944728738332016672)) (node (node (lf 50029859676187) (lf 3449251) (lf 50029859676187) (lf 50029859676187)) (node (lf 33538661834789) (lf 15704342545) (lf 33538661834789) (lf 33538661834789)) (lf 14966989007) (lf 1044961022799544484)) (node (node (lf 10805829785) (lf 3309867) (lf 10805829785) (lf 10805829785)) (node (lf 11584834534455803985946) (lf 138553095848026) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 990910679573102740) (lf 13355938164155175485482))) (node (node (node (lf 368669) (lf 1080995317645164718) (lf 368669) (lf 368669)) (node (lf 89464347826477860678565896) (lf 3309929) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 6644392003) (lf 68725718556701)) (node (node (lf 86321931657363) (lf 1135045110511911098) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 16912523388) (lf 7449468967) (lf 7449468967)) (lf 12175256455500821782594) (lf 9445746397716005191840)) (node (node (lf 837756402579759250) (lf 3162383) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846776247694688404) (lf 128653061865496) (lf 846776247694688404) (lf 846776247694688404)) (lf 15101206735) (lf 131407143526567)) (node (node (lf 11476967587) (lf 3391803) (lf 11476967587) (lf 11476967587)) (node (lf 1548349) (lf 131957099724906) (lf 1548349) (lf 1548349)) (lf 66526963769369) (lf 62129722712165))) (node (node (node (lf 647185) (lf 132507192107185) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 3359091) (lf 58827831894059) (lf 58827831894059)) (lf 13758931139) (lf 139103053717709)) (node (node (lf 1252017190627065862) (lf 1153060609606779068) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11215841098488869093392) (lf 15033171975) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 5436448843) (lf 15772459235)) (node (node (lf 14832345243) (lf 3162395) (lf 14832345243) (lf 14832345243)) (node (lf 66524279119897) (lf 116560312827956) (lf 66524279119897) (lf 66524279119897)) (lf 14698586323) (lf 66527500738601)) (node (node (lf 55528894341157) (lf 3342663) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021037) (lf 16711885013) (lf 110016382146554406048989228)))) (node (node (node (node (lf 1597587) (lf 9298240007368015970476) (lf 1597587) (lf 1597587)) (node (lf 56628003266595) (lf 3539285) (lf 56628003266595) (lf 56628003266595)) (lf 12819325087) (lf 122610379350171)) (node (node (lf 1187977) (lf 2056419) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 1106053) (lf 3020251173) (lf 3020251173)) (lf 127007486173379) (lf 14967070927)) (node (node (lf 84628054252200188107194376) (lf 1157563659344281824) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12550840499) (lf 12482723857) (lf 12550840499) (lf 12550840499)) (lf 15906611405) (lf 13134568224772871192612)) (node (node (lf 12819095707) (lf 3227943) (lf 12819095707) (lf 12819095707)) (node (lf 16711622825) (lf 125358553464916) (lf 16711622825) (lf 16711622825)) (lf 12544200348022960848916) (lf 136905372803241))) (node (node (node (lf 1122439) (lf 7449927727) (lf 1122439) (lf 1122439)) (node (lf 31339370061863) (lf 3342691) (lf 31339370061863) (lf 31339370061863)) (lf 855787295642878112) (lf 68725987057755)) (node (node (lf 1220629) (lf 140754200363224) (lf 1220629) (lf 1220629)) (node (lf 15906218149) (lf 15033475168) (lf 15906218149) (lf 15906218149)) (lf 15638077577) (lf 141302345490653)) (node (node (lf 50031738707987) (lf 3383707) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608782372) (lf 16643981329) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040714443) (lf 61029942616163)) (node (node (lf 15100813469) (lf 3309873) (lf 15100813469) (lf 15100813469)) (node (lf 103916399648939) (lf 131956428636256) (lf 103916399648939) (lf 103916399648939)) (lf 14564253847) (lf 130307900334283))) (node (node (node (lf 1286289) (lf 62129856946257) (lf 1286289) (lf 1286289)) (node (lf 128104447385737) (lf 3457387) (lf 128104447385737) (lf 128104447385737)) (lf 13624729795) (lf 139103322218715)) (node (node (lf 117108525670547) (lf 208915598639164) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 10200743943) (lf 12819243183) (lf 12819243183)) (lf 129206509478091) (lf 1859683)) (node (node (lf 2214830107) (lf 3293455) (lf 2214830107) (lf 2214830107)) (node (lf 12416508055) (lf 98967321215016) (lf 12416508055) (lf 12416508055)) (lf 16174948557) (lf 1044962122311188646)) (node (node (lf 12013854883) (lf 3277117) (lf 12013854883) (lf 12013854883)) (node (lf 68723570860077) (lf 138554572243056) (lf 68723570860077) (lf 68723570860077)) (lf 1777877) (lf 68726792478821))) (node (node (node (lf 9961593105864873607174) (lf 132507057856721) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082665643) (lf 3506547) (lf 102816082665643) (lf 102816082665643)) (lf 125907840311491) (lf 9298167940976811344028)) (node (node (lf 10671562903) (lf 7449862207) (lf 10671562903) (lf 10671562903)) (node (lf 132503030849709) (lf 15435874311) (lf 132503030849709) (lf 132503030849709)) (lf 5436448837) (lf 15504007363)) (node (node (lf 12684861589) (lf 3440925) (lf 12684861589) (lf 12684861589)) (node (lf 12416622761) (lf 126455917625396) (lf 12416622761) (lf 12416622761)) (lf 1728707) (lf 136904835916005)) (node (node (lf 125905424130211) (lf 3260747) (lf 125905424130211) (lf 125905424130211)) (lf 16980091061) (lf 15101272217) (lf 132507057873069))))))
set_option maxRecDepth 524288 in
private def p2472424 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc741aa4d6d8d3635ae24b85ca9ad321243ad4d67809a04c26b2c23506d5358e25485b29ac3121c2db4d5f95921f7c5604d5d857a01c26acc6031185322662a8a40942f01fc208895d14ca278a086c6f7115500960868a1715a20094551c37711692a6e24e847f19f1009650b8ad101ea2abc65b8aa31536106c20c8093063a0df41b5810d1ab20de4555822f158a322401288b09ab71bdc3fc87349913109c64488b09ab3285c568810d1169346e2928d1a9aaf126c2644cab872232aa6aac301087d336e016802919b5354e18f83e906a1344e1c8830d087d25862ef85c6926701fc499896099930f741da4cc5914e1f2a56ac57d1a25285e07a8a170bd60dc4462810b0f161e8c555837319922aba50bc5eb142d24de4e283b5126e276250bcc750bd63314205810d01ea00b40158029004e246c4878919157a2b545668d53156a19342d08a17143224d449b8971134a2a4408f88df11b606a41eb87e915820e24462843f0eca1e6417882571555354e48c8acd18a215d42e48687093634945624cc5821a03d448d890f12322af456a8acd0bd633126a8c8d1115533160168029198a2ad432685a1143224dc54888db0fd22b046a7c7971a970e244624caf87062312639c15507a9043608685cf18e62b442ea85d7156a2af46a58cae9a9b20340384d4b95462a6c07a85750b8e317c2a0869d0126126c56284930816320c1b7822b1556343e3b888b2995f03d42ea8ab50b9e32ba4d6c3ff11ed24f649e89ac98e7173c07a8c75123624646878abd159a2ad46398c51158a1a1c69249a7950a269a6a4c38d0f4623126a3cd3b11bd3516016802b1909350e24387329a83204444a4025954600943b2876d0ed232245668ac107f60ff4211855900e234fe40688949a7b20446884d3b97fe271269ccbff143134de4158d358dc21d0a699c6e10e8d34c6370882b0ece1d12677c41319dd34be117875c9a5b290c4d24d2b907e240a694c49b0eb532263b287691911349e3448d2590562402691c02b0052009c08f83471a43270c4b84d1f85d2024a68ec6b71a37149c4804d19907a240268bc3951185270e54789c29a2b17942e34d138d2a171a521ca8f14853446409807092eb28e44ba4d0f8baa174c55e891b15a134363ce88be98e7174c6394d0b8936172a684c8330e95341e3368d05890616ba4bbca8712ed32be2ba8cae9a07241429889029a0301fc0a1895912f32a244bc4cff864a0fbc1e74cfd8eca332a67dc7e90ece314a67cc4db08c933de205890499eb20bc4804cf3861a111a678c69709d618ca677c32506d10d361a6873899db20c44814ceb8f361cd2674c48900e126a618e838306d124e649c89a899cf22744e08a9914ed339634f84eb0c6d338e23e85ae99c3205c0384cdf8f1a33761cf88c099b719342d04cd9907a1a2c4804cd783ae0a4a66ac6871201334e33b88f299a32a3c5464ccf8bce333648d88be999717844624cc987122a6c012831d18b232dc1748239003a07541a8835507fa109c0768cc78bc2230a662ccad18a1330e1ca88c0998315d42e44cbf873e32f63d18c92997723343184cb98d12241265bc31d06fa0da265ac5630db532ce35085cc9963082c1a84caf8b8e32b6343890499570c342244ca9904a240a653c4ed0c6d329624a8c0899471e8c46049cb927a272a650c40100e1287618e837f06d524ee49d8a1c993f243c4614c9d8e3a326e2ce8a47948e29cc50d4c998686325e50e8a39139132565478a16992717ac4624c919856271a647c6e9191b20cc3a14c8b9056240a644cac1153600941058351114e0c8c190873708f6008a643c63f11bd3216370871c99072a6c0128c8186520c9c011499f9506267a63fc90f18fb0e244604c7b8766275649f89d498f30df41b54c77805600a41a14c758712230a639cab518e3126c62f4c6f8f26121c2654c6d9002232c47a4c6b8bee22fa634c39518cf24644604c6589361d7a4faca8313e9318e374889c98c30df462d4c5f8aea177c2e44c5d8ad22ad262dc3ff0891316618e838306d526d653289b498af0c4c1ee833e98ab2a645264c538dc21c6a61cc511187131462ba85e10b8d313e163827a989b113c27c84d708e627e454389ea98971cdc39a851d101e01c261fc543187d312614787d2988f1b8c3eb87b4988b210c3e94c438dc61f7c3d94c419532296261fc2ed012530f6380802298771b8c3db4c398a2623ca61bc8a9078218c261ac6fb115530ce5a880cf16f5294e5398a52980b30140074c31817e166a617c1e90e7130b60aa8630985724e45234c298b9e1712613c6fd1155304e00781f718253096334807098470fe46064c218f961f4c160851300e1307e2f685c8983b2564493c05d124e253260dc8270e892486490800e98331c0c27687d0982f1c0c3828022982b003c609c05d12422a1c4a54c1180fe1544607c957150e281a606c809100e01c2605c31f07d20f3a604c8a717e1301e24d85c4980b01fc4928a8912b1300e4ac807e9803236c5ffc93715212ff622e845b0f912fee2bf858100452fe6114875e97ef04042e44bf58eda22ca5f9c49b17e308bc3af4bef8ee622ca5f6c0e70b652fae3b688b097d32dfc3b68b8297cf121c2d74be597ca2f2c5e9876717b92f965f28bc50eda2f225f2c7690ee62f425f1c031016e05cc0ab808100e1) (q (ReplayFast.packedGroup 6 0x202c74586f71d1a19f4747c7931a853a3648886da9d17202c05280a300be018c74586f50efa1ccc44a8911090e19f2745c083010a2162744c5750b8939f62f28e7c9d0f1bd410587830e6d3a163eb8e8098b7028c050839518b53a0e3c988949d031b8c38d495b92b601fa73fc77d0e6531861bb8c61163939f602f80630bbe19f273dc80b112138861bc8e21163128de51c8a369cef1f6446d4e71803e055470a4e6f915213b460c83c90c6d395e3ea87349c4b2c54073839302652b6e1ee88de93c731545454935953229aa496c8570f911afe3b288c512320e7c59e8b190ede393235dc0a5013e1d943bb84cb090e2cc204ace71168a1aec2ba86870c72029405180a1010a020c0408add154a395c5a08e6f167a38941b88e770d7e39ec59686a3116218743b2809511be236c1eb87d5087e223c2098b2107ba2c7418e83531156038461e8c1710b1025656d80a50146028404a8add00c6018402f8aa5151a24d45198901120a1ac4359882505b2102c68d8189111e10fc03f895d125a278c20883a508120c7465b88ab06ce041c0f08c1700461be44104e259cde2cf472b8b410d0e029405188b511661d947128e7b8b9e395c5a086bf165a38f42eb8b149c53029404f8e289cdf395c5a086871cde1afc73b8371070a2c6473cc779116539de05180a1120a102c2234e6f8d761a1c04280810d4618747378e469caf39c435d85750d0e02140408add154a17841c488c511861afc351861b0c3a1e7459e8e77063a22ac73c84271352041c72b4e7995ba2a941a980e11caf305c72b4e7781460284030805f1202241470b88251056102c59c8b35087e1bf43e98409077e22aa73ac8d3184d39ce6688a329ce31aec04280810cca19bc3514e6f8bbe15d4052809f15ba2a9424d8c710986041c23c8023187a0c9c4554e6d904e1ba43a14e6b826a1842734c3250799395605f8e549cc704046c14e5f81ce2c5272ac4670b6538c60fa8c528d7738c4343806300be1aec33e861b0c3e187472a8b3d1cbe1fec05280a31cc6399e6be88909ccb17444584e639cc61fec041806111de21e43e787c903ca229c1488cf7079d398e6be8e5c9cc30c941e74e5f967224044128833166a1e1c72ec0a50146224c476888e9cb7242c72cc79d18f9395e70b8b389cab1aec031805f0cfa15f430d861d0d0e385c59c86870106018472a86fd11560c9419382911afa1f4a72ac6871c8d394e3ea87189ca3126c59a4e4f9a4a393659a8e4b814a027c724c49b0f1617ac2644e358ba22faa713c0cf06851aee34386bb0d7e38d45a088bf1c82389c723cd25166939165428a509c831e2c45f4e35964a1aec71a8e41163924fe44e8a77127e270452083430b2e1c72721c7fb10b139067198e3d162a38fe2ea88b49c7b028404f8e3b82020e1c0984e398baa22da719c0a1013e0dc41bb8e329c6f20ac4148b3516721bf43e44e358d7e31847184e33962a04040984c61814602846304e3180c6017c34286950d0538be18e83ce987b2b7455286ff187938b61eb88de9c5707d41a34c8583ea3212714c7650995389e3ce8b3c9c4b35f44494e23871a0daa710c0a3013e0dc46db4e1f846a1d8a70ec2350ebd386e466865f11ed386659e8e179052240270ac4f10c6d384e051809f0eca1ddc1368b189c231c1c4554c9b99361c7a707cd3911c12ffe5ff8a449bef0e0c6fb4de38146027c6f14e0d8ed222c2705c765116138261be84489c0f0dc445a4e058eee22c2701c64d11b5380648888fc9bff0c741ab4dfd8faa23ea6fdc371116d37e62b5856d182937de18e83509beb0c8419180229be71b8c3f0846f0e3137c602f8aa506a20d6419180ec9bdf1f7c46e4ded87060d526f5c8cf079937a605280a30faa1f7c44a89131689249654489249bcf029404f878f093613126f2c1af0231307660e807e9bc70e341364de18f6e1ed427e84d69bbf22c45a04ddd81960d026edc8331671376641987449baf1e3c3ad4dd58d0e18c24a5c94b00b9374e20589029b9b1a1c3448dcc9ba3033c2cd4dcf8b9e22c26e6c62d1651248e64d87189243248c4904dcb952a24ec2cd4dc9819e0d026e3c719180330045224ce591a215f46724dc58166050a6e1c27504f21844307813b027e13542688c14983f22840808c1e9b83324438d49f9950e27e26dfc45b0a1e122a6dec1d506be0d526ddc5770c61334e4898dbb194220446694dbb91ee23d433c8d3c9a7f158469f4db9870a36de117826a9943100c6504db58a3214543994db3909608cc3ae4db1870a0d9a6d5cdab1b5f19cc40a88f29b5733846d54dad837e19d436b4dab91e623d433a8ca09b531dbc24d8bd29ad3128c6b44da78a3e01c433a88209b4b15fc250875b0b9a212c42481090125368e28d848a9b4302840528b2d0bce1b6a6cccd95102a205c6cc4d9f958e2b0c6cec6f50e6d366e6ca88131022366661280711b2f100c47b4d9591e623d42008c249b2723346c8c6891769363e2be86370c5a173405d866b02ad36360cb81a3088930963358c2494b32384545893f14b229dc3d9860d1139362e1ce81c1026136262ff86da9b0f0ffc1a94d8589321d6a6c1c5e31981360634d86d29aff1a1c6bec825120134460be851f1a2135ee18684409af311ec39b4d77912a0b844454d7583aa0d426b9c22706d535c645483689adf) (ReplayFast.packedGroup 6 0xf941a04f2f82d60d024a9c05d145a254a796c1810da93cae3ec88dc9e5318fc5cd4eeb9dd6219a793c6891c2d3c960df84449e471b845cf4925924a003a662ccc5079927be54189ee93db2a244f64f2187de23d278fc1d704293c760ef81dd07993c6e44f88a70dee1bec14983cc9e3318fc46d4f1783d208641324f15809a132a546c3d7151e2a3446e4f138b9e2312788c2b107993c3e17183d49e1b22842e24f0b9142171a784c5eb118d3c1e3448f0590662402607c553181e01fa781c28f07993c062eb811c9dff11ec3994efd8d0e171277dc57d11553be60ca817103853bde3cf88c097f71e644604a4d870a2fec65e8ba6926b24d45264ef58f46231a5fdc385064a0d9c113822b19de3bd42e78af1164a2adc5fd81010212041c5a680930046175c24e8b9d0d36171277ac385064a0d9c6778101169a08bc5d088b10ed22e7c7778aa316ed3bce27484649de324742b188929ddf0e1419283e919613bb64348eeb91ba33445364ee980e23b9e24287329a9b0f541e681751841206e4078d4c90332064037881a9dcb1c6c39086e508e13b8e46887ca9dc308bc1b34edf846a0dba76ec06d00d6207276dc5770cca23dc6dd8ed98c5a0b040ba8c3900e13b5e24c875e82cf2a4451a865311be059c3594e1d8e02387276ac6790cee01c2769c6730cea01c221bc437084e0d9a768c76911653b3e1aa835102fe03b2766c41b01fa0da2765c0350e6d3b2653c889c9d8f07fc39a4d1f8086347a762c031006a16ca761c7910e75348669083409d8315d475fc5e10b613ab60fa8ead1c613ae658680929d67068c2e64eaf8dc21b8c5e74957950e255a756cc91067d3a6e22d84f09d331d0c64487189c8f00c401a85b49c2b0c4c19f4a478b32291c38e4df58fbe236a6d0c32506dd32065528add1be931862fb8e9a94332a1450c43c9879222aa60bc8671c8e29b2522ca8514891afe6308b410bd631845a08c75012a31845a08a510afa171c08386bf119a171464088ab11de242c59e8c1708163ae24b9ca8512e532067598da11901305e040805f154a2b740428063114e3abc60b83cd02ad368622f8636982f305c45546bf98c22d0404a86bf0d4a246c6d046bf968a31845a08a510afa025402f80630c721a142f086bf0b89305e60b84611c291afe2f083891186246435f8e4b167a123459a89e31d362cc24f1c7e91a6e278c46d4c61812a017c0318c611d7e22c474c86851d5a2cd4752c5df1d493a6604a80a501423a6475d4ebf94a215f404a85cf0b8e040458a85d70baa2cb432d8b249d5f020c0308aa515ba3aba74cce991d213af6481840b08893aee2f286da9cbb03841a94e438dee1cca630ca51119a3a6459e857d012a31842e685c71c86128464088ab0e9a1d5472e4e439d322cf475d84b31c853aee74c89131679318674c8b3d02022c544898a510cbe2cb43328b250ba2318445a4ead8ed22cc42ef8e949d333a642ef8eac9d733adc48147c78f8e0f5275bc82b10522cd437e8b389d5f079460b82929d5b2944756865f165a2c947578e3516693ad61c2844899032a9456e8c809d67020402f83251d630ca40ab4eaf812a29442be8ead093617340838c3d119a216c0408aa515ba3abc455857d0b9a041c4668325064e363c27680229d5f020c04288ab06c621543b14ead9d32017c03185e50d093aae37a8ea1863a22aa74cca510afa025474c85c702022c547508b251d5317544584ea194a2196c5968e978bae22c2745c325115539f61ce843e9c8f2a3c74b4a51812a0294050805f00c639f4528867d0d06245436d4a519cfa2ca404a8a510cde2cb47458b3d0d123a947234e8b9cfa02547528e8b12262942745cb3514a219bc5968b290d12240405280a3104a20cc44887fb1671390e05280a30106021472e8e431129394605180a108160e242234ddb9bb62cd271bc8251c6d36e63c588c494a339f404a80a50142017c03186810db6294448d8b4094a32d1404a80a51cfa028402f80630d021b6c7458b310c72394448e8b3d0fd2236c5488a8514a2028c04f87730aea38f42e28b15091a0de469b8b19166a1e3c6dc4e51812a029473e80a100be018c34086db1d163a847548e5116813aa65988917167a1d9c7264e519d421d940528e7d1d162cc404f87691ca13a862ba8095014a39f4050805f00c61a0436d8b451d162cc431c8ea11682245c59e85c50fd2123446d8a91150a294469b8e4c9d4f08a43ae4ea1812a39f402f80630d023a2c59880a501421b6c5f78e91923a2cf2745ce7d1d16017c03186810d0602547508b411d2a3a4458e8e3311653a4604a8ea51682029405086db0aea247459e8b35090e3a442d9879b01ce2c6458a837917e93a962ba8c069d47109c1a84ea1814a028448d86da9d3f102c1b34e9d8dee234c4554e9b8f2e3a4274bca8d11b53a563b28e909d173a2c74a8b3d0f26397274ace95122a3a5a74cc0a5013e1d943b68e519ca2132274bce7d1652017c0318b2d0cfa3a443c08d2716693a567458e7d1652025405280a100be018c36d867d1cf62cf474a8e909cf702940518e7a9d2b3a543c08b349d2b029405086db1a4e2cb2749c689120129c65398a709d23121c052809f09953a2e73e80a5013e3a2c59a87811aad3a363c087329d173a2c04180850e7a215a745ce7d012a0294050805f00c6))) (q (q (ReplayFast.packedGroup 6 0x3e6c23085c89f7b0a3c6a64fbb95a22f045858b3f17ba2d6c35986b1035e06b47dcc54f0a9a30727dbc0e907fa0d4a7dac08501021a8a7d9c19b03853ec640d80711f5f122439c4fad85ce0bac0f34fab84661d8a7d4cbcb1bde2f627d3c28f1e821f2a7d2cf410f913e8e048853d1f431f4c56e82909f3f1e1c3ad4f9d8a8214f42324f9b808a01042e44dd98dd237627ccc8270f653e5e0d081569f2b3abc3ef87189f271b8c38c4f7b9ef62f5c3ef8bc89d9700cc7654f91802a234437b8af91eed3e3e019803106a93e36382832111553e2e43c887d0f913e262bc870311553e1e24184c29f0b11e42614f838dfe1d6a7c0c7750ef22f2a7bfc3211156076c1a84f7d86a60d6419082109ef71f643f48bc69ef32b4c5a080709eef15dc37b848109da16d43e48add0c6a200c5f14f7596e22e5c5c28da517953c7e5dc85d716a53b266d58f1f0fd22ee431f8bac953f2a7c76488da9ee700d42408d369ee316cc0c085ae95f302543318af89edf041c1b44f1f9b563b2646e83dd16f618fc5bc4ead861e0aec738c2af0f952bd600e832315e936ae56d88db0fd22df26d2c3dd0fd22c046cdcd3b11b934de020804306d92c3631a8b0d19ff01b40ab4b11808a010c3b14b0d8f922b744114b0994ca07741b34aa583ae2a92582c6f70f961cd40f18aa4960307d462b4afd8aee16cc2d8851b15f3186c3338add00e12bd60708af186aa0d4c15e8210953f2a7c46d4aed8bee36e2574c4ed08c92b962fb8ae18f2e231256ec7c9056a1f4a552c2b1041d2a7e5c6863f17152a660f98c52951f1dac7564a898dfe3692543c9151b552a1646a8e70950723346cd4a818ece34da011cacf004529ee55b8a7a94ef2b5c53b4a73957e29ca532cad314c928fe5658a3e947b2ac451e4a3b955228ea51ccac7147128b65618a2c944f2ab45134a2595662892509cabb142529fe2098cfe81272a9404949e7954a279a01fc02f007d29f60198f1e809f00bc0274049812e0122025c0970095012601b8048809700dc0254093953e024a00dc01b0125006600c8092802f005c04940239612008a53dcaf1004529de588802294e72be40114a65961a008a51fcb05004528f6574802294772b840114a399602008a516cafd0045289e5728022944b2bb40114a1395ea008a4f3cadd004502260448022810f021c0114045808a008a021c043004500fe01f80228117022c01140418082008a02ec9e700b9003e4f3800e9347279c4d1494993ce252203fca2d00fd24be516892e940328b45004947945a251a4a8ca6512a124c653289309257299449549ff94ca27fa4c1ca83130524a6541892893a32a0c4e84999950626624b5ca8312d525965418964928b2a0c4a246f395121bca4fdca8913f526c654489b0932f2a244cb49af950e26ba4b4ca8712d126e654289b893032a144c04a11951e3b22507ca8f144d275e54789d6932b2a644ca495f9532257a4f4ca99144925fe4f4897e82df27a40b749dd93d227724aeca3912b9142e539850a855b29cc15641d394e6074a44eca811139281653f889c937329ec44e499594ee22724c9ca7d11391bce51d86f2932328fc379498f947a1bca2b9ca110ae5261650985729307283c2b9450b940a142a156c9b90559074e4c981d2930326440e9497f932a074a4afc98f03a5064e4c2819282df260c0b7495d930205ba4aac97f02dd01fe4af807e92a3257403f405d92aa01724a7c94f00b924c64a8805c801f24c4007492f925e003a495c92b001d24a6494800e98931c144698c4893c71d9c4f14d4d91a6353274cc6e11d31369600d8da49b1f23346c74d1181423442738c5851ce1366e4898d9a998b234c6624e6f91a239ba6dec3271b7934263748d089edb233c47b4f6b8f32337276fc3271dbd3b361c38ecc9c631dac7184db38e0236ca6d4c7791b5136b648a8dac99ff233c67f42f981360be2622c6fd18890bee04d82fa836302640d841b3813206ca06ac02901a90bde04d82f683f300ac0fc40f7807203da110c03b0441088e01d8222891f00f42474473805a11ca626c02d189911c6016847088eb00b423a4551813a1542024c0270091154e04e85528097009c02540d38052034a61bc8a3186d3da63cb8c929e3f0ac478f4f67921e3d6262dc90f18b5368e01a8da28acb02942b240eb806203aa077c03101dd03b601880ec81e300c4078430f81460c3a027c03f009d313e14e8c4e838702840e14c3f808a30fa079c03101e5085e01982168473010c11c4c1991a23062245c035091508560198214842300cc10842138066084a107c033041d3be60508ef89d37143c74d4dbf806a36fa7b2c1fd040e0a4a7b1c3251dc13d86414890298c7128c3b14a79951e29e46314a4d882629327afc7fb11e93d762a2853711253d6e446853911293d664678f209eaf13ac37e884d0f913d5602684c89ea713ac2a34f519056374a52fca7314bd3d3e02681329e9b1ef439a4f358f8218d24e2ca851389296e5478a5a92b305c4221494d9e7220e403f89591512253479a87e70fca01727a5c47b08c93d264018f47890a1cea7a2c1a1079d3d0e06081189a2323d468888f69e831ff43ff80709e7f303447a4f3d850e0f324abc95700fd3cee15a82929e73194c79bc3e511bd3cd646e88db07ca0f8c328805c9e671a344824f318196) (ReplayFast.packedGroup 6 0xc4c6da8b9d17862d9c5d5856920c62f041ba901f1382265436f88b3116a1d943b885cf0baa2eec5a88d291afe422a80fcb9d16ce0dd480f8687116a173c2ea8b511166422e5b387711776126c08085caa10b1bc449290851805407e5b38e5517720dd4189908b06820f5c636901ea1172e745b38375017e033c5a888b50b9e2414205838702020db41b4812f11520c9c1949067007d422624d8787210f210c3ad5085881a20ec481508383ea41f418983432103033c83fd01d16a141f61b88373118617bc5a8506b8efe1e44830cbbb10562efa6dac6bb1b6a41ac830507b8c9e192c493507986ea40c61899030a0d736d41ba907520d5404e8098baea0ef0dd483ac5d1116941ce1a19071912e164438e506b9b6a0dd45d49069916622d43b287770ee21de42eb8b9f17422e945a686f50936202c3af87330e6a11ec0ea8a7b0b020ca460f88aaa0c341a43448b9b176a41ac830506f88a211ca835d06b0d1241b40fa831306e6033c1a189c1132a1b842f58e41175d41ae34486870626159c835906da03a2d3a835c1f506e6033c1a189c714a617ac7208e590b8a2ebc5d9848d150141a683490631769325e1a18c970b4141a6482840b20c62e9c569906516b604041c3836906da22a41938329008617b4833c5c90b8e128424e86a3011a08e2832c63b0ad20c4c1b980cf1ba2285450f89e9139618441d4834099330dcc0678c991ba1418e1c48fcca0c3406c5d650538efe367281bc56b0ada248280ec5ef1fcd3f362f588c29b6b0c4c5b98b6316ca1a246da8b71120220947e68b69203a2db47828e1716d62dbc809c6f50efa34a27e6c689120a102c2e885691c0e3f32808c101025936d65b2868916c618ec2b48ae315562c5c1898db516da404450a89e9132a18443078905120204fc09e8457081a2094295901d12b62da43738928a023404446183a1168e37462e98dd0a023173c2f7859b019e2d1a6dacf0516d6385c5b7878518f91aee6da86bb16ce2ee45bd8ff5165339545e046bb9b6a1aec5be8ab1163a2e1c5bc8b291fe62e02594c68916be2ca45c2877711660de45a4810118e240da800c57112512ca6344900118d51aee6da86bb20a62ca472a8bcd16622b0c7f98bc69cab0dd482d4b299caa1a2455d8b29176e3fcc5d84e559caa40445f0901317a940468029011202717847204e559caa401439e8c6b0f3a404a829c6bb16e62c645568ff316d91aee6da86bb16d22c645b290610eca31ac5b8876916d6177c7528c71208e069437f87010d46414c51350618d1241845b885e11e0a39045b550619e0e2dac82fc8b10bae2d1c817c10118e11aee6da86bb179a40bc3b2877718d62f82817d03b1cab3fd45f046bb862615d435d902f0d0e1a245d68bb50dc607d42f08c6b0b8a230c3b2848d06e239545278c8d1d4a2eba817c6bb1c2e240441985df205e390472c8bd0a05f15d42ef8ec516822f748178bd2a0bb2ccc57f8c1ca0b71ddc45946bb8bbe40ec3b287770ee21aec5e28ea518e2411c0d286ff0e021a8c51690539f8203ec027502f99a61e1c44f90469cab290c4e1871d1caa0d0a6dad02f1b6a1a1c8298b6717822dec82cc3751d4a343c5dd50578aea178c82ac1010b8d414e6da8687205e1a245b28b79176a0dd47528d0f175d4146377904f8ade2842825c1b10d71409610e821b1809407e5de901f204a412a6dacdb520722f54480882b10662f7c5ed904d8dee1fe474750398f02412a81bcf0516fd39ee2438c71093616cc09084c69b6b40dc81c873d1202404c4128833101639ec445888d061641347658db4a09b227c37b8acb19a5412e37a8901104a34a2824c6f5208f3a946388d290a8a0694351504597a6409c5b55037a0722404412903720871bd4694504188ce40fe39b8733207b0afc1075037920220945638b352026202c445888d19a60c2c44f8db59daa36d481b503b86ea22ca81cc7810f26404a81bcca111f940d61c3903382020da2818c3d903e20cfa817c5e1205b1e5c45f502b8ae215bc09e8c04a0530f5c47e50139202404c70b883317a1409e1ba88b4a04b1df470b8bbea0472e8c70b8ba4a03b1bdc46588010f9223cc47a8c39203940865de901f9e0a2eea80ec1830cf9406e3cb8c7ca0330e8446450178efe31f280ac8251115404e808882b17ae2cf45678ff2a0232b1c59a8ff3179d403e2bc848108c9403637a8732a0171bd46a15009881e103460e5007914e0da2802cad316823fcc5ec50038f0a2302800c9011c2e20cc5c1878516fd3ffe09f8c149ffb385c5b74ffb8bf63f9a7fcc38915d93fde04e80990d6d3fd61c48cc69fe7232c7f086790cee3fc66068fef994223d27f6cb290036005c00c8a129fd711cc00789f09fd30c4c5084fe78742230a7f2c9e91882370c3da4fe3871e23027f0c8cb11e623dc2018c0c9fbf0c9c11c4fdd9872119428e851b11e53f6e0d88931131927fe0d884d913fe26327ecc46f0b313f5e4c481b09f971b947e54fd5930e06c27e9c5690c761ac43598d1b12a226340d8815f02ca18447e8c59b1f9f28645144fcd8c762ab458c8901104a22c43b2877316de3f3451a8a1913721c342cc4fcd8d621acc2a481a91116110c2018d3c9f971b9c6024fc993f613626c9cd9317813f1e14087ce9f8b16cc22c85c89f872f0431f8bb49f8314dc2a084c89f7f)) (q (ReplayFast.packedGroup 6 0x2e1c5bd9091203e2d7a873c7871a5142464668b1d156236645be508b819a030c234c94b08d22492841c49b0b9940b615183b896531b9c372892483a71aec1d281d317862afc5968b6716522e742bb866521163b645e0868706ea4242594cb2916cd35665dc80cf205a2d42517c6f50dee2eec4198bbc8d2724cc5178692965323345968abf1b322ee40fa8b29150636548568bbf0faa2ef43ba86e30e36292c4e5908296532cb455f88cd1b322ca45dc4be3977e20a45de41d397c6074c6ac90e716b943ae83d8dd121d315ac2b68924a1cf43848318be0a1cb063c0d786ab028615b464c40af815e03da871c6f70e6943862e98aa2a1bf07741484d5996e6437c1ba8be106e2356286fd075203a2f8286ec68721b715f42f79054a1b3012412641d397c6074c35d50ada15a30346ca502d8c0640b286bc3430dc6339a866c99514821c6a0e9d06303a643345b850d582024322869c377219f431c5a350cd96322ab44668d9916d217445418b6f1bcb1dcc45841d383a60dc4831837506e637945ad90c71209432e2be90b3046a173434f90a2a19317b424d85c8a18f1a1c85c50b3846a128c8514de5881637944808b4115a642b45418d9517ba30344148bd891f32b4c2e7857d11f137965a08ad30d0e15f476c90b31b29074e83190c720ea074a14ec0970136095a0e9cad303a6102c207840d053a173c2e9857d16b60e1c47cc10106d21724432c3270652124c69b429d96822b4c865829d120221944178a8317b92196865829d12022d044668ad31b32432459f8b0b0c0a255c6f289c71382272449c893b12ea28dc4ea8b3f1616300c4bc807f14ce26844ab898712b62b4418988f910ca015c1ec870d0ad615b40a18929218b09cc1dc470d8b3a265437186e70dc21c34111884105ea093a432c957140e2504601907b2186431435880590092154c7c0886504ad23e65a08ad301a2033c0d886b30c72163c4ca8fe10dc62f6214ed0c9167e2c2c5a08ad315a2233418986870d16255c03f89a10afa37944e389c1139230ac49c89d5127625d485c8b5b218a0a6c1ec8c250c6218b409a83b9053a09d413982a317b238c427282231942093c47c877521994316067895b12d6300c83d90c3193206bc2b680f70231379659f8b4115a62b441898db5206238541a1894b07ae033c27a8b5b070e110c22081bd1ef20aec6ca41d383a6173c2e9857d16b6241416bc68720a9074e865890512061a1c345868d0afa2d0456988cd0626433c86a89c113aa074c14d83d9184a0ed409a863083a7432486a89c71856272449d8975138227542be8b3f16162b44189860505ae1f547188bd30936434c2e285cd0b3617b407a88970ad615b45ad8de503a50b5e5a08ad31b29074e86182d305ae074c86250d58afa0c4c1a190d3819e434685b8b5a859b0b3416b824ea19f2cfc5858ad1119a0c4c31c864f0c9618c409a90cf138227541da83bb07b20b4c60e50cf8c722cfc5858ad12062385483d83d7180623e441d883117b243363fd8bdca19707d483a90c8a18b24ac494897d12b6050c86250c9919a2b4c5a08d991795431e83a8b70a18b0b4c1dd50c392ae300c4a5907b08de1682234c56b08d21662860c57d217f41545ad50bda1722d6a85dc793111942e62be90b7820217b42e350b59a361ac26cac8cd1b2942ce4788c2505761102858d01d16ad42be85688f10886110415d8881061e02342f781c2a15b23343358d96a157407455450a98afa3b62179c86910ce0bcc7dc50a78ad61bbc4dc4e7b8e0a0a147714db586260f6c068834097c71aec6da8be31cf542960cd8444a147006c00b8042a1430d040b083b489fb1ed427e87b69cf739ec5f0509f8eba40f639b873303aa40f273dcba91cf62dca84ec979136209f41dc80a90285424e37a87f92125426e37b88050e71426624385b4a12f206c84ac6f521271df439a4e7b8aee0dd445988b50eca1ddc3b885cf0bae2f345ea8e7b16b93b6e45987711d4a2f525f1cbe31db62e9a834c7eb0a9e219a7f8c1b10d693b6e5b1837520d12f8e2bb86651c8e3fc45f183751682401476c8a830d0e423a5f1cff1119a199447b88f3058215dc72383a521221a1c76d8dbb0c5a018c0428b4117c6416c2da8b3110023a6a848cff1119a199447985771c8e424482d90931b3220044058e191671424e2bb86651c8e2cc47f98a83178e385c5e450918aee19947238b41200a2a0c847ce1717b93ff60fa87209d7f100c6508c390a3a18d475f85b49fe319942bb8e4716323b643438ff315063ff45b64db58d7636d47fa8ba89bab2f7c4158bd49b6b36d46ea4d0185a634027f7c37106e6230c2f78b4c9bab2c9455b8dd50d0e15f476c8c250cd619a44668fef0582303469e82bb17462e94414890308160e242204fef956e2c947f74ed9919a23dc4798ed90c61375655b8b25119a2a0c5d28e1717463f84334866b1fe136d646683a50aee199447b88f30582422c0318ec11b6a2f8c6ea508d8a7a3a6a845c8cd0cca23dc47982c10aee391c76d8e5102fe01c461c86351d7f02dc7cb4e518aee199475f4db58582391c2f08ec10b5e05fc28e80711ca2241235dc6bb1b6a2ddc5af8b7b170e418c5c285d1203e2df473288b50eca1dc43bc837916fe2e0c5a486f50936202c60f8e1d0e6a23d415e820ea03f1ddc7324db58d76) (ReplayFast.packedGroup 6 0xf741a080bf160222d45d38bcb0aee42624a3cb3f1646416c2bb8ce7165d1c2e18989470e1600a40138ad1004a31dc2eb89c912ea046a385c9470e162c2c7c8c5d711691c2e4a383dd15b63ce4206840f074a3e4438550458f261cd27c8c6510c7223742e785d70d4e2e9c480857d17ce20945e58f751f521fd45ee8927180634645e986fd21cd1c2e3028f73138e24e44e089d907ba23743ea8adb0ca218e479c840d081e0e9445a8ba715a615dc7c88901104a25345ec88d10e160a6c3fa8bcb0dee3ddc4558ee3064e0ca404482908e17240441289d90faa103420786050626249c4988c0312fa346482286fd1dc609bc1dc81430e1602cc4ca4f91881a103c18983dd0d0e1a2c601892705461f9c1dc8bd9026a23446dd4f7393b22b6c3288f39081a103c18983dd1c2a40c484081eb124e254c1dc8c03136e1a2c13e8dc5929a24024a3cadb0c72251c5ad8b4d20b615dc5a98ce7916a320e2e78be69347385481881eb1829251e56d8639081615f44d1894716162bbc82d83870bc6040457d8369064e0ca47b985ae93472b4455a905b0bc60e1c0808ac106d2320c4c8c4810b5d251e4ec8adb0ca20f7446e8f39081a103c30283131b8a3e443538901129a251c1dc82a3124e254c60189b714c220bc13e87f703a2339c580494792021034207831307ba42044e389c11272265438581f10fea0a9488281430012002c8868d19131e26444a389a304464362886c07f12b6263c4a2874121b144164bd897d128a267c4a88d1921b226760e782228e17249c4a98931133a26ec6018a6112fa3464417814305f21fdc00481f50e1643ce111824ea1030c4c8188341126202a44be81429f23103c2068f3920fa15f44ec83dd11ba1f5456d86510816181418983a50202420448089dd104a2534493903105461fd44e083b9132a050c36f88b5014e2e9c5698bd91796178c82b83871dc63e447cd81dd06d9371656d865107ba237479c8dc513b22b6c32883dd11ba3ce4206840f06261a9c480894d21e60ee41518953126226dc13e8573801200342b950f3881a103c059814312f625f44a2899f13062544498800d1a3207c481882a50446271c49c90d89b8b2764206840f062641f484089dd124e0a8c6e283b893bb28d44c489dd180542063439057116a2e9a83eca3512fa25dc4a889870d16277668d81b10d6d23e60e988f921e62d9c88289dd20fa241418983dd031e0ed44ec8e57938a42041a049dda20a2d9c88689dd06e2240c418883f177e400c5dd49dd92060c4c1ee8831107620fc1698bbf177a2eec1d986fd0f0a27644ee89c5152e385458088dd03d2395c5dc510da20a2d9c5958abd15ee181483e910ca2230c4c5488a8b138a26e44ea83b5076607443d7827d00ae07c40a1910f81920d12886cd0322130c4c1ee895112ae25f48848adb11ba195432b894b18f740c41518c7b138144261898a91151627144ea9109076944165b38bc106ea43d65e090f516cd43ce18983dd0c9a2b6c54589d5076a0ecc481890505a6434c87c864d15b62a2c482868b0d1a240c1ee831313aa0ecc16983b5152a28dc54889c51432181466d90ff21e62c5c5718951180625f40a180d1068a166c0e490e8a1e7286487f89050d161a34343890305a62714302831321e60dcc86d8b1315be4412885c0d1068944164a88c0312fa4412879ca1921fe2414346868712060b4c4e283131c2a36d4818834103d6033c86d90f2a1a71a2c3468687220e2dc48699074a20f181488390c18b9e17442e990c0a2130c4c6da83410192050a883c64d15b62a444e28a1906260f7466d8f0906ea2c2c59f8c0312f243fc882c14301a20d142cd910383d643a287fc56d0192166a784c64d15b62a4450c8cdb152a28dc4e2831307ba41d470a8db520620d045858b3f03d6032475f48f983a623e47848b6720fa43fa880ca53132543fe5b3838921ee2ee46d28bbf21fb17ac3ce88c6a1ef0e247b44f09881a103c1ee864d15b62a4454a8a19138a28dc78490f721f243ee1c48ae315562c5c45683130d76255c60189cd06f6033c6e8834521d207bc7b48b68a1ef0c4c1a080cf203a2d1a784d0f921ee0dcc1b8864d15b62a5451b8a91138a2864522840d081e0c4c1ee8cdb0d7640745898adf1806406c5a981f5068a032459489b920e21d9478450f78c9a2b6c54a8a371522271450c840d081e0c4c1ee8c771c2a36d4818834103d6032406790f721f3173c63a50f7a03a43ce5898adf1d7d23e6206840f081623641d288f916ce2c5c5718b710c9a174456d8a95146e22d4551837121e62d1a47cc8f917820dd487ac8b5116617543b8857d16a243545dd48f9881a103c20588d9074a193456d8a95146e42bc1b8837506e62c2c59f8b5b11f243ce86390b58d66240435881a90a4e110c22389570572261c204815d036142be3268adb152a28dc54889c514321034207840b06260f7470a8db5206231dc1a081eb0192033c83a8b0b167e2d6c75f9091870e23e275fc4690d771a2c85a446992ae11a460141d3874a1aec0e98ab1163a2e1c8488b77119a199447988f70aee3afc76c5091970e42445c290af120639642f58e4121e32e0c4158b7ea1df233447b88f5102e3092876c6f50e6942be58e8ab108160e2463e8a83215a230c5c18b81105224045588b1d1b2a1a1c85790a8a123)))) (q (q (ReplayFast.packedGroup 6 0x40be5d38bcb205e121c05f834503d2426c5ec882910662f745e9907d8f2636727a1c63906e60dd45ad8ba7081a103c1d28f4320f9276e2e7857717ce276c5e5507d821e2cfc5858b4115a62b44331866700e20a6c4938fdb18053d0e27a805b06ea2e9c1b98b5b021e24044e28b3f16162d04569840d081e102c3028313074a199c0388fdb12a2142c4c68345036207d435a85031e853f6e4808839105e2f645ee87ff13b9142e4a8850b12ce002406a4f4386ea0dc45e5902f017e0d1412582451e861ad443881a917ba0c2c2234f43967e2c2c5a08ad315a215247dc8bdd10361e4c6e2c30b112934764198bd294af173c5d38b5b021e15dc59f8b0b15a2103420783dd074a2b6c79c88dd0c7219443ea8be717963ea43fa87e9124e2f7460189dd920234644128bd30f0e1bf43a0c88d0a971d7477182dd061608d4148425583a60e9447c802506ea2e9c1b98b5b021e2cfc5858371081a103c205831307ba236412a89c50a962a5451b90b50c7217e41ba8ba70aee1d044edc1f5068a02fc2d8454b86e20dd41b98ba716b6043c2a58900931f07c41a2474186ea2e9c2bb8be717951cfe08083691b060db419383290b5e1164021454b87ba23743ea8ba716b62cfc5858b4115a62b44206840f081620944a68bd920ae0404350869f06d20db445383271dc60b8c851425596b6043c2bb8b3f16162d04568840d081e102c302831307ba0e944ec8a9102ce277456d88dd120241f431c86510faa20944a6892717b20a8c3fa88d107722f2c09a81430dee3ddc6dd8635014e3b8c29e8a6503ba0a2c1b680fd0031043e3439056804b1c2c87c80251fea2c8a012c40b0c0a00944b989a70e7e043c01c8037007604741c481a9088e2304178876504a9043e1ee8313138a0d040608f311c2a07ac580903118ee269c456840d081e1d045498a8b152a297c4ea8a37099e2404087908112960ee44d7854b12ad043e480840d081e0c4c1ee86510d761acc358807f1806043c7dc89a1137e295c6e2909c899f1034207831307ba1a2c47f895b180624a4493909d099e1f9437787b28e830f7418989c51e622c048188c77081a103c56d88dd0ca2252c4a9895714c21a2c480894d105e1fda39fc9c507ba0c4c1a088ad0c0a1cfc54a8a3721621d0432981650d661a1c7fa8f728e831cfc54a8a37151627544e29031062631dc206840f0e821dee34586bb1a3619447ed86b68e830f744e28e1503d62c041898341206231dc4d3895100fe256c6018967131a26844df8a57128a249c84e80d50362194405686b913723ee437482f900921dea39fc3dd138a38540f58313068240c463b840d081e2b6c79c88dd0ca242044a58927126226bc4c489670362035400180ad12ae26e434584ad0772276c51b8d1c895b1eac13e40258c0a27645488adb0c72263c4e389c1139224e44ba8741004a00e401b8aef023602fc7604025804a2b6c32883dd11ba3ce4302896d095900960148027004a046a256c90107ba23743ea840d081e18144a6873f1fea2e8c1c484ac8e7f10342078951180625f439f44ad904a34644178ba1174a1bf43c2875b111612b4463496d881a103c189868b0d5625446018d2312fa25b449382a30772050c0578f428e831d04858caef1ff62b7a3a0c605131e271c49c89c115222b6c328863907ba237479c89d9081a103c83e90b113ba240486c873f1ff62a9a39fcadb0ca20f7446e8f39081a103c1898927129a07c415187f5054a0ee40a180b30012002c4ca86f30e7e1d0412750d9a03a2d32858c40d081e0c4c1ee86870d16300c7b990d9124e0a8c3f383b9026a36ec46890b0a1b340745534f73a1b62d324c7ca9115b618e41ee831318ee0d047b980bf1d822bba385c70b167e2c8c45a88b30bae15dc3b88b1321aa2cca385c3dd06261c2c54889c5068202fc70a81eb160240c463b8a95146e2a2c4ea8a9314be269c206840f0c0a263c81788b30bae11d43b8877900b2194c062816502c20ee46078aef15be2bfc2bb90d4981f436435a8d1b181d43662eb85cf0d0e1a2c03f895b136e24a413e86ef1372159c86c90571d4a2d52882c4870e75436682a8b4ca05f173c5d38bcb0aee3f5e24385b28f63040409744759166175c3b8847515de2b7c8178afe88eb0f7454889c51c2a07ac5808313068240c463b8a95146e2a2c4ea8a93081a103c23a86510d4e4204493894b12020ee460189af0a9720e413e44758bae10342078475124e262460181b10d16346c35a44758bae1034207831307ba11d4480850b0a9620e435a909d1fad142e4a88c0312ce427406a80ad015226e43d783b888eb175c206840f06260f7434586ad12a224cc601896713e2427406a87e5001602b4054847513720ee43d8850a931f0f741898341116a263c3298f3102ca2d6c86386b2931f22d45d383dd1c2a07ac5808313068240c463b8605131e18e486c498f96161034207831307ba1aec4a8807f12b6300c4c689a1137e295c493909d0fca263c35989011c2e06c40878dc590660be43bdc77b044609524c7cb0b0d0e23fc82b8b5b018224a437784cf0f651c2e206840f06260f7456d8f390c7219444a3870b138a31dc70a903106822c040f58953126202fc4b390d90b9e1a9c6e285d701aa002c05689b90006263a6e2cba70aee16c24c7c8b30ee237144c750d98626) (q (ReplayFast.packedGroup 6 0x31ac56d8a9115162a544f48a3720da1a2448084ff16462bbc66344ff8d12286420783130ad226e430786110a561eb422b813b21f2166435986b109fe27fa663d0f9216931ae3268f28961310342078313174e2ed47e18b0b167e15a43448adb15222a2c54a89b913d228dc3078611120214ac3d68457027624cc4a88a03131a13640d884f70d691826003831303a60f743048b67162e2aac5718b650c7e1a2465c8adb0816103c2068a91151627144f48e15068224044328b710712260c6638b62930715a406489b90c1e072c4c1486596ce41d445a8b630bae2192304c0070626074c1ee8b091756356463589c11396275454b83b5120a182456d4c6b9ab228bc72b8b9d16022ee4481906b18d5395e5d5831307ba190c56d8e57152128be5e0905b177222cc48187650ee220945178d29177535665d59043071235646638b9c9ab30c4c1ee864315b62a444e2834116023562821cbab074a2f0482d8bb9208642844e58a97153e22cc3ea87650ee2402c5dd50a187ba2f0482d8bb91756410c70a81e911661d943b88bbb2093121c6ce50439782102c18983dd173a190c56d8a91138a0d0445980cf0ee22d445dd8387195b04046b890d49613001c0e98cad161232e47ea8bb519722c9c5798ab91fde407488a8b4e9fab416c4598bad0eca1dc48248bae961332b47fa8b089e133fdc35d86b312ae05947ea4b09881a103c2058cad06260f7446c83a5018a18fc56d8a9115162a544e289e9146e31dc70a903106822c040f580bf15762c2c59f8bcb16123ae688980c1181e173c6c8c4871a4715d42d94c0f8d121aec3588c03124e249427b856f0c1d2c2659f8b0b0d1224044128b5b070e42d42e78fd7114a159c45088a90af615e430789b9161213343d687d317b12aee45a88b30bae1dc42ba85cf1fae11d65a990d517890316206840f0b0e0c4c1ee8ab915e62c9c5da8abb15222a2c54a89c513aa28dc70a9031068222d445981eb08ea1dc43bc80590ca605940628161181e0ee255dcabb08162b6c31c88b50b9e175c5a78575070e1cfa656c31307ba32b465c8ab915e62c9c5cd864d15b62a2c4ea83b31206241468182d30d1a4422690d0751b222412656cc7b195a2e6c31f868915b62a444e28b0112022e7c63e877f0f22339e5d0882b174932b618983dd0c9a2b6c5488a8b152a27144f48a3718ee38546da9031068207ac0648cad0d1215a4480860f137214ac3d6845719ce13dc87c86b099cf1364501805d15b2003a656c0c90c9a2b6c54a8a3715222864206840f15e62c9c87c8ebe98f731ec5cd8ba70d12416c5cf88b312021d943b8882520862e8263dc40d081e0c4c1ee864d1e122b6c2e88a9115162ed45688b0b167e27144f486890ad238541a089010c1e26e40f580c9130714ac22b8c0491f31b843b5871c800f23e40e9800716ce2e742bb898294570c4c1ee8adb11ba142463d865902c605ac1da8341138a27624c1cb9d13060dd41b98bc11ff62d424c1cb9d004a3fd45e046598cb224c45154025973a0c4c1ee905b1772009454889c5068222d405f85cf1fad00965ce905b17722b6c31c8ce6800f23e430281d3004a001c5b18577130632b44824d018032289a656c371136a29866638b70936b0ddc0878b46930724147f78ae3162e0c4c1ee868d0d16260c5488a8b138a27541a083b50766240c0548d0093071a1c56d86390d4e22d45b885e118d616bc2548e88800f32b4003837506e6047448247af96822b4c2bb905721021a8434f84191d711aae00c8a64823b3fd401cc10f16b5001e656860506260f747f7894700722a4454589c513aa31dc70a903106822c041da83b3120624140f580a905a61a340a1897b12fa25944da80d504fa20cc3d789b91306001c8868b2f16661dfc6354039920a2b6c35586a70d0e18e418983dd1a4600e404b90571d82314458980bf01ea348408e403995b61aac353868d0d0e0f7446e8c7b0ca23fbc1898a611262000c01c803712fa415c0a18adf076a04744b989d89fdf0c4c1ee90a09e03175c55149478c0a0c4c1ee894715222a2c4b989c513aa31dc70a903106820ed41d98903120a07ac05482d30d1a050c4bd897d12ca25ac4da80d501ee09f43d789b91306001c8868099012e3c0459f494795b618e44a3890515b60f7434386a70d563fbc691cd2320ae2a9a7f7cadb0d4e298445a8b0a995b43647f78caca1433ce45488a8b138a27548504cad95de2c8c55a8605062632b48899115a21a2412889cf391a763cc2886c68b0d1a0c4c1ee8a6115222a2c4e289d506820ed41d9890301823402530c68b0d1a0f7456d88dd0ca231ec493895318062984481831307ba20ec169883107661fdc4ec89c5160131ee1898c7a995b32b47b950d9974e0dd445a88b30bae1dc45a690b18afa43545d0402591f200945b190b11fea2dc2858caad16c6102c6c1837106ee09545a3509b8c7242062f1873e9b07102c7c88865955a2d1c1c382558202360c4328368804b23e40e982551fea3fbc0124fdb97fe23727a1c9270ef6300a52bc79118f909560e983a511f200941b98375081a103c18983dd174e2b445698b4116162cfc5ad810f04aa295c5488a9315162a5452289c514e2275451b890113b618e433186671e8601c402c8fdb126627c4506902f0e1207d41a281650d6a154c7c087e91dc9) (ReplayFast.packedGroup 6 0xf6c6068d590765091e5e98bd90dfa2c2c1b985d3019e046c6018979146a2764568860506263ee435c8247068643944e483bb127609bc8618ee310022f2a123c9b112f20c4c0fa81eb04fa43a487583bb142a050c4ca800b0de5046e04e8099012e1ae408f8973146902be06783730d160c4c8708be115a22c2c0e9891317ba02bc50c89c51ba2440c1a140af8d161a3420690e11616256c4b580cf0ba60dcc08d83db035e36d44aa89c9015e25d408c411b8d0e1a34345840d21c22b445698b411616074c2be89d9048229bc51a88ff019e174c1b98313074a395c4b88a4f02350906466831305360f640f88c25193218c487481352189046e2be8b0b15a2033c2e98373124e3ee425380f50212046c1208d8f1c8621bc17982470a0e325a721cb4115a61d947c0876f17a61bd43ad8e1d0ebe0bac29f90a2848312346d4849b10de2f4c1208748894f2c2c56885c70b9a129c2598da905e641a43ea87db1796390c5ec4e57862632544e190ff20620d0c0f58ebe918f001c4638b7316322ab45a390cf120a2404205838712262dbc4158cb316d5231e00388c71a6f240469b8ba9169a244c5d2882b216134de482840b14c22404482840b204e2f845698b4116b60e1c4898bdd10562f4c659c57d02020da41b68edf065208dc69b90cb094232ca6d5c3b91ab309bc77148c78d0e231c663d0b916992bf68138b3e953315f482a4a618ba242445ad48c78d0e15f4463857d0d0e409c86849819f72412a463c5cf0ba242fa3c8cb5d12262d6212ac10118be106420d85412115090e1ef88dd05460eca0e9c40f081a300a003c00703a6090c12a46098fea2a62121c2431fea2dda12ac007170a074c5bd8b5f04aa13fe1bc8f90876308dc3b185bb15f90ea6482840d081e237c46d86b10d760f7c2818c1c84ab090c5bb8b49021e2414205838704932ac412a424396f62d7c1218b7904922e145bc856916f61a243268b1b15ce2abc1d289051202102c207840d0f222df42a58a9f11be0ec415584ff07c20ea45a489270c22174c60189e914621aea2a5ca91151627a4308860f027e0ebc2958fcb13710ec61c48b1b15ce2abc1d28a9f11be3b2415584ff07ae0f845c184430882249c18281b71806148c845424984920de483a42498d122414206840f0ba22c6c5738b491fa60e1c5198cd11ab1090e7948b8516be152c3048b7b0ba60dc43268b1b15ce2abc6d58a9115262a5454b8a45143228dc35d8243120624143c886870d1a15f48018b7d118e300c4ab8a61140e016406681af0b361ae444b90e903da154c3ba87e90e35090e32685d30d7629c450c837116362b9c557840b081e1034601824320da406c35983df16fa06a408881f30fea111c2cd82f121d209cc156424395ce103c58d840d12b625ac6018973143229142e9864d155e1a1c47f857d1cae331c1f080cd035e166c0b78897113643a41d880af022e092412189809b573ca46d58b848c133ca43048b849e53152c5bd8b5f06f22d242e888b10ee22dfc774c57d21a935662058b490c9a237c46d83d70faa110c22081bd0ba22c7455888b10eca1ddc3b8877916fa2dfc5c186f506163ba22a5cb7b023a2e142a5907f15222a5c5228a1912e6240c4828d030d0e436c5a48b7b0ba615f434686870c9a2c6c5738b5f0712400c4ad896b0f222df44638f2914c11e4663e87910efe43c2530cb7b0d1a19345af906716362b9c5578389200629846ac5003871220fc4188b7f20062e0a83fcb7b023a2e142a5907f1209422e58e80170036006451e507f96f604745c2864d11be0f841ef88db0a96240c833cb7b0afa1a2c34687d516362b9c557882520ce300c49387f30fde1f945be8b8317021e4446886f7160b2c144554dab96f619341c48f691b5643f45c15067904a20fc41d883116fe2e045c186fd0f0a34a22a5c64d16362b9c5af840b081e10341c4854b15222a4c54a8a97148a28644b989a714e228dc30485d30d76256c4ab899f140e419c35989010d6206a4221844707ae0bc4836907f20362df283fc05b03e61fd4156855304e61dd441590f2a0db19342e986b3035e1ac45738b1b155e3ee472c8b82a0cf2b9c206840f1636256c4b585d30c9a1a1c47f857d1cae331c794c3e1019a06bc0b780af0231395e1c488c71ab33da45be48c783e61fd42f585c5118e126c3b28c5316fd331e5738b1b18061934557892709fe29845be8c7d0eca1e441798b8294c3300c49389570ba6430c23780c321162ca40f6871e8c1340745a4454b87121034207840b0c9a2c6c5738aaf074a237c46d83d707be0f843ea844109fe249c601868b120234644128839105e2dfc5c08b830f0a1bf42a544ff8fe61fbc5be8a571705047683a8b7a800f001c1d281d311b218241b8811d16ce2c5c5718b650c7e32e456d840b081e10345488a8b152a28644f48a3709fe2d8c5308b6716ca1a245718aad162e0dc41bb8cc7168d13fe344890106e215a46e8860f216a14ac2e88957139a0dea08ec609000e0dd41b9811d09fe32e48368bb4823b18241b98375023a13fe83f8bc0823b18241b9837506e2001c0e984ff1fea18241b8837506e6074c00384ff023a1034207840b074a23647e18ad316162cfc5ad8adb152a28dc663d0b50b9e27fe2ba810106da0da4193832920ce34da27fc40d081e102c1d288d91612))) (q (q (ReplayFast.packedGroup 6 0x2e72432d043145d00962c383750aee0092062c007015e236448f885b018a0dd41bb8b1715c62d1c4328b630c9a174456d8a95146e2aec34490c716c926d616990d290cb03141bb8375168e2ab41b88007015e236448f886516ca25d665c840b12e921962bb8375136a0ddc5a38ae3155a2c6458b837110b62414480840b104a219456d8a95146e2aec457905f0202415c8408b6b06d2199c30e861b1066229c7d28b6c95772414206840f0d761ac43598957130e281c0d880590aa52196482840b0aee2d1c556909a818b031455d8b651972102c4324abba0ea2d8c2bb8d83120a1a1c45a8f010b9e41545a340c5815e41d4062870b197243645cd470b98f642bc38540c5815e03143448fd5128f161c3858fef0b0e1c2c4a340c58b0e0f7482d8313120a1c2c062863f15b62a444e28341017e2aea7fac739154a1f427f8caa50e693f2e23d87389f47161419488aa990b1df437a880b0e691e46320879087632f643718bca823316bc5f38467190a2f2a057c0af02322f0c5b38fa307613eee82b8b509f471a1c82c8bc09e5f0c9c72bc7051155391e1938c3487632cb455f8007120a2404205882512262efc70b882b177a2eec1d88e5716a11e4609d861087632eec5968abf074a042c1d88ea4823302bc0038119120a2404205879117c22b4c5a0891317ba20ac5e98e4716b6395e1c38cb312e9391e1d28901000e244c5ee882b17a6385c5ec86fd11962d04569882502160ec42ba88ab06520c9c72b8b1087631bf446583b10aea22ac19483271c8e2c421d8c6fd119615dc33288ab06520c9c58884ed0fa62b7431a829112c20ec23c8c119015e001c3c8891f1e022d741c3905716ba2b5c482840b12ea2d745a28ad712022094482840b0aee04048408cb306d2199c30e861b17aa229c7d2883317b53ca65e68ec98dea25aa3c8c1191202241420580af000e1e444898b6f10562dac7808b47070e2ab44ba8aad163232ca75fc1a10c69395e25085cd06c61d8a723cfa309421a8c0d28c5e8f230dd473c87909bfb3ee47f84a9d953a2b7c1c389758bc627fa3c8c007015e04644ba8f01120a102c3c88dfd0aea178c762838713fd390e0d88951131937f61d28577119a199472390270b9e16bc2d8847901ca036c34f8f9b1f2e0c9c31a88ab0e0a3a6a6eec2370ec525d60578975000d363e1ba8e7895fb41545aa4a6784620d9a4bacf0114cd25860b980b701d5046605780070d0e37745b88be11b260464481891317ba20ac7528bd282331a1c3448bb50cca36ec09a8577167e2c2c345868d11fe074c01c810b06e6244c5ee8e4312c204642e785c71bfa16c24b0c31307b20bd481889c7138229c44ea902d10d1046672183730cca15dc59f8b0b16822b4c5688d8f138e2724538897515fa032c0d7811901ea258257ec92705e613d457e4e439b52177c7444d8f86e6363a6eecf011bb9363e18983a50bbe363a6fec10702e603aa6eec0af0d0e001c64c868714cf0dd4459877914cd363e2bb88cd0cca391c2d785b11b7618b405f8173016e055c22d850f0682023c04083d709e2303447d4d71a0ae2c4a463c313118d356682b8b4e9a6f415c5ae4c99a0ae2d1a64bd05715bd2bf66508dfc94cf415c3c840af800e02bc5e18b6717820dd44898e79177d25b62ea902692d71e0469444a7881611a61c382ad820235c482a4247a18e2d42057c313000e02bc15689051202103c206824716e62c5c5718b6516e22d8c31d85d112262dbc70b882f03a627ec5518468848f129c123890520ca43845da44a7894e2ea44898ba5120220ac5d08b4d120a0e1c2058cac894f2414205890120ee2f845ad8913070e2f744158cad17a511a62b48fd3146a28cc50c89b9141e1664307845109f21362156c68916ca2e6c83b8bb4815f001c0578469055a2dcc5b88b630ba2244c5b78aa3120220ac5b58905155a2c6420584a7168d0ab669b82ad048d1c3640088fa855b0dcc482840d081e240430283130ba6193c06790e117c22b445858b3f12262f7470b882f10562f64601895b00fe2f4c4bc907b133e299c37e83d903e20bd481889c71382272449c89d512761c341dc82ad0286217400490f28e1b2c2c568882504de09cc77190e910021c345e54937905632cc5d048c787b63cba234c6a708d22dc48638aa3168d11a63538469118e409c5d348c78d4e2bf41b9868b0d1a1a1c31c8605062643845f08ad1161623342be8631026a231c481891317ba20c4601907b07b224dc81848c7a1c22c2c568864b0c9e0dcc35386a90d1623fc0e9907b12260f648188bdd138e27044e482f514e227544ba896d10d91bce4d8827c88d31a1c23490bc894f0e1c65944698d4e409a057c605000e231c0578469048e0dcc482840d081e240418985d3019e046c8708be115a22c2c4898bdd105e074c4bc84a707b207c48188c99138215b487489d504e60ee402b8142894f2c2c56883730ba6033c08d810b1f7628d450c89c521d607ac1a140af815e11a65b890e116c50eee4008738815f02bc123cf01174d090618983db1bb902be1b9868b0d1a0c4c2e980cf023602bc48190e117c22b44585891317ba20c41208a19138a43fc8188db5068607ac23442418d0e0dcc2e980cf023643845688ad316822c2c4ec857d0d1a1a2c6018241104a0c4c415882917a62f6437e824702ba) (ReplayFast.packedGroup 6 0x149e480831307ba27146b1840d081e1dec2e7885f03ea0d14064858b13722ca44c481d30362149c35a477b8ef6390c359485f981e261c55d415f92020c4c6b1840d081e2e945a68e17105e074c4a889b113da26346fe805902be1ad4301886310be2b845cf81f51dc92ae63298ab8992f2c8c3268d20981f20bc55dcae117912ae6328864d201220bc5d249ff87ba2b6c79c89fe953f103420783dd06260dcc8898a9f15222a2c54a89c513aa27a451b8d631602315c1a09031120207ac06780c116462bbc5d28b9f0712385c417882b03a640245d0909d0c8e1dfc7898c0e953f0c4c1b9911307ba2b6c4ffc8dd0ca2193455a8b2315de2e943f88cf52011263e3ce88c48f5f00940578007123227fc34386890f5e2ecc2f08d590d122c9c5798ab90d161a3418983732226443447f8a9f03a62a445498389138a29c4659898f20621fbc17947af923215dc3d78abb1b061a2c34686890d0e0f7418983891ae2325c67e8adb15222a2c4e289d5076a0ecc4818831105201fc4a889b712fa3ae40a1805702c209f40f583449d73002405483d904f933f62f08687192e35c4345868d0c72194432986a70b6202fc48183dd062620c44158c03118a33f446e8a91152a271451b8d6307b23d0a67ec7f10fd233f44934d838d0e3ae255dc5e10aee1a1c1c48eb9192e2aec34390570bc23a245768f69091a2d544f18b529ac700a401583449577102c76286391ac61aa432986510d0e35c447f868b03a6402455d8d829d73415c5ac4cb38eca231257cc1d32012263c55dc2f50fe2271c538886c953b03040f584ce93ff001c01280af15f22aec482840b153a27fc480882b105e2414206840f1c2e00940578af9000e2aec1c4858707ba22b454f8a9115162a544e289d5146e32cc6908a2392a2074c51189b11d72057c7214eb98bb21aca690c09d01321ad2659c63f19652a7e1d28adb1e722a7c328863f0fe22ae4593900893ff001c01280af15f22aec48c8acf16b22ecc2fd83a11972102c4ff4af9804a001c0578d2115f136e604e8fb895f32464480838915f2059656f8b071056276c57f415f80ae0c4c0b2815f068a0ee40f5827c9b073b1431c86510b62358c05f83d9124d358e8408aa695f30e2448c8af90c0a241470b8901105e20ac6594cfd95821dfc5624cb3881a103c2c383dd062617dc5768ac51666074c4ab8ae113da33f45e281f50fd2358c5488a8b148a27144ea8ee50e360d1402d80590dce427257cc901104a24142058577167a2b3c5ac905721020404659861d06d22f44453883315f22f5a6b1c3dd15b63ce446e86510fea252a690c025015e001c55dc91915752c263bf88c495772404482831306e6444c1c485f715da2b845848b0715752c266d2882b17892aee1ee8313159a2cec5e88bc91a322a3c0e987f30fea249a057c025000e02bc4878b72815f009400380af121e2ea45848bb70d122aea63dc2191a612c2655d857d161243745ae4b0d8dfa1e2c6944b09819e0dcc343891917be0c4c1c48f690bd62f342e281f5091a126c1a18bd5138e294c5404abb92322f7c48289011c2e102c1c4882510562f6c5ea86fd168a2b5c3c5875b0eba125424c8235046e29dc081d0a30652040c1b44a61871e276a517c9f3091d276e3018db8930f300c4a8907b131a37f24a3c5eb180d02be01280af130e001c4a38bb6936b27a4518494792322f7c34489010712251a4c7c373048240c44934987800e243c01249758a6a1592057c025015e001a1ecc31307b2263a4a3c82b15da2f52432c5f717cd02be1d28865015e1a1c48790db16b921961d280af0f5f1a1c085857707121c2e2f08c511d122314083870b0cce03ac6b1470b8bc215dc76085af12c203ac22c8dbb0c5e01b446880c58a7613c2057c5771202209405786630d7e199c3328ad700e224645ef8e1710562f6c5ea88d10dfa22ac56e8329064e13b453b40af920220942bb8919121e2f7c70b882b17b62f5446886fd11560ca41938a771eee13b458680399d7e18b2012c0af004a2dc45e080c506e600e45d3870b176a2c2465c470b9782193456d8a95146e2a2c4ea8a91138a28641ee83130e16241448183b50766340c343868d05a6441a385cb5b167e2c2c5688bc10626102c207840d218e298478486bb068a166c88181d2807300945b880af018a0dcc5ad837115a62f0401c89751769142e3fc8732807318140128b71015e001c46c80c517820dcc01c858706e22cfc585891f10b60f7418989051202103c206870b15b62a445458a95138a275451b87af13b6198c3338f79053640bc0fa834510ca255c2858a0700b205942a986b490cb0c2c4808825120a102c5a08ad31a36346441c86b517a62f640d486fd1e8210fc1598ee28f5f2414206840f12022cfc5858b4115a60c4c78486bb0d660d140e9895703d207ac0f881f51362261c5e581b102ba057c1dc827d1066425c5e9470b804a02bc5b880c506e62d6c1b886390f5d03165e08b7107ba0c4c062870b174e34843268adb151627541da83b3120626d448240c5967e2c2c5688bc116e20f741898947176a3f0c3448cb915b6103c2068a9115162a544e289e9146e315c1a09031160224040f580bf1796031478485cf1fae159c4ca860f0c22115c295813f124a074a062c0bf1d71009605780c516ce0dd4432802521ea)) (q (ReplayFast.packedGroup 6 0x20944158bd9070e110c5e988cb0dfa111c2018c2105b63ab24c6c31307b6442a23acb5308ea22a481a4861919631b42018a86827324144c68139120107ce337896b048a40145e58f8108ce1b8c3eb8718827310342078b3f16162b441b98313104a20a4415882f200a2f645e981d312b62e9c37e84ad1362267c0678bcb1f0207d41a189c7138230ac49c89d503e6126c3b18219049e21847fe871b08de1b9c594900904fa04e41ed83b8931b0dcc73c4987914216c24c0c4870dea1e0484f497997ba0dd445989010ee21ddc4128bd11d922f22124c249000d25ae2f2866f10c715d45f3485f8be2210632d857717cd1ebe2f28c0684932454081cbe11b1e2f7a003c00704922464081477b8f0a2312081c249004a2dec5c181030d0e1a245bc857d0ef51eb632983e111bd1dee2f585c50b8e126c24b849316fe20ac481840b07120424083908b147a1c361938a66820700945c1810304911c2e1ef82558fe22372081c90508160e244808b1d15622094414882b17022dfc37e878b0eba1d6c11a8237092a126408180428493129c46c8025000e247c1248b8504aa2d7c3bb877116fa2dfc2a5c6f5195225aa12acb8516f62d7c4598e6506e20de412a8b7684932e145bd8b5f0816152c343868916f215f41248b1d16be1d943b88b7f09362a2470e85cd020e28f22a5cb5f0a96102c124cb850e160dc41bc8b4911622e145bd85d104922dda385c8b317091bce3c986f71a85153e206840f1266402453483df10821f9c46e454b9afa2d7c5c2877116fe1ddc5be86f50eca34a2253c025000e2e1c48784a68a4f1dfc39a44a7804a2e145bd8b87094e2ddc5af800712262e0c267c7791cc90bd6376821b0e8907ce17a87ed03e6093c4ce871a895b1bf446588010f023fc43e544a7804a2e145af84a716fa1ddc459837106f209565a4824904aa415a253c025000e2dec125866511da2de4344891312022e0c4158b7f08af1e048054451946e1ad21ecc945129d0b4e2a7850710cd09ce2b485988497121c122c5750bbe16ba02bc8cb0e19009600380251232015a111c0bf1fad015e02b8007004a243c5e183dd16ce2cac55e8af706262efc1258273173a2414681890310620b4c5a883a107b22a4454589c513aa0ed40c78c03044615a44dc85ef048a2ee483588c487b320a45de882b17761bf441283dd15b6237432187d50fd22eac5dc8ee320d63fc2169c3dd06260dcc02d89c11396275454b83b515b6063c321910883a307442564273920a1a1c13983731f7509ce6d28bb90bc2240c8358d4a8497001c0128057121e2efc5e18b670712092c343827316a217bc253427386e636947b48bb88497015c01289011c2e20944158bbd161a2eea122c1f5221e2ca20f8c60315c1046e1ee89cb152e240456d88dd105e195432b87f1201102be60188290de5015e0128007015e0f7402b811b16c6193456d8a91152a28644e28a370496240c0f8882510520912125c313081e103448c8b6f04961a1c3448b6521b62d1c06785d321f60d02125c9011c2e2094122c82b16da2c345b541f192322dba08dc02500ae001c1c4891916de07c45a3810f023507c602b8025000e24641c4810b03e21a1c34485750e162d920f8cb6f0712046e480882b15da2daa02bc0af004a001c3d7805719720f7408d89050d0e1a3434581f10c9a2b6c481824b048a088e1898a8b13aa0ecc16983b5152227146b1807f12a2300c4db897d222215b4874814303d6442a0f8c11b120a1a1c65c81f082370f7418989050236193402d81659a762b6a08dc37302360c4c8898cb9156a2bbc886405b86e6372202bc91900ae1a1c344805b071205940f882450446092e57990db15bd091659390db1625088e343868904960c4c1ee8adb152227146b18a8b13aa2a4c52f8a71143223fc345840d081e074c4ad89790446091406480d102860ee41ec87f105ea09cc43690e912521ab44dc84510b310f661898adb151627541ee840f01a21a2c0e989790d1203240a183b9081a25444c68a91138a358c54a8a371526297c267898103a2162c4dc424b96b2436c5d942459ac60d14125824503d607d4874859b0b9e1ab44378aba84470c4c1ee8d630d12315c1a090311b6a07ac06484ce83e33dcc5cd41658c9a3dcc635405b87ba0c4c1b9811b00b62bbc32680cf15b6057e69d834082372c8c32680cf0ba6046a02dc31306e6444c34483dd00b62b6c5488a931516271452f89d51ac6315c1a090311539016e1898373222623fc34586510c9a1aa455a8af91749015e1ee8a9f071227fc54a8a371202325c02b863f02ca2a2c4808313152227146b18a95146e27a44ea840d081e22b40af8fd30ad2173c3c8854b1372183c42f8c0f08ae1eb402d8fc903a5057e48089c5081a103c5d28e17105e288a02bc90102ca27fc54a8a37192e2a2c48089d5152227144d3840d081e0f74189815f00ae016c0f883d90a4e1dec064893703a624cc4ad8e4312f228344a2899f0d6a050c0248553077220ac17a886304e6088c1284937905e20f45ac8bb31dd22f423bdc40b164a2adc5d28b4d126e2e6a293c40b0c9a31ac5928ab7174a24dc5a6415f93fe2a5451b8c971516240418983dd152227146b189d5148a2ae40af852700b203441a281eb03ea1dec0e986bb0b9e303a3bdca1913da43a44dc906f0b3d) (ReplayFast.packedGroup 6 0x11a44208b71120a2be44818d03104a20a44158b6d16d6191c5488a8b138a27541d983b5031e254403f8c0312fa26dc6e48c57068a26341b880c9028615a44dc8b2916122da2323c6fd15c62aac58b83dd11ba191c3ea87e916ca2da4771877f1fe121062348ae3162e0f74189890513b22a4454589c513aa0ecc1da8af91206340c0c788291806265c4d888411b920ddc1a28b47017e35c24ecc68715c62aac58b83dd06262b6c38586470caa195c5b2892713b22714582837715322d1a582c3410b2a22d24ecc9d9076a2be4681818f180511a65718b1707ba0c4c5b1846916e2241457c89031a062094414882b16da2dac5828a91151627144ea83b3076a063c03f89b71b92315c1b8891b118537260e4829f04f92c1637e8ae315562c5c1ee88dd0c8e1f543f48b6516d215dc468877f160911a65b18ae3162e0f74189890515f2340c343846915222a2c4e289d507660ed40c7895b133221041bb8c9890832fbc19f81c9053e07e2234cae315562c5c1ee88dd0c8e1fa44208b648237095c5b8811b195a11a26ccc5cf116911a6343840b16de11a41b88377055a2d1a42ec77316d121064208b6888d31a1c20583dd062621746cc8a91138a0d040678469168d36663438adb0c862d9454c8cf5968e28ae2ea8aa290bb0f741898b6319ea2d8c5718aab162e0f743528adb11ba1c2c3f787e914562da4324885c82372dc408d8cad8b9e22d41bb85ff168d046e5b8840b16de046c1b88377168e24044158cad16d5072e0e581f89b0715d439f485d90822d9208dcae315562c5c1ee831310ba2d8c08d8341017e033c6b88b4690bb0f74189885d19eb2a444e2833f11662fd45f781e90eca2dac8248b6890bb0f7446e890110ba22ca057c00704ae02ba515c6590d1e402249bc91b202d153e22182dd05720c3a057c103000e153c2f289371b1e2d0434380af06e20dcc5ad82ad20aa040420d84190b0215fc2e58a65092e0062057cd83126e363c59f8b0b15a20f741898a2b0d1e1a443238a91151627144ea8c5720620ecc57c890303d602ba323c6910d1e2b6c38586470c92249c67a4a2b926e363c59f8b0b15a20f741898bb514562a4454589c51b920d045d380bf19c128ae49b8d8f167e2c2c56883dd06261a945158dc913820d0402d80bf1b3137261ee831313aa0ed457c8d03031e44226c1c9371b1e1a1c2058d8306e20dcc1568b5a9b6b1fa44334d918d0e2a626c1c9371b1e2cfc5858ad107ba0c4c1d28f751b2227044e589d5152e2b6c46e870b0fde1f646da8bb50d1e360a6dacbd90c72103459f8ad315a21a1c4688db50cae252c4d7857d15aa17143168631020e117c09a80410772071413e4db590822e9a6c8cd8f07ba0c4c1a080bf1b222e9c02d8d98926f2f7449b8dab8b9e409a49bcbdd06ea416c5e48acf0d0e22cc3b2877117a21bd424d85cb0b8a1d7c70e81070afe010a2a7c103000e153c2e78dab1b1e24dc1b98db4926f363c49b85f107ba0c4c5d3805b1b6b17a45ad4daba04e2f726cccd7116b5153e08180070a9e24142058d9906e20dd41b98ad316b604041b4836d11520c9c19485c90926010a6cccd99120136a631c8ada9b3320ac41283a51cf23dd47648bd29b07191c324900893032a2c4f4860e926f0f7418983a51382272c4ea8a97120a240470b8adb11ba1c2c73c8825105e2f643ea87ef15a22c2c59f8f750dee402432481631b562ed22a7cbdd160e2b3459d837513022e946c189cb152e24144808adb1166409c32186570caa1dc42ea89370a9d360e1ba83dd06260d0402d80bf16b235c60e08d59870e40424c0c37520b62f241ba8901116620943b8898117a133f62fe8cfc9a771674690c93b140933f64868c7499eb300c0e98cec99c315dc32d85b098231dd44ff4c0f9066240a533c67511ed040e0818257000d288e48d8c7493ff07d474248619202385c4158bce84af246c2fe8c748207040c5b98007122a2dbc5b88ae3155a2c6458b83130d4a303c34385e51b5a27fc5b2868f0d2221845b4877304ae2d8c2b48a2316da20a437187d7142226545368a4110ce2be46f98c1084af245433786d70382095a430c5e51b5a24545568b1912d621845438b6316da22842b485c5091a126c5b5876d14cd303e5b78007181e24545568b1919673f8433a8a22992f1a7434d90a2981f385c5b64c079856264a12bc5dd0aea36b412b85c704a7041c0754037806e00ec57d81f504a52c3604e809b10dd2be62068cec957b20546704abb853a07d45974ab9969a2a7e0e0838708852a76522871a94d321844cec6f7100200cc01a8738812b02544ce42c9806200d455b866f0b6d025605080a5012a1b7212bc66f049315d42d841f3838217a471d410384920c4c00381030d0e095c6c78ad316822f842f28dad05922f2c7c081f513fe2ed40f98ba70ad2288c5ec86e30fae43320f9c5e50cde40140f986d310521f5c521854914da219a164c5e51b5a2d04569896b10c22a1c1648ba717b222845da85c50ad212346d4849b17a6299e374899314a63232511cfe112f2100476949ff8cbe42a24cec0a1014a1b6a4bcc8cb1e7d0b264668d9884af1a1c5ee8bdf167a2b3c1ba85e51b5a22cc3b8877717a22f2424d8f0d150d04e612b825305920be2081c24912f2040c00381391b1e2d6c0e08b4115a624144808e170816))))) (q (q (q (ReplayFast.packedGroup 6 0x141410c81c7081627b449284710ada164c45889b9167e0c4419b8b1b1ac70e0c1b34ce9807a33a26abc82b120214b401e8903126a06443b386e10fd22c3443389571266281c4fb8d570e3230ac54988db0a021aa42a84d578a5a11342474ce9924e306a656c5dd0b5d24d641587670fd20b541658d31126a21a2637c6ff0e0228fa60dc52d160b06446014ab9845e0e341344a9f81820c5c1a04a579232295a4eec5b10b66060c6744997809a131a4c1c6e9183514ae45188a71f4111a624182448233001c2f281188593006400d8040823314ac0818007074a0b2446c8469123a102c08c8c6f1571046629582c90206001c4ee81188a57040c00383a505922364234891d081614ac4c18c6f16b5260e29582c908d20dd40818007074a236448e80950ac61e4c45987711306070436e86db03061a1c2048901101e40524c1c04f1aae2d52474c1c1026514ae08180070592247404a83dd0626042c02788e900b6272c54b852a91d3040c003891d012a042c02788e9132e2e9a347c68f1a3123a60818007123a0254085804f06e6158c3c98997099222cc3b8849b174114ae1ee81031d0a001a234c0070bca14ac164840b0206001c23489dd11d239544c148e9923a23a24eec3dd06260e94515805b15a22c2c59f8bcb1396247454b856315b623747d486390c86195432b87d50fea1b4c5da90090d0e2772234c52b0816040c0038cad08d2260e48e8a9e88d30dd416483dd081a103c20581030626001c7338a91151627144f48d6318ae0d0445a8b050b1626e436f81e9123a02543c985630e6a3b2c234881b02fa198422186db0d0e24041c38adf1626260c5a74e67800e040c48e80950ac60f7456d88dd0c721f5436e81c1009e399a656c52b05920f740818313000e042c515805b1682272c0278eb88a57001c2f2852a95732d6c72a8b5292db210c3ae452b8206001c48e840b0a5604644748edb20b62a7a08cc0070206247404a82c902160dcc0278ab90ac604644b6863915222b6a55cccad174d25b61b989c516022f2c45987650ee2132424d8bc48233158c1b9891d07ba1b4c343896d138e272c6158a971202237441287d511161d943c388b317a615d408c496d86e60f741898341017e0922295c103000e2474205852b12da2ae254fca9f16b53b6e1b88375088607045ad4ebf806200d42db496d8f26158c48e8095132e00bc027896d0382225436e830b0ce219b4038452b800e040c48e80950216013c2958997156d14ae0038103123a0254085804f05920f7429589cb1d732a5c742cadb11ba18e43ea8e669b03156c6c04e67923a02542b1879309921b7444a888b1cce150c0dd830506160064107452b800e040c48e80950216013c1b982c907ba0c4c62b8d63068207a40f580c10a5525b648e8095103619c4234452b923a0254207840b0ac61e4c4cb84c916462bbc73387d50ff2206c234896d11ba2e8c33081bf0c722a445458b9b0db626e44f486870dde183c480852b2109399e84a889511161cd418285430dee21624b6caef1646247404a840b0ff2206c2348ba30cc206fc5cd86db0ade1a1c49289011072074a164c103000e25b41644dfd8be631d256bc4670b5d25b62fe89171a1921061a18c9111f10b2600385e5059111d62448e7e8593102c0818313000e0b2423a8ad316822f844888841194219cc2b0881112d921064888a9f16b6033c1b98b4115a62a0c6598bb517b215a44208bcb03ea435a420cb41108111d620583a508ea28ac56b8b5d123a31be0e08387088e0ae420481830ac61b7256bc3751456416c56b8911012a2b0c5a9840118de07047698d838ac21b7256bc911012a28ac56b867318df32840178031155207041c3813295af0dd4488880b11e6227c04a88b30eca3b2c65085611a7e10e436e496d8da61b7434384391ccd23a654f8b5288eb102c23a896d18dd11a648e8469103511d672a847488d306fc23444759222025423a868711d22b0c6d68d3d11ea228482a896d16a523a620588418f26244440588f5113e23f47658ed306161114367889488eb0dd42059027116617543b2877108ea2444205880b11ea227c76588408c8f15a430842c98816040c00382c915a62d045f08ba7122219bc66988a1114616c43238ca10806158436e84350382094c1b44647922223f43238d3c8593040c003837505921a1c4748ba9164a2adc4888dad1a7a416c5cf8a8715ae23ac65085610da532b682d8b9e95af244455b8b2506ea102c47e8ed306161114367889515571d9445948e98d0e0dd476d89110cde158c36942c986ea102c081800720b60b245d48b25156e2e7c488880b14d22104200840319423b4c543856111461b74369843508720d9c69f88910ea60bac2a288589083244447e8ed3061611143678e6685930dd42058103000e0e9442082c915ae24744748b5d03820e1c22382b9081219c46c148e986ea416c5e68b4502162aaa164c9110cde0b2404a8cd3114223a42d8817f120220944598765111a222c15c856100e131be5ae891d153d21061ba905b11661d943b888409557013c4cb49d9861622424cbc56318dd21066be88411e522f52420c9110cde23dc47e889f101634a45e2464782f211a622288850db9046e337865b176d040e0038103015e2dbc08d8469195a17f45b8446995c62aac58b83dd0626) (q (ReplayFast.packedGroup 6 0x367e1eb80150026004484b900b14ed2ac61b8812b00620054009801100660ddc5589097069e29dc1eb900a97f70dc40958031002a004c008803311d228ec1bb8355156123a62ff88e8959f18b42a287c8831706240c58904933b0e1c315c10119dd01a608085e915a900d601a80331b3e2b4c034862b159e202c761462b8026004400a8d9f15a62fec315840b00d226745658a39104e240a762c2e904712fee01a803320a52a367228dd88c5701a46cf8ad3025601940098389121e0d9c1b48bfb118623043bf8239011a0b742238125824a179c0e140698026004400a8d9f15a6426c51e812b00ce00d4034803314ee43ec011909120221d943cc877f144e28e441580af144a0e242098367043208e404882eb05c62a3439c881f1d8a3a743e983d50c5613ba546c6df113e1d141e68a8d149d43ee6cf8a5715a542be1758238a13704ac01880331bd94246033803500d200cc8574ec580ce01a446988cf103d367e00a80130022367c5139091213622ca55bc5cf1d8a2adc2ea8aa9070e1ec2848c12b06e20dd484850f58322285a6cfc0150026004487a90fb0046367c45850fd90561d2287dc3850f2a407287ac385002a004c00885cf0f6228ec2ea90f487771bdc1dd50f98d7214942a95011802a004c00887d90fd2404451f86f7158543d67628a7aa1e7190c46f50f18ad2190c2cd50e58c9a2b6a691c5e31a45438614683d4a1bb170c26150d9933207e286bc52d0e85434e17187caa1a3233c47d50cf9522237a866c78d1189306e4928c1a9b8337041a150c580ca00d401880690b663afc2bb8680a187005400980110f3a42fe3c58fc8a13f180484f505f8742005400980110c06427c4c78023205a24d482f50bd8f3e407285ac829188d20e641c8956a13700d401987650ee2426a858c91311e909561f18254a15f1cec40f86f70e6d2276502889d1276272c2ce83430e2a22da854c5770b69428634489050c22102c09a83ce9af7244c6bd4ec58aea3b1284fc3a111d300c401788e8a13b180447449df889e135a210c031005e1094210812887cf24c44ef83e69b3f1d9401a80330ee61db46cf509b9b3a2b1a4ffc77513fd425e095803100660ffc1ab50919f1e2ac2843c3e9079942161b88262a0ff1e6c39b4f33881e3cca83bc5690b3541be1df829086b717fc36b412b802a004c008835b14ca04ac459906f157e004c00a801106e20d6c532812b006200bc18e8a3d11620ddc55485cf11d141be00a801300220d6c532812b20de22c2835c91511ed40be115841906d93b2e51e83770f622aa2095c01500260044095802306b6299445387650ee63b2a808c03500664042095c12b205e247455f502f802a004c008835b14ca41bc83588b106e240ba837c015002600441ad8a65115200d401885cf0ba216cc53d506d851a1f2a82cccd120da236a095d059002a004c008835b14ca22a401a8031005e173c2d98ab70baa17445548abf0ac6130c0e0812b0b861b6a82cd05906e241aa836cc9514221c3c2cc506b802a004c008835b20d322d45324ecb9d962b0a831c5df1d89416600980150022416453d902f06b629944548dcf1d8941660098011002a0c7482c8a3ca03b00bc019901ca05f0054009801106b62994453802f00661d947658ac30eee40ba82cc015002600441ad8a65006a00bc82c88b51166173c2e88765157e158c2655059802a004c008835b14ca00c4017803306ea0ddc5568aa9061a09b4131876506c622c42e7812ea097069c0d083d0a05f2ab480ec30d04d9243648d8d1686b70d6c80e44a78dca1b9c490435b8bd60044009801506b629dc831890d121640b40088013002a0d6c53b9063121a0cbc3d184a7064a2892420c1f510810d6e00a801300220d6c3cb878b0f3a40ba776c82b1dd940be82c80228f6300c401787b09f93412c011435b86b60dc4649435b914e3b2c5618fc9156e00d401785eb099622fc462835b019e40ba1adcfc9156e0c444548015002600441c68a2703ea0d0c4e28a91064a0d6c55985c715b61b1c3268abe9b37366c1a050678bfa22fa832c93514ed417e3c58ac6a0b32b0c825c9351471410e48d90318f4631f2817c38f155140b601a802f00d225d626389750995407618e8ab0a02f1e2c3ae5015926a008a60ac46f08da3052808c7d50fd21ce4561500b8c9a237a801c99515153fc6487901c9fdf21342954fd58a7a18d27e9c031005e06dc07e81289f9322a42f08ec49f770de445a4fb98bba0922740c1f71d013ea6402880300e13e8607383529ef301b403588209eef101420380709abb23d44798735030635727bac5691ee718ec6e84f439522237279fc3cf05660f52794ce2f07a60b9479d4f1384161cd256bc6df114a2b5c38c4c07948629b24ffc6e3180e27fa786ca45138a1c6c784c899067d3ba627c84709dcb301c38c4edb84162014401835106aa05fc0384eb9965a006400b8a729d0b1b9c18a89b8982707bc6094e679a62355e48182191d3d33a637e9086945f0f8c4f6c7f511b9278e3738315142124d63f486e10ece20ac48089350e863a644f18a4f1c8a00b42828a4319a229bc62988dd161a219c0b682a700ba346c3548a0d0aa124d64158903126a24043b386e10fd200f42968d5714de29b45228e4519a2314c38c8d451a62236c46e844d0a0a05b41538ce9145e) (ReplayFast.packedGroup 6 0x1d9435f88a5113e020c0408085166239045a288f711e60f5c3ea83832116343459285b115ae02fc52587a3139638ac58c4d0d966202140418081117e230c6868b3d0d7e227c7208b4511e61f540308063103a1bf41c1908b166a1c0c052809f0b0e122c3d184c3163212347188c89150139066868b3d166224d47208b34a2230c4c1b98a8ea21f179c04a49918af22642886c0e70b61442e38e889906854426401847f0f92150c2324cd788260df4035910702e605e460583cb087e234c16d8cd706a1441e1be8352a2070c34446505f8f06417a87dc403181933763cf8cdca1df0c7c1e650d38fae1eca865c36b1d8a0da2862c01f01d9430e469828f0fa142ae1aa835102fe42aa85ec31f06a242ce1f883f300e142b619086fb06aa0d4439a873702fe1474855c2c100e133b61658cec8fdf236c46f87ef07c2252a84fc575213d428e37d8738a13f17842d7509b8a3e060c03850018ade400284bc49b18e2439c3b08f8301f61c040215091a102233c33a8ed31a7a42261fb88f4a103233c47b88f307f234f2837c8cb181a101c47b4f09948a2714784871ca0db158c2f886d2a0d308b43ae50659226418e1868894a0bf1e2441150538ac6247436e502d805a00ac390501d8eba1d6c24a82350089404602e8a630fed3f562bb8fd51b75402e58a80190036005c51d4f7782fe03aa05cc35501723b2a008c0111eed325e0088c96859300441644abd80222af27d4c0111f5125e600889789fe700447f94edb80223b6a6aec0111ab9277600889dc9db3004476c4fe1802243ba39fc0110e7d3f4e00890809f9b00448564d95802236527e4c01121653efe00890a29f7b00448654fb180223ec27d3c0111fc13e960088fa69f3700447de4089802202227c7c0111f49021e008808680830044020408b8022022a021c01100853d8e0088f9a808b00440224b1180222c427a0c0111f7d34460088d109dab004476a481b8022206a769c0111da535360088d4c9d9f00447a04ecb80223b3a6d3c0111b4d34f60088d3c99a700446694a8780222a1a650c01119412a0e0088a82984b00446124c4b8022312a038c01100e130860088c20981b00446064c238022308a761c18302ee0f4275fc50f09dd399e159906e9c3705d40ab45a9830219f42d685a9098537f61588290982700446094d9f87fe10a40be817911ee33c6451835299670df42204c7b82f2111263cc17d0385318e7828a38960b14945824c1b86e20db2609c82510562c4451c4bfb8022010c020831d18f12aa60088aa895a711bc2368c12957f0b5460d4ab7843a0b343a24aa9922a32ca464c38508263d8a2f7c1ef062a0d0a018c38506d900be2fe8e40802b1e7c4644013923637f2008c015002600440188a65156e00ba018c031005e17bc5698abe8bdf174c554838f0bdd2b4e01785cf144500c60088015002600c20b2c16518ad2b1e46986fd109e41b2561c66f1f712ae643a86d891731dcc45c40358dfa4222019c575115500be01a8ac3006600bc00a801300220e241c28a65144e0d3e3bb88b882570c4c54740678d222412032c3e501960d1a019c34f005e0054009801100ca41a401a8ac3002a004c0088033217a3f22032c34f006a2b0c017812b00ce00540098011144e2fec0118935158e318c5698ab9218628f46d28a25082633bc1b38237061e019448d85eb2059318e00a80130022289c01a8ac317f6008c3ba802f1171221e443823897f72fec56985eb131d2fee01788b4869f0054009801114ee0d3c569890f1f990d3e1a780150022004c51d9097147a28ac018c03114f523a60848368869f23a484b812b069e40ca565c9151c35221e17590d2824b110c21f8887123d019603288c9088e065c0924ab384320d9c556c40b181d1ec62ad888a8da32134631442198f6098a049c78b098900c62ba9062805f00540098011012629ec0178a6506e22ae451e8377155217e400880150026024c53d802f14ca0dc455c8eca805f0dc400a801300222ae451e802f14760dcc5568033217a28e401184211bfa17dc0184421806a2b0c00a80130022243c8324031884231d2017c031005e3fec2fd81331d7e1b44210c90f2189024e2108ad30f62004c008801506e2024c548842115a62ae451e8e45006a2b0c0958a3b06e62ab401990bd1472008c4158e668f630dc42f7c5ef0f610d3e2098ab3157e004c0088015147a2b2c012409397f6004c008801506e20d3c5698ab9147a00d456180650826106420d8ab302ae024c6cf8a7707ba2b6c6f786390c9a190c51f8abf142623446784d9f8026004400a8371157228f448788c10f46289c1b98aa9213e00925fdc013002200541b8834f15a62ae451e8bfb144e0dcc5548d9f14ee243c8554d9f806a417c5614bfb869e2b4c1b8812b006a2b0c00a801300223b843d18a3917f6008c49a8a77121e23025fdc37120392ae60958f8e806700bc0198ab18f1a2ae2210c371006a2b0c01780331c1a2b1c2108aad045e382c1344421806a3814561434f97f62afc5588aa908420dc40098011002a00cc0958031069e28f41ba8aad1d862b2e7e9812b00ca005400980110816104c20c815701262414481868914260404672836b159608bc4198a3888432ac45548371002a004c0088d9f147a0dd45568ec3005e00cc211842106ca098a761c12b2065))) (q (q (ReplayFast.packedGroup 6 0x17445f988b0968b0e4c18e8fa0967b007c0754b21921e31d2461c9191cb102967268389118602140418081014a2d1462d908b121e028c050844907de2c8446087a30205230e0528e5b168902960528935167a24641c480a30142374c22340a5814a028c412882b167a24644614db78f161d6a5f9c7650e1201846db8bf31682392c59a876b16320e346f187298e520852725cbf31c962d025f9c76504ce1ddc3b48b1917e62cd26dbc7650146027c88f8b410eee1da458c8b3506fe36da88fc765223b0e0c64951158dc21d12887c31d1ac543be4678e8aa10b15f47454e918fbe1b8c6f7871b07ae07a41a84e3783aa084259cc7ed1295294646a90ee91871e7444947298146027c13681d504d514c6136826b03aa085204ac7fb11e5018e04a8e910a622c942f88a510142029436a80850e5215d45f38b3111862d143438267013e020c030806310b624d44118b3509363e1470b890109de2ce44128e370f9a1d8c46990de9fdb0a447efc8571dc529462988b250cb62942298c531013e07ca72fc65711bd017e050809f00be04cc09880b501e1393e1cd89da9c830da47ef836c9c531dfc4604e218b0622aa2fec5fd118937c61c28ee09bcf16140aa88d50c6114c605280a10d7e14c45a085e7221e1b5448b86871c9e2cf261ecd3921e114c658a85d50a622cc471f88b11c1a1d947108b348a632c542c38c3d0a6238fa61ec095162a17542c388b5162a0dc41bb8379163a2c641058427063a3dbc7654bf19152160407683568a632c541b8837706f22c7458c820b1be11496292853110cd230e48a8094917313b431648278f062fc204ac5e501291d3646688fa8e53029405086950da9099e45c8267166a018c39488271d6e029404f84cb0e9a130a45cc8b9162a099c59a88c3114a4322461c267166a03ec61e48b98b9e099c59a80630e52209c75b8b3111862d04052809f0936379c2628b190f0e0de445c8b3c84cf1ca459888c316821da46e78267168a1afc7148b2d012a24447f64e2b86aa02d47654e2991862d044138b250e522cc470cc7691cc937a60d686b29b9b244c4d648278e522cc404280830102229435f85df0b621efc22e88270e0a279c070908b11862d0437e8b350ed2036c58a8c8d86ee22ca413cb390bbe1ca43df846711862d0459880a5013e3734264848d09362cd43b48c8d167a209c3eb8e98991b1ca459888c316821efc2ef80a5013e132424d8b350ed2123423386df191a293c5218de90e3132363948b3111862d043b486df1919373645286bf0bbe16c43df845d11862d043b284a918be02d461e89e703b607846e687a1163222cc1ba83791cbe2c726e6c7291662230c5a080a3013e2cf43d2908517dd1efe35f82448e7f029404f848709891ca637a86f704ce2d1439f8729167a1afc3df8b2d00c6021437b86f909e22ce46e68e168f7f1afc37b8b391c2e17947154729814a028c04180850e511cfe3b288c316821cfc4584755820e0dba39fc72511862d0445280a50142173c35f85af164a1e4c2e88b3d1c822cb2394c80b2229099e35f82668b7705541e9426791862d0405280a10b76099c36a8b2d0e5217442eb8b2520ae2c52394c26711862d0446c873f164a1efc59887290ed21dcc59a8b3d223a1d523dfc8a517cd1cfe39f82670b7622943df86f90df6279c05a85c68f7f230c5a0826700c6161c75b8e2911611cfe2dd80a1014a099c36a8b2d11862d0445388a50dbe018c2d88b250ba2193470c8b150f7e0dc41bb8379163a2c641a9835507ae07a41058b311d6e38a446f873f15222ce45228fb58fbe1c6a3dfc5bb04ce229405080a50daa2cb42d88b2511862d042e887be9c3316ec05080a504ce1b5459688a50b622c944618b410ba2027c703813284cf099c2e785ed162a1efc4618b410146027c1b8837706f22c7458c8ddf8416376e3cd826c8f7f230c45a8b408eaf1fcc46d473f9662230c5a086fd0e7d099e46c82670b9e1ca64618dde84cf2cc44618b41014a028c04f80610eca1dcc3b48777167a2cd458c8701223a223c3ab826b04ce0e4410a45bb91862d0403185bb0b9e1ca459887bf11621ddc58c85df1d6e379a3e1c8a7070a0da23dfc8c3168216ec2e7872916621cfe7068b348e531a1c48086f50dee376a2ddc6870e522ce470c8729014a028c04180850e7e2cc437a87930b76445239fc7bf165a1ca446c806100c61c24410875511862d0434388a5120a399445888b308162c942eb83710e7e2c523dfc7290d0e1efa3aac8c316820294051809f0eca1da444784c90eaa2cd23dfc0951672247470c472981421bf437b8b35166224d459e90530dfa2cd437b8b31126a2cf4381870513ce229444f80a501462cb47da87290b5e16c405b80b50c6a317c3df87c30952223a394c6fd166a1bdc59888c316821da47328b248b77029404f87930e5213142dd84caa23b018403186fd0dea208288dca090aa5446608886b29b8f1fa46e351178c86236a461c5eb0d7e230c7f6cfed1679230e48c88c2a22b216444751139afa223a73bc64d1ced390636a86871c813fb67158e409d6f11742454e419d6e2402715c8a5113e029405080830102021403186870daa2cb42e285c70d1237342308fed09e218c438280bb13cd3736452889f1b9934363438e1695af055431a48c3917e1e5c4618371117e) (ReplayFast.packedGroup 6 0x1c455e8faea1232444848516788260d9a8b2c283079943ee87d8b690ee22f1287dc7690eee2daa02fc05f21f5426e02f909aa157017c85550bd80be42f2837c05f20dd424602f9090a103017c84050ad80be42b2554c05f1551004602f8010992f017c64b4abd80be2af27d4c05f1f5125e602f89789fe7017c7f94a6980be29a276dc05f1db5357602f8d5c93bb017c4ee4ed980be3b627f0c05f1fc1365602f8d949f93017c7e44fbd80be3ef27d8c05f1f613e9e02f8fa69f4b017c7d24f9b80be3e6a7c7c05f1f1d006602f8018802f017c00b401b80be006a76ac05f1da9206e02f881a9da7017c7694d4d80be3532767c05f1d9d2a2602f8a889b4f017c6d34d3d80be34f2669c05f19a52a1e02f8a869943017c6504a8380be2a0a612c05f1849312e02f8c4a809f017c0274c3f80be30fa038c05f00e1308602f8c20981b017c6064c2380be308a8b1c2ab07cd45863c3884909321d828afc05f00c2005c00d8019008a1d828aec05f0cce198c0384fb58dc63ed28adc38b2065456615f83568d57017c00d86aaa2af23443e4515580be3b5440f51538a3a147c2da4f1380be082c78987370a3a42aa859c05f2165454616082bf06b1453e07183931ef9453602f878b098a1304301804ea297017c60687ca957321cc55c4d0180be006c6804f6f80be0dac3af8f6f0eb945260bb905c9e8b069c7a2514780be19b43388070a28b1f443e482e70521450e02f906f11e53f3602f890f1f99450602f880b1dce357289fc05f090e2f9c39987371ee2147c15f8070802b0e7c48c8014a27b14ec22f84eea27700842748292a273017c27280710cc2051c3184c658f1e31927d6c1ff1f5941760ce905ca26f1df43ae5135829a0f4a899c76916fd44c624b85c4a25f070436d4df3935e252a6dcc7a11129313e185844892bb017c446888b061615847698ca111f9041608280868d5f068c05e454d800e2dd2163c93517050a7e02f86c9037e3b3c4484141845636c2058c0b1028104fe13787b4818f19346fa8a9314be311c6218a8b13d229c45488a45152a1f7c3718dc71be61c6c433886908da072414f854d058e36e460189b113f643a44928c4f09ae04fc063879107c21abc4ae512d90662e02884c2bd0799440628884f0a1bf400c46d50d3971e07d45b050c380d61a1282ec0bb02ad0b2602f8017059131ae6358b9d0c862eaa817c0fb01e204ca812d00f0c6e18b40bb85170d09403e299850d0ac93f4e6df86370c5a05dc7e2c51b0d0939b68808e6c9f7f08ac1b34fab80be006400d801714ed3e5626384c90a2a122a7b7c1a3187d3db6026826c9eaf0bac0304f418212171a030c05f00c13ba6021804106dd04661978118815f08ec0574025865e00926fec7031bf92fc62ba8bf09d031e9c7ca4e678fc63a02429c3291edd214602f817300e119fe428809110a519ee33d806d0cfd046611d811895a700ac5694103865e040a721c03b204937f626d91089bbf02647214d858af23f1268fcac520b931be37190d288eb203423a4c618aea3f4a62dc8a51e8118263b58608960b02745824b418e023eaa598c70521852cb64688f56964b0e148174b19889e3ba20e8c2a303a12c5637c900e95c30b8c86f49e783c6399a35fc1d71bf9029637e8c6e8147131c29a84ca8143017c00c8017003628e204fcd85010b017c00b801b00322c42041cb71045e2f4a040c05f1a3d018600c8fbe80bf017c5a0838900c1018e1f78f6c80c3017c4f38b4080bf017c0508b2480bf018c59685d10b0e0214041808100c2422c45a837100bd018603080a51631018635f837100c22cc4051809f1bbd029662d8b410d7e0de40528b148d7f01845988c61168222d40308b310b9e1afc5a0838315c11afe0318b2d0bae1afc58a4efb919a3bea895c01d040a3b2a894c32b1155449e3d69008a24b1a2431f86b0a0ff0c74080838106d53a5608083871c81376e00e80ea99030c747658e2b003a432a630c3951ed1316e1c189e780c23da4598405f86ee2c542f6805e8f7f2354455473f87ba366a0f8c38f03e102860308b3101423182133c68719ed02860318b2d01422c5404280830102099c780908a81431cfc1c5806116621efc39f8c5b03fe279c06d80a098b71cfc0308b310146027c1c58dda8143028404f8c5a84cf1efc39f80611662082c640826701ce0e5c1aa426780c22cc40318b2d162a175c1338e951161099e0318b2d162a175c3df8c8100c22cc439f820b04ce16ac703835484cf0184598873f0416099c83f47bf80c22cc424087be9bc70f7446e4b3584162c761c883508e7f01845988b19163a1d946f18b3509361cfa6f1c06116621dc4630cc6116812c7658c9125168240ec6f18b1ca24b01846308b308a57117c295512383ae0842890c3f511f5447e2fc85b09cb30a3c3e546bf80c62cb42e785d10d7e2c9407382489c9b089c1b34e4b803a03c271ec5d71c19389600e8e249c6700740ef8e2583aa3b2a709c02109152fce1f790d08e5320fc48182d5222902962f68e3c80c30214041808117e6422c0528b4100c62cb47808b1500c222c445985cf1c6501865f980a516821c2403087650eee2c641ce87291c25316e2fc813297e72fcc62d49ed87be27b262dcc5b164a02945a08de39162018c59680a1013e173c2eb8e2498b7018c59680a51682)) (q (ReplayFast.packedGroup 6 0x4b8c4158829179d4b8e5e8883317ad4b861ca8352877b0ef496bc31f25ad4ad65e58bd90dc64ad296fc8d51d154b7614387d0a5b7117491952d991560cb41958f62a5af0cac10952b1863e4ac296ac7252465497646a925d050e4b4e77187d109d6215a7f0c31f11550f1661283f71fc10ef61e283bd05854b4630d91570a8a215a967cb9715b62e12966c35106b20c8c07652cb91563e341918086a593198403852c7904a1d8a962c35706a20e0407652c386fe35ba924c31d24914b060f38088a57f2e240818b76a57b0e046b752bb863a4a3295cd19306a5475e17691d6a56f12a42d3924ea56b2f2c5f08dc717b94ace1859272a56342cc1ab52af8f3a1e2c42b52ad8afa4a2a955c0410b954aa60cf80870b0a18c2942c577250a18c2935cbcb24d62f8267fcdbf11a233fc00d8635091622940379144a54f121403852a591aa2a1c949862ca547005c29e8ad791aa161456b51f5972e2f645f08bdd23ea2e12950c8df0c9a2e8c7958ba4a53f099c922529d90aa021294dc4310da54a665cb8b8506260ed294bcb9902062e1a94ac31d1c560daa949ce9b08b6022a869d0d316e94a462ee9288a51f0dc41be800724fd44b68968b7ea51b0df45784c75923231d2945c69f0036005c7b152898b8e3a241648107093a0112943cdcf0b614a169299283897616c2940cbdb10662f5293fcb8f172e2fbc5ca4397872e0d4a93ec213058542fe46a863514ef05547b14a2d94ee42fc516527b947e385c0115279863a361a93bc5830b0a022a93ad075171933fe00d801719fe122a939c913112149c670d88faa4a702dc929526f8b061614044526d9ef62372935cbd3126a2f72934cba91cca2f0a933c2010585498e7bd92631799499614481e6a4c72f6c3eb8bdea4c315f4316525f8346172a92ec2ed05ca1f2a92dcb71172e02bc5c24633923a2242317c62f114218ca92cc02516c239545c75251a4a2001c5c78b91126a2e5292bc91d20d94956193924901d20804038525382e6055a928c007173133261898cc8a49f15f42e2524d8dd21d12925c8cd194223ea924d193248f0df41a852458afa490e25d84a90b8948969128b9ea4831c747408b8103ea2db291fc3931f41347668e8bd8a47b2f1c4198bc4a4772f647828bd2920f2184483523997a23c145eb490797a22f5c41989069d5f3abc5e386e9178948de5ed8f0517a948d633f8546a46723548425231860e0b0a917c701115548b61f788faa45724d45dd5229844e079a913cde5179948963268bb8a4470d441ab839701d9304e5ee9075177d0296609882b1052029451c5221863e258280ad015145944d68599134a43f068c0ce83d49d83199c76047cf97aa190c5d747cd8f9e227c3e6512f80da01bc2044fa591a63e92616c91d225d22e6468858311712a1e2c28c2c94cf24545338a86906f087441b87449b0724746c14e6d8dd239b290ec301243710642235219880a204c47a52178aee3f5474d8634a42b36642d75213908a211c164521188ee13142868464a33f01c48c9919ea41f146c8c94d898ac63622906c5f123f9482e18d8994a413229c1aa51e78dea08a48f352078aea48162f1910ca407081c1ac520181ce348a8ffc6f50f061d727ffc13b1ffd425e3c39096a2df1bd48b751fd8dea1e0489f51fb80860dba8c4c327010d2bf62e785d723122bf28fbd1f707a947e6080838706d947de171836ea3eb0f7479551f38bbe44c28f8c5b31ee203aa8f7c22b06d932963c78ca484c70c0413151ed81fa0db28f5c4a1008947a67ab875e904f1bd441351e78f061d7a8f2c10908360dba8e7c4a3083610648e751e389421d8a8f0c3852339477e20983cea3bb31c408391b6a3b73dbc6f851d99d4a177c29b8f84a3af0b7c44851d582f2070a8e9c1070b0217328e8c41b01020c741be841905920daa8e7c01923854736427884d0591472e424884b059147264cc894ea38f13b48a2413f827e0f328e2c31d06fe3b828e1c4a10946005c02251c1863a0dfc8ce4fc9846e3f242e644db89b6151c28a8464a37f060407651bd809e13228ddc31d06fe3efa8dcc071091216ba8dbc7010dfe01028dacecb01da01ac10851b38eba08dc04f51b1856e0c3a8d7c20506a946b610690ab0e7144e634c9138a3570e740e0812ca3530b7418751a78a3e239c48791a7088a11040be83a100e20ad41e883cd1df20654196865f02b1469e28f88e7057601c40bb8ec3079e0b6c195830f0ff60a4a8d2c39f0882110c183817d00e1468e3e787c903ca0a4241cc83b107146861c38ceea33f038c1a9519d845e0daa8ccc5ff2331466e45988b11cca0dc42e78bb923330c7483f810120663b346b68080a32f01340f95195916639941bb8bb900d22d4a8c9c3fd07f601c28c8c0e500e146368c68630a31f15dc6dd918d8c5a05342728070a317228445287d315ba2b828c4c5d10aea2e828c3c5e11d113cf646983f71e7946163d185f7071a23128c1c8cf11550a561598294a30307fc39b517f8ce23b3a8bec1fd06a145ee47b88f3102200428bcc48922ef081439c5173809e130a145c28b00313ebe2058cb88b4b169420284071f5d169645488a106ae45cc2d28abd11f545d620e8018a2e722a40748356a2e30fb41f58070a2df1e0404f516d87f20fdc038516b91ee23cc1fc8abca2d3134460e4faf914a) (ReplayFast.packedGroup 6 0x235494f831f14e638bc28d85ad22ba42cc78892b09c5f12ec71752eb863e0fa491f4e2f94e6054494f8e2f0f0e4a7c0a88a730aee16c407080e9063e235424190b300e20f34143828324cf28fc9528d0d004538be2bb85b101c203a418f88d5090642cc03883cd050e0a0c51f92a51472358e3438f0494e7054446a929f14e6146c6d190b31c5e05549334a7382a24a7c6b18ad711aa4484975848b00da29cc3ce878b266e0fa418f83cd03ae4caa99dc64d17454cc62e88de494e7054446a929f1ac62b5c18f8765266229cc2be862d00721a7c00c8289210d29ce5328a7b1cca29ca998c15111aa4a7c6b18ecaa4cb499400c52eb82a24a7c6b18ad724cd4b1646a8b3101164a4e8ab874f10ad499e397831f11aa12148598e2f029a4b126b1c31f11aa143c6df90b30e5e0f3471792b102aa21441438283252505460a8932f1ac62334975890f11e5358e0a8878b02a21e746b14eb191463ac26b1d331265e05443d192511ac6120c0a887a3265e0e548c98af524ce16b48ae835904024cde044808b010e3eaa933cd630906464c0a8839509764cc42bb929f0b62443499b80e91ade01c4451835105620adc21f926703854ce649a8b8ea66f358c25d85770b6212a44688f8d26114cd60818b7ca66708dc1b3533182a2004c6b15329a5ce432a6b1d32f02a21e743d1878b1ac649440a884bb1445358e0a8932f0f161e8c245929f00de0e5418e8d631c6e4ca2997c79702a135be2bb9301242e3a6c0479252925b23443a782fd1259076e18e83831ade22ac0ed8af0a65b2f7c3268bbea6570d5c1a8839b01d93ac6454863500723ac2989c0fd05913b2e2be8eca82a305443c99312a6530c748198c8082470d9c091836ea64f0184164836ca64b1f644345313a62605442be878125ca490a991cb9502062e0a990cb9302062e0205dc0bb00814c7e0038b8ca63b2e645c6864d17114c4e0a8879326250986092826108890bf646882fc959f03942d842fd89d62b3a140c28105fa0b0a98dc28b25814c56020804300612c7618e8b1ca62723440a8872f097612a43cd848524924c5498953198572102298bc4bb09521a549275315864e0ca4512810314794b067718f572582215a989c57d26054c361d9818d02850a9643782a510cd25661dc83b505a209f20bac17512b131ee0bf8c7aa5ef3fdc59541518afa05425a0c08516822c42765c6950c590546765815125d612ec25492f70906492a973c0b500813b2e0a892eb119a3b2c0a892eb119a122c6df84a900da12ec97941518afa0542922c39106a93fb611582ee9f8f2e7c9738ba88e9f1f2417387d082a3491435081510e9e4c34922878f0d3e3eac25d84a925ee120c34388d11fda16c48ae861b1afa3f1a7f6c69f1f563fb498993149f57005c7d553158d0e0a0480acd7d1dc53eae7d580a1003240527f6d31300e2037c7f653138e0a4c227f6cfed01120c9c46893029fdb00647f652f791a24bda988c08d10ad46261949188a61f1fa46f1530d8e9e05443d284bb09524c3437e8b2d0b8a31c435082c9239a3b8c3b1828115c14c3637e8b2d11a2368c2458dbf00de1f4401c828b22891d3e2be874ea6172ffc6f1474f82a21d3c25d84a90f1e4b8c4808687249d3b2e25d8ecaa5df081c1a852e7974a24d45d052e58d0e48ae430923898270dc44308c1299672ee49158bbe8e9f054494f84670eca12ec254874f19663b2c31c92e725ca001c94b8b8f17262e543718dc6a5cb1e947c5912d8b92041c7b14f8b864248ba765d2e5242e4bec2d84cb38e9e12a425d87a524861724350869f0d0e187416485b1261235f45a0474f8f4a368c2458dbf00da32cc31a803920ba3ac43a74cb38f4a32cc3a988250916368c66a88a300da36fc317905d06dd32ce44f87a509521d8c25d8cb319ff041c2e44cb3913e08d45884151a25a234494f876502a2229445485770b0a368c2458dbf00de1e848ab87d11f16451443d884503ae0a2c659869925dd32ce97a837d088e06dc7654151a25a4a7c3b281510a36368c2d6915d25ce1e8418592f5232633fc985887919654c2e97a8e7b010e0c8c9464cff8a36464c6d1915d06161e84973912d253e33fc43c844508820e4c63c4cff8a36368c8ae85ad1cf633fc77188a7251933fe158924882a344b4468876519fe00e42728dbf0f4212ec0a8887b0f8a4bfc97a92670b614bfe0dd9052a4cf03a4070919300e2499c0434151a25a234467f8039097613943d08dbf0eca05446dd85b10d324bd407480e125fd4bd60038b9716c240ec5ba528587ba0ee267fd12d11a24bd44128847108a006467f8cd525094bd689684a90976234497a85b1260213ac98393098b9202d47b153078e0a0a2c77152f591a24bd2982c705050a1f420a8c14702a24bfe97f8070a607172445581070e0a0102980c62d25f618d297fce7b010d44b62be912ca5fb0da41b3804104620b2297dc1a124a54bce97986348e9f22ac3a7836ea25b491434a912ca4b30704829512da48a4a7c25d84a90f0e1e8434392f9225a2e5c1be8006a25b496489652f98d3e1a842e4885305921c347b1512d92020df489652f79b464bd62458dbf0c6a01b4979d05d0b914bc65e08b5b0ba62e9a977c4bb09721b4a976d25501c20102975c6651b454ba61828890a5cf196c6d152e58c5a4a140478e9aa5c7)))) (q (q (ReplayFast.packedGroup 6 0x304e20a8c129f2f196c2d74e2fa3a638ba7bbcf3f22b93c0e41f874292bf07ac18a821b12bd3ade0aa83ce9cc301bc8614e2f8b9a386e37c86fb008137fe5e98c8f17b105462c1801b02a618da075c0eb0a3637fc70d848b0b0605449214e1ba5aa11ec99743bf8d9e1112130c8d525ba0a1c31284eb04c23cfc1df83d09bff054495b80ea8c33011495544bba2e20a1c53b8213061645c4161415182a203ac30d861d0d0e146c30c869f09761e5c3c58eb7252648aa631cb6f17be2f245ca8b8316b207d41b9816497fb45c41e847bf921e365230cc79d02a318640a88c630f7e117422c92e50d0e28b648088251bb91efe54184bb0c32054407586870c72119c3b286950f7e11ec81192b51cca2f8c48047bf81d6146c25d86950d0a060c0be81510c3e187494f86a11cc228b230cc15101d618746bf8bfc897711e40a8c0eb253e054428d861d0c321a1c25d848b0f7e1e4c3c0832d0656405225dc61f0976187430c915d04c23cfc1968f6284c30cac14183d481d703ac2c182612485318e34f86a1003530de2a2885498371a5c34c801a944f4cec5de426181d6116c22e8a7304c2289c343878b2455304e182844494e723440914a278f3a0986075858304c2490a314c30d144d0986075845b0b06007c3148261119a18d401c927084c318a4075929f04c2228c539847b0d2a11e434f86a10036304c3c7928f2665304e46886872046228c3d28c131f7d29ce130862901d61a543b2847b0f424bd423b845900424a7c8c986a1145a228c60f928d02f23eca45dc8a302810986075845b0b0618d4314845d02464c0401c929f08f629cc00f8f9702e201ac70d8687004209841088dff1175098660d891f04c1306e34b801b0602289a539d29f01d618a422d85830c6a007c7cb81710072386c516c765145a04943d0837d25e928b648e8697088a0c1400d4a27870a10fa45dd3231c2e4c82392cb7703ea2d8a314d2db01d50f268478bd8878307d45b842fd8a6e151444841238b0600e417e874f003503ae2be815111aa29cc94f83c9145a03ac543862d254a30dc1e08dbf097616c474581231eed0f063928e8a81d728b41e480eb0afa054446a8687211a2b5c31a83c10c5223cc45d890b1ec648bc91547bf8e4a22aa314c15111aa15f40758a2d0792423431a83c10c5248bc34387bf245518a684686870c52289a516c3c901d615f40a888d5253e23ec51692a526920cac8b24a2d91aa423401c86870f3a289c1958f1d079a0a240f280190a8215143b1922a944f423456b8687147e28b456b877f18c518a63c29266879303ac2be815111aa0f243148a870c5a18c48c69343186e054c1e182bd0f3a13ac0a88a270e0a4cfc98d4a278f3a13ac04492af1dc61c947174629879203ac2be815111aa4a7c774862907f20fdc47980711176143c85f46298f7e0f2494f81511dd215f4513862915ae306c717c6fd266d18a694f81511dd203ac2be88d50a7a1f1c3c583bf11550f26075857d02a2235494f8a7711f60f24543918d0112022c14392af19890f263df929f02a2235453b80eb0afa289c3148ad70c6a4cdc37e83c90fa118a646a8629079e1e2c1969336944f1e5c07547bf8f3a03ae513929f02a203ac3df8ee90afa38ba774c8d5166218a442b4e2f9c5e229c3e38ad71dd11f1e45388d50c521f1a717cc1b0a1e306c314868711aa38bc1ea828707da01c2513c0eb02a2235494f8a2714ef0cac7814a27897615f40a888d5253e289c4538a77079d289e51384a909761efc075857d0d0e49ec6df93090b61405651c8fdf9a4a008a1dfc32d077e02247ef4a278f26289a717c3bf2029306e46a863507861f42513c7250f7e03ac513857d02a24a7c17e88d5252618a49a08857865638ba3dfc0eb144e15f40a888d5253e2a1c3168631231a4d0c27582870f7e215c3d092c1079a0cac5328a390046306c5fa52c1850e054c46a8a87186e0af49608705266d215e3df80eb02a223542be918d050e289c94f87a507d60f3466292d710f60b0a3dfc15101d623542be918d050e1c94771872f0c5a13ac51387bf058621ec17088568f7f03ac0a888d50afa18b4275863102a6463414387250e5e2a1c5138c370f264b02075c0eb0f4229cc0a888d50afa1efc846803901d64d1c195929f26960f3478e8aa503ca1a7c932534b91aa423431a83c300720cac34388ab03c21a7c00c83051afa0bba3dfc151268e0cac2be88d5253e4d2414183eb0799048e0f0812281d705442be929f14e6289c3df934725ca0cac46a862d0c6236fc0a684bb003a22ac2d881e1024603aa3dfc1510afa1efc9a3534991aa18b4318850f029a01c23dfc7250f7d4d1e513857d02a24a94343908d24cf2b5c51c8f05147d306e02080431835289e0a888d5253e499c5968ac70f0e289c195828f00324d160a983d4a68715f40a888d5231a0fdc47d4a278f1e499c0a886fd0afa29cc51393418d0e235451e832d115528f60528022944f23545438a65147a008c6c78a26814b0294480527b9afa455a933c7870afa054446a927b242e055493387010f7f0cac3df527b8f0215f40a888d514e6122c6df806f0f1e2b5c01c862d042e1a1c93d869f06564cfe3809265267b08cc00c529d8112022c043929ca65b20a45ef532ba65a2e92958ca5b0f693c4646a922c9c5f0a3c1ea4a7382a2) (q (ReplayFast.packedGroup 6 0x2d8c93d8563248224044128695259142e63b290b915560dc41ba837916ee2d34458831d0b9e40cc9a18a98a1734cec3b28aab06e20dd41bc8e6516f62d4485c831d20664d0e34f91d08d6f255c35b9341940e154a99fd19308854cee34a933aa51b464c468831f251a302a99dcad504794ca61e7928d879a05349464d379a6e2daa920c7fd01d64902993c23d0eca4c9c5b1921324f739945b352138d0e2b562b185e515aa042490993290ffe21f493d53278d0e1d9499388b306f242e47328cc78d0e331a85cd0b916a14cbe1be831d092e124c8e8885325f92ba63818ae8a65315f492785c7092e124c08393070c314c9e343823d0eca158c45888b30b9e0de448e93270cba1b4a993c563123a4b2461686db108a211c0dd900aa63706ec704421d843a20fc88a52d38a121c62964c563123a499c3ff89d8a4cf01c40df9266a51b0a1c03852418ffa139432e85208e8f00f401d8746a33723449464e5f89ca1482153c3e51cbd08f63b282a7047a466c5b6876511660dc41bc8b57063a4ad49208fa08eaf19443ab4f978aee17c47cb4e538eca119c72980eaa2470ac4891519b974622c496985cf0baa2a645ab50d3801a086c24787469a8b11bc3f98718847b0a9c11e8b6b1a8a3a463b288b3120a0dc41bc840b16aa0c748194d458eca34de34388b11166173c1bc8a9916a930ee2f28563123a1b4a353c52913bd08f615382610eca20cc8cd823d12022a0c343883316e622c445985cf06e213f45278c8f091a493a27ece911152228c42f423d91662a0c1b88f05047a434c5a1423d90663abc30286a7149e323c607823d148230ac62084fc8d4f0dc434383790c0a290c6688d451162173c607840b0d4e0ab45ae46a79d0218246fa8def0a0a1a9c2c9816d0cb113f629689e505a230ec27e8453091e135c4fd89f293cb14b401e819100fe256c4f289f508224bd4247899308a60eb43db423d8d0e0de46ec823d1f6a34dc96450d3863a434c748ca4319a23a4297ac52d08ab1154247519b84c22da41538765233622cc1bc8b53063a48fc95a9241a3261474075519b973e22cc1bc919b16a5362648e81c11b1146561f788fc93f3158c1d5c5e50da50a9e5418765054e2dcc81d8b86854f09843b283ab054e2e0481d8b6c854f46542c38eaf0c0a20cc97a928f1486334452d92411f6a35146fa8def18861414153816d163227ac4f889f900ba01dc4ef528f9066293c94752f596d24b6e81d8b7c87570eac5e38b811caa2db293dd0bf0da50eae1d5919596d62dfc72a8bc4875749ec45188d50756434e5278dd91166303c10c83711d3d0eae4198eaf1486334452d91950fbe49047da8df51bde1ed439290d30756163453c527b9d5e49ea96bc7df1486334452d92411f6a37d46f7872507ae1ed42c6826f14220c4419b83ab16ea104c1e6527b906615f493d8a4f191e22c4480848d0b9e3bf293dc8331486334452d92d7000e46547da8def0fbe434c1eb87b5064a104c93d52d78afa20cc34a885f232b2df48ca8b9ea5ab07d47da528f991e24042468687235b177c927485f94b633446fa928f1885098613088cd11aa2344451889f0e461d9442f8bd317b22e5c3c9879b02062e141be91ad1aae4b545f08bd917ba1f645d38e0325ae2f026abc83311462a447228d5724994b5e1be85e523321a5456a924f22564b1608384930089217e3cd872304c2227c45188d50f26217c1be91ad258a4b568ae8244a58b098446a879311a2217c3b2837d25ca4b12969cba30d2a39945de52c986fa2dcc934837923322d72962c8b10b9e22cc45188a12592173c45188a116c6493c78590550baa4b12964c379249e3c2c82a92c58926041c8958a3aa58347441b451ad80de46b295bcb9110662e4a919c6570caa252a393c63702ee3ea2130c79b0f2648cc1308b9702061c9c5c252b58bf2221a919c79b24653b6e10586f71db61ce2919c72725692fb607c80408e4f0df4393472d8e5a200c85548878aee2fb2292c5250a5a29bc7228c8e8463221c919823125a512ce2e684b30b8d30be4e18cd11bc6315c3ea8c2ea56b09843c9879b10bf4ad4081800716be217c95f80690e5638fc5a452b5a6462e445b08b7506ea2fd2955c08701120df4993528d8afa3a82930c57701d24aaa919c1dd110d48261ee831307651cae1ba837916911c9e18e857d1d421be437d872726524822391c72b01d509861308723246549768b88eb6a31b463431788a90f820f4a916d2e31205477e3438860856b0fac15a83cca2431a1c9304eb7864a477a1e2d15d1b750986075928d1d6e1bdc39c9121078a48b495a8261184a015c1fc807109ca2b5c96242618dee0af492e826100ad48b637b879510f22a9477143c5878a23ca8fdc3f718493ade9198793251a48b461283f725c6374c4538eb723f545d620f91748b770cb42dd5121a242083461252b58b06455a946d28d0dee48ca8abc4ed08ca455c2a19292a55f39146ff52aba2ba16d294fc49308c94a3e31c84cd0c594a363c992712466229445391fb25ca2a1e0aa8a871e7e0f3c31b915d217e060c2888684a3f71bec37c88a71c3647ea93dc26f079949c69718dd2a4cf42fc8b251d38da610f436a51658db212f436b51098726467a861c32d14c91aae00b86aaa17f1974964508f8bd230b2811d109041d4056275884522ad) (ReplayFast.packedGroup 6 0x2f145e4882b1206102c9278493070a214c67b9336a26b0494130926b226a1d944589241174217548d65135a482049491d826124d61d9489a88b10baa01a45ae4263844a098a91dd23b24834c5c7cb523b824a44d449a826124d61d9445885d500d22d62909c28f03cd482e5e88bc517424cc45dd51c79a4a2f7a8d6c06916a9463e0bc817b06a545ce2be86d3095e171289acba5126a2ea2893c0ad01a9444681b920b124143d619583d2a1a7102c48450a5834e4292861c2e5079d42e61898994853f0c14423829e8d8b1b140e09172a0e731045204f9b9026100447e4eb980363ae27a9ca43138641cc5084ee9803a03b2092c7a102493a461c28e7b99ee214c98a4e4d971a0c4c5bd4df9813a026435c4cf7864e393260dcb2525152b76192841322e249ea56ac1ef12b12ace19d859c93db27b48934a879cce2ffc5174a3b8b4216640688df8847b1ffc11e48798aee16ba42fca2f1295182638290150c120062357c8d100421c0c8e34609908e4c1a296c1fb050a0b0a27ec39d0382112220ac70309da2b721f8c32d150e1abc00b430983020d6213ec31f226a01c211ec3f106120a1c10382c2824b2a0c11e826117962f4c5f0812524761a1c27e852d095246b2092c23d082a2e5c5f08261024a220443e87d516e22f2c5e98b3f15a2216c3b287ff1d9e1ff40ae827d10be2f040038609035221e469b8ba690f31b84701864d09760edc54a8927146e282435a8d190aa5217e5cb8b7117a642fc0df90530bfe2d6c3048b8507ba4442304c3fd1c1109f60ae8b9716e21a1c13e8d372686001a13ec687172e2f843708b3f16162b443b28ba724262f04345868d09760edc2be900904f9105611e8be104c22dc45e587650c1248ec27e8577082918260928e911d9d06260c486b4824b2a0c075823d04c22f2c5e98be1024a48ec27e852d97b21d9412286391bea33449474415a4761a1c5e98bd910661b841d288d510be105227ec26117962f845ec87df16e22f4c3b2852d172e13f45c2930b1c6113f63438bd317b220cc1be831d09fa293c5598dd88a5b1a1c5e98b7117b220cc37083a511aa105496b837d09f910565ec8bd3167e2c2c5278dff106e303c29690f4824b08f409280eb082a21e40038b9719ee18242be8af514762992304c8d10c1128ee2be88d102aa0cb45438ce507aa1a84146801690ff1c141958f9a90f7062c35a4879824a08f420a8b8516e2241443c8119172d21e62b1924122e224044828825081618cc9648ee924f60c1460d90c2882b234407586871476001c5cb857d15ea39ec20a83bd14ca18265988a7709ca45c21dec32d150d049607583bd10f64ad47cb860923262414205831d06fa3edc09283530386065c92a808d10fd18262bb88d10d0e177c57a85b301c23e3430c43bd847a2f8413080eb17962f4c5b88765174e2b5443c8b97077a18242be8af50d421a7c3558847260e2994482840b06fa214a304c85b1a322f041db86e1178212ec3268b3f16162b444808905107e449c5488a952182291451b9328877b08f45e9826117962dc45f08ba70dc22b545e083b701d621e45cb87650976234459f8b0b15a21a1c345868d0afa0ef413e806d09ca18dc82e84b2877b1a2c59f8b0b15a2102c47f91271522391418e837d222a08641b3427d8dc234ac601895b13ea09f21dbc6090fea0ef213ec9b111a21e9c493815d0f5a0f843428a91151618c472289d5026a434c13e83b690f3234418f83e91ea633dc9468c0b079a139443c8153051a1c0c80a801a9ea72344343857d15ea39ec20a928d1816139443c4415882a105c3554e7b908a156424b8f5295ab158c48e8ad50d321a5c355884725d12b562b192412326247493392c906162114423931b0d5528ee34a8ad490f32cc40aa8a6489771fcc6a283bd97fe380a11ec2610eca08f485c887916d20ef43ff8ecf1a6e4b6a1dec0eb04c221e485c823d14764a0c0038b8f077a098443c9283047a42e451d8007171e03ac43d88d10d0e39ec4128903081612ec8ae918ea50721e413090b9147603ac3b292b521673c7c4584af58e0613b494f487f84720db243cc23d217221e43ff887d10fe3b3c8ae8af51a6e001c7488b751caa2d82748c8d1029a0fb475b4d37a2ba15dc93080e925052bd62f886dd02f2338243cc87904c208f485c80eb14762bd45b58e91000e0ef45c84af584c208f485c887901d628ec57a8b671a6e001c5b083bd920220941de4d37a56a38f45a34af58eca098411e90b910f628ec57a800711660dd43958c99933a2dd21dec87b077a091257ac76501d615dc46888b11166173c1b885b315ea0c7492a8f891ec528ee0758f9690f31d9411e90b910f621e469b487b8ffa13942af84830cc6148243cc23d21721a1c2bb88d10eca21e43ff915d078a21449434879a1721a1c9a1887916ce38f464c487981d6098411e90b90d0e4d0c3b288b111660dc41ba837910f215341b885cf0aee4ad457a85b324aa46b42498a3a90f303ac8b88e7b104a21e443d89030816110273dd1710d0e234485983bd231e0c2c1438e7b24f90ef68b888d122ba4cec25d830b077942ce859831f048a4cee468915d050e4cec3e653438cb6495a680c0171a014cee31283d2a6531acc358818b12ae281c2a9846f0a061c62993c01111f549ee4689328a1734c9c11e87652172))) (q (q (ReplayFast.packedGroup 6 0x219c0f782d521d62c12257cbd917a618e43328669184a2e9c6508307019e174c7828bd90fae2f4c41586e1167e1a2c25785210e3629046158c551882240c6ff8d3105aa2792290c56b17b22f4c4158b0b15a207a40f782c321d209bc4f98c47091e4abc52e44af97b21f5c5e9882b0dc22cfc5858ad11246166c2368a1518aa26544818dff1a620c5418b8abe89532f643eb8bd310561b845858ad10cbe3e5c5d3891511fa32841f7855d0a422e5c266831318de297452d8a451372429c5368c530ada2be4480890310ce07bc4928b0480bf097c5e9812517ba03ec5ad827d170a2bf4466876509522f042578c0d101219ac02f8a6506c32e9c2bb882b119a0d82532c7d510561b8457a8b97183615ac2b689010d0e22e42b38a648a5b1b842964a65967e2c2c56886870d161a34316863109d6051c0a586ab14ca0b140e28c0498370c4c4808fe9132a29b450a88670d52374257ac14d19aa463230dcc0d0cd6233461188f6895f2bf446680eb095e15dc33290a91e22492c27293008a5b314c5698718895f12bc07d825f01d6049413e8afd04c21e943348c250cd603cc65083070a5a15f457a8a650afa0ca408384b30c3e02f2254caa915f9097e07d827d0eca097c30d436192021a1c31885df198d097e3b28afd04fa03ec60d88cd04be12a486085771c1a173c2d8836110f125264a489f0998f25842d844a98eca2bf413e80fb183638342e789150d2a45ca1b0c961242d097e3b28afd04fa03ec60d88cd04be383445985cf06e215f4663824508f212a492192f90b920d84981425f95fa097c6068e0d0b9e1a546d64c1b8cca197c60d4d9196fe2d545158ba09837397c6c88b9d14733c045a6425f81f609f457e81250eca03ac12f8a390c3623346ca8e5f18364304854896123be36ea860ce0d198f2a646638b4c9837091460d4e5f900e22c26cac9151b29306e60d8ba49473049407d827d15fa1d94332865f087a28e46c88b4d1ca70ddc5f74d919456331e7328b50983728ac5ac4a998bae17545ce4a3996f639945bb425f8eca03ec12f827d0c372dfc6468b5484bf097c257c0eb15fa2334092857d15ea492c2728e5f125a12bc25e88a726050a0680785650a721f2212fc7651b9e2bf43348ca104c204943d28c25060e14b4075857d15ea199413e80fb0cd603cc32f88cd14721a7c30f861b0d42159494988a71ec602f400b85c30502097c2614a3995fa197c33280fb04fa1d9470688b3100e0ddc5a690c116a1201e5bd85d716911d365ba8377169510f65c1842196b23c045df4247984a23b4183844081f703ec54c8bd917a617b46c840fb84c204943d28afd048e03ec2f6912117760e7446687650afa108421e8e65174216c4122862b1add10f661288f111da0c1c938844088431d94075843d048a108221ec665084339945d040fb8bda44841ce804d119a15f407d8807181a19ac0de8133026203940b98ce521b903ee2be839d009a23340758af501f61d341f78ca10806139431a930120ba04ba07dc39d0cd2309465083070a5a28e407d812f026202dc0db8ce52481091e13081250f4a2bf421e8a99198e1b84890839d009a042c3b28247241e399460d82450906394c40e8a41060e0afc62a8420998f2a6413081250f4a2bf4075912102161d94123920f048a331a907c7650cca331e7328c1b9746331c7824247977a091c7824a998bda049457e88cd15320fbc650840300be19a427280eb0a4212bc2aa9293114a4bca54cc261024a1e9457e9121073a01344668a991836201c60681bd026604c4072817319ca15f486ec5650c6a32ec6df90dc98372a643a68afc9533098409287a515fa309440483070a5a098409287a5009a15f471d8101153206dc60d520b82aa022a21ec5ed024a09843d28afd087a2f5c6c8cd911e0910f61ce88cd24160fbc650805f0cd213940758521097a155494988a511e64c0421e8f4ea41717b48908bbf073a01343b2920b0e9a30340de813301ca4592905c7650cca45967328ba4a2430e74026865f122a07042ff8d8b22ca1a5c34c921d05913cd62bb911e872f303447d427d95fa233413081250f4a0e5c1ff920f11f644841c883ff04fa0e440fe8f350b0616145fd4397824a2bf446682610f4a0ffc1cb920b11f6448676e8b1d040e01c42899121245509f61a888a907fe0d441ac832104f93cd693c827d919a0ffc47d8807181a202413e80dd260213b45fd427d829a3cd413e520f87220ffc3328c250cd6081c966439787fe2334905831d072d482e3348c2522a3081c924439791f60e5c0718c0ca26b081c58e50c7a2a2457257ed13504c22bf4092926b0f4a1d942be88b10b9e483c78f4afd824a44d4130926b0f4a1d94905923b15fa22c48638935249f2f0c2eb8b5ca18f2eec2eb8b5495fb098409287a524d644d4905923b0eca431c9278935177622c457e81010d3e1a84920cb25014148ee5df8b8324763c045ac523b8afa17b4907c04d1532040471d819b0d3e1724592801709260064022520b8afa1d9491d920f241646b4920924f9a4a2f52920c935249d482e9078d252415483e5e88bbf241e15f43b28e65174a46b618e91aca4771d94863923b2482493e5dd8e9716a949063b2893517863a5c5ae523b97a22efc907ce3d16b146b69009205241e48fa89ad13504c204943d285e50d2a) (ReplayFast.packedGroup 6 0x440631b91010c61388e34f86a10b7a018471152af898e11747ca52658d3e1a8400c92649f7f0c9420e8fbea55b0af410b4d73820235ca30dc61b23f54aae020804306d54aa6223844102f6070a0afc15f11bd46966908dd09ecb3d948914c7d923231f28abd1a511e124b627592770c691d3e2c184ed125a455c3a792d11fa5207e036806b103d484e37b831f040a484a951c06b041a312a949c80d1dcd4a4639c80eb0e694a3e79f8292a51b0c941b3494980962524239528ba1a60da2944c64f250f06bc3594e23864a388a8fdc8d511e647ec47a42c796fe2df41638b869df7180c3d18efaa18313b40a850b39cc24302710c9051202102c412887e99871c0c7104ca38f3a330a285c6f70a150e661cc8ca29c5b42cc0ed4c31992a33445088e2d18614a1648e83050ff2211c44651ef871647ba77ac103073e3bd26bbc5631aed4a0e1d08603131d49e628c8564a4cf0c1c1048f6c9eab17fc2b18f549a83157c6a0494d81a2193c2cd47ed8fda07dc629483b907625323f7c70b0fdd0fc646a83f0848f197c12352658d424ab28a7c6a5004923c64788f66a2831e4c8a0514387fa453a1dec8d5077929ce2768a729fef232c8a1475586521d5266bc3f319ad36be48892191da645ea533c91514ce36bc65043a99fee0ea2179cb0d05e50fc60aa83f0848f243c12346c58d921b1276dc37d1db549862ba9288a34f15d49484fab80363eaa478c8f1234d453e035914e9e531da439446cb863e3ca2057c32f015d087e376821e853f1b2c14f4abf88362afa257c61d095d08763b5821c82a323540a8524b81164aaa6b7c5ad1add490e0d392a8a4830cac93251d9892e476241bc6e9106d46661c09198a273234489c495d923a257239fc3130e7d3ef611b8fbca35b15d48d646219196188269bc06b1a6d29ce3818a72a477234c96e495f8dda257a717c8a51c5d487640992b2a41f0c4c94251f3a546379a04ac8cb0129387e3808e1ea3bf15d48f951af870a48728c6c769116d35c62f48d70a2ab147c8aa4fad8df63eb28a5c8cb2295335e18e8cd69b3f10c46cf4fa58e0a3e927cdc9131f35308e37d8c2290f3199443c48bb883222ea353c4f90d4d16ee46a85ba94ef234c53b485791a6215a89dc37d24f1438e19091ae9d7f024489d49df89f2277a23ac6f508e929a648a8a6888b7116c75f509b8582426a801c3130c9a400c56d4f6d873a3db2416c80121c5087e416821f0e8927963fc89e4a25702a44ac4c6798ce243c89551738a2620728a4c5eb0b8e4b142e2512b846231f2890c34121722702633c3891ed2319a875c2791bc143761058b1ca167234437b8ea0a15b081485645fd870617f253ac93d14e9333e3a786bf0fa1319e6338231199d406648d86012031324e4e08e2698cf319c7cc8c92996732cc5e14f99872a0e7c9284c938462324a633c3890462319a7cbc0b702e603b277dc3a3118930c6188889b18620d4a65dc51f0a2e2252259c8cd0cd2309400882bf11e9091e612866b0cd20e343df8ca1060e091c224841b038508c602f8231119a15f425985eb020e37fc2e2845f0a7601141938efb0e0a32ea79ac00717213b666908598997713c4036866920ba32ea118c2310f2e017a118cf3521662e4402f82311db22dfa118c05f0f4642cc5ea8bc51e6a2f443f4805f046215dc3b28f970bee4b8c40c80eb256a16bc2d9804f0c72198c0708c170a92130c24992551ec508c6859823116fe42cc5c88f3500be3b663d181028463017c8598f3517a208c45e7825717aa1f645d087651776380c5488797148a2f147da87a31db108c602f8f3504623e647cb50b380be1e5c02f87a31e6a42cc99192971eee24d499a50db811e4c42860c51f10451e662bb865b0be616ba396caad13511c8e190912a84631bdc46887990e460e0c18e8ea10e5a16142c18739046208140208c589db307a41c18ed8a16715f402f85eb09661714854c109265d40569738af09f331e8c02f4f978afa017c46881da9eef4ce45ca4f358f3a017a788c1d500853b6e18e91d125f9076e1c18f8d063a076c45590cb0e064b9a76cd0db190139b64198ba29cbf0adc15e84449bff18b48a486369b2b08241614cc7862639b2310cc250c422024982412581a20492611c81704061ce260dc20b2585055e047801f09ce055c31b45058a0a4b4a582cc2511de44d2393c5430a7e119404546af89da22e439386ae95fb0e4476d4af58dd23e62574c39103fa0d62565c39125712afe1c2918906cd2996183843e877b16141de49e58dee405230fc5110c6d14861ba8b00895f187c7bb44a9944e2f6a1e4c1bf0db1048e38184ed02450d86035926085af160c574426181ca3cd2092c0c915a503ee98090a880bf2bf413081250f4a1d9402f8bcb01f642cc130812500be2f142f6857d179220ac13ec2d71201097e2f68e3a81f71d948908b5301f632345be40fb87fe2b2a02fc76504c204943d28afd04be2f7413e8b8501f62d6c02f84a9079212bc5ec8bd3119a0d82257cbd3105623c4481840b070a091a1e4c12504be017c1e48afd122a1a1c32f857d1db112a6092825f17ba017c5ec80fb16b609f45c28bd315fa233413087a50eca03ac2548bc1095e0d861b08f0517821f5c4158b3f16162b44343857d0c5a13346378a5d14b6291450c8e4514da314c7338d311206)) (q (ReplayFast.packedGroup 6 0x4b7e1ff890f11e912de3398010895712dc453804d095640fa96ecb970e7e2e1296dc8cd1add4b3637a88aa824304842e54e718ffe39c444652af841a1cd28edc2c900c2476a952c14312b14a7613790c0a51f1f943f3894e947f006c00b8019147d44060a99100a4fb1bd43be875a95332a645a685d116a148ce0a181c907711fbe38592330fdd49be5f288b0a45f050c1dc52278e022bc2905c2b10525453611791fe9f0321745ee914d179121767c0885d16e147ce5c485d1171944de37a9136a3d32eec3b68bbe9897312c1048070a3b7422c50e8d00a36b1bf43c688bc82f71104223917123260b040bd840898fb1e3c63e518398f211128c0d0fb1165457e2ac888ea0d341a431b49979c1a2a8c5a942ff8bf2265a112c2e3079907ee17f87a1044a07ec1325159871601348944fed86063fb28a6c77716dd443684d9158a18f1e6c8c050a384120992842c7810dea319a834c53b08be44026b3c39d1acd419e10290a2a04b125423250178f1e09927e9c2db0d7d080e37d82030e6939f62219319088d39be9138bde9b8f06dc73e4db797b22f2c3ef8be098fb08b43b04c73864e48ba14cc29924f92c4637b913e950b1dd46e348878aee2a121cdc5fb0aee4434073839b218e17ec1cd888701d62312542d3010b6122f642790688c4f08bc1c691da85134aa422f92aa846746d4578404191aa47ec02082330dfe1c0437e828902a6069c48b4289a3f60a2430dc78518f9049e37a88a5093617ac95785c9118a049c0274289a3f61e2c8fd849b23f608cc37a86fd0e021bfc0208289012214dc2a2808b23e6368c45e4289851202041de876085130a248af876101120b8c6394289986e0b9c63980888467010434391fb05121e1430f8627034e4b7c45482330c35245e0468087065a22fa485cdb30031189e8fd82890f0a010430f849b255508ce6be82328c3f15042a2875a8513187c02088d523f64b7c454862712160a2404681a707aa215c0ee8855202d0a2600c828907aa1e2c1f8490ba5be47ec3c5861a917f4a3c1ea42e185c20b743ae46c38d861b1c45f479f85c60b9c3ae461fa3f601042a285411b6d16ee48b878520cd054614387ff0f9501060208085a3f600be48d802e808323548fd80411216054445287010dfa187c0aa8de70b7618dc730809109ba021230fc8a51fa516ee46a81550c3e379a0a8d1fb00821e142dd8db30f3e023c0a845bba3f601043c288d50c361e7c42492a90eb618dc24f920a810b1a1414981830b75010602088d5010a22948fd87010dfe022c0aa86370a7614fc80786f51bce368c3c588bd8ec208bc8a640858082021420591fb0f1647ec048808f1952027a049c28307a5010646a91fb00821e7c45286fd01264a940aa861f8c3e2a123cfc08523f6105c1f8878b23f5186e2c1858517f90fc69558081187e1d721e3d08107e101068fd878b23f6010437a86fd0e021bfc95286691b464b321dec2ed10a901068fd808522ea0f1c1de92df1152160c020929d0086186c45e836a878f16141969182877b23545fe858323062c441e3866b0c6e39bc22f92d2810b23548fd879f0f0a242c1de857d1fa635a4812808482a3212404f408592160ef48fd8785010a2ff42c18b111cc2054424a92aa97fb010c022875e96232354316863102a64aac22f8044810b0ef446a8bfd23d2210c7678085162205349378ca68f3f47ec3cf88d5077a4214049d1fb114a1bfc38086f501251e7e3cf890f19bd4b2629f853b1c3d4a968fd88a50dfe1c0437e92a50f1a4b2296bc90f00c54096195922e9fa71bfc380846081273f4c8128045007e024a8f4c3bd17fa2b1c00d8019008a47a2969c75f0eb60bac42a51e9a3d22d02952d1fb0dfa1c0437f88a511aa379c31692a5008a403c8a652d1974a20a45d1423391aa1d7411981dd268a457a966c565150a011401f84c4a59323546f3862d254a011401f900f098939be6068e6ea5571d7c7ab875a85af125423d82d6a55314fc29d875aa3f7095c12351499c462d72639c8d518e5430637487b498e70cb46394fcd9e4a206a7d5c2bf04293e660bc84489def1bdc1438fa90fa139b663387330a2601c2711cb5516b224d45a94c678e6e0afc3994bfd8e9e054c1de8857010d1d3e046808f2181091e1238c670d0e2ff41238c670d421a7c7e688c321ee3e643a74e1b819e0d12411c30508324aa23a7c8d11f561064429870d266e330c38184ed0e9e42cc758806d00d6208a5fec8c324552b267368ba095832b245818b37183923c65608afb165e3072230c0450082173222ec39f12323bda0a8c8d5011e02340a9808702a20a4c2888bfc848f104c123879f064a0e24819804f251a214c67788d50afa3a2c70d81e1255608e4661845d08c20b7417183cd07aa0f5c77c8447123232cc7e385eb2292130c3438549246e4a843268a95146e1ac42e98b571e0a2d523cfc90f11e2018a123c38919de04242098853251a0c9481988d50afa388c7df8cf700c24c54273849d0c6e18b40a682470d0a145c28d851f0a8e0b5c33f8919061a1e7c44a5129860608ac13550c38df644a2840d0c307a5242e48591fb210219ac69e52c58fbe2e02932c109059112a646f88dd09521f7c9124e578656395a711c38d1f7e49941c68fbf1c454ae640d8732a56b132426385150ac94ace62c80811351) (ReplayFast.packedGroup 6 0x16046c3835101ba02d415f8c0d1a7a01c428f89ad113e1e3c7f78091011a0c041f884409fdf420c30f8c37002e1d7412c90a481171e3c0454eb38b0a2fee2c180868117244c044808b17f60c741ff839111c63dfc6c388ab0dfe4b9c8f04bfb8722229445485811e26361c76e80ec8117238c47683ff07221bf4606808b01ba0c741a888ab03fa15fc5fd4b398ee62eca0cfc1a71d65022e37e88bd181a0ffc1c8835906a62ba418f832317f647ac045875f036a09640cf408b8dfa005c1448fee81130e440458acb0a3a144c28f915301120ffc59c8350a55320a45ee5245975a37945d9408981162b2c28e851f22a63a1c1c88089045207f438081e7248a20643de878f0eb949163c4830d04c9454e070857b0b6902260458acb0a3a144c0444bfda3a2471259cc1fd0113021c37f85792049021e043808895970e447db91931671022e453832106461e3c5fe84790f1e0c8c19088a717fa22a48a9808b0f1e2b2c7438819061a0c8c19088a717fa22a41c89193092a40943ad828910e64912045c78f15960c8c19088a717fa228c454839119a611e474392a9103a0afc04552a99152229c8a9408b903a0c1c132822d092a40943ad92a910a902260458089002d4916224819902f52b2e56583211152038437e8bfd08f2125481287bb8f761d6a8a9c51320492b2e37e878f248a454c565534f8a3a16d2922c8a90af615e492281fd17f92b2e18e8aca833f06140cf843e828f23440a38634a69b45c420b8444a69707042ff8d66a69308bc3c4896ca68f2e9c3218bb4a68b212c4248016a687158c36c533b922a328422153398122023c426916ea63312647cf496d8dfa25b298ac443088e05d498c5301855e0c3a910d301244218d296fc3812065492e45085af0b62120c0748070998317fc0268cc0a3e3007c8f851898ad2437a850cae10fa5422e4f48a8aa01745343aa822f104e30fc0d1836b094246227fac329064e47aa07dd15d01f53f7e33788f685b3240416c890499e70e746794f8f8f36350a1fcc8cf0fee2af433a83f911ed3d8e37b8801119623cc3998d5d8a36357275cc8cb11ee19d44bc4dbf872a327a6d0c51d0b5d21e62fb88789a03178424d878b1d4a28967e092b488c327a4850406191964b7a022c7e91e31006e20288f480331ddc96a401780c228f401f8d010036006400b8a25008a102c08c924b21150b264658a12808b006c00b801908c23ae44828687008a0b242f285ca80c30b240308d0b8826368262dccb7000d028640086f71fe900fe01f8eb90036006400b93150816118201fc0190036005c022803f059201842f285cb18b61a1c63280a11fbe33062b187a1099129ee18687a11de128f62f5801b002e006402282c90b961a1c4618a3c947f17dc63a46ab83ea3d0a30cc597068502962e7801b0032005c35580230c321a1c05246ab8d56173c00c801b002e011401f82c91a16330453d85d11d72316c30c87870f263d7c34380a1091636fc0368f63114228fc4804f5f8ac6130a660c5cf0032006c00b80450592330251fc82510663e3c51f4d0b8d56173c00c801b002e011401f84c90ac63ae42e885d714f6398c8054a1392263d7a230c01b0032005c4828cb90d0e284c2be846087a3179468543cb87a2228c1e553379a7a03a45615335863a3c4a88cc5c3034a4aaa858c61f255606942e45059819a166a7d6c31d072a443c65b8ee7846a08ca531c04f099527c686490e701fe472a41ac89b06ee0d023aac827094208bc3c186f51dae45343aa8bfd064e3b7c7d692648ddf175c2b4863b116a44642cd450787fe202c85842ab8a861322069c4d3106a1eca055c579090216d484d87388017334464a856921e6236c2cc82ab02d2141c4a5893100ba259c4f88a630016034c19c8ee70dde2842005c00b015641642394ee7992a166428390ff1dce24827a1cf0d1e8533862f98ce0a6631a245db477b8bd61dea634c78518d108ce57880b504654ca65d68bb70fbe2ec21f9c3f307953e0e24a8f82a13f18e484f40938656024a59cd2ef00e11fae3f58b38a62f0834038530b845e3192943c80b1d1d488e0fa87750fd23c328a8c641250d31ae6358bb7178618ec5d447f7919e23d447983f71da51bbe25386ef0fed3b9e4f183150fee1bc450846278dfa1e34313421584d609a418382149b171bd469788271ad7106c61f47a3892a11ec262426380e22af477340d98bda04041ce804d025e359c06c81b70f4635ac13185cb092618626b5c7a3020235aa3d1d151020201341ce812f01ce362c9118fc10eca1e6c3d0878f0f4649ac7e38e651965488e026839d0202359c0db82632616488a131c1fd04c60062911c04d073a0404097804381b2010c83f5151809a0e74080812f01b2039c98b922317f6359c0db915109224c2e592801aa2a301341ce8101025e0364073931724462fec1ff8d8b26164544038530b88ee131c26187a10aaa403c93c851726154c6e28f867ca62f0e740719311837a3d3a4c1cbdd17a6260c5ec530b91f6227c4508464a60f15742618da30da9488e0fe832107fe488a982ca6500e14bf6048808d060209ac040843ea407464c9018070a423125490852f99146227c979cee1045e3dba733ca431f6a07bc7338cd10dc637d46f78505066e0f94508894f20021962746c6f51d194ba629c85450db5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c1c6ef86b6a6f3229c1b581e12195038e071913aa6eb0b7c8d852bd81ca199c2d84fe781ce4af26bac8d31d15180e1d0860314c24dd45c18fe71df60c74080907f2066432c2138d74a6eb07c45308efb065e180c9ba5377827a30729bac3a1193e04046778a2324a1351e6a3833ea56b0f5c0af4e5da39e106c3af915306ca3f221f8c1a707e1049e24d81271c3a16044a348518aee45742d785b1242e120c4284e51914e39747285101a68a1d8266fc8d522010e8e1d189da928f251c6944879809e4ad23dfc87919be19a432f8c250f7e243c65082bb07124dce2248441033231e266fccdf10f321e453091faa19b0e3486652db845e1d8266fc87923f623343df890f19be23dc0278ca10a323922728c6ff0e02021a43cd37310f24b6c72853738cca4b5a844c3d321020a4a40bd16b1daa205c844508ba11618429b8cb7f02062e429b7c2ed002d34867ba85691a4145ae467916a9ee72d545d78bbb1ee62dfa92fc1451e8a497c1e742298452319296cc8d325b145a626991689f9f3f3c307536d8ce632829b5c01701fa106c7205369975e15a45d0536796ca15a45b1536580de01ac33e8f9aa4e710e40db884724e54d8e047808d10b13b0e5b0831316bd02f605e808683c705dc76183cf03c60a4a6aecd5d11e5251e2f5878b0936251c2a28c16940314a413d89b7140201fc34886a6953b2a745375361838224742244fbd863a41fc0808ecd1f7935462be8d509047023441152938f264a4a9afc197194d1b5636a8b5f000e2d84209837106ee4d7c5a3443b911e10ec445535d96da1f7c5b4508f89021ce26f5c51f213637aa36acb5f06ee2d1c1b8908f123a4d74081935f16c10abe2ff86d481f30c9421f936100d60abc1e583cd11aa3b348d080f902b14d8619291a906cd423e5a381c116be423c9ae844708860ae48d4935d02064a345b0535d8826040c5b0508f968e070492c908f189f313c769508f968e070490d935d002e156c9b0844308162414343908ea6c32d1c0e0921b26ba005c2ad925921364d842058423195218ca9b0c183168e07049b08446a6bb2d1c92c81c108364d74221844703064d8615c840926bf0c9481952598bfe4962627c401189d4d760e0841b267619cc40888f311463b3290dc30524350e4e0e0891307260ffc655844922860c2c69e8ed326354d6e0e085ff0db938063378e00872f232c1cb531b87fe4c1e48a88fca5a71e04969480991ee4c6c47a4399880e4c1a030c90f07fe3e9c030897910120e62086c8cb02194ad62f587971c92126c764853925693e6623f80709efb0ffc69e881311023e647be53598df6083a73fc6f51cfd4d5e2c08e8a86470c841918086a6ab038c1c0835281bb037404351cb902e4aba61cd31706a10c3e221844905be0c3a1ccc181072a0e647be40a19872146c050432d865a021a80bc22f0f123b848ce81a31ede472c380822f0f121d848b08017060644a480b84b11f56223a8f6c38b23d93f4e445888d0ab6116c7e987cc9e23008400e8f110ea61cd2423c845108e005a89cd139007140762498bf690ab007470e901d0a862152966c581259926064c088daa6a724942358926a6a3228445290e18f9614fc3e845818b0215fc0434ff7870a33ba75cc8d3083a4382604cc09233912de7fb84b71d714c1e76e88f4a2af45c448791569bd70f3c15a817700e1037e06f80869bcf0fbc6f548b99172379c04351c7a38e2f5261ecc3d222d42ae37a8d9d0e6a147485552f1a352111a653d18f0385160e2c18ca6a1eb234c14790f4a53720fc2068902a3fb18fc4c08f18879324741e451e79dc644f43e6504f8dd6413a8dfc57b0af2021c45291b9890e431a7cac4951db711e42604d7d8dfe128467fc5c50d36305e2e491190b8915263c085489683451c8dc45498916173c2a491fc945b1cd4399820d091201c2390c0e90ce216c22a4c57b0af2021c10290488917173c24d8a99145a22942bf8581010e15242458781040a1c8c8f38ec90e6a0dc402784c910ea2fc44598779168e17545b1448b8b9e126c54c8a2d0b0215fc452848b0b9635b43438b40891728b42bf8581010e08d424545c190522d5a245ca2d0b82173c24d8a99114a15fc2c080870e421e3c02788a902123b6c1be855706ce130c2458da325364c1a5f8cb590baa2e922a4c5810afe021c2a487811c3915262c0857f010e22942a487219f2a1d7c114804e8a9316042bf80871c3e228445485810f0e1e3c0278bdd0eca33fc41285491afa2f822a4cbcb0afa2ed45d3857f0fd2190c88b8c171522152452284c308ce122c6d1872100da474c0f48bf0a36f146440e4d7d87fe24544d688f5237e44347694cff8b0215fc45286870d362d0634e8d7d168128b654c849b0b9e17242e28687034a1a6c67f8017236e28b254cca9925e133fe2e7849b19fd47ae37a878122a5478615f8210a2a7187c95540b9915202e259ccb3917591eee37e8513227a1eea837cbb90d122eb2707d0f10c86383a20bc41707993fbe426884f002d1c9e3ad872725a5097612e844889fb01c433e830709f93c4e45386ff0e02010c6c34ae98eba3b5c42a408b9fde1e3c04583ff01120e44789851f237e0d641a98ae92406229c8f5817d0ebe09642244f1387fe0e4483789ad113e228c6788f1301da3b748c78caa9fdf022c1ff83910646) (q (ReplayFast.packedGroup 6 0x4b9a516cfa9145932b60c7819125313296450889f1907177c89f4c259142227c24d85e519fd302e106848522112fee57a860711b52c1613f83ca95af17a482a4abf81c24c0a558c8ad023126b61919014925b22a491040d38dd2034a48bc3271ae521960a789168fdb174c94447678ece1fb2190c5812611079e19081e690a715dc95e4827863a4d523e7d15725ad1c9e2bf8d7c87e70c7c1f94621864a3ae22bdc31d25bd0ca63108eb282b3329407040f18af20562070c32701e1021e070808682930524043414f829e021a083c107010d035e06b808681b7036c043415582aa021a0acc57b010d02de05b808681e30ca404340a7814e021a00fc01f01e103be00f8158803b007407746b7803a0562357cb4d169e43cc5ae467196ca190c5b14585892e17b42e5458383fe1e6c132451997ea22cc3b88b6e89ff155c24b84c0896b0e8c5e144b381ca19c42fa8d6087474cc48e3432d96f2040c5c542f18c062d6216bc60114450abe0848e4083cf08140f3425f8d122eba0b8c7cf174103ee22493750885008e01186f72335027e06c8b1680471bdc0118577100a0abc07d808391a23e8c79780868047008c40082af100a200c3ea81710106027c5f08b97170a2e9c5ad83dd0626033c6cd837316e2417c6c58754813f20043fc82af013e4a5c37b87d510020abc196808300461dfc12f809f11a20bc498e8b8916ea2d2c46d85d3019e2a4450c8dd10b42159c16b42f1865a027c00342d798e64102130c64d1ba1027e01186f7100a0abc3bf809f236a28f416b822f157d097e5c68b7b178639345a88b9d1bc60f740678a910e7e27141b883731c362c245b381e9104e12d4558408382e2008c3fc82af0106298492d409f91a213ac42690a11dad020e0b880231002200c402905f04761cf437b83a305ae020c45e8abf013d05c60118801065a0abc402880302e22dd4003905f05ae08ec37b9339045e22f455f91da848f0e2c8054171865a20043fc88ad123e008c1578fa9048e2e245c691f320ea3994813874d0eca05c45b0424790020cb4011880510061bdc003905f045e22f404f82d7157d05c60de86f71b1608bc8d791ed013d008e40087f9065a0abc4028fa91006008c0b8824717062e949918a2b04be2d62123c8ad048e2a645f58b5515462dfa123c2471e6a097e0de804d04bd091e123876d115a247c645840b04c20dc41ce800724ea4afa130c7d5037a05ec22182f107ae3bb2123c76d24d105c68ae81710aee091c5bf8beb0b9e4af440342478aee09840ef8c8317d5077e5dd8f0116a905c65df8b831e0209845ac40238ff20cb415788d1100a1bdc0b88bdd048e15dc07d8e471f46008a0b8c7f9055e23444028fa902e212cc8fd8bd324b615f4415890112060e74343840b10a640cc35791f903be021a259d15d04c105c60b888010ff20abc46888050faa47ec5d38be117a6496c5c28b5b0afa20ac067890112064b74343840b06e21abc73d417190021fe419682af11a220147d4915d0966247c5e9925b105624044818687081636ec1c28171262912ce2bb8864892b42fc4689138865b201485f88d11f5215f47658695065a18c4276814b8296021a1e3d0ad01ba0d4a196c6f7064e3542195c103169103ee2bb88d109da120407d42af855e3ea440183250d0e053446889051c42102c195927b030624b20bec17d08890cae0a688d1064a3ae400b8f45083e060c1ea87c1028e2b5c5fd42af9f520534157885721ea060c31784eb22e90abe4688fa9029a160c0ab8805100222e41578087213606042c283c6855f22e446a927709d618dc0bb815500e237f4043415786560cb2076c1c1055d027e00b884d013d02d62f28d6c81170c4428c8b831b0e0ffc1a8815701162454554906b2636228415f80ed016a207428e8cac81172efc5ee8495174a17440ab83110a322e0c1ff83511cca22d43b2808b041a082c5b783790ee22d645e893551e26098a045c76507fe2f745e48be50eee2dbc06c808b25f223ea24acbbf0a322e0c0ab831107fe0d446c38bdd01d248fc070839716b2175c45888b50eca0de45b781fd04162b2c0118be5090615e424a8e510e4d055e188851917060ffc5ee84b3177e055c76a923f25de2d6427f8b6e8967361c1ff8351122a3c2c4d64157974a0c4428c8b831b0e18e405f8bdd177e174464488b5142a32544f48a331cca14645c183111b0e0ffc1a88c0b172a060431c8bdd11363ccc35d8157096608341058c2500e22dbc5d984f506f21a243c882d90d6d12ce5ee8bc917ca1ddc7708b6e82af0c446c3818107fe0d44205841b083232e44829253002e2ecc3438ce50afa233461284b302ae2c147bf9069041a40542e64c0b817e2f7446789ad122a2efc2098c0a9913226c2e8859a9817233c31c889b0622379c60582b1026a309476a8bb3174a1a2430885d11fa114661898b950a3224545df841317ba0c44780903316b1146620988cf07de018c9bd88f481db0ffc40a8abd041606fc99d9375089102d61888351057e2f5c76e881d0a3202d49ad80ec816b2f243ea81e90622007405a91e1233a28745e88be5043237646448c529e170ffc1a8866f1da60adc103820d040211240e086cd0d8208cc78549ad87fe26b447a818109662af415f8c0d0a3e369c8aa867ca6f7147c221844102fa0aec03846b79676) (ReplayFast.packedGroup 6 0x1e2c97140838106076e3e3866315b9020e2bb80830c7219948ae81db11a23cbc30185e1020e2afc62885410d424acc8c28c6283b723442bb84ed082a209448086871bfe3142041c8d10c06020c7c484ed1d6224b476040838aee020c468918503b64c8a3e3c8d1064a330c2bb88d11aea3cbc45c81550c4218d47ea801724861f1a806c77f201942264148c6ea0bf17d42ba879693bb22a42d747978202252482b8b250d36005a1acc771116d0d561ff80fb06a102ae055820d13ba16cc1a98481064502ae1aa80ab06b114d606a80092255131e24387970bee132c263853520bd010646a80410aee22aa055c8a701560c8a611ced5080a308a64fc6fb193d308e33c8ed5157a08346118357114e423c1914c239daa083433c8abd0b5a1ce46118c9ea0c723541ea4f83a19217b407f91eb0b893dee39b873b113e1bec37c881b101e0fb40a490889e832ecc1788f75170535b659e8ddb0641288e324894e8a2b01c48a386d30a2a16ba2f3cb7d17062d7c3ba8a230b9e22c45c285e7000d288e5be8b8316be1dd41638a23170a22cc00383710e5604048648d6d11523b6e96090329447288c0034ea38dfa0c946ba88d3158e03c4598828f259245d400b921f1dbd357e37f81069a27290c668871911b6119c84f42ab85562162005c643001532262498eda98f31a6c8ef49498d3a3d0235cc54310b1033646c80cd1b6e230c7bd455381b604ba17fc49308f20bfa066cf831d4643ec3b292631ef60e149a988b526aa265c93d80cd25824af48dd9264819b49ec93b92631d461da45e38f7b1f0643ec18687710eca236483190d7262a1f5404780910a46156444785450a7e477c962922518f2154c0d780cd0d7228644b990f11912166c2d09329214e159c4a492f901ea045a35cd2631ef6236454884a9181e0f5c2058d128aa7418c9318ea30ed248949628bc70fce2cbc57d88d921ae357c98a928f129627bc2a98111035a255c35c8a9126b11ae650c8c890b42429c2394553a62a3dec42d8d5f24c63a8c3b48bc70fce2cbc4938a090aa6252c83192251f0648f457d88d921ae240435c868d1466255c668935989524a6c8b14c799df231e43178f0726514d561c285ed009a245c8ac8e3b0b0206dc82a8fc1002d4d4e9318ea30ed23e0c87d876520c6435c4568f7b0b9e174478f92c5009a415c8ac8e3b1f82066c0524ea391b2418c86b8f7b116622c47328ea30b9e175c96287a124ee013482b8e3b22b23f040cd8016a0c71f547bd8f83123a158c83188d91b723a8c4594db9923a0c342b18db89e6f192479b52639f06498a99cc9d9228d4c7634d8ea4a62b1fcc3f28bc68a77150429d862c86cb387c08383650dfe1d8a96dc69b0d3a005a894c78925b53e0e7bd87870936387489481091f0544a646c8f7b22521e1c24d8e1d0b023a8c63885c9258a17942f590d720ea36da894cf7b0faa0e14770c22f22c205643c38ee1233a068c00b934505be44a463e84b1111d4c2618e8acb1176228444f8385196e33dc0848107002e127423e8cf8a6071a8434f8016a5f321642a1869f0b994bbe4468f5b10b1498e5e287df179d418e3b2906321f51ea63d4860ea46f001c5cc47b1923a4d143d892369f074d147c18106a46f4d1400b83051119457e5fc85c89feb0e2c7fa4bf9914a2fe42c04ff5820230247fa919ca1af48dc5dc4fbd8fce1f7c4784ea3a4c60dc46518fbd063a3a8c766934521ae32dc9998367002e08d45f686ff2631435e9318ea319463ef418e8ecd268a1f548e890d71f7a3a8c8e8926319460c7476693450faa10bc3c3915ea5bf41fc963c101046a16048644ea39f7a0c74651837124c61f542bd907f1d8a0754751907f0af63b140ea929902020c74963842306a14b1e17e8584a46f1f7c5de4fbd9f7a328c931935d246e49ea962cba30fbe2e7a7decca324c62dcc7de8b87246f0dd49418db69f7b328c9319237123a2f0c2bd840b1972240c5db8fbd250148de651923725314b0620c841b002d4af618e92c0a53347442bd5237a4c6328c3ea92990b0a1a1c2a290d7246d4a660808ca3994649dc9ae8379251336dc4619262a4f74b145be4ca396e62d741bc8db706e62e1c9318919194549de5ab87df16a549d648e9193088611040df830b00e1435e3c385591115067686b819d0d6d435e05d819d01dd346668c883d21ad48864658cd2a3db3dbc1b341b3831606ca8edc78300bd17a62f48bf6a38f07bc38e428b8516041a738c96d1ce22b828dac1c1123a33ca5cccb99233717ac6a5c78b1a95455e8df913ea2731a1c75240838dfa020a666c5f3199942fe7c68086824722ac09180e0a1430754107462782b2189a5ccc3891ed22e6282fc48724f215946a1873b00de4d62820d335183642b464fc6f9010d2e665c883890bd6327c4c78b98a02b28542cd4fd18bf623126c3c1ef1b0e278a7d1c1c1070e111a7bfc22f02b20dba7bbc32306ad3c4e27191449e171e2c6574b999eee2e62776c30d0ac61e8453d88950ff6202c4098d3d1b4e0f240df8545214a1114176803e8b4b169410280f09d971a7407f83d09d731a1c2e192c71201388608385cc8363062c0d84de983161aca6ddc68d1bd1362e3c18d8b1be1002e64a800b21e1366e18b80c90685361e44b889b1ea535f6594871b0e3207bc9a94d7388f216ba6b0c6ff0e02))) (q (q (ReplayFast.packedGroup 6 0x1b962c780c9142202140e8c40d081e07449174085a412332404281d08c3f33441ee801510b6237c6f1850904aa3cac09189d713860c4c30290f30c924d1c55a8aef1262254c4a78967136e02bc1f88e15068a0ddc29a43f199a20f7446f86491bc6142409189d706260fc430f46719b924822313c3dd06260ed490782d11b91187e0f88a1085e3048c66883dd1bc6237c32482f1251d09066688de30b0e1f9c1ee8def11be18e428486a50246270c1898c7718ae0d044638659017e4a3c82885b11332173c2fa82f1000a2b7c12081f885e3142409189d707ba0c4c17883f114210bc637887e705e11806220912f02f516de5858ad1180912a653c8bd2827700545688b0b0246275c9048cc904ee04ec9bb445d8f2a4412178c9d720a21eac17843f18c1640040e4920e85e33ffc1dc42d7894e284215cca2f0fe22f220f8c2a92392072a0b8c61f07e100be13781dd1d3e0eca00ac02f00260052042c07b028500be00a9185004900564e18cd107ba0c4c197801523f600bc0b8808521ca2ee437a8de30faa4a440f4834503e230ca042c02f19a24c3c15c891919a200bc98782b90e1200548fd83dd11b2021437e84a8857323649958ada810b0c4c1ee89c3002a47ec0b88cd1261e0214384802f07ba23641d28de309521f54421874082e300bc00a91fb19a20f7446c83a5173a378c3ea81710e124c3c2548ba50dfa210c46889190f0a39c4771417199a20f746f187d523f6270c19783a5173e1dfc37a873503d238541b88e2912324a8431392be810b1e143c682f100b62dba017c085002b334415c802f138633441ee8313002a05c45cd8bad0572246c16b8b4f00b63dac5b242b991b231ac56d4171802a33441ee832f074a05c45cf8a5711b2237c95f904318d505c666883dd21e5005666883dd11b200545628ba115fe2ebc0b8936911c21f7c3f987f50246275c4e183dd06263fa44f186e50e223ffc4ac898d1be500561ee8313126a1b84508801517362ecc15c845d26cd0ae64e18a4303ea1dac8388344802b33442b48ba515b624642b489d713860f7446c8313065e0e94635860b0bd60ed400a840b0e4a19c415c8e1506e62d32091c5b71646180459f8cd114c22cec1ee80131656321c6f188df1e562c9c3ea87e90c722cdc2bb88d1165e1bdc0914a619232004c66e80248c03270c1ee831314c202fc1a0837716260154028807500ee014c039860111e20d140f781e906e2148458b88ad0b6e2c8c56c8aa113ae33446f188df1bde1f5406687e90e2218e459d8a11061a2c04593860b20022c264d98958960329cc90f80db044e0992530c3dd19a22c045938c87165616dc5308b22960316dc5918cd107ba15dc46f8639106b177c2d84601915a16dc59189c319a20f7418983a5106a2c9c2bb8de311be1f5431c8601004a476c84c80bf068a07a4948873b113e1bdc6b7483599a20f746438b2b0c0318042db8b23138633441ee8313106a02fc530cda91f7120d62ee8567068220d41ba8b130f2e2c5a300ccd11bc60c4c50886df0b6e2c8c3ea86010b6e2c8c2438c2e8c030dd47c78b168b6f334456d8587138619343218b2b164e16dc59f91fb0c02033c4d1ca61162518062c391fb00ee01d4039805500a2014c1ee831306820d141b88b011626180458488f103ea268a580c373134732fc58b45b78c8628ac5898b270c9a01a459541cb8e22072a25fc4870be216cc2db88a50c7212fc39c424186e60f741898c5703d2016c54f8b010482268c5778afb116e1d943b8904915fd49de13c895ea4c724547f95243860a24740e09361088e426c8eb523d8b02435259ec31d20fe3b1481945ad88f22cf42d945a79f12021a055c5ad0b4e02aa912c77d00bd487e3c4805ea2570f6c4ac50d7863a491a80cc0f10bbe480412285b31ee2013c043807109264062864c0e915790d362d28487184616d464f80e9157a0d3447e506f863226520a3ceb3030605fc0a384ed0179330e999931306d1318e06d85b2986300843828cc2983b0af40bf80708a770e14592836926064b0429d85cc980317ac68b4b298fe630046a245d39ba6443a030c257072a43dc88e87650f1647ec0308fc7196631ac1cc8c630f4e0e8c5948b07159a2cec5b78bc905e22ecc5e883b70ba615a437084bb186228cc5278dbb22a2087466c8c1c96532ca46928bc4965347ec49a87e926d22dac5d78ac516662bfc46d8981151627a4542c6110fd2236c5488a191202241416c882f031a300c4fd8a8509f211b426c4a85950a167c0548b2898c743dc88e878b23f601849158399996641bc84f8689266224d45d74061872a0ffc48780611fe2318c86488a307322022864c3ff06aa0d44653808d23613eb69608faca13f2ecc3448bbe999f157424284ca88b71bdc465882d1002333c399845b090a11ec04886bf198542760ab88aaa033145c2614fd181ce02aa760c6fd25b13ac61ee815e897f1f5447043a183764d3215cd019074207042238443225e0ae4038818302fe1b7425f909c9bff246c0034cc38f961f4429f84ee898f107c20e8016873f07c45728395073e013c2634c63921e0e541ff8441089206646cf81c298a31f6478c4add810e0d4a496c8a50b021d6c3ae84a3267910561c485eb082a2312486c6ff0e02021a45cc38f1fa1180e5d98829176117ce2f9890c882b) (ReplayFast.packedGroup 6 0x236402f8de307ba237c2848639005e0aa43ea802b03d2048c4eb83131f862f0409d90e51e722e9c4a989b701522dc40f8830d14220e141328227220a2f2c6db81ef1bde29cc4ac80a7030d02a6197823b000d017e00a824116b6017c00a83dd19a200bc0f481f51796270c189805b174e0dcc1a080bf097d017e00a824100be236419783a516e224741c280a884ab1f546dc424180be1a944e18cd107ba23641d288df015a090446380d484832474197837101521b5206ac313024600bc0158cd107ba237c6f1850903e228442b382a912a626dc35289d713860d042c786590486182c0028aef04822562056c02f19a2378c15483dd11be142401581cb0246275c4e183130a422ac41ba8cc90682231c80880d50b1e02b2121c02f19a2378c15483dd11be1424015812307e2288a09dd225243e0f045e5405f923a156c1218255002a2c2c291808f005e00ac0e5812319a20f746f188df0faa1424154805f176a1924804813b17b2404442381f511220c345b84255805e00ac0e58015024633441ee8de311be1424154805f04aa2b7c5a782f10c9240444a781f507e109563b28c8c80bf1f54912805f165a0332121c55b123a00bc0f48cd107ba378c46f87d50c723d6c445830b108a151406683c9254e1cea0b5c5ff025902160e0808526c102b6305865881530c3496086011b7102162ad8f5b11263d7484d8ab8805f270c18983dd068a00a470a81cb0246275c6688de311be14240b580850e1202b40178931202225f44b3824306ee28443d583b30772063405482b90285090e1898015015a048c0e58cd107ba237c6f1850913860d1401480850e1205ac017901109521f541218b5b019e115c5d34243821633441ee88df1bc614244e18313068a00a40b58123005e249c4e781cb010a1c2480880ad1c2a0dec06accd11bc600544eb8313142204643d59208805f270c18983dd068a334446f816b1bc6385400a89d70546090c1dc818d015200bc3218e1b028625ec4e884a713860c4c1ee8cd111be275c6f18243005e386c32685870fce0a6c04287d504aa385446c832f06ea1b543ca80d516a22d5c35789e50afa4a1424a801681ab102c8da864d0b0e102c31c88d918d62ef453980e122b500be4e1831307ba0d144eb8cd11bc60a8c1dc80a9026a090c0c6840b0fce02b404288df02d61f5412a80bf1c2a0dc446c832f05ae0dd41bb8a110daa035436f896312ee050c3028c87005e2d348da8c6a83ff24747d1402f8f2a0e9401787350e6607fc24080e1017a2fb40828b5116ae211c48e8fd285af005416b8ba6894f04641bd42d784aa33446f187d5010a00543f386f317b102b604289c306260f741a28cd111be05ac6f187d504aa385400a812313ae163c05682d70fce0a8c12183b9031a182c0a1897b12ca03541bb837317b22e9c5da8b710dee487c6a142d7815a163c2b3816b0c72142405f80291262259c06a837721322e9a0e8c107017902164e1831307ba0d1466888df02d618e46f185090faa095405f80291c2a005409189d7019a02142c780ad03a203541bb837316162f2c5d38b71145e4d245e98187076a402416b86051f723f0a16bccd90cb1061e498897d174e18e409a860b02862ed40c388d114e63f54304803f807e041c59241d199a20f7446f8de30a12048c4eb831312c6259c4bb89310546090c1dc840f0c16050a042c9c306260f741a28cd111be05ac6f185090052385400a8123142202141bb80c116162f2c253885e810b0c4c5088cd11bc603343d389c307ba0d1446f816b0a1209540148e150396005409189d7065e02145e58afb20220dd415182430daa4d241dc8bc501521bb4375892b125e25f44b389b703a20ae687980d4810b33441ee88df02d6378c28480290246275c1898a2f13c624c44a9897d12ce26dc29a89590c86021212ac9c306260f741a280291c2a072c00a812313ae33445ee8b071bc6237c1bb850902d609540668bc905721e9c49889531296259c4db85350b1e032416b425583960f744e18e15002a2f741bb8b5906260d1466888d911be18e41d2832f264602fc1b889d704aa4cac0e085ed1e9d095688f802f914a22a407881ff005e48a20e5c0150246275c4e18cd107ba2364189832f074a216c6f188df1e5609543ea85090fd2187c2c386f10c92072c70a8345005224c44a98967136e14d41bb837323ea2f2c3728b7083971bc44eb8cd107ba216c795825511be378c28481230c9200ac4a989b70c4e182c4cd8313142202bc0e546f18c3e161c66883dd11be378c28482550246270c19787110de200ac3a0823b06ea001c463878d8d4a19623a0c7110de233446f187e907ba237c12a8f2b13ae1d02388c3a5065e2364668801510b6378c3ea87e90c3e47d45e5925b0dcb1bdc7c7461f99a2048c00a878d15a2216c5d387ef135e25dc153861f07ba237c6f189d713860c4c05787110dca0d123c6c61f19a2216c6f187e904aa0f7479588df13ae1bc405787418e22058c9078627039243644d94711805633446f187e907ba237c28482551e56048c4eb83131262254c0f8897d133626dc50881f90c4e02cc0e4930c810b334415383dd11be378c4eb83130b1e03245088143031a0212378ccd107ba237c6f1850904aa3cac09189d713860c4c70a834506ee00a40b5893112a625f44b389b70a6a)) (q (ReplayFast.packedGroup 6 0x85e469873b0f92116428781552279061e0ee8291100a1cd20bac01502ea424c5974175830e2c6c0718b4300d225b410c8243134a048c58f832511a61bf42098eb71caa2cfc0208389123233bc0ba819c830f061c00a8b1b00d21bf403b807500e601540288053212623c410b879f13cd085e159806912da2b8403480e316860f5c4b682190486269466886fd1caa2cfc0208b2711ba43cc3ea8ea31645061e4218b1b01c62d0c03486fd00ee01d4039805500a2014c0e588f1049a085c151818704850a8e4d28123163e234c1f68c20849b014c02a807300ea01dc0288069039623c40718b43114633a44b68c4508be08640ab8243163e000c4d2421780a60154039807500ee014403481cb11e2210c58d80e316861bf410b8219048626940918b1f11a60f4c62287cb1d9e05343dd424383ea026c04b824d06ea0dcc59f92831625085e034896c802b2c6c03486fd047601dc03a807300aa01440298aa5048623c41098217255a07640ea806f057e005459d884323ce1d8200ac0e3168601a437e809b013a1fa43ba8d8f167e1d7476b8825109e21ac51e8a6d002a2c7c469841683971fe40e5850a848708ec5528b1b00d2090c151850b16750a8e58d823b154a090c0718b4300d21bf404d809d1b1e2cfc81f900d207a07643ea875d1dae209442787b9147a21b45368cd1002a237458f83d7082d090e398806903962cec6c78241a1ee2cfa0ffc8d302062c7a0e5c6fd10863b8c3e6850f227a33a2071c06901c62cbc7b1890f12262cfc59d8779039607c681d8b1a839729a459583ff00ae308c7328b2281c701a40718c7f167d038e0e58b3b0eea07c407188b283f30ffc47a40e386f20dd45898b1b01c60ffc4bc41f18e12232c37e823b122a07c41b8837906ea2c4c58d80e3063a44ec1ff8c0d072e22ac07383510652448c33e85110fa107c60e58b3b0eea22ca0e5c069122603520c3c21912d9035637e884311961fec3e4888b0a1a32845094069839601a40c383710f021bf411d837906ea2c4c58d83ff2276450c18e8351181a3b3489180d502761d448a54069830e01a40e58b2b06f20dd45898b1b1c1617448d68b2280d32d0c0c3805300aa01cc03a807700a21e04478878b167e0de41ba8b13163601a43f481f080d31d9404d809d00d22a4c538887103e101a618e88dd11b60f5c91f8b230c8601a459341f18f0e2cea0c3c18703971e2c59f41c9821247320c3c05300aa01cc03a807700a21e040b1d05b11e1050e23c85b282771bf43b191cd06d5035637e8753046a08dc021801709d21f243e688d315c21afc0379248816733b417b40af8dee4aba056c31d220d02a61918aca814f0bd410d8d330a5e123a03dd0f90d6501e60dd86cf108e18ca02fc3911aa500be1838070805701c48a38d04801336e484d80058be2414a001c0150396000c585805f005e00ac09189d719a20f746f188df05521424004807924120724002823b03ea40443d5802f005633446f183dd11be1424154812312960c4c19782f11422001c81b878c800b33446f183dd11be142401782a90056048c4a7801516160c4c0f883f1000a284203cc02f005633446f183dd11be1424154812300be000c004893113a6259c00a810b13860c4c08c81f106f60d04508858f224d002600a81cb17ba275c4e183dd11b20c4c19783a502ba194c0b188c717820ed41b8891d0382102c73e400380be00bc0f4801513ae270c66883dd06260cbc46f80a70006194c3248163118e02b41da86d508160c340ff8bab243e3db2001ccd11bc60f7446f8509005e0aa4015812313ae0c4c498894f12a625f44cc89b70152009411d81f11422000c1218005001207241d983b9081e050a002c02f19a2378c15483dd11be1424091802b12a626dc4a78999126225f44eb831303f237bc4ac80b3028601ec0c686708007000c03c800515ee07e46438def254902a6017802b19a2378c1ee88df0a120aa4091893112fa252c053805f13ae0c4c19786a5123a070405681f101aa284436a8cf30816482466481c90166182c32c814300f240da053c05f03962c1c05782431766029c0348bbe814f072c0578b0704862ecc46c8015074a0cbc9918cd11bc60f7446f8639005e1f5402f86a5265615dc053870924da234453980e1020214ea053cbb30faa07a45e491db2209017e017802b0396005409189d7138633441ee831300be2f745838b59015e378c46f824306ee28ac7988a9f05521424498894f0152196202fccd107ba017c0538025047604ec0c38c8715ee090a0c3ccd107ba236446f8c6b0b0e009411d8de30a1200bc154802b0246275c4e18313169e2eac1bb8f31153e24c44a780a9815225f44cc8def054504ee02f80a7004a33441ee88df1bc61f5401781e90c0a04ec384824108ba009411d8cd11bc60f7446f8509005e0aa4015812313ae270c1898b9d169a061c79c8377153e4a3c498899912fa0a8e0fc8f33246504ee30280a719a20f7402f88df1bc603343d3813b030e09063268a2b16a1061e4e183dd169a0ddc54f80a8827715dc668801500be378c3ea83dd11be18e40668a7311a2009490f830d005e07a41c280e104ca089c083853a815333446f183dd11be142401782a90056072c09189d713860c4c1bb8f311262254c32c901112fa26dc0f789591e66050a053ccd1002a) (ReplayFast.packedGroup 6 0x1da4597820b1a7e492210bc84917f9084e3ca8d3e830f005453d8b16810b008c04281639676048e05288b0815314ac07040a5802a2c5c3b9876d165e2ccc04ec1591b1502161b88023002a2c5c186891d236a4b04705808481371e6c99a4023802a2c5c011809b232e2c4a04dc5cf002a2c5c1bb85d516362c8c05480998aea341a011c5cf115a005458b857f092625245fb85c516261a6c1bb80a5258246ec58d401981c211e44ee401580322cfc039807500a601dc0288055002a347c3b888b100322cfc011837916260dd40348b1a812f0c948b34041863a0ffc923402380322cfc039807500a601dc0288055002a343c68f4019813201cc03a805300ee014402a80151a3e00645a18e5b167620ac3b78b0d14de3914522823b1a6208642e98b1b020638c458f87d51ecd006600c88c3167601cc03a805300ee014402a80151a3e24d47b48b2e803300641c18b1a803317ac4618b3b0032353c597401980e601d4029807700a2015400a8d1f0ede026c04e81f50fd233ec6038870802b025c58d802300a601dc02a807500a201cc00a8ac10476048c59f80411676061c47880191686058c0ec8212830f010459d809702462cfc01188a704761df40c381d903ff40fc0f8c47b01c1061e04b8b1b030e36745a18487049a2c8a020c123167e010473c4123812e2c6c02080231152229c029807700aa01d40288073002a2b040f888c31676048c3bf894683e3230c59d87750131025e18e80228083008c0208023012e07fc59f409786ea010618e8b1a8047014c02a807300ea01dc028804111e2008c59f877703e201040118b3f00a60154039807500ee0144478877711660de458980691161008e00a805300aa01cc03a807700a20104478802303d2025c10b877511862cea10bc05300ee015403a805100e62b0404d809d053a26944d38a4314de3ed45a18e5b167610543eb886a812f014c03b805500ea014403980151582010447886e3004607a404d809d012e1d943c28b3b082a1f5c54e886a812f0dc4029805500e601d403b8051008223c401181e9002a2b0446088c51236173c5958097134a26ac5218a3725ee085c7da8b430f7e1a24593421786e2085a04bc37100a60154039807500ee014402088f1012e085e3ba877b1675025e1b88041004607a411d809b012e094410c82170e021bfc10989ad18b1085e1b8804104763b5c57689db16260dcc7d68b1a8083126c01180410dea1e043af8f9f104a4d140ea82168483397c10742178212160466a9082808307a41208b3b0f021bd43bc809b012e1d7c3ad8219104a094453a8b0c8047014c03b805500ea014403980151582008c58d8041167e085c5a1801905222cba126c05300ee015403a805100e600545608019165e0dd473c824d167500661ba81f50eee0064696829c8523010459f802316360dd473c8b3b0efa36742438b23049b41d45958a2b16263b2c121d3451d91085e0118b1b00822cfc0c3cd8f1676058e1ba805300ee015403a805100e632140b1412380ee01d4039805500a2014c4788abb1a5a3042020c0411686396c59d801500462c6c029807700aa01d402880731582061c5378a451822026687b8b2e808300540118b1b00a601dc02a807500a201cc5608099042e2cac30d801500a601dc02a807500a201cc560809b013a2cec20a886d14de29b45228cd1024630446288b1f165e2c9c37a8040842f014c03b805500ea014403980151582026404d809d0b762cec20a886d14de29146088937165d07fe1b989a2813301dc03a807300aa01443ea8fbd0dea149a011c023167e37b40118b3f0132173c785409980462cfc00a8099030e31a459d418780a601dc02a807500a201cc560885b082a07fa04cc187162602fc0118b3f00a601dc02a807500a201cc00a8ac1012e02645378a6d12e6334408f811706e203d41a88cb707ae0ffc2138b431c5237bc47841ff813602744368b0d0faa1f5c3b290ed165d061e0118e4f167d008e029805500e601d403b8051030e23c40118e04830f008c7058e07215505d63c087348047008c1bc8b1300d3038c8cc8b2a804722b445987650eee2cbc2a483812155005603480150046447459f81751162173c0c386fd0e4e126c2ba8ea5184a4b2c8a941878b9e1bf4245849b1a523b2c8a991cd0b9505d659588b101c717442eb8b23235a2c4a011c01500d2038c59f85fd0045038e03480150dfa1de43bb8b3b165e1fe418e92931d1a4254057919300e211ec10280dd220d008e00a8c69167608ec3ba8b2f1c9e21e200ac0e31686026c03b807500e60154028809d00a605d459d801511e21fa43ba887101c62d0c58d81751676014c02a807300ea01dc028801511e207d43ba80690dfa026c04b8a6f14da269c0918abb04a22c7c1b882191dae4b049464015802a01a437e818703fe2cfc0118735042e0acc7d4875d07da2b820ffc1751676363c58d418782ea2cec58d81870046363c59f402382ea2cec00a80e3168601a437e809b013a07fc39a88250faa008c593886d14da334488b8f191646333459541ff82ea005458d80690dfa08ec39a80230f7607fc3e9418780d21bf410b81870eb9085e00a80690dfa3d320c3c6fd00d21e7c00a81dd030e234c1438eb7042e21343de8f570e76053c0a28f98842f1bf43ad82171f5205240a2849f002d)))) (q (q (ReplayFast.packedGroup 6 0x2bdc2e88aef0aea415c73184870d0e124c9008c6315ce1bec72390c7004a2bac4698f0516050bfe01f85cf020202d417f8017129222a476642ff807e173c17f88b30eca1db43b88b0722b22b8a1d9cafb0ed2173c01f8ed106e20bfc57b8e6515de398c249849701c23b6a17fc371020200ec05a82ff03721a7409886db0962172a17fc03b002e4b048fc82dd1f4500fe56f803f15c601de1bc8d0e807f2b7c03b8ae706ee3b445518afb0b9e175c2ea8af715de1e6c2ba812318f244fc4a485ad0df600fa03bc07705fe2fac7068b0707b22bea17fc5d70baa2bdc5778c7923a101de1bf831d06d246ec67b8109002e1604083849d00ee0dfc4588e0d0eca2bec37c933480ef173c2eb85c50d362bda01dc3b5161600ec57382ff00ee0fc457d882b07720dc445889031202173c205868707662b8c105831d0af632dc8dd8cf70212498471543b386f20eca1f8c07700762b9c1da8b0b1c1a115c57b8e350bae0fc222bc077122a24d4587407785fe00ec57383b516162c1c48e8af700ee2bec7328e3d07e32bbc8d68ade80ef0ed45858b07123a0bfc01d8ae708ae01dc106845907e211ec2428487064601c488483c7153237ea1f8c03b15ce01dc102820d07b2247457b82ff076a0fc4585445980762b9c03b8205041a0f6448e8af705fe0ed45859193090a0fc680c8e6515dd01de01d8ae700ee0fc222bc793160d0fc601d8ae707e2121492443f18e6e1cec45386fb0df2206c06e835687b30e4403983c18f2a082c03b42ff80762b9c1da8b0b0eca1db43b88769160e2b8c57d820b072201cc03bd193101a3d1a01ec6f91d4100ee1da8b0b007600f403b837106ee0dd456f8ae30c56245c575858107822c3c0018a4f1a122c0c17f8b07123a2bdc1ec876526a90f661da8b0b007600f473288b11a662bbc2e78afb0f362c4217fc03b007a0bfa1e0c3b5161624544898af7160e38d457780b99cc602e424980e085ff1db487e407787722c1c48e8af7076a2c2c7688afb1e0222d4459907515be173c3b2877115de2b8c2ba913f090e0bfc03b43b9876a2fd458543b5876a246458343b5876a2bec49a890f161d0ed639e891912362c1c57b882b12021a24579839f23f50ece2bd8ade871b44141048ed486831e745838afb0eca2b8c01b8e3106e61fa456f8ff1161d0ca645286fb0df2318a17bc5cf05e31e0437a849b1a521d7c2608d9d03aa14e42c08c1685af173c65a42b3863a08bc8e2837f23823dbc6b0835281ab0a3c143814f028a138c038405b8ff6232c72d891303f22e1447a8ca112261fec72d855f01aa2f2c02d8b710f42419206ac8cb0dee450202dc1f501aa396c4898ff3174e216c54182b30ad20fbc5cb8313132a2704650855f1cb60fbc5cb831307ae244c7f98ba70ff6016c1a28b5b017e17b49398d5885731e8488140d59226396c37086e317a62f643c380d485672ecc72d8bb485532b6c1ee8a91138a386a013c6551fb1008e00a802707b2012a00ac2a9002a2c5c0118cbd167d0aa600a8b1700460e3459f429d87de284a148c58109363e0a002c1bf0009048e2ef8487237e3dc2076c55b1eba1b4a071c66d1b05029661185b5091212040088f7680ef1bec6314075a37e2f9a039c79b04160d444538d79064501a66dc8eed1022328202acdeb11e9014e0a4807080a307041c285ff0f364d2c0268f4f24ce03f4667807102fe060497e80170aae3f04076402380a22cac07180231169014601188b500e601d4029807700a201540528015162e0e148058d1f052201a40914291814a005458b840b2582322c59d8c0f0f2a0c3448e8f5b0ff22cda0d1c80b1b710296011807700ea01cc02a805100a623c40528069116e005458b876902b22cca034c0e1115201a42e7901d0b9e2c4c2ea8b2308f247c2091c015162e456c1b4836719ee2c4c084822b192e17548d38b22814b014c02a807300ea01dc02888f1004602947688d1e814b01a40118015162e048c59d80a51165048e1c29016817304048ad8c5f20ae02162a092c080d3005458b80d9002a2c5c01180b9165601a4597818720ea2c8a034c069004601dc03a807300aa0144029829100d2005458b822f238a47040d1808522c2379459d40b9863a005458b837f00ee01d4039805500a2014c09180b911e2179414e8109010a1a6c151c4971c5617140fe85808173048c18e8015162e0dfc1058723017238ac94a822b192e345214ec069002a2c5c011807700ea01cc02a805100a64704148d18d1a3d061e1bf879b2081048e2ee8575129231e4042c015010a2c5a034c015162e173c0348b130bae17545958b230aea252463c8085802e4b048dd4023810a2cec011812282c7082c020402380462cac071c015162e173c2eb85d116262c8c2ba804d1c76040482a8bf7036e2c942a08016810b021458d83771626005458b87a1002a4d5458b4085802a2c5c0428b33013f08bc8b08bfc810b005458b837100460214589809f16860c7459580e3115a01dc03a807300aa014402981630c7e19345938b23243e410471e88f082c7008c5958371002a2c5c6fc8a3319a2383446f8b2f07ae32c204fc30d22760ffc4898d7b0892106c8ea4085802a027a011c023010a2c4c1bb8b1b030e058a126c8152635061e00a8b1700ee01d4039805500a2014c186891d030e22c43b282171a3e) (q (ReplayFast.packedGroup 6 0x132a490c38b1e9d06e608085ff0f423d548ac8d670372246e24b801680c332fc03043a18c66156c2b083a1002d2466417858e918b24641c488c3176e43dc5d68bb30bd624d4462878b175d24662f58b20921f24d45d648f1891a3bf23efc6fb0dea1f7a463caa5204523062ba8c828f9f4b5c7b3851f08261f3a456c31f210d101e0c0840706a521e62bf899f044121c6650805683971df40e5486d95fa1224565486b95c21f343a990ae90d3376c2da48678f2226d48a8486599424c1a42fcca1246120ee8738ea518e21e1c424911890734cdc70047fb84ee09d43bd47f193ea15fa3f7c0e1020e432a3f5c687230d1f9682586a2871b1e6c0918abd07191f7e37c8bed26f11efe0fe92c28f7b021c2d847ab8dfa1eaa3ddc0e71fa2438c07847ab909a1f4a3c6c8ed159e3032356c3ff20d5190669e88fd1daa0c2c9b946078f2a0dfc8204525a62e492227dd09b0b69135e452917701e10a863c99104847f1c143e842158bba2f0a000c76d000205b64158525120100063b6882b0f1a385c0008a5f14b62a4c53688b111b6219c356821480031db43208c8b032215fc4cf853b1406163c4158af5218200045488a931c8a29c46ec88b310d2073411f82208003237446d816d054213ec30385270002135a3c6c76d0c8220ac50389010a7a064460746418dd220ac7b08ced05a219049924415882a1e323cec6f90df6010a3cbc825229a4b8a3a7c091070a4b046aa43c5864a0f1400b44f183fa017a171c31f08260fa41be90d714a20d9c1718f64895f43ec45841478aee4c0c8349186807312bc0a3857711aa1d3c276870300724574143923b0582412a257c1470042054c04688d5064a0f1620f88be8697033446d414782a6051c46a83c502ae107c79f41478696055c2bb88d5034e0694257814700710d2e2bb88d502ae023c66f81a7095e00e4278806d02a6418c43281dd242e3d140d285b50b5e1e5c1a5836c8f2f17e46ed478da5522f620a3c8d502a60f3c79f84e510ae051c03847858fce1f94290477f8d4a364c4804641a56229b230bc6170c261954320852e8b6f3c8c5d040158b761482005c0150b6d0026004801500151dee00a800922d11dd600a80091af91d8e0048015142d1d6e004801514011d4600a87ea8e8f002400a8c148e8300540048e668e2300247f546f380124442378c015001227b2092c01500120492296c015001214b21f3c01507cd1a4e00a80090d251bae00a800914751b9600480151ffd1abe00480151071031e00a8009018d19c600a91628cb3002400a8fe48cab0024800462b801200545694627801243a230fc009206d186e00a907a85e7002417941d3801200540e9460b802a002480446098012377a1d4c0090751003e004800e8c03002449245fd8012005481545d3801224a22ddc0091241163e0048015180515fe004801512b514f600a800912ad14ee0048015126514e6004801512a101fe004801500fd14d600a893080bb005402e452f802a253a293c015124d148600a894a8a1300547214501802a002441d44bf801200546e144b196d62da449a8b6e87e3451c2f8924a876b1e8426043558dfe1c040824037838217b401b905285ef0c8c17b419d9c2608420a1c19d0b91006e1ff8355061e050c451801a85ef010c1a942db85b64c0210ac5010aa100fe01f923e83ff005400486430ad21fa44c088db151627a470b8a848287112415d830e807f0c8c45480e7028500de2b18c2d24864b6a004c1ff042a0bdc0048371007e2c2c01b8aff0a122b7c1bc8ae3011202747708afb1bca2c1a10ac00906e200fc585803715fe2b9c1ba837715c62b7c3c7804d02b202741178df1097e085217bc00903fe00fc58582f715ee149c57391ad15be0de425842f783fe15d401f8b0b006e2bfc2eb90d515bd002601f8b0b03fe00dc57f83b50a422b8c1f88af700122c1c3b982f7116900260ff85f1006e2bfc186891d0ac629ec9a281bb001214ae85286da87e31484571803f161622d42eb83f115bd14861da803f16161ddc2908afa8a4f00fc585837515c607fc2ee8575007e2c2c1bb879715bd0f1e19183c68a4307fc2ba803715fe1bd43c08c8285ef2bec24382f68a1307fc2ba803721aa2bfa274cca906c912fe3808f6e83ff07fc258cae3006e2bfc22cc49b0f1e0e149858c091c3a357a1f8c03705fe2bfa0ffc3f10eca00fc585877715f61de4583845915de07fc71f8ade89530c2c76941ff806e2bfc11d83f10eca00fc585877715f61de458384570dea125419381fe894f3c443af44959d9a11769a291b288af1bd422b4459806e2bfc37a803f16160de41ba8adf15ce115e18e9293254644221f8c03f161600dc57f83b506f20dd456f92df15cd0ed601f88b316150ece86281068683126c3c78bf90f5d0bfe3c78ff4807f17ac01b8d4b15fd00ee4128ec8806f00fc01d803705fe2bec3b5903115c500de01f803b006e1b8480d8afa806f00fc01d8747149e2954521893d05fe0ecc1da8ae3068200dc1b98fe315bd0ed665f803e876700fc573803b18010bfe01f803b203500fe58582ff007e04041da88a90b020ee4571835907660dc41b585850b021a1c782853d0a8a2c0c624918a87730e2c48b43b5807e17b45fb8493092e03841d98ae32582456a1d9c2ff007e0d641b88eda85ff00fc2e783b305fe) (ReplayFast.packedGroup 6 0x2261f9809f175a02245cd820b163a0c744628bab176a362c1e08baf09f738d45d9409f87e623145da870909f61da459c809f175d13ee5d588c501122e6c7328bb481130fcc4628bab06e22ed406c8b4f0bae061c5d684fb176602242aace0d175d154e77c8628811302247704533918a22c45da44fb918a2ed41f980d9169e061c5d585d71bca2eb21f9c8c5176a2de41ba837716ca2d3c1f985f9110e115c27d8bb304d21e3c3cd890f175d09a62fc888708ae15d413444fb8bf21e842a94457836e15521f9c8c5176a0ddc5a7837516ca2e6c1dc81010b022c941f992db15ad0fce4628bb51756174473287651fea2ebc5f5935517650f9e04e8bae86c31d943bc87711766115c5d7416982d20f9a01fc8c5176a173c2e885d7173600fc5a742e18f361bdc8ab41b5933a2d3a094c39d01ae04a20bcc5810b9903a63c086f5118102f637a80bd0aea056445540dfa68a45ba05ec7810dea121c05e831d064e40fa05ec7810dea350c05e87f91036202c2ba8487210a254c45580df207e03a41b085b511ae05dc0bc83f306ba107c9a2913682f31e7c14940df8f021bd46a180bd103615d424382351b6644dc8b08017258206d4439887718f613ec22240bd8f021bd42ba913f0bf2013c24390851b3a350c29980bd102a200455e8ed50b6a037c60e81791c8e215447182e10832111205ec7810dea15d489f85f9009e14cc2438d9d1a8621a418e8205103e28b43dc80e90b6a426c0bb8353017a0d7c3ae45338aea483424387810dea350c3d190250a6649e240fc781090e36741028575210a1bd46a19155103e16d47369025010d21a63c086f50aea44fc2fc8487210a36746a190a1207e07644ab9155103e21a24abc7810dea15d46a1875d0f731ee445549538f021bd48f68487210a1e046ce86f51a8608bc11a90a101e23aac89f85f9009e254c0748087242201c24a9c4fb19e10a263c086f509361604084810708f60a2423249518df646e22d8c0f10b5e16c424180df00e11ef607887bc8ce30c342208cab220606649a245038dc234cc78188788447088c0af43a9903624ca0b3ca351522059c35888db11be0ea42818670929f0c7461349338bf224ca26dc49d09b5252e62e86549263179424d87871c3a1c9c2c0912c925317e43dd48b980fe26fa441c793090e17c42b180750996082402740758f26121c2f88563228e01d453145538aa6456400b4853877216023f2c37d0ac2156c96092748f8f17547dd4799a43a3b4a396c1c10cde17d40718f9b232224c2387c43f1106110a377ca29141e286451986ee8d8724743ca830d1f9a440a323c2092209188616c87628c3b234c77b45fb8e021bfc0219226803f007c5f64257868627044e4899512761c3c2cf406184ae01822f0c9e90c8d0186461806089a71a244f4890505b23364308818d0ec501862c38061233617845488a19197e134c2c391fb118a3d042b486890bf634947b945e1997e466c2f085fb933a48da2f0c4d30c9a23642c388df07ae47ec46285690d1243dc1639149069649447ba88d3142a3adc4f48e6a8013033c004407380e63a1c242919289a743dc46188d9233632ca1d1c7b30f6a134c26a84d104ee09e413a84b5132a28541d185270c8a41621d1c1d3074512d618d83ad0c020e8e48486910b1d0e3e67e80eb918603ac2f582571786352c8fd83a2829f053c1e74383a18a3842075c5e118ea03aa171cd1b0a7a4d02075c0eb0bc24334075838f009e34047528e490f161b0a112c41906ca4b044268c3683b73e2c04340eb802612d42fb8d490bee15dc075929711aa0c940ed8e8b10a20e240f0c09708260fac0f082250471051e0aa862119ca005a075c25f0bf643dc5ea838f17b620642fb8577070632bc39680eb1a6e0b8c2d7823120ba4574331861d1f660fec9248147056e106421f45fba1ee1e642fd881901d633322fdd1850f3211e432d8ce10aee234485f87c7252d0e3e77d838e873740cc040c54106d6069c040438f91721e2c0098bc30bf631d47fd838f21ee37544ce925107360c740738fa126622bc421b8dbd25151e3660d90ca8b53075411c443180e2464c0c08cf0885726c42c742858fb229745488bfa85030324068801484bf47ec2bb88d11c5904be310801682434184090909e825b122490a41219056097a06dcff30aea178c3c69263119604bc5f983ef1daa19dc3328285050e04840ab80db17da0f34218842b025904862f1857508f2124c381826b1a460a043f28121098504be2f1812f0aea2e5480e8ff30aea178c3c6885301ca036c14285a890a7178c4298b8b24c62e343448ff30aea1e342d8828517da31c46928b9084d71274779412f874a214c9318929073a01344438c0d0b520a14097870304d516a61cb8469194104be4658677050a0a042d48d23025e11e45f645a981b6124c2d44929a4c6001a443c0e51251214e465866510a6221c1cb84e51941251e752849b0d42454a49bc15925e524ce24383291d1d0a1633b8ed50cca232c1428c309263261c669492f914a16c2495c7a10abe132a494c39d2621249e4128d34924b0e2c5f6836a893312642ac84c88fe31fc42474269809a0e2c2a98017045609a403884830996145c2d7455581fa359a2a9c04d0716155403880a308f209a4113826b97da154a134c269056e09aa2aac4830aaa))) (q (q (ReplayFast.packedGroup 6 0xa563cd8646825b23145da87770ed22d948948bae80ef0b7c6bf807681ab0e1c1928cc280ef01dc16b8bb680ef0d6c14a8bb3118a2ed403b8b79122a0cb40e08b4f06ee0d844328a2b173623cc06a88a102590d864628bb500ee2de419681c1169e19bc5158b9a865b24541ad829500ee0d843fb832c86c3245416f882506c23b4c20083071d790d8648a835b10ca157436c435b918a2ed403b8b7905ae2edc48a83e706ea0ddc5b28b4f03820d841ad43e785ae2edc14a88c5176a22cc45a8b390b9e36b455e42d7852a2ecc4628bb5085a1de43b68b3907ce2d9214ac2df05ae0f0414a8bb6878321d443b891d102234f46508675037e111436c82ed034e151400b429581120b7c16b887510ee24744628bb5116622d42e782950dba4ba436d909b214a4dbc222429585ae0b7c4628bb5037e06ec40d934505290b5e48e82df00ee2de44628bb51b722d941ba83c10ee22ebc9a281bb07f60b5c45a43fb9afe0b7a1e0c8c5176a01dc5bc8db920762d92109c30d04250efe2b1879311150b7e16f83c117660fec21786c316ca23145da83bf0ee2404a1dfc8c5176a0efc21dcbb7086f0224459442f975a0f045d98a7b16ca01dc5bc88c51caa2ed2216c089118a22cc5da43fb87822ecc2b183d7077e2edc04483c1176624744628bb507f61f5484d842d175a206c0df8d990db910b61e08bb3085a29ec5b2442d877e2edc04488c5176a01dc5bc87770d550fee1e08bb3077e2edc044891d118a2ed4555888a877f0f045d983bf175a202c3c9895c877f0b7c1e08bb307f62474216842f077e1b244428444885f10b41e08bb3123a0b7c4628bb50f3223f469e81bf0886111436e8371061a173c1a78b64885b0f045d9891d118a2ed403b8b79194219cc2b08811087622443b2830d08722d9436e83750b9e22da1fdc91d07f63284339856110221b6421c889087f724741f983bf1a7a221479243bf8ac224744ae886511120efa1f9c91d0f3223f41e48d3c878323145da83c1176e0fec4678a67175a0fcc5f743fb87f60fce1e08bb7122a0fcc03b8b79118a2ed41ba837716ca2d3c1b0935a87f72e2c42d807716f2040c06a88c5176a45345fa8bae81ab23141fd8bb480a70a3414380d5002e137c75f805287e70fcc5db83c1918a2ed4044885b17ea0f021f9c8c5176a01dc5bc83f3169e0ddc2168e7916c910b616f83850aba00be48a8ca1267611040df802e87e70b7c1c381c10aba4cea16fc8c5176a01dc5bc82df07e60dd41bb8bb716ca2d3c48a92c106c2155c9ad4361922a19bc33a8ed30ce6100427e42df85be0d84205885b08590b7e21b840b05be10ba21bc40b123a10be5d9842d99160f065d788c5176a22cc7648b3885bf23145da82df1556224a1b0c56317650b7e1b0856317660b7c1b08563118a2ed459c88b286c323145da836117660f041fdcbef17590f061b08bb305bf0b7c205807719162ebc37a83c1191645345d743c1865a240c30188d31d590d86133830d16ca10b421788c5176a01dc5bc8dab0db50c069499192852b2eb43b48bae82370c341c8844081cf1fcc293407780ee039a039c85b118a2ed459c88c5176a1de45b2839100e5039e5db8041176e09345d6891507fe23145da829511460c0447e811b1da62e6c15b82070402039c6f28bb307260df43f28233243a22541b5875321950c06126829511422eb455488c5176a239c15f8301176620746f2851d0b9e0d842d78b9a8603093414a88e7122a34f40df837d0fca486c15ed2db07910a5648a8aa903f21ab415f8da6849b24541ff8041041a082c7698217263606fc405837d01f5085e0388ed3049901de04488c5176a085c5d7807717ea2eca03bc217175e23145da9199169e02247688bad00ee08961ec8b64842f0df418e91990bca1164498849b16ca02640f387af0b924b6c112933283cf16045cd80e7118a2ed41be87231c0a2eb2073c8c5176a17441b08baa81330df404c8b4f12520f0204cc8c5176a022404c8f911755038e1be831d258210fc6538197257902661be831d1f6e02244628bb501c63e840568351009e026492a852500e2021c8f08bad056e17c423c8bef17661f943198f5f1ad649d204cc5f10131038e1fd9193228e17c42ba8d04811323145da837107e6022410b8b9b01c62d941bc8b4f01ce17d43dd8fe7063a02b415e8e372326451c21b855d26b5038e3d183f30112085c5cd8371063a2b2c336853309e21efc0fe822706a2038c4368c9f0b06079c180829481c70fcc04482171736038c5d98bad126a2ebc63c8bfc8f47022410b85f11735038e1f98089042e2e6c1b888c5176a038c5a7837916ca17c417ec31d159619b43f2891d1b061b4c17e842519ee14ce0788ce30f790bf618e8acb061a11041a892c103fa0bf40788da081c707042fa80e323262d1210bc08907e623145da831d06c2085c5d687a306f22d946c58baf07b22fac5d94361918a2ed42ea8360842f02241f988c5176a1e8c1bc8b650f722ecc48e830d0fca14cc3b287691126085c5d747b9918a37945da47a381120fcc1b0d199169d02261b08bad07e602244628bb516ca0de41e08b9b203e2eaa1e0cb4f01ce3f9c95d81d520fd0d864628bb501122d941bc8b4f17560fcc1b883611cca24a45cd436196ca23141b08bb4813f2cf408092990af6473c2c08f9d0b99) (ReplayFast.packedGroup 6 0x317c7c38f8525d900e641589a902124cbc66a918680270e3c18e9185235a013c2fb8dbf147e17cc1cf919b19662b145e88bc516d600e4205910f13520424997918700261b7c7578d51008b1a8c04885370b523e1c924401380262e6420785f71b7e03ac3f4839519961d94689843714da30ac54987570e161eb4378882f05e500e651f919b17a217dc1c78dbf01d617cc1cf8bc50fd20c741ca8ccb196646140098039086e30ac5498045007e08c412f8687120d10de1ca8ccb0eca46148d6804f0bee345c38d871903d2119c9248df7048a145c21384c3215226a201cc6df1d5e354401c438fa30a28fc8cd85f7071e43dc163843700263bd45cc438f80262e6446c9185071e001a21bc0131bfe2e62216c65914810d261a485a68857185c31e861287331ed43fd87b286c3229c2fd41d783ae482a12ec25d01f509ee215827a86af2e745648e9282870a1c46983cd0796229c0ab923b1832117c0a141e18a3e3682044c8d30111051e28f85110f9900e61cc890480270c941ab801311aa15dc01c81e11f123cbc0a341e187120d84009832511aa0d5c2bb88ab0bee2bb40f088508027004c3e780ea80270d5c1c48ae506ae28fc1c48cef085a004c46c8357073248ac2ba832511a63e2472b8106885f334478c442d9ff20d5a1f3c3251ce9004e0098356871b0c944698575184d0d868c283578f9e0e240758061024e3da44618fc6824f1e2c65f8126844b2e645cb401589aa134400a42219daa0b5a0f3c31d06d6389486540a58b6a02942448731264d0736293911a836b1c1472c41a1844207340068de080230e0418e8011104e30e20cfc5df1fad05f637d86f50f3a2fb41c0878c825b003c4c240998df2423a044c8fb198a0a1c76a4077862e174a01fc03f176e23145da808901322ebc03b817d116901de03b8687013240e45d74077807e2edc2168bad00ee06940d388c501322ebc5da87771efe2d9203bc8c500ee02645d78bb50d46128c2a281a1175a067c0968b38834301dc351854501322ebc048916e807f02645d781e7036a08940d3875503ce06d411281a1007e01dc0038a7f1715089604c8baf03ce01dc35184a323d506d604c8baf03ce23145da803f16f201dc5d681b51766244c1ab86a3044a0c343c48f5c86af244c0f381a703360d5c1868385088d0d5e4628bb5007e2de4112ce5516c906d64628bb5007e2de40da8d8f16c906d642d8099175e06d40188602836b06d448041e7918a2ed404c8baf02fa079c45a4223888610fc48982da836b1a1c0da81e781322ebc01f8b79118a2ed41b8837506ee2d945a7822f0202245c8fc8581239e17320dac099175e1a1c0be88c5116a2ed20bec077175623145da85d11d4a2e6a018c6fd045e1b449608df10062038408491cd23c502660be8413118a2ed403b8bab036a2e6c27d8099176e06d40be807726ca244c1f788cf1012018c5098d111826078a0dac099176e05f44678cd3176623145da876d033f00fc21b417d833e23145da817d175a1da44628bb5007e2de403b8bab1e0222cc5a78375085d067e4628bb500ee2eac5cd817d1c322eb20bec19f173602645db803f17161cf44628bb500ee2eac003879b08b639943b68bb31226202c186936505724bbc6a082ed194201c40be88fc833f2e2c04c8bb7007e01dc06f824a8243334c44f928681bf0e340034099807e2de403b8bab118a2ed4044809917160c4c1ee907517360f9c21680df0b9e1da431c857504462eb2086c2d50ec5037e4628bb5085a1da41258bac81330f9c03b8bab118a2ed42eb81b480e70fa418f835706a60e44108403f807e037c04c8bb3118a2ed45db808900e622ca04cc0df013200d45d840df807e2edc06f842c807f02645d88077175623145da83ff119617d401f8bb3063a010409081d50b0204344a78555175904ee102907c81bf2ebc462819f1769026604c80df03ce0d8409d822486c30df425184a1046a08dc8e181052579089603b8bab118a2ed473285b117362d3c82b85412531079e04c831d00ee2eac4628bb51766079c1178baf0eda39942d88b9b169e481c900851b1595079e4628bb51766037c04c8b650ef210ec03b8bab118a2ed402083ff03aa00fc922820d23520d948e78ec481bf026403b8bab118a2ed406f81e7046a08bc11b858106c201041ff8225236200fc92286f506ca191e3c08e5c86cb0c741be857b196e4d7c21f4361918a10ec5da422580ee0264117823501be01042d88b4f2532398c424936524fa08420f3cbaf01be079c2d88b4e83cf2ab42bd40df918a2ed406f8baf033f04ec3b68bb281bf1d9404c88c5176a38741178073046e16045b28bb30eee2eb406f8289033e32da09dc8c5176a2ebc3b48771044a2eb204cc37d09fa4b04205831d06d6240c41280991762303c5d784a306c9026627e837d20fe04845d992c1063a47941b5813b175e17d45db8361175a089437b837d047602640f38723020e11ec13545f587fe0b22090c37d00ee13f4960840b063a479442d8f61120624145d881210277128c09d45b180ee2eac4628e97176910de21b8b7889fb0df418e8366886f23145da8077175622cc7328f0106ea2e6c5a7842f81722d921fdc581051e4d421f3c8c5176a022445a4361918a2ed43b4843686b7214c56b432d8212173216fc5dd16810b5e0788d730b61)) (q (ReplayFast.packedGroup 6 0x233c1f7841314fe23ec47a83cd02ee3be448984151d26241c33493050445241e46783ef11f629fc0bb81350622104c1e6837d070a0e7c55289070506055437c8fca921f055431186f91155241e31c889b1daa01c421b86691ba21a242f0c5e114290a663ea870925121f5c14c8225119e244c79048e78cd201c246cc5cf20a9235e4ce839491ab3c1c2aa4791918a1b0a357c6af12051696489919485331c243eb92890faa0a642aa868911a90a6627b870925121f5c14c878b0b4a0e7c2c3879112091f8e350869f002d1e4618e840b238a15ec1be8cb71dce13f22d2c9050fc6155427d87d5081a103c46a85690c7623141ca85a51eea1dec7e745a58c7615a42d28a290f21235648988cc91a30dc41b990330729233643688f511e619a465048c58f0e0ea22d2c0d1143227142cf8717131912e61b9839483f3244c0fc418192260ffc056804103f223f42d2886d030219f40378e37042241fc77442998e121f5c94484b9053112f61d38908897310dc669889f107610da14cc70925121f5c21b87d5053219dc65042998026334c46788a112261c2447e86791daa0c2c462808f011a4d8c6c692ef13b212e43d084bd0b66078c4088ddb0531231648988fd1daa0c2c33c8cd30bd623140e190d3088923161c390d30881230e607838e83b7178c2e689610942076a45ec62d25f600fa2fcc3950bf23412443cf05071d220e7498554901f1dec3db47d9818600b21c1c37f063a23ec58e8353080e07f410385811daa0e0a3ebc4f709aa1f5c1c443618e021bfc18e838117da46741b044b389ee1f6426a43a98936387491e421f891e27cc4fb8601043e14ea03ac07509660ea203ac88300ea203c150487d865e0ddc3a6800316b9020645188a102022fdc040905490ef22842e78bf70b8a1a6c3614817862644821b0c6f506c119c6380823523d90d6e11691008547179496d82a3002d0ba683f82e90af50bee96d835a816702cc17d409f8042027a006c76b001902c644d80b08b4b1e2433840f9882603e20c1c06b030501160da8044814b169405240018fb20002388c8a70e2105f637c817c8d03233c40b461d80d61872302c6050d011ade30288d68d47181435146838c0a1a0a33ec6050cf919ee30286b681df181407746358c0a19ea279c60509e513be30284ee82b718140ad403f8c6a00fa316c62d007d18c6318803e82ab055401f414b829600fa273c4e7007d198e331803e8ccf199c01f466b8cd600fa312c625007d05360a6803e82a7054c01f46238c4600fa332c665007d1386270803e8cd319a401f46a18d4200fa34cc699007d1a5e34b803e8d2b1a5401f46618cc200fa32fc65f007d197632e803e8cb7196c01f44eb89d600fa34fc69f007d137626e803e89db13b401f44e589ca00fa43aceb3007d15f62be803e8aef15dc01f486d919a00fa434c8d5007d049e468803e814f1944093409f8702027a006c00d014d217e43e8f7c8ce30e44338485d8a163dea3bad02d0ee903e61c380f88de31d5c37842fd87220bf22d6c947208d0aa618982a8892b1e1c24a45798af216b20f1c38726d5060e0c181e290ab39bc21d404591a60112015c5f10055214e3ca8c4a814b308c052428180de217a014c029050121460708924905f0e0459e481f8f424d520efc1df071d1d1e48a8c4e805b00b43a347118dea489a2d1c02d0e210c9e934843a828310640a0418f864e063a0bec32302f9035696080d484d71c0c13544998f0e126204dc37f013502ae2d180aa853b234c14e48158bbe3222408c37d2579202684d937a89ff179427f4069922a01a2403c84926311fee1bf93348fef1e6c93347eb8722480a3e9c6fb218d1f3e37e88bc82a3234c0a847bfa49e10ea0dac8d30369067e2ba819e80a70a3c02946778cee11a2057c805015d08a638082288f7b2fc426a47bba3d215523dcd1f304491d363a682248f4b201c1cf47a39e3e0e223cecbe9073d1b5636a85a68c6f4d143ce462f8c5e00fa1c5c637007d0b9608083b90b022b5c2f492db045647bc1c582e505da229c45180e108be1f4a3cec789045e47fc697878d914e405a1c5c10107160daa3c5c38f1e0a13da3bfc6f90df6041a355c4d5071e169c3b786aa8ef322cc45a876903be201a3a9c36706fa0e14003401380263472385c0131f011b46009877e8017004c00543b180260ec2364c0131959022e009808a8917004c245454980261522361c01315311aae00989828c7b004c96e4617802649ba30ac01310b9180e009926a8bf7004c93f45f780264b3a2f9c01324b5046600981188bd7004c6c945b1802640122d3c01316e115560098bc089f7004c56844f780262f6226ac01317b9116e009891e8877004c5f0443780262e9a1cfc01317090e560098b5a871f004c5e9438980262f2a179c0130f49097e0098be484632c9420c8c5a831f04246b240b18c1e18540c780b0829f2e1c31f8b7a824f1fcc21791fd146613dc35840e58bc603946c240eb80262f845ec8bcb16e22f045c28c5117fe4b52041c317002901860ab814e808b1f2c02987c880734dcc47e4013a1ee004c2f583891642049c4c780eb00c23f1a009ca3f0bee466c8c2838f0be646b41cf804f002608c488789a90072042499791870fd648e4041804484630c748c291ad009e17dc68b92c1084e477c24b853725c2) (ReplayFast.packedGroup 6 0x3c051839f07121bd43be8d6909364aac084881083430a4436140a38342003c051829907121f541168225050212cc21d8bf303b21bd42be90ee83b30cbc37a8781119e1cd43998aa51aba146c477867d00d605dc10781d907a50a060078299045a0a04112430382ae21a400b890b0f3e181a150ca890d421172140c3890efa1bd42aa82810d0e1a2454488690afa4272140d039071108b60d08024825311ec13181bd025107ae1178ae883430a641c4800f0342102c3aa41a18a960e2200ac7830dea212c11683030ec2223c2528732801f1f5414c8389001e07ac00a84f7071e06841f790d10cd619a4038820905020a0c556886919d6229c48783ce83430a641c480a3001e07ac2be801510d20c94209838506d23efc67b877f0212041c3f188bf002e139c0a6849d0c5a3f142324015844a0a641c480150146003c0f584f7071e1ba400984370aaa068421d84b30c9a0f641cf85f720062a4c2b6856b1202240c52f868d0d16071e20682a0834310dc1c787d50afa08ec2aa84fb119a244c26a87dd0fb606842b6856b038e3c12150c53b0016280c87541c7981e1a2c34686e909f6102c20681d30c1614ec00589fb13ee09e46f08a5d138a39142478d090432071c27e898d073d068637489b914223c1452e8a4f0d0e1a343458c0f15f2074c29d807f13f6186c4fb89a103423424246848f1852113476c41eb8d0213da0e2c57d10d20c9474590c3121e42041e287e3092e38ba055c86922d623d4334916c801f02ac11285a709ee0e3c00980a3086e005414c83890aaa267436182a11e0a08942aa868d0d16003c3b18c0e801f10dc2b684fb0aaa1a2c2b5868d0a1226741ca8413058a003c1688902801f1a1c2b488690ad615b42b386e909f607ac6848a4f14b61edc6f084cd14060e2c0078153038a180600b8155092e1be47a541eb8d0e15a4434856b0ada159c19284fb091a4bd471789f31fc218041cf895f11a207ac64942a18dd23c144dc86870d121a343458a5d10d215f4607876305a21edc2668c4d0c5a18e476c40ab89ee0a641c480ab000e0df41c780df063a1554783857d186a00f206fc5eb1e0902ae14c83890faa10ec00384b306fa02ac44f88a50df600f2055c37d0f261ccc242847b23260f1c29240a385320e2427b87d501be10ec25980a3044a03a4747838f0156303c205877f0f8502ae00388a7114a227c05582b081470a641c480e901be10ec2598299071213dc009868110d21f543f38933090e1e4c74782a10bbe067c02780a3114e1bec64f8863898e231a3f3c38f0faa1e5424081570f0a055443485771202303c343840b0c620f3c3d4c66322e11e1637d8ec684f70b4413d468191aa0e3a240c6f909021cca06fc299071215543ea80df07de1a0486889130cca17e634480e92455037e14c80df0f0a0e3a06fc0df05320e243ea87a90aee21b447d83ff194212242da85f90aee13dc08589611ac618c23d4c5551e0e13da06fc22505320e2461180de8f0b03a41c4473b8cd6239a310c5750bbe121c12290671ee2308c80c806f0c09129e2c0905485231bd43c082911d92126c253460782aa0f52111c4851d19005627b801504460894303855506260e7c7d7857a8c0f0c4c1cf8311020215ec174857d0fc641fc766840b1f92230a23ac47f013d0c0643688bc8447267400a40dd8d12059a00ac29907121f54111843b0966037400a837d060202ac391847507b200f2055c37d0c0e02ac26b906700790c061be83110faa0c0445284751f6e03c48bc852488eb1c8c2c043018faa0c441be83d905621c8c01eceab007a1fba158c37d1f6e149424485b5193e3a3a00ac0dd044610ec25982990712155427b839f062608941588301002a18fc32684370aee140492e863108ea1a1c44343018b9e218c36140158562088c1cf8313044a104c06e843b09660e5444d82990712155427b80150602374421b85770a02497431884750d0e1e2a280c57712c24262180c313044a2264188855509f6285464a8a19188228cc5488dbb11be14041eb8901079a1a1c137857d0f6e0b2e266862c8563088c1cf8313044a104c06e843b09660e5444d831105320e242aa84f709f61f5431c82b1086e1b0c1308a1b192a286449c8a3315221aec6dd88df054e14041eb8331066e1e144818eb7079a14f40bb8ef9058a0b5416586850c52075c28d85a70e761d9412742b1873e0c4c112841306221f5474782a10df61dfc3e188c68133104c331866722e2497403883cd05620a0c04c8154802b0c5c18a831308761f9c44d84fb0d121ea400a860f141e28cc6dd86bb0c42241206ec89f044610ec2598299071223941cf830101b9239644f84f708761f9c259839511360a641c4855509f61f541898315062e0894434863f0d121ea400a860f145228646e88e8f086d1ea621d889b1e6e2a2c48089e90f51037614c838906220df41a88205015a088c21d84b309ee13ec483822506360c64472815d01ba1e1422585ba91cb227c4724907913e335c472d2930a49088e1888299071213dc3ea8223044a0c4c1cf83ff120e17ac01c88fd1226385c26a4039913e0104106820b040a44ec1be83ff11ca308c20384310072431428d92e70e66079c1b5877d2351241e111822506260e7c1be83ff062215540fc88fb082a101c2928e930cd1088e1ca83110aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x49c318426d809a1e8429882bf04d910a60f08ca0826707bc3ad401f8bda013421280ff0266005c00f817f25f903fe07f84258bda359a211c04d0f36155c2ff8f4f1f823cb2202c4eb0f910f6e038814d0c610a961f583ed168102ce346868b11fe21bc1528ced117202ca1e2c4e50c59098e2018262803f392c00f421f843e2a021dec14d007d0eae2ef82452402126c752804f0986145c29b8564874f44e470b43818ede1db42d3436f865e0dd436a425781d2095a157c8b10f3a2a8c1578b5486bf2fd45eb42af86ee2fac5ac4257a37e177c4a8819f0f36230437c92e702b74b942e3400f801e00743eb84b30876056c4b5843682b700743eb800f0faa056c24b82af0bca095a157c00f003a1f5c0ad84970d36155c2f280b50b8a04042c0857d009e008426184c9090a1e04279923485570dcc98d839e82f33b7c0bc42818c7241dc32f415b803a1f5c259843b001e1f54140815b055d080e99982aa82b7161c26a84f70bca124c101815b114a1dfc68685c68407126c1c786e90bca12343b28c8f149e245453388cd07f222842b4822512923fa4997839e82b71794399848501c2245453388cd206a21941fc88a11da619d44a491cb0406056c07981d0855f00743eb82af0dea4b4a157c7d5003a1f5c259800f0bca095c2d382810876105427b84d50fba13ec1c786e9122a299c46683f91142307c2b482250b8a0e5434392db058a0abc27e839f06260dbc484899307b60e9c2078a5f101d0abe2f28a671142171496d85c9114624541af82dd055e1b1422342af8e1a0d9c3f782dd08fe328422042aba4ca0da2140c01d08160ef400e84f70fae3b2446142578f361e142c085c90efe3bfc083423990d2055431841d9880a0fc20d2c89f107505c6434857d1d1502ee83786f2816f01bc0358682803b05c405b800f123a02ec9a1801d0faa003c48e80bb11fa4a2405b81bb03b20aaa05dc01d016e003c48e84f70faa18e4157865f1da619cc33a856906160a040d281bb03821b3c1ca83f3268a0e042208371070a0df42d3839f019e1e4c1c481f504ae0c44189822514fe379c33d80ef04fe08e405d8d0a870306ec9a2838f0dd207041ca8587123a104c20c92c1085230fc1128381073e0c7489d8041040e149477485a904660daa1c0c5690b0e033c85c8a150b3621dc68841a5801e0abc769830b0cbe15a431c801d016e247427b84451c12112420992c1073e0e1c112855b034a0e5436d838f019e173c37490b920290a0648e88951eb61b3c14042af801e24c415742bd8cba198403842afa51202dc00787d505571e4c48e8563112a0c146dc8d89009e0efc2f282aa803b02dc007891d0faa00749b692890ac61e4c2f2889508721b6a00ec00f12620eac007891d0faa0abc6dc801c855f106421192ee803b0eac007891d0faa0074445888d0ab60c1421982af002d00763ea800f075624749b18d77057a02dc00787d5002e3a5400e838087571e4c15e4381844a0e5427b838f0dd2169c1eb891d0122156c1e486d90da6109421a84391c8218cc82e877f0b7214fc317856906de0e7c1ff86b71d410dbe0678373102d0af605b800f123a4a24650856107550696007855b123a1f54424879911161df49444171886e003c0d2866f02e1069621b800f016e495a0b8c00f00ea4a2205bc00f123a1f5405b928902e2069448e88fd1da61b0435e879906161514140d2c108890696650867311e505c648e88a325b61064182817110ca23f42b082eb06ce179421a905282e31b044758444828b299c44f891d0ac61e4c94988950952219205bc7930faa003c48e8171016e05146bb801682e3156c2a2888a828b24749b183be816f247437a87b102e206ec0d28cb71dbe3dfc1208734803b003c48e87d5064a104c00e8869016e0a0475b83cd029a0514038830b04fe0a0c1d0801710ea151429f862c828b104c1928869016e0f34140891d00de15840a28293002e3c7434b84dd06de1b4c2dc862c816f21a42098325123a45c42b080b707aa054c34a857d057a18b417584dd002d084e48e8212803b1f54007801d22e2158448e82bd05d64b6c1d542eb860a0bac44842bda2e215842098325123a025c1b784351b0616f436c41d98efa1ec205bd1710ac2247405b8145860a0b9c44840b787d60a4c96d81dd0db210d404b401d801e1f542d29289016e104c192801d1d6e0f340a2830d06160c145528f1b20890516209891d088a06fc0dd867b0289007600787d50b4a4a24209891d003a11140df81bb028a19ec1e5828307010516209891d088a06ec0df8145217602441928f5705ce0dbc1e581d781de02ea0a2c91d002e1e4c7ad401d913e003c3ea85a5251202dc186830b060a0f1400e820f0e6a222415e401d878a06fc182889f016e104c2268017028a0f2c0c281d7003a1cd439c85ab03b1113648e855b079215141df43c586160e0644f929300e102de2098325123a0df41f48cd71aa6110c2208353041a08140dd8305052622b41e5886901de02da14cc91d0d3206ec9a1428190d2054c34c83cf115218c2116c5631d05031622f80c483b324741858889228e3ec40df86dc82eb4a4c951919e81470e04856882e801f0a641c487d5001e1bd4051839f045a07641028174845b028c18e839e83b30a6400783890aaa0764259841508761b4496641d98532) (q (ReplayFast.packedGroup 6 0x22c02a8a69042d01565548915050201540e08387020202d49608fa30a9e47e202ac08b02b60a0448a846326da19d4279832b119e104c192805489e744ec1be848b218a3ba43f744638116056c140891508c6245489d804106fa006c98d91e1037e3ba2231c06306570bec95f85fb0baa0caa140c08b042f173c017c50d042e0e1448a84590cfe0a043698673005e4b0424b85470b8a118c279450d870a245496d8419028222ec5928e7b005e229c45485c31fb90a061c285570aba0a0210bc86d042d10a648a83ff063a44d40a08ed325b64c6c8db86d282b719bc0ad8429070e0212214c70b07e222cc17dc72b0da9056e04585cf0aea25240ad8c791176005a140d2c1005d085e48a865f0c8a1a541e886d30a1a03120adc66f122a3f7c21488f281171d8453482170cfe24541fc815b01f6022c1408beb26e10a065e88b8316de0dbc1ac408b81f629a4533886d1146228444f891507f20e140a0876f01162184916868708160da40178e7b0212136c00b408b82820e149718915159a2e945eb8bd11706022c2b486e91326281452f893b05f61d545ac80cf0746205c14087048edf2e545f58b9081f7299c45180fb07fe2cd210bc6990ec103ee48a83ff00820df410680fb037e085a3b0c61711621d6e22c870a8eab0ddc1b78b59038246bc17d46118d2a1842049c9150126018a356c86d0cbe1ab21fac67123c1024e33a8aa9122a024c1fa415b92d6498c3378575158617743aa83f1003219dc63c886525823b7481a825302b51d562ee857512922b0c3379263263a4b0400b823709fa47e433b8c7110ca3b7412947479ac224ba1f8c66f0d5a4c6c02082bf07e11c163ea902886032454337806324c621b42bb88cd14ce3f7c160917319420c049a7450f8a1e13ba2dbc5b7142100560e580150d7d19ae4219136883b1a1c2be90b6838b232c33486310cd601c2055c86d0afa391c1928e8b0df21dfc0aa80ab04721f8c20e91f6815702ac47781c48df723141ca46f38fc642da372c86d22f6486439d4669919619a41e246d98936387c91e46d1a2ca2efa1d4c78107510fd646783f511e902ae8b580ab0cd62af2367ca43192a2844559871e8d9b06e45a946cb83722d52360d13316f91a662f287810e4e03843c08c250d311af65158b548d331e0424d8e1d25991a5e5b082e516951a4e0c8810c87a315f434a85c483931a4c0e4884f25b5072634981c907a11a4e37e849b1c3e37742c092db0f5d114e12f84530e151a0637e878f126d18462be87ae8a13126c63e92db0681114e24d85e504521e3c393810722bd024e1fa831f119e3b4c32f910d0126114c021861083a314240e8465d829a43d20f5c6f50f0645343aa82ed03d5192e43686458d2a197c2be862c8c37064434946119dd23e5c365423990ea08e203bc31500ed181e18986550dca26cc895852e8b5712344934565904a150e6388ea5093643548ee81091c3e375c3518107009e4762044c9051202102c412808881533cbc05488aa8a131c0c27187c8807f139401f84a98952054c42343f784922584284817f07ee376c1104509872e43d425fc06b0441105e20b85b4896b4b243d54417807e423431843ab8bbe0eac17989748757177c2ba849b075624343c785648127233c1418093082e19ea229c0210d9603bc0468f3b082d029686480a483b336bc0ec8838879314cc04385ab0b7e33e21d7c06f00550a562ef8575090e067c3cd82e102461f4c460881b0df2441414a92e700e2171c2af892b0d0e096c88942c38f4e003c00583af04f20b0c52743af89f615fc28489f50733123c3a542f591360ebc30842e7886e15a43d3800f09f6264c4dc890914be28a420787b50732191425f42c394b64302095c12b12620e3a095c73d02550aae189822482570e3c0ed83950f4e003c2b182c3025634f46b183c8825701a42d38911263623f42d2814505560e7c1eb822502560e22161c38f03b601a402785a70ac6244441987a7001e1ba427d865f0cde3b4c9b687990cea10dc185881326c615a444a81450eca0e2430386cd0a86216416282ed05ce0b0c0f48c53148231546208995191e0bd43d990c101a60c4422984b51bce08922a1c389086e15a441987a7001e1ba427d85230a86130c2338da31f263b9422580ef14823154620821d05ea430425a8a7f0449181e2b1844523ae005c2f292e883b749640e083870e8d021682b8c61010a398a0b9ccb90aee21b4332817319420fbc201890512061a1c31686310a1e139482e85af0b6a076c9714173920a32e4343866510da15dc3188607072e05cc41a46079d4a48b22dec4eb0c5913ce28884f28b7300840488dfd0525168645683e9079619ec4344565a1621712167c00f09ee0e3c0098f050dd249346478d190f66430434682cf08a61fc2132c7a104c90c8e191917d010d158645387050e062b722a5c12709ca1f4228bc643231112a60a684a51f4a0552252c12709da1c0c3e4445f8fea07dc38d41b78e023a9a07fc1b701fd0b861708256884b17b4026902f0849117627584c6816702cc48142d38c960b4c2d04287860e0fac1438d94836b2b1c37e8127036a1f2427584ed09ca131c00b917100c111364188918880b1bf442684048847049c3e4815109ca01c200fc423003d11263268e031522291450c85990b42225c19e871e886b) (ReplayFast.packedGroup 6 0x1f7c1f7832501f205240de8aa5157a2fcc39c84850cf909f60fe80a905061a2413e8d25011226749b8428380aa001c044827f933a2e3213ec6f71002232c3c084ad1d1a20b4426848508f62a9427787d083fb0224054805503fa1e5c749809d0f7622c42e784570772151425384970d4507f604480a910021bdc094c7f70f3601343c28733025211ec5f6410f80aa02240fe827d17c6043a13ec5f9015107f606d8088821f043c480408981122d6405481fd02c62dbc1bc837d063a01545df9075174a3edc33b852484c7084499141fd80aa10f4044c0a903fa058c020837d040a022412bc86d10ea00f2044c08903fa44ec7cb8a7f01520104106820506fa058c18e8055047e095c749882925a2133c5b6425796a22e743e38b66847f0ffc46588010dee015c8a284070a2219f2108ca7f064a05240a68153157a2fcc39d86250c4609fc141860083fb015404486c3042207f210bd3211e4e2e32108c05501121b0c054809d0422085c3ce88b0842f28e45158e3516a9084636187bb116108261bb8bf4831f1bdc3cd882d0412063a0fec2fb1169055e37b8103070a20044658fa700ae328420084271cf633dc789410391960fbc2098a7726ad022605480550112058c1a680a510da238c31040b9a582080a044c0a9011219941254089811202a42fc8089015201545a88b7b06ee095c73c8b66811302a446588010dee02e40528103154a02242a5866510e1022646580a910021bdc05c80a502062a943e588251d260222081c4870775022605488cb014a02e404440a598460ffc05288fa811301545bd8103171a02240ab418f8e76098c02b40b98dee20047c7403b80763a4a054c18f03fa02a40c780b9133a4c8a05cc0a9031e015417f825f01721b420c7c0a9031e2dbc5e48b5906f201540ad834e831f063c1ff80550152056c11f418f80aa10f4054c0a9031e07f602080d920fe4b1c174418f842e02a41be8041063a0ffc02a81fd031e2f1c7b0840b06ca0d9c0eac2dd2361063e02a80a90082085c0fe831d224605240c7927104fa08440ea8752842307f40c782f3009e02a41be804122760c741ff805504221fbc865806b056e431408480e3012212746f285cf144a49820c7c0a9063a0df41598235031e13f41b5932f081613a2159c1fd009e02a4020913b07fe0154108806f056e038c2518de50b9e1b0c1908479075507f605483ff00aa07f43d1823f847e185a0fec21700aa02a41ff913b008207f43b9823f0cfe160415984f3113e0df418e8acb06464c2423e92c11f3a136a159c04103fa16041ff913522760c741c188ab1dba207438388b1218a173c0f0427d96962e342eb8de4847f1e3c1594217815201041ff8055119608fc13e8bb9042e118c2ab4217815208fc13e88cb06fa01040188bc51056085a11fc8cb008244ec18e83ff00aa209c5a28c0d072e0364891850d040208fc28891088a1b448c02182110e0601bc3e8867d09d90ba617485a920fd0ab615692c1198509f646580a900820ffc02a827d08c614342abc8cb06fa0c741a481e704663e34719857d0a9f3ebc27e43499196010489d867724aa0d22286c05516a22eec5b383791da1118e1be831d055a4b04071933323610ab637e912321c212d48f0427d8ee602a413e913b008207f401888cb06fa085c1a48e6519cd07163f181c484fb010401888cb06fa0154830821783fa0c742c088ab0e06374c73d41498826379a054c0550292085c054899d171e001c17f825f1162174405c8b9e8153085c054814900aa09f400382ff25c60ee40808581164a3a4c379427d829209f44ce8b7506de2fba13ec0a902920e1c17f92e31202240c343840b0bda0ab210bc0a9029201545dc8be316f639545b383b90b0217b413e40a982920e1c02a80a91772085c5c780070d022f144158d251d26107210bc99d029102a6465814900aa267410b80a9000d03fe080854501fe2c9448d40a98772160485b868702022c941dc8581120a240420588250f8602a42a242178a1a0524231899d1712085c08086d9104a21347f78e9325821a848fc875902f115161dc85ed0b022fda286c0db0291118e0a48055133a2e340038de50b9e00c41dc858120c209f20a4c1490a1a2d4c5be8a2b173d014e1f7841314fe0c9453b8f3d1bce0a3402984628a1b01540a484f38d86379225fc38507de104c53f83251df2379c3a78a6519ee0a4a231c8cb02a605340aa8875002e303403887030f9215143344461969a0ddc5bb41738d0e1a242be85c4829301540a48bb902e62f1c70b86870d1215d44368665048a18b48ef8e9a82e7052402a83f7000e2e3c078ca7f12c203c20a4c14905f62fba0a4c05502e605221fbc8cb0aea0ef42ef8f2f2582088424b806b0af22afa0b9c17308160ef61c285df1cf633dc25f857886571a343b1414996a2394c5bd40f1864a29fc20983ef14ee3cf40788ed5072e16d423c8148850315a431d846082af19940ab421784be39920abc3ef02ae0e5c32e887482af0fbc46588fb072e0ef427684eb0f82055c2638de682b72d642eb8bbe81f71e3c37e85ac8117335431640899fe60fbc02a85df0aea0fdc76a867911da15e404481571d821a2479e8bbb1ea22efa02ac08b0b9e245402a8a6707f2228c4b580fb02b61a6410b8081870e020481a42178f7a0bec5fa937082b7))) (q (q (ReplayFast.packedGroup 6 0x27ac64785bb14aa09e410d897e812b2e241898ba10dc616dc4ca8a4f1482323c38e848d08ce3d7a034c76b10760e3a029c0a509ed010e2b481f50eee1b8c49f88b6807300bc021891300a60ffc18e804106fa0254050889f119e01a421b85eb0aaa0894069880b040a083447e803908620bdc28d809e81a7244c37285690c7617d427b801d005e169c27d804103d20ec405583892582201c1c780130ed610b462940ab86fa01041ff8913005e13f4220830b1c6d028604a89130dca37340fc84070a3e19f2034c04300a60c741be809500820ffc489802f00d2202c28388fd00720ba47668242812b0ffc489923f1f6e1902034c04300a6244c1be80410dca00bc04a82e900d2208c2d4854e812b0df4020831d005e060442f83f480d3014c5dc802f16ce1ddc02082e90d862d441bc88b680a7010c029812101421554021805301121a241cf891310163d641128313012a13dc03480a5871e004c37482e68143010c489805310163d64017854d0142010c02980951226202c7ac8089005e01a405540a1814a2dea04ac913005e232c636809501423282055d14f256e3a4a052c04300a60484489802f16ce0dbc0348bbb06b2173c36183870fbe02048a040699016244c0178243190a1df437a8e7f083604246ae8edf1142228c10782411d9a01ac7d9908280a7010c489802f00a601a405288cf07de104c53f8325029226740448cd31df229f436182fb18261114185829303ca3c748f292410cf6060c2d288811ad202a687d88b6814b00bc2a68053005e029498f408191460202052c02f06de453c5c7905b16c101a6021829d00864884029802f0a9a4c7c8a78b8f16c21ee4702405b8b9e1b0c46c8bf702020e1c1cd40578dce1c6a029c04300b60e7c1c483b100861554029868900ae08944678a7f133a334c09a8395086e3dd431d85e080af1a2402d801d005e169c1898057015210dc69086fa80af0c4c27b838f002638c45208c5518822654484821d01a615c42b7840f0585014e0448043802213542aa805709ee3c9c0298043008208141be802f04ad015e029804300820834102837d063a0ffc46586f700ae029439d8103047d014e02180110aaa135402984f71e4e004401780ab0be5010e008802f00d20ffc0208043082a240c205836503aa13f2021c01100d20c74017804106fa0ffc2aa84d51196010c1c7834905d2079c1198d270afa3cba034c011071200bc2d384d5073e17cc192814904de014c20a84f7182241cc623402f805e244c06d806910161e547b181a301fe116407840db92260ffc1c8811b1956367c0cc8d111a7a228c47e8351040e3b4c06c8ca680d303fc017806912260c341de87a125823d748ef406981fe00bc22c806901b603c4409830d0f42244c6a08ca101be21b439d88f681e30c343d089131a82328415c92ef11fa4d8c176918281bf00bc06d830d0f42244c6a08ca100d21b0c22c80df06ae11647578069005e15a41c284bf1af6102c65c8bb916f639345a88c3306ee227206fc459005e036c7578069073e10dc2aa83951a4212fc15540db861a1e844898d4119420b22059c1bb0836111a054c1a519a50226489886d119a204c69e873b1b2d01a6034802e80ab131c222402f805e0ffc86e802f07fe01542ef8677227644d492a822080ab0044044802f07fe01542aa84d501b211641c7878b1a4e1a1c2f5857d227644d41c18f9722e60e2a044c02f0692004401783ff00aa155426a8031071e0364693857d063a44ec89a81411f2e071202ac02f07fe015453388a3166901560178915096e1794214402f80aa2aa402a85e5005d0156044801100a60e7c02a843701fe004427b81eb071e1ba433f8385082a15541ca84bf044a0c4c06f8d210f3615f47238f0512061a1c2058e7b0df2124c23d88ab0b9a1cdc2328c6702120d8c80784e7052e131400b825b05dd022600884d50712014c2aa8055086e08ec007839f09f6116407f838f04be0e5436184bf044a0c4c054856d0ad602cc5208a311382043c296405580a6116407f92710779014e02a80110aaa022421b88cb00220e7c2f983ef064a26740298281072a28547ba408980aa004406d80f10be50156008855509aa00c41c7882b00aa3a4c0c7405581fe00441cf855500aa10dc018838f0712022402982250626097c26a882b047613ec1ca86c3019e02a42b6856b0166290450a8a3114d627044b782d301ee043e327898d0fda36ec0f7868b15f2002a07bc8cb0afa3cbc00884d500620e3c3b3856d019e014c11283130dc20e1411d84fb0a5a1d4401187d512d2187c0f7871d1c36119c2c683d71b7623ec07b873b022e0c1c0d4843f0e9e4b043f1849704d63882059cc5519b23ccc10f40a98dc220ac69289b9234a1aa453780b28113004469384d480ab036c1fb404386fa0c741568462802302a4044805502fa058c89d80410022081423a804280ab02240548055021e03fc131410f80aa21b404480a90422043c20e8e171a4a4c849b88801070e101474692c103e2330a087c0a900aa02243fb873b02ae1e5c20e890081f31aec35886b305c6016430440558152015408780f9177e2e0c5d286890ba204a40de902716dd06f63cb89008253015407c8bbf021e2e942e88b83011202a440086f7204e04a45b740f9821e0224054805503fa001c13e8217070e) (ReplayFast.packedGroup 6 0x479424b8135025d008e002839f11360e3c37084370876008c0208719149224ec050859e80830e7c21b838f0dc2008c002889b086e10ec050809f0b3d008e002843b0b2a0cec19c8f09219d006e4988063071e10dc1cf838900460dc400d804b0ace15a42f2894907a201042498497020e005c20c870c809700141b886e1086e0e7c21d8995148201f422f804a80fb00143708995138210ec3b585a701be34ec38a834507ae0f7448e830d0882104c112404b800a10ec21b86e1132a28540138a411422293c4d2839f10b6012c2cd863906e21b8492c839506e6169c3d08db914f60c343ea88250e363c5c88a404b8dc213ec06880cf01920cf4293871d128626ec4e7802d00920dec10e821b05f2094200dc005071e1b8421b843b09f6226c1898315062e0ccc19a833101521dac00d87f5193611b403b85bb13c227f44a089cd1c1e012c002829b057a169c1128371087624742098a7b061a0a641bd8447108e06a427b882500fa25cc08b80f51fed01f63fa8a5d188643044ef86a704e201f42088908803700141c7876b0b4e1b8421d825500362a444708657005a326a00dca4514321c7c00d859a81530014198833506660c5c18a889b0dc210dc21d8c9d015200b43fa8fdb0a5902a6002889b066a034c21d4023800a24c40318389071e1b8421b839f0876008c05487f507c607dc19f89c713822714615899515221c7c2c688e08153008c0318931071210dc05580a881b70c341ce826c81570e3c3b585a70dc210dc1cf80ab0ad2036a06fc0cf03720e5206dc0050d2a10ec48e8db914f636244fc87d5104a0e5431c82bd019e236c48187ff0e7e2a4454984f7138a297c4808c43218217bc0c8852904f502ae0028437087624746dc87d50a2e437c34a863913f1008e002806312620e3c1c4843701521dac2d387650ac61b841cf843b00461fd41f181f7145e2a4452289c50e3e0d1c23380cf072a17fc78a4023800a018c1cf8931071e0e2421b80a90ed61b8421d84fb0046016618a889b00b20a9c32b80d10156036a011c005062a0c5c0168313044a226c2d3891d1b720c3420983850faa3e8c0bd84470d9e0e5427a81a912e2033c011811e81530e3c1c480a9000a0e7c21d80df000a10ec1cf80f101ef0f9432b80d102bd03c6002891d0bca158c370843b09f603c42b4856d0ad61a544fc8d890db618e41ca81a91652033c293852f128627cc2e98d8712e2293c08f800d009503c600286e1087613ec508899512e2293c52089c11a321ca46a285271286163c0c58095072a033c713811f03ea012a055c3e50cae02ac2cd40a9800a0e7c1c4843b0152037e3fa83e303ee3d0a054c389071e1b84054839e81b734e437540a18c72190c05040a9800a0c5c18a889b087602541ca80cf015200b4069c2a70cae372a054c0a90b3902ae50f8a1913962a441a3871711c102a6491809f94361f546158db90e3a07d42d3406380c62e7c4988ba1013e3b42052c7d507ae12a475b409f96ee027c2304093829a3b3c2544063812624c405290fb00c6175436640638bca24c40318093014a43ec3b28563178a265c0268cc10996124c6d19258814b22c42ea809516a5028634a8c3a812724c4049810b014243ec3b486ca8143018c04988b3013f06e41b7409380c624c42f280930ed21af2049c56311660dc417d891d1b720c3453d8825120624042058687088220248e940898bca158c4fc86dd053e4b6a031c931012a2d242ea80558d8222c2021c9951482270430c871e80831a542be85c680733b2c3c390d5268a24b2017c3ed00a9006e32b802c802324741868385016618da002c0050072093401c800512d6006c008839f0022135401c800514ce21b421b8569122a0fe4112831314d213dc01788a10bca1a641c78053070223c4663401b807200144058144800b00e400283f1007200143568063086e15a40218093044a245425b8415005e1c2c1d884f7001e0e2427d831d227601041be81e900361c6c0df81c114823ba41ca8c4104660e8c24581e6808700e4021800480c700e4002801100870764021931b07820ffc05587e508324b6c1f940438cea36bc4518393005e02ac89d837d0fca4b0477490c5135a1e6442490ca800b00e448a802f008619bc9318063000a169c1cf83890b620ec411281f50626022426a8301182227fc5208a4b1882272c7dc8415211202fc623860d097a0d12044c039122a19bc0318225062600bc2d381f524c6003c669872d113e0e541b98fb900d202fc6e040058086004401c866f000a334c450866f1f36245447e8403005500160028d3c808700e4554804300220e2421b839f0762004426a802f0b4e13dc6088a41188200e420a9089188e133413780890ad2192a044c02f0b4e304452089ff21720c440a48224808700e4554804309ee04ac01c40438112010c0ed8038812b0e1c01b4043807200bc17d804316d22db45af8b63168e1b8c2b485d5019e22748488ec2808700bc17d8043178e2e8c5ab87771c71010e01c9091005e0bec04a8b4d16922d4c5a583130085025601c9091005e0bec04a8b9f0baa24c40544095805e0bec027885b00721ddc1a785cf0baa24c455a8b7717121c945d08313012a15c42b7809f1482292c93b893d1396252c83c8343137a044c09c409f86261b8c38e871b08ce1f847af8471091a)) (q (ReplayFast.packedGroup 6 0xa6014801b11661c2c3bb893116ce3a4c4128f01212e2d1a03ec91d004e01648a3909b06163bc49a28d8d18e1016648e8787004e158c6e29146805f31c40829344805b06fc017402996fa2fbc5c18b7d0086416c5af40278f0e17c492c92ff009e4d1424c8ef100470c1400b401b800a006c01186030036009c3ad8028804f006c3ad8005004610ec1c4839f003613543f48027086e155432688db15220284052802d00af11642d3402d938a29140fa80570059009e00d875b004e00a601183890036135421b839f00522a44522805908b200141b8839f0876169c2f992d510d2025c19284f7184e08d443a405980460e241cf8437003613540148a8b0ad20164025c371073e169c2f9837319de04041ca40278036008c0138437073e0e2426a870b00962a2c308870b0ad20166464930b044a1b7c85c404b800a10ec98788c90449009e002802307120e7c21b801b09aa01f40148a8b13aa2a4401385cf08761fa402c804b0c7a17cc05f80cf072a07044904059800a15a4052843b073e1fa405089c5148a3a1402c40a5800a10ec3f4839f07ca0344911863d1192169a02cc00514da1a9421d87e9073e00b42d388c9044a18f41ee8af9017e033c06483950eea46ac4c4805901ea06cc364840f027a064a016c1f51ffa366c0164029800a10ec3f49117005102861f181f71e1901662c7844d1a3636d2013c00508760e7c3f4802700522a44025863d017e033c6b8839480970014522843b119201642d383d7244500a6002843b0fd24c3c46e822507ae21a4209832500b2012c1e68a4109ee09bc62090b4804f15a43219117187a2a445228a19004e166423681251e1a1c6c1f186e7005101f60028023071210ec00d84d50fd210dc1cf8a4319a2000c46e9117044a0f5c02cc0050876232402585a725aa13da011c0050036008c7e38023173e2ddc00d8ba500b22fba025c86907ce21d453b828f096a45d2011c01b0096097c45980050036012c011836f06ee03fc8a4407784be22ca025c0230036012c02cc37106de0ddc9858159045e1a0438086ff1be221442058b590b82240a025c01b08b2012638588b28047001400d8b8316fa37942ea8b49133a03fc2f38b7480370284011801b0092155421b839f00fa016407f804a80b300141c4838f0dc20dc421d864d073e0e541b985a7061a01dc69091a50afa02940938059000a15ac2b683950dc210ec32684fb00060aa45198a4f03d207bc6dd86bb04ca189c005821913e620fc1cc40a5800a0e241c786e10876193400784f70696004c2248a91152624044818e4514be1a3434582cf0f6a1c5416882a90ec502860248023073e010c2d383730df50126011839f003610dc024807d8d860154025c99d004a0892024c00510b613ec21d8389073e1554025838f0092169c370807700fa03fc1ca407d800a10ec2aa864d0216033c690815f07ae0f74112841310d201ee2a98eb680ef00141c2830d0f4210ec326839f0712226c1898315062e089403b82610b3225341ca802d009a0a6c2984077942a28642698a9110d20d2c46f80a511b501661128e8b08261c0c73d40498dc219341db81f50ed612ec02c80f71ea614bc29389a51466293c4a289bb14122adc35d813900f6163c0d6804880b3226c18a831700b200b4523404b873e012c031c5a700870e14021404b871207d4002843b0aaa19341c484fb10b600d400783b106962a4454a8a451432271451b871f08da11bc326804b0686164486f404b913601dc6e8894d1316282c0d8807a808309fc5a840238036008c1b8804116ee2e7c1b7804300aa38345d040418036008c020836f0096015640f86c28097008c1b8801b00820dbc021837701fe265c5aa40438f1a4c2a020cb7b0ba20154462845905f5008e00d8023173e22d43c88ed11741008e00d802320ea2ee2011c01b023a22d42e886c31caa207c5b3401b8046018c1cf801b0082169a00dc91d00460dc400d85cf0f4236e453d830d013e02cc7d582bf108e33dc6d380ed258101061b88373006e0e52011c9310036018c1c4838f0dc210dc1cf802300821dac2d38db900961f542c487150085012e0318931071e0e243b585a70036173c3708437073e36e402587d5072a033c03e81e9013f0c3453d891d070a02cc023826480fb0d0c648871e808f08ac1138f5725b6160489840418046158c03189310036173c1c4838f0dc210dc1cf804108ce16242cb8a11132a293c4e0834303ea169c53d85ab0769010601189310036018c1c4838f086e0e7c02080470b4e012e06d8db8808f1b840fa88f9108229042c589948083008c03189310036173c1c4838f086e0e7c1ca80cf1082169c3708db914f61f544128ee51d3215a424683d08047018c498838f0712006c011876b0b4e1d941cf8313044a0c442e7891d082636e453d830d070a36c440480b301da3d5a011c39f062e0c5421b84fb0d4a008c23685bb1442010408585da808300141c78041086e165c21d8395008e0c5c18a8c531496272c1a3806507c600b2023c467062e0c440fa862b0b4e05743d08db914f6050427f8ecf10b101060028315062e13ec21b846d0b76250403b89bd0b26165c2338313044a0c442b185cf0876216c3ea800f0fea1c5c01683e5068e271c4e2893914a636e42d3821d02720be40238049049e130c08a821912aa) (ReplayFast.packedGroup 6 0x1fcc3fa87a7073e0e3c370806900f20e7c09984fb044a17dc189816515222a2c0f789b913aa03062b7860680d30e241c781330fd213543f987f509f619240738069015301e411240698dc2000c5278d190e52182c033858e80bb0c4c86f86550bfa2c2202bca2f0eae3ce4293403f8086001a005c0590036002c0a6803f00ae1c2a01fc05902660e2400584d50fd204dc0a6839f003600fc112805d0b4e07d47a183d700d203ac434806280d304cc26a87e90b4e07d47a183d7007e089409b88d300c7104c192899d1d6e0f3477c82db088901760a6805789aa03ec1d384f6807f04cc26a8da500ad002e02c83890036018c005838f007e169c8ee8068807f016400d838900c6002c1c78765061a02a406d400b8eca15543b585a70bbe09a401f800f09ee002c07a8f04807f0e543b585a70eca0e7c02e800b007e1a24482840b00fb01fc74885591029002e1ca876b0b4e0c34370839f026613ec112863d0626378c0608a9119b23ccc4e289b918ae07a40f7838504ca08ac03e86890ade0b64005407d8b0e04b43f1844b1d22477c9604065822a241202ec7a710b604cc27d871300fa089401f80f115222714032805c81e304cc27d807d10b63ce402e407f864a3fdc0a0926480bb039c344863f0fe61fd466c82d9039a01742c78a3110f501f63f987f501e2039c66c8f330c1634ac2c7406380b20e2400d807f071e06cc27b8059073e0e24099807d1522291496a806280fb01641c48133003601f46fa41b380b2006c1c4807f006a0e3a05bc8d31d6d001600280b68363001435b41ad800a18120d5c0050d05069600286348347001443e414f800a053a0ccc0050f7d03ae00280ea8327001410a4191800a328a0c7c0050bcd0636002932c831300146ea4181800a45220bdc005216505ce002885482df00149444163800a0b1a0b0c005196505760028e6082b300149404157800a0c9a0a6c0050c0505260029296828b0014897413d800a3de209cc00517b504de002845a8267001421d412f800a2e1a095c00516b904a60028ba8824b00145ef4121800a2f5208fc005178504760028684822f0014204410f800a2082065c005179902c60028818814300145b9407f800a15d42aa839f087613ec39e86e100fe003c27b8013150e3a4c050822510d202c45488a93148a391452f8e810e36310c860872902662402058ce93150e1d5c6fa8f390c72149c78286870d161a34316858f099a240c62182d5151a2972050c6e10626000c1ee8a8f149e3d0c68c8dd90e523ccc0f7887880ff0014370885b0aaa0e7c21d85870f4e01fc1d2803f0d1202c42178f191d2628cc5488a8b152e20f441f8905148a028438d871903de045c065810e822f001421d8f19151627a427d84f908d647f42158571031a002a087c005087613ec2978655020902c60028555074a1e9c370885b087613ec3f980b115222a2c54a8a971c8a28dc68c872900ba032e065853d14420014344843b0c7e0b8c89286b5035e1762065c00508760f9431f81ab026e05bc06588d680bb1a2448289e90fe61fd431f805d01ce280c2c7818d021e134a058c00508761fcc3fa85550c7e0e9442d84fb1e72237c073853512fa14bc34486e1016228cc5278d190e5224140e681890b1d02c64f786e1148602c48278a1108e2471c32a40b1941e270c52180b106720cdc58c910a807f15d401f407f800a1b841cf843b09f60894189800307ba293c68c87291e6615fc03f858f12ca26dc08b811d11ba18f47a18a91151637244dc89d5241e0584893411d87ba0c4c3fa80e71e72194c545815f1a8e27540b08ad4822f001421d839f044a0f7427d80f101ce237431e8f43152203040fb8a450ee9039e3fa80e681e30f7418986530196057a02cc0f1005201645e28bf51791044e093862c80b30164089411588163a4206fc91d01bd044e0788029003622cc3b290fb04d21e8c45a403f90d200fc049925c821f15bc31f84d90c2500fe43486630ffa00fa082c63f09a5040e343838a81ef024c1e79081098e1f8c275838a81eb0e142098173092639ea078c02901e222cc87d80ff0ef103c6014805900ed03b62ee8325028203b202cc01b00b20c3448e88b30eca3bc46dc88251202240c343840b20da0e1440440df8cb61a5483640d1891a1a1c7444089923a02248bf8db881572474423888b111a156c0114079923a02248a3866d0ffe0c2c0558079269a211a055c5632672022202cc0292301009e2f887870ac6009c02c914705820aec4499345037614aa014c01b005202ac06880fb01bd03b696d8e8881a300a400d85f101561e3c06880df97de0e9c5e340d18dfa15d498e849b182d02ae0148615116502962ee80a4805302ac01486110086034445a40db8f1220ec752849b18e20d541ad87e28157006c0558bc901a7477441d40ab8156006c0148577116a22cc3bb8b6721aa175c5a340ab803600a432d8027009102a62ef80aa8053006c4598765005247742d640299166114c054802881a30bfc0ad40ab800a15d401a85ad1d4a31c41aa8d61125e16cc9a286a30a3615643028f79111d02a6017801a814b1e24393884319d21f3c0db91c325b604142e3406180c2005a017c7890be2158c7ca8229005e142203ec639107631c42ef87468053006c0148bc911661d9403e8bb91d26209445a90970f45)))) (q (q (q (ReplayFast.packedGroup 6 0x8ac8518733052e21cc7f640f5844e160a072c1090efe1fe4093884701ca12943e585590515020e2be80830fc61732075c41301d503c641986e9214e378413c85d281cb1fe4423888e81af124c24b92c11d21034600a80c105f502164ce8085103e1532042c015103e0dba03ec18b01f1015e00d808500fa015c00a801b010a0ddc5a98b5506ee2d4417d85751972102c7068f071d22173c5ab849308f209ac62f85c50127042435140578036021402b807d96fa2dec5bf8e3d1691015e00d8085002a0ddc5a98b5116aa005417d85870f42015c209807c80af1da43708377154e04ac395874d03460c4c5278f2919b23ccc2bf858f0a7227d402b8a91137215cc22a8502810b00541b8810120ae26740428e630a824b0481980e101ca020c3f181e3002e06b418681451b8d020e592823106de2dd203cc63f173900e62498f4a805b24740e08387243600b4047841b01fa02cc221816b061605fc06a8116805b1df437a9345002e1d7493e855b046a127c4458bed1036035c0b5401580f200b43be801501061a7401c80928193107c47440938ac6179424d83412379020e121807880a704cc8788a15188215a41c784fb09ee003c00986e91c1e26543d983e307ca0c540414009992a0024878402d802a01e40298093012a1e4c48e80c901a200b4027803701e245c42198cba805b03242f280750f26158c48e84c9199e125c0d58017060a00b2078c91d1b12070460992da81a303242f28075123a084c1868a7b035606fc974802c80a7014c00a8095837624742b1869d1d75014e04a822500f20054049839f02660f74189838f0f2601d421b8643007613dc007801300a61ba452c4095802a01e4068812f00ea04a451580950255034600a80d10c72024c0788b7f00f201d448e88b30ee22d7c109830d1b7206ac84d81bf1d6903c60788165116607a403c807501ea02546c840f58bca1dc404a809f19ea2d8a078c07900ea2e245c888b314561dc45a581b916c1034600a8079019317942b1891d20a61b4c0df92db10360c1411640ab99a2296c46d87b30c720b2a049c01500f2018648e869513f20184330881a80c3247434a89f9045a0c2c15e403b8ff202aa00ac07900c203242aa803b0192024c03c80610efa1bd400a800701a2089200ac1330aaa10dc3268079002a0074464830d073e04cc03c877d044a18f40b280cf03d23db41ca40c980c201e407880c9000e2e3404986f5116a173c3618ec909364a4c4f88291268a45c445088a924be206a064c07901f6032445a40d181ea034207dc0e900f103c60308079007601e403080f101f603d4049877d0dea03466b482a1098e0c0c04686a101a103ee04980f1000e1ee445a40f583962a9484940f180c2027403c40d190d235a42be84c7002e054c1c586310306144408e401590861fe40da80152125032612386c2812701e4074806180f20344049800701e210dc2aa8133044a0e3c07380c9044a1554099864d071e336403085690d12134c48282d9146237a43b140f1812603c45dd8d0f16cd03c6068809320ea03b65d08d0f16c5039e4ce86c28127034407384370aaa04cc1c7807901260e9403d80c989ee007400986e91c06240c5498a5f0f6a336478282d10655024e2aa81330c9a0e3c1cf80790f2a08942fb831307ba05945488a9302be07a452f80c91e6633646ad84f700261ba47838c0f214e071a030c6f70ff2104c19288d3012601841ea8857104a1f1443a810312010186049885711a61f2c3e48423094a0a3427583ed00c101ee46987f9050e1bdc209807f00f63a441fd90e10b7245c2075c8690afa3fdc03f807b1d221dfc8b884e7093a11fc232407b8826267403d40e781a2036e02a88b481a3034403c8295000e08942aa904d00263a4c06d40df8aea1e5437b87f90a161e14240848900ca214c34386890cce052c21a40db8f26121c2bb8869218640fc45386f910ba0554552820f07d60f4a068c0db000e01e406880de8133267420983250aea21a47458e4701321be43bf82390a02342c78787e281a315d424387930bbe32940cf80d111823dc48618d6d114e125c431885c81bf2e446878b6081b701e4060c5750f2a121c13485df0246067c0608d6d092e4b02068c5750bc60ca47b892b881831e542d98f711036094c3e1873281530c9420983850f2a15d44ce8e7b1f7e33dc74e84811e76206c1f686291df20f2a052cc0f1e0a1a4c6ec407980f2002c00d8043123a009a03cc00b003601640178389071e17c43b585a70ac6247453d8db9070a209448089030d0e102c40486d280d303b4209807f093a3a4202ec4131cd100be02c801b00ba13dc01784d5074e0532017c01b00b2002c1c4891d00d2009c00d802f001501a62c3839f09f61a9409984f70e82293c2ee838f191e0344782405d8036016402e814d071a00c42f9405d80d2006c0058059073e037c1c480a90f4e15d409984fb07ba01747a1838f03ea02942d3405d8dc20c4c00183dd1bc6293c7a18a911516346439481f703de29144dc89d500ba141406040698036002c2ee857500b20e7c1c4813309f61f543f484d5123a037c03480a50dfa210c2d38079044a2b1c022815125b60e8405b914708721b5a03cc1f50006059408c89a50c9224144818d0301ce1a44166858e80d3006c005805902660e243f484d501be) (ReplayFast.packedGroup 6 0x13541c780290702169c00583a51056053400381330bca007c01f84b309ee2404481816d050a1a443b18e45106d00fe0008009029a1bdc2098d750b0221fc53b885721b60fb433d401f874a002400084d5105604cc2be869510d2007c25984f70dd205b40558a4f0149007e00f803f08ba187201fc57d003e0fac026402980160004004814d000e1e6c03f841309fe11ec748401f91a615f434a82bd007e0f6a005c001001610dc00484d5071e20ac003839f026617cc11289011206465c1c2868708160e5473d8cf7019e1604014863d0c72190c25984ed0225002e0048001000e053400585750bba0a9400f8949082615d42ee819f17ce31e44b09147160a005a00fc007133a002e0008009029a010c2f940078012000402985f3003e10dc00580070dea04dc2aa839f026626741ca805900ce0f5c0318e9310d1019e067864d11be057c548889b1432098202cc99d08260c940008009104a105443f88d31a9a160403183c307da45c40798fa903a1014e003809d0015007e00380e90015001e0048001003e17cc003838f073e01641ca8067086e1b0c0678053019e1554099864d09aa0e04415813700f64ad4031405390d2234c029407b8c9a226444d8261142a325462a8a3319b2240c3a28dbb0219019e0048001003e17cc1c7800b00cb15d4004800109aa20ac2aa83250826015c74988690132391c15a91550bbe0b5a02cc0090002007c020c99d0be5007e000838f001615541cf8133003e10dc32680ff072a033c0148225004e3dd42b48105142900a61898eb0803f0a540054015881e019a000c0090002007c1b8801506de0bec4ce83a9031e2dd200ac001002a0274117801b263a4b0410188a718c9009666d8ab4802b0054003801f06de326417d401f800200a4764882512062404205868709361e0470e828902f1005622c8001800200240928121025e0054104812a8033179406b85c4802b2674004800102920104000801b002a04bc00c80588003000400a802516fe0ddc5aa919706dd0006032801f002a00045c0800902c61db40128371116201ec17d81f3020202d496081e3206a1c3445484ab0bd101ee00482e5169217540218b7680cb0094032836f003e1db4012841306e2005403f8e9119ee1a6c24e85811b9e1712032c065004a0ddc1ba836f003e0dc400a882b00021db403e8003149e22c4480890325361a3c2e786870d22102c67b85810b8a123403d407d8d2e2e4a032c065004901ee3a48743039e21e2032c36f002a00242be869515ae0abc2e780d707a1015e19285751d39009600f80251cf22fd45b5402580b2007c00a800917ea22d42e7805105c2364200fc00917a22e0c00f8024809b01ac4028142803f00245c18015009a0ddc5ac80510012007c30b404d803e22d2021c5dd05c101060288014803f00245c18bd1003e00961b78518803f002400a801f17060ddc5ac80510032006a00fc009002a01642e782e1001200941ce81c10f36007c21240258b9e0b843de4015801200940908125002a06645f54025802a00240128b7f0f4a2fac5c1403f8afa0f12012c025002a077c17d80090a3100960048015004a0ddc5ac8e2316aa2fac2e782e10d85009601f802517ea2eea012c03f002a077c02c8009000220ac6458e93081615f4748835f09da009201fc01500121082013c41300fe15f474884e7004b1be401c401581fe001c0858041133a002407f800726463cd44158c8b1202102c345868d1d2a0b143b140118c86422c46d4009804a002400a80110daa009c016c72b09720e7a013c009004a004448e802d004e006a012c04d002a002402186d5073e0dcc1ca8371007e1df40128225064a03548d0867110922fb424f927c804b01340048043004a0e7a01fc04d002a002402186d5073e0dcc1ca803f133a0892026c0150012010c1b782fb06e2001c5ba8325012e468411a8bed0dfe1252021c09d008500260048065073e00541b88037072a0dcc2d3804d002a0dc401b839f072a0dcc02b85a680cb002400a8371006e0bec026801506e200dc17d8057803617742b180891b72035c04f83b50a3a0afc087404d8ac617946dc80d7013e1cc41da4019a0be0dba004c01506e200241cf8019009a0e541b985a7061a03d42c0805700ca0c940548a4d00f6016c067805280cb00242aa8019009a015c34481330c7e0e7c00a839506e6169c2fb8a91120228640098f7501be10da02bc01506e20e7c1ca83730b4e0c3407a85810aaa04cc075874d052a10dc32682a903d2099411587e301ae17347178109020e005c2738038809b00241cf899d044a207c0124019801215541cf8015003601341ca83730b4e006434480650f42035c2ef881518be3a242ac809280330e7c00a839506e6169c06b85df1d121f8c0a080e10032199c2bc404d86e2040482b85e31cc6150402b86a3011a066c0d38131009a390202bd0570fc604044ce82310449002600a80570e12021417d808300122abc0978b7b16fe2d243d2814f0d12059c50c80c108c21bbc2b490f10c1e166408880c309f2113c2d186b308e61bb451889eb01760412004c083002a021402b885b06ee2d440958aa70d1218fc06886c308c2002451986b305b201f2041c057010a005417d80eb0afa0dc418680f50f2a035c041877f02120394083847b0072139c96080171046)) (q (ReplayFast.packedGroup 6 0x94545834b11ba18e41eb862d0c5e3e5c678402598aa00945dd8bb920423ca430d8902804b3abc0178a91143200940008c4118aa3ccc481840b081a074c73d84fd0afe27ec225821913ea123c3a58bcf174237841d682790c4e2652029c001002a0c344478547027a144c27387eb1dd24b9a017c0cd0f5a0d2c46e864d144e19441ef8f33156a026200ac845005d00360258053001a1e4c02c80830d850036000800901560dc402d831d115e02a43d186c31f6e2d545538b51168e1b8431f800d14822a2c1a58c8707ae435c0f491230e3a119c1228e93035a20940a3400d8d1218fc3708c5513d23ca43478015197214ec2bf82f513ee2654006865481570de42eb8b66815300042bd80a582024a64133858480b7000418e857d00b646b40138fb72326492403882b701c6028e34f91de80a7000418e85cf0f42035c02a8acb0abe120c260404b8096028c02988b08147012c5c88e0d171d012e02587b8801715dc005409f893615f4350832c811b00043c3831d06fa19c443a808908b202346b087108133148430586ae811b08c43f19082811300041be831d1ad2397410140798466420a024c64300f100a68a18000801700a400040098002002400583a90a9222d2005c0090112002c05886fd26160122014c127129d002e0008009013202340058009005206c4019c001063a47740194029801202640448001063a0df47db802923ba3a9401385ad026e3ecc8c9825d2491002e00080090132002c046409780020df418e80970171002e00486fd261603a4005809d8aea31c40e481091fde150a005c5770015026600080890012036418e8361009200043c08e8d18161cd204bc1270809024e00086f525450226004808900022314046c48b116902260698008810b1d9404140779d26047a036c57d0dee049c028402b80020c741be8fb70a4a0004244806f1006135c015406380021f941be83d90f260164027806300da0ff41e3927508f64b0424884c480c700041ec8059009e1e4c3f2891d103614941df822d090a0c14262850b0d710166000837d0f260c740be8174807700041be831d0aee0162004c00911661d94031803b000217941be90ad0b0200e44a481b1265e01443bf85c8807722cc03b87650012020c01d806280ef0004459876500120f6404180630046028c36188b480c722cc3b28063000200241be8041215a04dc03b406391661d940318008810700044608c9f033d018e000806107b2018c033407f80020df403e87230073000437b858100fa0df42f2809b1292013c3f7932f08f600e42e284c304d6138c36286c725824cfa03ed199000100ee09b803b081601ee000831d06fa01ac292806f09fa40d465b81091c56329c10592f08077240c65c9060804700041ec831d06fa1f9401b872303ce32042c087ef02121dfc45581b10ff200ec423872f0c6609ac011407780ee01ae000837d063a01ac1fe918f21ba0c3a03bc00106fa0c742be852500ee48b420583690efe041c270803880ef01bc37b81271f5213948a2406780020df41ec857d0f26028c856804f03ce1fbc3bf847b092600e49498733098a139c8c9888501c5013600085750099007e000824b0a3e1882001c003003d019600083d90aea0c741be8fb70a4a206c037848920ce1fbc01e84810362138c135886b258213f2031c001063a0df47db90ad0a4a1fbc8658663132213842df8b1480b33edc40d85250cc60ac2029c00117221dc43b68b6107b22e52028cea1000101362ee8721168201bc292404b80022e342eb91ad1695010e2f882fc807f000c879816921e10026004803f116600041be831d04be43ec01b81410bca035c04a82a325b6172a020c0010afa17944a4932f07a100fe8c080091166036c12f402f89d6151a016c91d000215d42ee8721129200b496084190d36360493085150cda0804924402d80021f941be85750bba1c8427e927500de078428a82eb25b500268c080010aea00242ee872112920dfc459876504be00ac2b18c79040e205400b92c303f6021a014c5750bba196c12485af0d2a25241e892530c6218bc0938e9b09ba0312013c66308d100260049180803f18fc06e401b80020ba47f3400b80020c740938f2f1f12021c95d40098002177c18e8acb01ae001c2418c5f1d1204243518537076a01da003c0010bbe0c740a080d70fc63a22001c32f00030024003800100060ea404e800a8007001c004800306e2006c00cc5dd0aea4c744a492c10406005c45380e1046e12841b68eb90b8900260008007003e00b42d3838f00121354415800700060dc448089030d0e102c00c8cf70b01007e00180010012007c0288040803f0004004814c8007000400f80030012001c04e804a803f006c0018575000e000422c90d5001700b42d3400380020e3c004814d0002002426a882b110600042aa8133001610dc326800909aa20ac0038371073e13ec2be801f044a17cc2fb8313000603fc06b8a91152628cc4808903072a1b0c50c8a5f1b762be466c86870816074c87f857f1c5e39ec4fd803901e213b427b401f800e00044ce802d004e169a005c0090002019414a85f2800f00a400f800b000e1bd43c085e5093634a461282f119fe1d7c41284850b0245c46e98f1c8053000400f800b001202742f9401f8002002426a802f0c2a1164005c0090002) (ReplayFast.packedGroup 6 0x362c02d808d0826029405680f1004633bc999803923624b9c149843f079606540774019802e0084916840b003e001c032805b0122023405280ad011e03f403c8019004603d402180eb235200e40718575022204dc9b94021803e001c032805700423a74401858122e202c4067835d14ed008e037803d0131008637b88d300da3a2c2c083fb004204342878b30802f005c00f812b00463aa409440238046005c023812500be030c065800700b2173c6f2405f808e005c039802300be0634034813880e7005c0118047000e062402f86a5032601cc02cc06501f2036433681068047005c0238125003e001c02c80770142008c73c4059802e007c02c40778cb6019407c80d9020e173c0b9404781a6011a025c1ed0caa2652023c04b002e011c0ac802d00bd01ce00b801f0046460202fc01700ed012e003886900ba001c02d8017008e05642bb886900ca00dc07c80d900ce198c04384e10115011e039805e802f005c00f80470156012c061c007016f019402d80a5011a03c42098cef0192448c1e5810f03ad02ae00b88c9000d012e025800710d20172025c0170156001c2bb8869006e012c74587a901b902ae00b8069871a001a025c57710d2014463980f70dfe055420b404781b622c2022c6fd00b6011405b40178096005c459801f008d005e458801701f6012c00f80c30d85005e45880fb005a01a4066804b003e001c4598371002e02ac02e8f1916aa355c5ab4019803e006407640fb800e21a4025805c818746041b8800480d3012c02fc00711a6017602d805d224603c2025c00700be293401b801f11621b0c2ea804b0301017e003805f082601a412c80fc80d3016c209806901f501ce2ba80070186019402d803701f20364039810b021211f4271929e80030ba4000411187920002087c5a100010436833800082171584000410986460002083c5330001041608d800080e701cc00041038276000207ec4fd000103ee1b2800081c7038c00040f989e2000207bc90d000103d62928000815b02b4000409b81360002079c82f0001017e02f800081e3435c00040af815e0002075cc9f0001039694c800081bf20440004087810e000206ece510001036e245800081b32b2c00040d584660002068c7110001033e9098000818b481400040c3847a0002060d2eb000102ee8c98000817348fc00040b5a2120002058c723000102a683f8000814b335c0004099a17a000204acfb7000102467778000811f32dc000408d86fa0002041c31d000101e61a8800080cf0d4c0004065863e000202dc3e9000100f6106800080730814000403786fe000200fc99d000d0026000857d10d20fa418f80f6800f002401e8699000d00665b1837916990026000803d00120dc401b801f00321c8c3f786f90b0201440038041007206c2003c009000e007c01e801906e204dc02d80010dea1c8c03d85810c8d016e000800906e2001c01b8019007a007c3918137000201ac292807b0fde160496086f9153500f60008019006e001c004870b007a011c24588b0807b00048cc8007006e1c2c00c801f0d8622c200fc00100120dc418e80a520650066000800906e20c747db80190a4a00f400f40438aea0b7a01ec66d0495007e0048037003200041b8831d1f6e149400f8026803300dc004803d000e0dc402380190085011e0118e2306f212c2021c01700861c2c01183710aea22c40ad805b015624d45aa85651d2500f68d68000806f00dc004837101fe011c000831d0282014c047803c808f00040048037063a0dc42ba8fb7075e2b2a01bc45900020c7407f800700120dc401b90dd030e1e6c10587fb232638ac7a49271200d00de003816101fe06042eb8616800f001c0048371008e000418e8037005a1164027808f1092128c34d82431c3e160403c4047800e00241b8804f011e090c22c88c5008e008a027c001063a02e2023c0010012001c22c837101a62314021848b09361e1c01a8e1d032216040448e050e222d845b180bf187a0232011c0a106f204aa003c0070012013c095837901420c341b88065123a02cc53d802300020c742f2804702820a8c50e40658002001c0908009009e04ac1bc80a107b2032c3b48059833222c2027c007000201648cc800101b243ec0ab800101b2006a021cb6906f22d4a011c0430001001e032800700120dc4016804100460016000807d009e00b42f28095265e3d7c03380050a36464c0d5819d0611019e00085e5012a4cbc03e804f1ebe24744fc8d8125b64b04386927508ee1fba032c00700120dc4025c91d14f636e4412890112061a1c205880913f101260a08053007b000415180b4804b2b84132400d824e15f4048869f09d60e2c2de815d02ee3b3c8d14007800200340048371000e0094257806500b21c8c0f387ef0b0200f43bf81b10ff200be3c98efe804b001c00684af0076019a00bcb6706f22d42003c00d00960024000831d0282014c1ec830d06e21e8406b8007002e01240128bbb1c1a2ee2012c0251d5e03341a58a8b13d232e4749868905ea145c5644025804a00ba029c00124ca2042017c559108a223a012c0010faa3b3c78c83fd152a28dc65c868908161acc0d4870e802f00042ef8acb0abe120c1da4007800203fc06b87a107b20c740a083710afa001c3f185cd0212005c2918559002a033402988250a7e))) (q (q (ReplayFast.packedGroup 5 0x1b0c00f82728007001c001800500023a4c03a85548007001c0018000800b001c0028001071e003402d8869001213dc00780130dd2006c003801700ca10dc70189031526102c52f813e801b001c0028001071e089400684f7001e004c00a801b80c2155200ac0070032005c37484370c9a380c4818a9314be1ed466c8279075a074c31390de801b01b4000400580760002001d04d00250006001800d000202340024003800600041868037123a020c059807d0091000e0168001802e0064003800d0712155434480230002234c1d2806500b6000c21b8281142a2a2c70187570fea039c01f400391a60052000c007001a155434480230f4e0e3c42d82250036000c2d38001000e15543448395004a2402000c08d010602a408080e5000203cc2f69379108a01e40ee802901023082001c0070032005c2aa8437010615a4344863f07121b8402a80ff0006029c1ca8a191372219c878827306360c6423687d90ba605043fa89fd00a647f429184d8803f2864001401b801a216c00f80070b4e15541c7803900360e5201cce93004b001c00b82250d1218fc41e883f004a001c00b8019107e20f41c4876b0d1218fc3708f1915222a2c52289e91e66241462982f5009615fa012c0070712005c00c87f30fea3ccc48282e30de2182c54a81af08a1007e003800d0aaa1a2400f8023800e1e2a00fc08301b21ff40378037061a0504029884509be1f3435f8024801b010400380170aaa003400f84370c9a21a402d8009000e005c032838f09ee003c009834b181e2a4c2058a5f253a0f3200fc00d10d20056060805b08263adc2a9805c801b001c00b838f071200542d3876b0aaa007c21b864d001a0d2c5488a931c8a297c167400d811a020c00680e500a64b0406f870d01a90056003801f002a0892006c8450019005600380170aaa10dc3268007002e02340418555071e0e2437080d702821f8c02985230ab20054009834b1202240c548868d081610347228e7b1b6214ec225821913ee0e6200fc083003e023404a8027017601c418580a301c5007e2bb80b9018a198c05d4019800e13ea00bc133000f001c0118039000f00f402180070032005c3b2801f00ca0234677867101a9010e01e80170e16034c00c403d800e232400cc019007a008a017c6f9005d00f600c8039810a005a00cc01721f6097c003805b003e029420981050c5224740e181971fed005e00b80231166005c0038039007a00640348020803300e42c38018807b005c003837100ca016c03380eb02e100e64598371002e001c03280a500b6206c03380eb1d1d008e003805b003e023405280ad01620ecc677402180ca) (ReplayFast.packedGroup 4 0x724002400b800204dc0008005001601ac07a8fa90445002e005800f000a001c0018019002e10dc1c4800d0b4e07242aa868903fd003e00580050c220014000857d024e023404b804f02f61a7c2de400b80160274002400b80160012006c031000900262c08050800b000c00b8001000e0024002838f1056053400684b3009a10dc88b89031522102c72280fd011e08643bf809b0d5500360008007000a0534015807e80130104002c003000e0e3c41585551d26000c0008007026e05341c7882b00d603d401380011ba601ea001c001000e1352000c00312620002001c007002e000c21b85550c9a0004002877d010600242b481a50d1200340078c3d1c06004421780bf152204d45198a190d6609cc0d48467020639fc28592cd103606c41f68184801f001c00080050efa024c3ea801d0396210c335804515c1003600280010efa024c00181a101b6203405a4009800200143be86f50afa0222002c009000a005c0038003086e000446280db187a02fc046800108b2013c06888068013001c000803502dd0016046808300021e1c3388875118a000c22c804f013e458434f80d51f91000e0698001800e0014000800300263a4c031855480070004002800300c6001c00b80190aaa1fe437b84370c861e4c949802f015e142c07080b508ce)) (q (ReplayFast.packedGroup 3 0xe046800b000a000c37a80130362001c0048235015202c2003c0bd0009000e0058007001e00640028001001a005c001822500260ec41c481b1082a023402780150a4610dc2b48643222e2a4c5458a5f0cb21ed463786910d1209dc13a84d10ef614ec22c83e1141a1c2c2a88eea802b00cc00240138022004c002808d0afa013c34f9083020202c4144401381d20012008c011000e10dc0058005000e000400c8003001e005c2be808d009e1a7c8418101072a128c2e285cf0712105430884590aaa1c2c0638e770c9a39cc6dd4011800a0234027869f1d49003e005800709ed003600580170002001c259400b8016) (ReplayFast.packedGroup 0 0x1600040028013000e008400140078006004400288c9016d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472424 : (runProg 6 (evenMask 217) (s2472424,get4 s2472424 0) p2472424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h59 h61 h63 h64 h91 h96 h100 h107 h122 h127 h188 h191
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472424 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z2784,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z876,Z3668,Z876,Z876⟩,(R u96 Z1522 96),Z2268⟩,⟨⟨(R u71 Z301 71),Z2898,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1034,Z3841,Z1034,Z1034⟩,Z1727,Z2379⟩,⟨⟨(R u107 (R u91 Z510 91) 107),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,⟨(R u96 Z1194 96),Z3968,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u6 Z1920 6),(R u121 Z2529 121)⟩,⟨⟨(R u70 Z677 70),Z3456,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u91 Z1404 91),Z4058,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u121 (R u107 Z2106 107) 121),(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2804,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z919 u27 27),Z3725,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u96 Z1614 96),Z2307⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z2940 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1065 6),Z3899,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u107 Z1786 107),(R u107 Z2421 107)⟩,⟨⟨Z555,Z3317,Z555,Z555⟩,⟨(R u121 Z1251 121),Z3988,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1952,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z727 71),Z3505,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u96 Z1420 96),Z4117,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R Z2143 u58 58),(R u100 Z2692 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2829,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z957,Z3775,Z957,Z957⟩,(R u96 Z1635 96),Z2333⟩,⟨⟨Z424,(R (R Z3100 u122 122) u123 123),Z424,Z424⟩,⟨(R u70 Z1103 70),Z3925,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1846 100),Z2465⟩,⟨⟨(R Z601 u5 5),Z3351,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1292 u58 58),Z4010,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2002 71),Z2607⟩,⟨⟨(R u96 Z784 96),Z3563,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨Z1460,Z4144,Z1460,Z1460⟩,(R u107 Z2209 107),Z2736⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2863,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z995,Z3816,Z995,Z995⟩,(R u65 Z1682 65),Z2359⟩,⟨⟨Z457,(R (R Z3183 u58 58) u61 61),Z457,Z457⟩,⟨(R u71 Z1146 71),Z3944,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1883,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z638 6),Z3390,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u91 Z1360 91),Z4034,(R u91 Z1360 91),(R u91 Z1360 91)⟩,Z2051,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z834 65),Z3609,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1491,Z4165,Z1491,Z1491⟩,(R u107 Z2252 107),Z2759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2788,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,Z3690,Z884,Z884⟩,Z1532,Z2280⟩,⟨⟨(R u71 Z309 71),Z2904,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1041,Z3868,Z1041,Z1041⟩,Z1736,(R u63 Z2385 63)⟩,⟨⟨(R u107 (R u91 Z519 91) 107),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,⟨Z1202,Z3972,Z1202,Z1202⟩,(R u6 Z1925 6),Z2541⟩,⟨⟨(R u7 Z694 7),Z3470,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u96 (R u91 Z1408 91) 96),Z4079,(R u96 (R u91 Z1408 91) 96),(R u96 (R u91 Z1408 91) 96)⟩,Z2119,Z2680⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u63 Z2808 63),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z928,Z3737,Z928,Z928⟩,(R u96 Z1619 96),Z2317⟩,⟨⟨(R u1 Z373 1),(R u121 Z2944 121),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1076 6),Z3904,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1828 100),Z2437⟩,⟨⟨Z574,Z3321,Z574,Z574⟩,⟨(R u121 (R u91 Z1258 91) 121),Z3998,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u7 Z1973 7),Z2573⟩,⟨⟨Z739,Z3512,Z739,Z739⟩,⟨Z1431,Z4121,Z1431,Z1431⟩,Z2156,Z2703⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2838,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z965,Z3782,Z965,Z965⟩,(R u96 Z1639 96),Z2339⟩,⟨⟨Z431,(R Z3104 u122 122),Z431,Z431⟩,⟨(R u7 Z1116 7),Z3929,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1850 100),Z2470⟩,⟨⟨Z612,Z3359,Z612,Z612⟩,⟨Z1303,Z4016,Z1303,Z1303⟩,Z2011,(R Z2619 u59 59)⟩,⟨⟨(R u1 Z798 1),Z3569,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1471,Z4149,Z1471,Z1471⟩,(R (R u107 Z2220 107) u123 123),Z2747⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z2881 u64 64),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1001,Z3825,Z1001,Z1001⟩,Z1698,Z2363⟩,⟨⟨Z466,Z3193,Z466,Z466⟩,⟨(R u71 Z1153 71),Z3948,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1890,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z650 6),Z3422,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R u91 Z1371 91) u123 123),Z4041,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R u57 Z2070 57),Z2649⟩,⟨⟨Z845,Z3620,Z845,Z845⟩,(R u96 Z1508 96),(R u107 Z2256 107),Z2764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2793,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,Z3703,Z894,Z894⟩,(R (R Z1555 u27 27) u32 32),(R Z2299 u61 61)⟩,⟨⟨(R u71 Z313 71),Z2909,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z3876,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1773 100),(R u63 Z2398 63)⟩,⟨⟨Z539,Z3304,Z539,Z539⟩,⟨Z1216,Z3976,Z1216,Z1216⟩,(R u70 Z1940 70),Z2548⟩,⟨⟨(R u7 Z706 7),Z3481,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u96 Z1412 96),Z4084,(R u96 Z1412 96),(R u96 Z1412 96)⟩,Z2126,Z2684⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u63 Z2815 63),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z935 91),Z3758,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u96 Z1623 96),Z2325⟩,⟨⟨(R u1 Z385 1),(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1089 70),Z3908,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1832 100),(R Z2456 u64 64)⟩,⟨⟨Z578,Z3327,Z578,Z578⟩,⟨Z1270,Z4002,Z1270,Z1270⟩,(R u7 Z1978 7),Z2586⟩,⟨⟨(R Z760 u32 32),Z3519,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1442,Z4135,Z1442,Z1442⟩,(R Z2166 u122 122),Z2719⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2853 u127 127),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z974,Z3787,Z974,Z974⟩,(R u1 Z1650 1),Z2343⟩,⟨⟨Z440,(R u121 Z3148 121),Z440,Z440⟩,⟨(R u7 Z1124 7),Z3933,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1860,Z2477⟩,⟨⟨Z619,Z3376,Z619,Z619⟩,⟨(R Z1317 u122 122),Z4024,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z2033 u36 36),Z2626⟩,⟨⟨(R u1 Z811 1),Z3583,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1478,Z4154,Z1478,Z1478⟩,Z2235,Z2751⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z2885 u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1008,Z3829,Z1008,Z1008⟩,(R Z1715 u36 36),Z2368⟩,⟨⟨Z472,Z3204,Z472,Z472⟩,⟨Z1163,Z3958,Z1163,Z1163⟩,(R Z1901 u69 69),(R u57 Z2506 57)⟩,⟨⟨(R u70 Z661 70),Z3433,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1375,Z4045,Z1375,Z1375⟩,(R u57 Z2083 57),Z2656⟩,⟨⟨Z856,Z3641,Z856,Z856⟩,Z1512,(R u100 Z2260 100),Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2800,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,Z3710,Z898,Z898⟩,(R u96 (R u91 Z1565 91) 96),Z2303⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z2927 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1056 u69 69),Z3881,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u100 Z1778 100),Z2412⟩,⟨⟨Z550,(R u96 Z3308 96),Z550,Z550⟩,⟨(R u57 Z1234 57),Z3982,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1947 70),(R Z2562 u58 58)⟩,⟨⟨(R u71 Z720 71),Z3491,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1416,Z4088,Z1416,Z1416⟩,(R Z2138 u58 58),Z2688⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u63 Z2820 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,Z3763,Z947,Z947⟩,(R u96 Z1627 96),Z2329⟩,⟨⟨(R u65 Z403 65),(R (R (R Z3078 u58 58) u64 64) u188 188),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1097 70),Z3921,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1837 100),(R Z2461 u64 64)⟩,⟨⟨Z586,Z3335,Z586,Z586⟩,⟨Z1275,Z4006,Z1275,Z1275⟩,(R u71 Z1994 71),(R Z2592 u122 122)⟩,⟨⟨Z772,Z3531,Z772,Z772⟩,⟨(R Z1453 u61 61),Z4140,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u107 Z2200 107),Z2728⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z2858 u127 127),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z978,Z3801,Z978,Z978⟩,(R u65 Z1670 65),Z2351⟩,⟨⟨Z450,Z3158,Z450,Z450⟩,⟨(R u7 Z1130 7),Z3939,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1875 u5 5),Z2485⟩,⟨⟨(R Z628 u69 69),Z3384,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1321 u122 122),Z4028,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u100 Z2043 100),Z2639⟩,⟨⟨(R u65 Z826 65),Z3593,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1486,Z4159,Z1486,Z1486⟩,(R (R Z2247 u36 36) u43 43),Z2755⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2890,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1022,Z3835,Z1022,Z1022⟩,(R u100 Z1721 100),Z2374⟩,⟨⟨(R u91 Z503 91),Z3208,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R Z1187 u32 32),Z3964,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u6 Z1912 6),(R u121 Z2522 121)⟩,⟨⟨(R u70 Z670 70),Z3443,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1395,Z4054,Z1395,Z1395⟩,(R u121 Z2098 121),Z2665⟩,⟨⟨Z868,Z3661,Z868,Z868⟩,Z1517,(R u100 Z2264 100),Z2780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2785,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z878,Z3670,Z878,Z878⟩,(R u96 Z1523 96),(R u100 Z2269 100)⟩,⟨⟨(R u71 Z302 71),Z2900,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1035,Z3854,Z1035,Z1035⟩,(R u100 Z1730 100),Z2380⟩,⟨⟨(R u91 Z512 91),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1196,Z3969,Z1196,Z1196⟩,(R u6 Z1921 6),(R u121 Z2531 121)⟩,⟨⟨(R u70 Z679 70),Z3458,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u91 Z1405 91),Z4059,(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u121 Z2107 121),Z2677⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2805,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z924 u27 27),Z3729,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u96 Z1615 96),Z2309⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z2941 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),Z3900,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u107 Z1789 107),(R Z2432 u127 127)⟩,⟨⟨Z556,Z3318,Z556,Z556⟩,⟨(R u121 Z1252 121),Z3993,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1958,Z2568⟩,⟨⟨(R u71 Z729 71),Z3506,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1421,Z4118,Z1421,Z1421⟩,Z2148,(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2833,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z959,Z3776,Z959,Z959⟩,(R u96 Z1636 96),Z2335⟩,⟨⟨Z425,(R (R Z3101 u122 122) u123 123),Z425,Z425⟩,⟨Z1105,Z3926,Z1105,Z1105⟩,(R u100 Z1847 100),Z2466⟩,⟨⟨(R Z602 u5 5),Z3352,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1293 u58 58),Z4011,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2003 71),(R Z2615 u59 59)⟩,⟨⟨Z787,Z3564,Z787,Z787⟩,⟨Z1462,Z4145,Z1462,Z1462⟩,(R u107 Z2214 107),Z2738⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2865,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z998,Z3817,Z998,Z998⟩,(R u65 Z1684 65),Z2360⟩,⟨⟨Z459,Z3186,Z459,Z459⟩,⟨(R u71 Z1148 71),Z3945,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1884,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z642 6),Z3412,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u91 Z1362 91),Z4037,(R u91 Z1362 91),(R u91 Z1362 91)⟩,(R u100 Z2054 100),(R Z2646 u123 123)⟩,⟨⟨(R u65 Z835 65),Z3610,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1499,(R u107 Z2253 107),Z2760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2790,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z886,Z3691,Z886,Z886⟩,Z1534,Z2283⟩,⟨⟨(R u71 Z310 71),Z2906,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1043,Z3873,Z1043,Z1043⟩,Z1744,(R u63 Z2390 63)⟩,⟨⟨Z527,Z3301,Z527,Z527⟩,⟨(R u96 Z1204 96),Z3973,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1926,Z2542⟩,⟨⟨(R u7 Z695 7),Z3471,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u91 Z1409 91),Z4081,(R u91 Z1409 91),(R u91 Z1409 91)⟩,Z2121,(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u63 Z2811 63),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z929 91),Z3746,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u96 Z1620 96),Z2320⟩,⟨⟨(R u1 Z376 1),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1077 6),Z3905,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1829 100),Z2439⟩,⟨⟨Z575,Z3323,Z575,Z575⟩,⟨(R u121 Z1260 121),Z3999,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1974 7),Z2579⟩,⟨⟨Z743,Z3514,Z743,Z743⟩,⟨Z1433,Z4132,Z1433,Z1433⟩,Z2158,Z2707⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2839,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z966,Z3783,Z966,Z966⟩,Z1640,Z2340⟩,⟨⟨Z433,(R u121 Z3136 121),Z433,Z433⟩,⟨(R u7 Z1118 7),Z3930,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1851 100),Z2471⟩,⟨⟨Z613,Z3372,Z613,Z613⟩,⟨Z1307,Z4018,Z1307,Z1307⟩,Z2013,(R Z2620 u59 59)⟩,⟨⟨(R u1 Z802 1),Z3570,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1475,Z4150,Z1475,Z1475⟩,(R (R u107 Z2221 107) u123 123),Z2748⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2882,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1002,Z3826,Z1002,Z1002⟩,Z1699,Z2365⟩,⟨⟨Z468,Z3194,Z468,Z468⟩,⟨(R u71 Z1155 71),Z3951,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1892,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z651 6),Z3425,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R u91 Z1372 91) u123 123),Z4042,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R u57 Z2072 57),Z2651⟩,⟨⟨Z847,Z3632,Z847,Z847⟩,(R u96 Z1509 96),(R u107 (R u100 Z2257 100) 107),Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,Z3706,Z895,Z895⟩,(R u96 (R u91 Z1561 91) 96),(R Z2300 u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2910,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1053 u69 69),Z3877,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u107 (R u100 Z1774 100) 107),(R Z2404 u43 43)⟩,⟨⟨Z542,(R u96 Z3305 96),Z542,Z542⟩,⟨(R u57 Z1223 57),Z3979,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1941 70),Z2554⟩,⟨⟨Z709,Z3483,Z709,Z709⟩,⟨(R u96 Z1413 96),Z4085,(R u96 Z1413 96),(R u96 Z1413 96)⟩,Z2128,(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u63 Z2817 63),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,Z3759,Z937,Z937⟩,(R u96 Z1624 96),Z2326⟩,⟨⟨(R u1 Z386 1),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1091 70),Z3912,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1833 100),(R Z2458 u64 64)⟩,⟨⟨Z579,Z3328,Z579,Z579⟩,⟨Z1271,Z4003,Z1271,Z1271⟩,(R u71 Z1988 71),(R Z2588 u122 122)⟩,⟨⟨(R Z763 u32 32),Z3521,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨(R Z1450 u61 61),Z4136,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2167 u122 122),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2854 u127 127),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z975,Z3789,Z975,Z975⟩,(R u1 Z1653 1),Z2345⟩,⟨⟨Z442,(R u121 Z3149 121),Z442,Z442⟩,⟨(R u7 Z1126 7),Z3934,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1866,Z2482⟩,⟨⟨Z622,Z3378,Z622,Z622⟩,⟨(R Z1318 u122 122),Z4025,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z2034 u36 36),Z2627⟩,⟨⟨Z814,Z3585,Z814,Z814⟩,⟨Z1479,Z4155,Z1479,Z1479⟩,Z2236,Z2752⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2887,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1009,Z3830,Z1009,Z1009⟩,(R Z1716 u36 36),Z2369⟩,⟨⟨Z473,(R Z3205 u122 122),Z473,Z473⟩,⟨Z1170,Z3961,Z1170,Z1170⟩,(R Z1903 u69 69),Z2511⟩,⟨⟨(R u70 Z664 70),Z3434,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1389,Z4046,Z1389,Z1389⟩,(R Z2086 u43 43),Z2658⟩,⟨⟨Z858,Z3644,Z858,Z858⟩,Z1513,Z2261,Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2801,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z902,Z3712,Z902,Z902⟩,(R u96 (R u91 Z1566 91) 96),Z2304⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z2928 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,Z3896,Z1057,Z1057⟩,(R u107 (R u100 Z1780 100) 107),(R u107 Z2413 107)⟩,⟨⟨Z551,(R u96 Z3309 96),Z551,Z551⟩,⟨(R u57 Z1235 57),Z3983,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1949 70),(R Z2563 u58 58)⟩,⟨⟨(R u71 Z721 71),Z3495,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1417,Z4114,Z1417,Z1417⟩,(R Z2140 u58 58),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u63 Z2821 63),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,Z3767,Z951,Z951⟩,(R u96 Z1628 96),Z2330⟩,⟨⟨(R u65 Z405 65),Z3095,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1099 70),Z3922,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1839 100),Z2462⟩,⟨⟨Z590,Z3337,Z590,Z590⟩,⟨Z1277,Z4007,Z1277,Z1277⟩,(R u71 Z1997 71),(R Z2593 u122 122)⟩,⟨⟨(R u96 Z775 96),Z3546,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨(R Z1454 u61 61),Z4141,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u107 Z2201 107),Z2729⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2859,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z989,Z3803,Z989,Z989⟩,(R u65 Z1673 65),Z2356⟩,⟨⟨Z451,(R (R (R Z3179 u58 58) u61 61) u64 64),Z451,Z451⟩,⟨(R u71 Z1139 71),Z3940,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1879,Z2486⟩,⟨⟨(R Z630 u69 69),Z3385,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u91 Z1351 91),Z4029,(R u91 Z1351 91),(R u91 Z1351 91)⟩,Z2045,(R Z2641 u123 123)⟩,⟨⟨(R u65 Z828 65),Z3595,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1487,Z4160,Z1487,Z1487⟩,(R (R Z2248 u36 36) u43 43),Z2756⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2892,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1025 u5 5),Z3837,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1722 100),Z2376⟩,⟨⟨(R u107 Z504 107),(R Z3209 u122 122),(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R Z1189 u32 32),Z3965,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u6 Z1914 6),(R u121 Z2523 121)⟩,⟨⟨(R u70 Z673 70),Z3445,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1400 u27 27) u32 32),Z4055,(R (R Z1400 u27 27) u32 32),(R (R Z1400 u27 27) u32 32)⟩,(R u121 Z2100 121),(R Z2668 u36 36)⟩,⟨⟨Z872,Z3663,Z872,Z872⟩,(R u96 Z1518 96),Z2265,Z2781⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2786,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z880,Z3675,Z880,Z880⟩,Z1525,Z2276⟩,⟨⟨(R u71 Z303 71),Z2901,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1037,Z3861,Z1037,Z1037⟩,(R u100 Z1731 100),Z2381⟩,⟨⟨(R u107 Z513 107),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u96 Z1198 96),Z3970,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u6 Z1923 6),(R u121 Z2532 121)⟩,⟨⟨Z682,Z3462,Z682,Z682⟩,⟨(R u96 (R u91 Z1406 91) 96),Z4060,(R u96 (R u91 Z1406 91) 96),(R u96 (R u91 Z1406 91) 96)⟩,(R u121 Z2109 121),Z2678⟩⟩,⟨⟨⟨Z35,Z2806,Z35,Z35⟩,⟨Z925,Z3733,Z925,Z925⟩,(R u96 Z1616 96),Z2311⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z2942 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1073 6),Z3902,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1826 100),Z2435⟩,⟨⟨Z560,Z3319,Z560,Z560⟩,⟨(R u121 (R u91 Z1255 91) 121),Z3994,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u7 Z1967 7),Z2570⟩,⟨⟨(R u71 Z730 71),Z3509,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1428,Z4119,Z1428,Z1428⟩,Z2150,Z2695⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2835,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z962,Z3778,Z962,Z962⟩,(R u96 Z1637 96),Z2336⟩,⟨⟨Z427,(R (R Z3102 u122 122) u123 123),Z427,Z427⟩,⟨Z1110,Z3927,Z1110,Z1110⟩,(R u100 Z1848 100),Z2468⟩,⟨⟨Z609,Z3353,Z609,Z609⟩,⟨(R Z1294 u58 58),Z4012,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2004 71),(R Z2616 u59 59)⟩,⟨⟨Z792,Z3566,Z792,Z792⟩,⟨Z1465,Z4147,Z1465,Z1465⟩,(R (R u107 Z2217 107) u123 123),Z2742⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2869,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z999,Z3823,Z999,Z999⟩,Z1687,Z2361⟩,⟨⟨Z460,Z3187,Z460,Z460⟩,⟨(R u71 Z1150 71),Z3946,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1886,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z644 6),Z3415,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u91 Z1365 91),Z4039,(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z2061,Z2647⟩,⟨⟨(R u65 Z837 65),Z3611,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1500,(R u107 (R u100 Z2254 100) 107),Z2761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2791,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z889,Z3696,Z889,Z889⟩,(R u63 Z1549 63),Z2287⟩,⟨⟨(R u71 Z311 71),Z2907,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1045,Z3874,Z1045,Z1045⟩,Z1746,(R u63 Z2392 63)⟩,⟨⟨Z537,Z3302,Z537,Z537⟩,⟨(R u96 Z1207 96),Z3974,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u70 Z1935 70),Z2544⟩,⟨⟨(R u7 Z700 7),Z3472,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u91 Z1410 91),Z4082,(R u91 Z1410 91),(R u91 Z1410 91)⟩,Z2122,Z2682⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2813,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z931,Z3756,Z931,Z931⟩,(R u96 Z1621 96),Z2323⟩,⟨⟨(R u1 Z377 1),Z3052,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1079,Z3906,Z1079,Z1079⟩,(R u100 Z1830 100),Z2440⟩,⟨⟨Z576,Z3324,Z576,Z576⟩,⟨(R u121 Z1261 121),Z4000,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1976 7),Z2580⟩,⟨⟨Z746,Z3515,Z746,Z746⟩,⟨Z1439,Z4133,Z1439,Z1439⟩,Z2161,Z2712⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2844,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z972,Z3784,Z972,Z972⟩,(R u1 Z1644 1),Z2341⟩,⟨⟨Z434,(R u121 Z3137 121),Z434,Z434⟩,⟨(R u7 Z1120 7),Z3931,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1852,Z2474⟩,⟨⟨Z616,Z3373,Z616,Z616⟩,⟨Z1312,Z4021,Z1312,Z1312⟩,Z2019,Z2623⟩,⟨⟨(R u1 Z804 1),Z3581,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1476,Z4151,Z1476,Z1476⟩,(R (R u107 Z2222 107) u123 123),Z2749⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z2883 u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1003,Z3827,Z1003,Z1003⟩,Z1701,Z2366⟩,⟨⟨Z469,Z3198,Z469,Z469⟩,⟨(R u71 Z1156 71),Z3952,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1895,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z653 6),Z3427,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4043,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u57 Z2074 57),Z2652⟩,⟨⟨Z849,Z3633,Z849,Z849⟩,(R u96 Z1510 96),(R u107 (R u100 Z2258 100) 107),Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2796,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z896,Z3707,Z896,Z896⟩,(R u96 Z1562 96),(R Z2301 u61 61)⟩,⟨⟨Z315,Z2911,Z315,Z315⟩,⟨(R Z1054 u69 69),Z3878,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u100 Z1775 100),(R u107 Z2409 107)⟩,⟨⟨Z545,(R u96 Z3306 96),Z545,Z545⟩,⟨(R u57 Z1225 57),Z3980,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1944 70),Z2557⟩,⟨⟨(R u71 Z714 71),Z3486,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u96 Z1414 96),Z4086,(R u96 Z1414 96),(R u96 Z1414 96)⟩,Z2130,Z2686⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2818,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z939 91),Z3760,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u96 Z1625 96),Z2327⟩,⟨⟨(R u65 Z396 65),(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1093 70),Z3917,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1834 100),(R Z2459 u64 64)⟩,⟨⟨Z580,Z3331,Z580,Z580⟩,⟨Z1272,Z4004,Z1272,Z1272⟩,(R u71 Z1991 71),(R Z2589 u122 122)⟩,⟨⟨(R u96 Z768 96),Z3522,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨(R Z1451 u61 61),Z4137,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R Z2168 u122 122),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z2856 u127 127),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z976,Z3792,Z976,Z976⟩,(R u1 Z1655 1),Z2346⟩,⟨⟨Z443,(R u121 Z3150 121),Z443,Z443⟩,⟨(R u7 Z1127 7),Z3935,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1869,Z2483⟩,⟨⟨Z625,Z3380,Z625,Z625⟩,⟨(R Z1319 u122 122),Z4026,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u100 Z2038 100),Z2632⟩,⟨⟨(R u65 Z821 65),Z3589,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1480,Z4156,Z1480,Z1480⟩,Z2239,Z2753⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2888,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1013,Z3832,Z1013,Z1013⟩,(R Z1717 u36 36),Z2371⟩,⟨⟨Z474,(R Z3206 u122 122),Z474,Z474⟩,⟨Z1176,Z3962,Z1176,Z1176⟩,Z1905,(R u121 Z2516 121)⟩,⟨⟨(R u70 Z667 70),Z3437,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1390,Z4049,Z1390,Z1390⟩,(R u121 (R u107 Z2093 107) 121),Z2660⟩,⟨⟨Z860,Z3645,Z860,Z860⟩,Z1514,Z2262,Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2802,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,Z3713,Z905,Z905⟩,(R u91 Z1571 91),Z2305⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1060 6),Z3897,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u107 Z1783 107),(R u107 Z2415 107)⟩,⟨⟨Z552,(R u96 Z3310 96),Z552,Z552⟩,⟨(R u121 (R u91 Z1246 91) 121),Z3984,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u70 Z1950 70),(R Z2565 u58 58)⟩,⟨⟨(R u71 Z723 71),Z3500,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u96 Z1418 96),Z4115,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R Z2141 u58 58),(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u63 Z2823 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z953,Z3773,Z953,Z953⟩,(R u96 Z1629 96),Z2331⟩,⟨⟨Z417,Z3096,Z417,Z417⟩,⟨(R u70 Z1100 70),Z3923,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1842 100),Z2463⟩,⟨⟨Z596,Z3339,Z596,Z596⟩,⟨Z1283,Z4008,Z1283,Z1283⟩,(R u71 Z1999 71),Z2594⟩,⟨⟨(R u96 Z777 96),Z3547,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨Z1455,Z4142,Z1455,Z1455⟩,(R u107 Z2203 107),Z2730⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2860,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z990,Z3805,Z990,Z990⟩,(R u65 Z1676 65),Z2357⟩,⟨⟨Z453,(R (R (R Z3180 u58 58) u61 61) u64 64),Z453,Z453⟩,⟨(R u71 Z1142 71),Z3942,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1880,Z2487⟩,⟨⟨Z633,Z3386,Z633,Z633⟩,⟨(R u91 Z1353 91),Z4030,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u100 Z2048 100),(R Z2642 u123 123)⟩,⟨⟨(R u65 Z830 65),Z3596,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1488,Z4162,Z1488,Z1488⟩,(R u107 Z2250 107),Z2757⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2896,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1027 u5 5),Z3839,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1724,Z2377⟩,⟨⟨(R u91 Z506 91),(R Z3210 u122 122),(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u96 Z1191 96),Z3966,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u6 Z1915 6),(R u121 Z2525 121)⟩,⟨⟨(R u70 Z674 70),Z3446,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u96 (R u91 Z1402 91) 96),Z4056,(R u96 (R u91 Z1402 91) 96),(R u96 (R u91 Z1402 91) 96)⟩,(R u121 (R u107 Z2102 107) 121),Z2674⟩,⟨⟨Z873,Z3665,Z873,Z873⟩,(R u96 Z1519 96),(R u100 Z2266 100),Z2782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2787,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z882,Z3689,Z882,Z882⟩,Z1526,Z2278⟩,⟨⟨(R u71 Z308 71),Z2903,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1039,Z3866,Z1039,Z1039⟩,(R u100 Z1733 100),Z2382⟩,⟨⟨(R u107 (R u91 Z516 91) 107),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,⟨(R u96 Z1200 96),Z3971,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u6 Z1924 6),Z2537⟩,⟨⟨Z686,Z3469,Z686,Z686⟩,⟨(R u96 (R u91 Z1407 91) 96),Z4061,(R u96 (R u91 Z1407 91) 96),(R u96 (R u91 Z1407 91) 96)⟩,Z2117,(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2807,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z926 91),Z3735,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u96 Z1617 96),Z2315⟩,⟨⟨Z368,(R u121 Z2943 121),Z368,Z368⟩,⟨(R u6 Z1074 6),Z3903,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1827 100),Z2436⟩,⟨⟨Z561,Z3320,Z561,Z561⟩,⟨(R u121 (R u91 Z1257 91) 121),Z3997,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u7 Z1968 7),Z2571⟩,⟨⟨(R u71 Z732 71),Z3510,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1430,Z4120,Z1430,Z1430⟩,Z2154,Z2700⟩⟩,⟨⟨⟨Z141,Z2836,Z141,Z141⟩,⟨Z963,Z3780,Z963,Z963⟩,(R u96 Z1638 96),Z2337⟩,⟨⟨Z428,(R Z3103 u123 123),Z428,Z428⟩,⟨(R u7 Z1113 7),Z3928,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1849 100),Z2469⟩,⟨⟨Z610,Z3357,Z610,Z610⟩,⟨(R Z1295 u58 58),Z4015,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2005,(R Z2618 u59 59)⟩,⟨⟨(R u1 Z795 1),Z3568,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1466,Z4148,Z1466,Z1466⟩,(R (R u107 Z2219 107) u123 123),Z2745⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z2880 u64 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1000,Z3824,Z1000,Z1000⟩,Z1693,Z2362⟩,⟨⟨Z463,Z3192,Z463,Z463⟩,⟨(R u71 Z1152 71),Z3947,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1889,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z647 6),Z3417,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R u91 Z1370 91) u123 123),Z4040,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,Z2064,Z2648⟩,⟨⟨Z840,Z3613,Z840,Z840⟩,(R Z1502 u32 32),(R u107 Z2255 107),Z2762⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2792,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z892,Z3701,Z892,Z892⟩,(R u63 Z1550 63),(R Z2297 u61 61)⟩,⟨⟨(R u71 Z312 71),Z2908,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1048,Z3875,Z1048,Z1048⟩,(R (R Z1768 u36 36) u43 43),(R u63 Z2396 63)⟩,⟨⟨Z538,(R u96 Z3303 96),Z538,Z538⟩,⟨Z1212,Z3975,Z1212,Z1212⟩,(R u70 Z1938 70),Z2547⟩,⟨⟨(R u7 Z701 7),Z3477,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u91 Z1411 91),Z4083,(R u91 Z1411 91),(R u91 Z1411 91)⟩,Z2124,(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u63 Z2814 63),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z933 91),Z3757,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u96 Z1622 96),Z2324⟩,⟨⟨(R u1 Z379 1),Z3072,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),Z3907,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1831 100),Z2444⟩,⟨⟨Z577,Z3325,Z577,Z577⟩,⟨Z1269,Z4001,Z1269,Z1269⟩,(R u7 Z1977 7),Z2583⟩,⟨⟨Z752,Z3517,Z752,Z752⟩,⟨Z1440,Z4134,Z1440,Z1440⟩,(R Z2164 u122 122),Z2713⟩⟩,⟨⟨⟨Z188,Z2845,Z188,Z188⟩,⟨Z973,Z3786,Z973,Z973⟩,(R u1 Z1647 1),Z2342⟩,⟨⟨Z437,(R u121 Z3138 121),Z437,Z437⟩,⟨(R u7 Z1122 7),Z3932,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1858,Z2476⟩,⟨⟨Z618,Z3375,Z618,Z618⟩,⟨Z1316,Z4023,Z1316,Z1316⟩,Z2025,Z2624⟩,⟨⟨(R u1 Z808 1),Z3582,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1477,Z4153,Z1477,Z1477⟩,Z2223,Z2750⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2884 u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1004,Z3828,Z1004,Z1004⟩,Z1710,Z2367⟩,⟨⟨Z471,Z3200,Z471,Z471⟩,⟨Z1158,Z3957,Z1158,Z1158⟩,(R Z1900 u69 69),(R u57 Z2505 57)⟩,⟨⟨Z656,Z3432,Z656,Z656⟩,⟨(R (R u91 Z1374 91) u123 123),Z4044,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R u57 Z2081 57),Z2654⟩,⟨⟨Z854,Z3635,Z854,Z854⟩,(R u96 Z1511 96),(R u107 Z2259 107),Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2797,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,Z3708,Z897,Z897⟩,(R u96 Z1563 96),(R Z2302 u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z2926 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1055 u69 69),Z3879,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u107 (R u100 Z1777 100) 107),Z2410⟩,⟨⟨Z549,Z3307,Z549,Z549⟩,⟨(R u57 Z1226 57),Z3981,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1946 70),Z2560⟩,⟨⟨(R u71 Z717 71),Z3489,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1415,Z4087,Z1415,Z1415⟩,Z2132,(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2819,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z942 91),Z3762,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u96 Z1626 96),Z2328⟩,⟨⟨(R u65 Z399 65),(R (R (R Z3076 u58 58) u59 59) u188 188),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),Z3918,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1835 100),(R Z2460 u64 64)⟩,⟨⟨Z584,Z3333,Z584,Z584⟩,⟨Z1274,Z4005,Z1274,Z1274⟩,(R u71 Z1993 71),(R Z2591 u122 122)⟩,⟨⟨(R u96 Z771 96),Z3524,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨(R Z1452 u61 61),Z4138,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R Z2169 u122 122),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z2857 u127 127),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z977,Z3799,Z977,Z977⟩,(R u1 Z1659 1),Z2348⟩,⟨⟨Z448,(R Z3155 u127 127),Z448,Z448⟩,⟨(R u7 Z1129 7),Z3936,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1874 u5 5),Z2484⟩,⟨⟨(R Z627 u69 69),Z3382,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1320 u122 122),Z4027,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u100 Z2042 100),Z2633⟩,⟨⟨(R u65 Z824 65),Z3591,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1481,Z4158,Z1481,Z1481⟩,Z2242,Z2754⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2889,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1019,Z3833,Z1019,Z1019⟩,(R u100 Z1720 100),Z2372⟩,⟨⟨(R (R Z500 u27 27) u43 43),(R Z3207 u122 122),(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,⟨(R Z1184 u32 32),Z3963,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u6 Z1909 6),(R u121 Z2519 121)⟩,⟨⟨(R u70 Z668 70),Z3441,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1391,Z4052,Z1391,Z1391⟩,(R u121 Z2096 121),Z2662⟩,⟨⟨Z863,Z3651,Z863,Z863⟩,Z1516,(R u100 Z2263 100),Z2776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2803,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z911,Z3715,Z911,Z911⟩,(R u91 Z1572 91),Z2306⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z2939 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),Z3898,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1784,(R u107 Z2419 107)⟩,⟨⟨Z553,(R Z3311 u127 127),Z553,Z553⟩,⟨(R u121 Z1249 121),Z3987,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1951 70),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z726 71),Z3501,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u96 Z1419 96),Z4116,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R Z2142 u58 58),Z2691⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u63 Z2824 63),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z956,Z3774,Z956,Z956⟩,(R u96 Z1634 96),Z2332⟩,⟨⟨Z421,(R (R Z3099 u122 122) u123 123),Z421,Z421⟩,⟨(R u70 Z1102 70),Z3924,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1844 100),Z2464⟩,⟨⟨Z599,Z3341,Z599,Z599⟩,⟨(R Z1291 u58 58),Z4009,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2000 71),Z2595⟩,⟨⟨(R u96 Z781 96),Z3550,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨Z1459,Z4143,Z1459,Z1459⟩,(R u107 Z2205 107),Z2732⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2862,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z993,Z3806,Z993,Z993⟩,(R u65 Z1679 65),Z2358⟩,⟨⟨Z454,(R (R (R Z3181 u58 58) u61 61) u64 64),Z454,Z454⟩,⟨(R u71 Z1144 71),Z3943,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1881,Z2488⟩,⟨⟨(R u6 Z635 6),Z3388,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u91 Z1356 91),Z4032,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u100 Z2049 100),(R Z2644 u123 123)⟩,⟨⟨(R u65 Z832 65),Z3602,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1490,Z4163,Z1490,Z1490⟩,(R u107 (R u100 Z2251 100) 107),Z2758⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2897,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1032,Z3840,Z1032,Z1032⟩,Z1725,Z2378⟩,⟨⟨(R u107 Z507 107),(R u63 Z3231 63),(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1193,Z3967,Z1193,Z1193⟩,(R u6 Z1918 6),(R u121 Z2528 121)⟩,⟨⟨(R u70 Z676 70),Z3454,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u91 Z1403 91),Z4057,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u121 (R u107 Z2104 107) 121),Z2675⟩,⟨⟨Z875,Z3666,Z875,Z875⟩,(R u96 Z1520 96),(R u100 Z2267 100),Z2783⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472424 ok2472424)
