import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s2472829 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 25636356158) (lf 155655) (lf 155655)) (node (lf 31338833174565) (lf 15301640199) (lf 31338833174565) (lf 31338833174565)) (lf 141300197744825) (lf 6510338081)) (node (node (lf 1433745) (lf 3522851) (lf 1433745) (lf 1433745)) (node (lf 15906250925) (lf 138550545711156) (lf 15906250925) (lf 15906250925)) (lf 5436416009) (lf 62129454243913)) (node (node (lf 50031738707987) (lf 3342673) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363446580124630417428) (lf 136355548954736) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449747535) (lf 62129722712141)) (node (node (lf 15100813471) (lf 3391869) (lf 15100813471) (lf 15100813471)) (lf 68723839311931) (lf 189124053827656) (lf 62129856946225))) (node (node (node (lf 1089541) (lf 1157563658807279808) (lf 1089541) (lf 1089541)) (node (lf 128105521160359) (lf 1490961) (lf 128105521160359) (lf 128105521160359)) (lf 5033730115) (lf 6913040483)) (node (node (lf 1712273) (lf 3260715) (lf 1712273) (lf 1712273)) (node (lf 11879702699) (lf 125356808634426) (lf 11879702699) (lf 11879702699)) (lf 1044949476249731208) (lf 136904835916005)) (node (node (lf 1286173) (lf 3408225) (lf 1286173) (lf 1286173)) (lf 1515577) (lf 8781650092566125297862) (lf 132507057873125)) (node (node (lf 11476967587) (lf 1089553) (lf 11476967587) (lf 11476967587)) (lf 106115557187741) (lf 122060556427466) (lf 141303419347153))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 58827831894059) (lf 15704342545) (lf 58827831894059) (lf 58827831894059)) (lf 97926681079912863791333380) (lf 13134568224772871192612)) (node (node (lf 10537312403) (lf 3277113) (lf 10537312403) (lf 10537312403)) (node (lf 62126769446957) (lf 123158724870216) (lf 62126769446957) (lf 62126769446957)) (lf 129206509461699) (lf 136905372803241)) (node (node (lf 10805813397) (lf 3391851) (lf 10805813397) (lf 10805813397)) (lf 106115288703145) (lf 132505178579145) (lf 9298226494919463764140)) (node (node (lf 99517413499043) (lf 15033475168) (lf 99517413499043) (lf 99517413499043)) (lf 9298010295745849426076) (lf 6510321693) (lf 2040037))) (node (node (node (lf 1286277) (lf 3490067) (lf 1286277) (lf 1286277)) (node (lf 1417261) (lf 126455112319016) (lf 1417261) (lf 1417261)) (lf 113812943986883) (lf 131407277777095)) (node (node (lf 10805764245) (lf 3522881) (lf 10805764245) (lf 10805764245)) (node (lf 8855234388183685070992) (lf 128657893703776) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315628109) (lf 13355938164705535475786)) (node (node (lf 12819112095) (lf 3391859) (lf 12819112095) (lf 12819112095)) (lf 34638576115739) (lf 5570600981) (lf 7449927759)) (node (node (lf 100616656707747) (lf 11274616839) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309471) (lf 6510338127) (lf 208915598639164)))) (node (node (node (node (lf 548899) (lf 141304224751841) (lf 548899) (lf 548899)) (node (lf 57728186064937) (lf 15704342535) (lf 57728186064937) (lf 57728186064937)) (lf 106115557171377) (lf 123710025212065)) (node (node (lf 1695879) (lf 3326245) (lf 1695879) (lf 1695879)) (node (lf 8707709976289488486564) (lf 14631223386) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 110514274869385) (lf 57731273269289)) (node (node (lf 87421711769747) (lf 3473749) (lf 87421711769747) (lf 87421711769747)) (lf 103915996881045) (lf 6375989319) (lf 59930565189677)) (node (node (lf 123708011454621) (lf 3506557) (lf 123708011454621) (lf 123708011454621)) (lf 68723570860077) (lf 51133398278171) (lf 111225344864161882050265136))) (node (node (node (lf 565253) (lf 3195139) (lf 565253) (lf 565253)) (node (lf 128105521160357) (lf 12885426193) (lf 128105521160357) (lf 128105521160357)) (lf 5570650179) (lf 7181492323)) (node (node (lf 3422773267) (lf 3309873) (lf 3422773267) (lf 3422773267)) (node (lf 11745452199) (lf 136351925076026) (lf 11745452199) (lf 11745452199)) (lf 58829174300739) (lf 132506789404873)) (node (node (lf 6241361947) (lf 3375461) (lf 6241361947) (lf 6241361947)) (lf 66524816023593) (lf 62127843418185) (lf 130307900350669)) (node (node (lf 29139809902627) (lf 12080021509) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021045) (lf 122060489179290) (lf 132506789224625))) (node (node (node (lf 7379454313395251101828) (lf 3178765) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816082665643) (lf 16643981329) (lf 102816082665643) (lf 102816082665643)) (lf 125907840344261) (lf 15638241477)) (node (node (lf 810733704834072708) (lf 3473723) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 91882494649641645491191824) (lf 131954818023496) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1053955576194228418) (lf 9150666052579048063144)) (node (node (lf 14832345237) (lf 3178861) (lf 14832345237) (lf 14832345237)) (lf 16711622837) (lf 8855378520966094717072) (lf 7584211051)) (node (node (lf 125906229469349) (lf 15436128358) (lf 125906229469349) (lf 125906229469349)) (lf 4362592315) (lf 123709890977997) (lf 1876149))) (node (node (node (lf 1679533) (lf 3162395) (lf 1679533) (lf 1679533)) (node (lf 3288703013) (lf 138549740404776) (lf 3288703013) (lf 3288703013)) (lf 127007486189767) (lf 130857454854342)) (node (node (lf 12416360585) (lf 3195205) (lf 12416360585) (lf 12416360585)) (node (lf 3557187603) (lf 126459138850916) (lf 3557187603) (lf 3557187603)) (lf 15906480331) (lf 131407546245323)) (node (node (lf 14966579355) (lf 3539315) (lf 14966579355) (lf 14966579355)) (lf 11584825526706189451290) (lf 6241689621) (lf 132507192090831)) (node (node (lf 127005875314855) (lf 1490951) (lf 127005875314855) (lf 127005875314855)) (lf 864796144030826654) (lf 12913153249393756454942) (lf 17249050813)))) (node (node (node (node (lf 1597573) (lf 141304224555201) (lf 1597573) (lf 1597573)) (node (lf 89464347826474012186542088) (lf 16643981319) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 7121298999747529801888) (lf 123709890896033)) (node (node (lf 927837191354318982) (lf 3326247) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228259887) (lf 15704965226) (lf 4228259887) (lf 4228259887)) (lf 128107132035269) (lf 66527500738633)) (node (node (lf 120407060603027) (lf 3359067) (lf 120407060603027) (lf 120407060603027)) (lf 105015777091751) (lf 14966989007) (lf 62129722662989)) (node (node (lf 2885984291) (lf 3408255) (lf 2885984291) (lf 2885984291)) (lf 68723839311925) (lf 12765570287955625000986) (lf 141303419363565))) (node (node (node (lf 1613957) (lf 3293443) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034123428) (lf 14630469649) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 106993846205060452603936802)) (node (node (lf 10403094675) (lf 3277107) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 123158187999296) (lf 16040452263) (lf 16040452263)) (lf 12175328513094859710530) (lf 128108608430249)) (node (node (lf 4093878293) (lf 3506533) (lf 4093878293) (lf 4093878293)) (lf 12416639157) (lf 101553901283135817486237712) (lf 132507057823949)) (node (node (lf 55528357437477) (lf 12482723845) (lf 55528357437477) (lf 55528357437477)) (lf 106115557138589) (lf 53332555816989) (lf 9445818464107209818288))) (node (node (node (lf 368645) (lf 3293453) (lf 368645) (lf 368645)) (node (lf 129205167038635) (lf 98967321215016) (lf 129205167038635) (lf 129205167038635)) (lf 1026932878448541828) (lf 1062977070777794724)) (node (node (lf 12282159251) (lf 3211583) (lf 12282159251) (lf 12282159251)) (node (lf 106114751783081) (lf 125358956118106) (lf 106114751783081) (lf 106114751783081)) (lf 5167996997) (lf 9150666052578913616040)) (node (node (lf 2214846491) (lf 3309935) (lf 2214846491) (lf 2214846491)) (lf 16711622825) (lf 680003) (lf 62129856897071)) (node (node (lf 8412526040113556504708) (lf 16107217008) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228341791) (lf 139103053766813) (lf 17249018089))) (node (node (node (lf 647185) (lf 3391773) (lf 647185) (lf 647185)) (node (lf 7315234853) (lf 109963242962996) (lf 7315234853) (lf 7315234853)) (lf 15503777987) (lf 1071984270166769830)) (node (node (lf 101165808402580) (lf 3490121) (lf 101165808402580) (lf 101165808402580)) (node (lf 1482805) (lf 138553766936676) (lf 1482805) (lf 1482805)) (lf 14832738501) (lf 130857723322570)) (node (node (lf 8191210140627843104918) (lf 3424633) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911211163) (lf 1818774) (lf 131407411994831)) (node (node (lf 127005875364007) (lf 12885426183) (lf 127005875364007) (lf 127005875364007)) (lf 11806208975238779568176) (lf 15101321423) (lf 16980484317)))) (node (node (node (node (lf 1335443) (lf 141303419248833) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 11274616849) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933327044768) (lf 1153045214564941984)) (node (node (lf 663569) (lf 3522857) (lf 663569) (lf 663569)) (node (lf 7449468971) (lf 105565599039546) (lf 7449468971) (lf 7449468971)) (lf 936859236700815496) (lf 66528037642281)) (node (node (lf 120409073901723) (lf 3162463) (lf 120409073901723) (lf 120409073901723)) (lf 104465954168982) (lf 16040714443) (lf 68726792429645)) (node (node (lf 3422904355) (lf 3539327) (lf 3422904355) (lf 3422904355)) (lf 68723570810909) (lf 122610379350219) (lf 132507192074417))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 8560118009301034107016) (lf 15301640209) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6778560579) (lf 59930162274341)) (node (node (lf 1946329107) (lf 3473717) (lf 1946329107) (lf 1946329107)) (node (lf 35737416622121) (lf 131954281152576) (lf 35737416622121) (lf 35737416622121)) (lf 120410282221763) (lf 136904835899593)) (node (node (lf 10805813403) (lf 3424615) (lf 10805813403) (lf 10805813403)) (lf 136902151184567) (lf 123709085573321) (lf 139104127590605)) (node (node (lf 88255274378863047984037892) (lf 13422862408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971869) (lf 68725718605901) (lf 811059))) (node (node (node (lf 9887797121271134814212) (lf 3244303) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167022243) (lf 109962437656616) (lf 129205167022243) (lf 129205167022243)) (lf 56630151028807) (lf 13208364209916567371814)) (node (node (lf 1499287) (lf 3375425) (lf 1499287) (lf 1499287)) (node (lf 132503030833321) (lf 136354072559706) (lf 132503030833321) (lf 132503030833321)) (lf 6241787981) (lf 59930565173323)) (node (node (lf 6375596059) (lf 3441009) (lf 6375596059) (lf 6375596059)) (lf 34638710399019) (lf 680005) (lf 61030076833871)) (node (node (lf 56628003282983) (lf 16912523388) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405471) (lf 1135028616763637916) (lf 2072701))) (node (node (node (lf 647199) (lf 3277089) (lf 647199) (lf 647199)) (node (lf 12684992683) (lf 126455917625396) (lf 12684992683) (lf 12684992683)) (lf 44535120453701) (lf 66527500755045)) (node (node (lf 1269787) (lf 3293515) (lf 1269787) (lf 1269787)) (node (lf 33538661834773) (lf 138553901154406) (lf 33538661834773) (lf 33538661834773)) (lf 1695823) (lf 130857655943338)) (node (node (lf 10625612834976808796176) (lf 3539321) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 103366643761306) (lf 794697) (lf 1080995317913600174)) (node (node (lf 8486322024707362447494) (lf 14630469639) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691421881) (lf 1008928926708908190) (lf 1153060608667254972))))) (node (node (node (node (node (lf 286727) (lf 210014103650366) (lf 286727) (lf 286727)) (node (lf 31339370061861) (lf 15301927012) (lf 31339370061861) (lf 31339370061861)) (lf 106115691323553) (lf 12986944728738600452128)) (node (node (lf 1695889) (lf 3195173) (lf 1695889) (lf 1695889)) (node (lf 12684992677) (lf 12483739706) (lf 12684992677) (lf 12684992677)) (lf 99135754491495030974873608) (lf 62129454243881)) (node (node (lf 10404224882845128286226) (lf 3375445) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464594523139899412) (lf 138554572243056) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5302214727) (lf 62129722712109)) (node (node (lf 123708011454623) (lf 3416479) (lf 123708011454623) (lf 123708011454623)) (lf 33539064504365) (lf 1794139) (lf 62129856913489))) (node (node (node (lf 73733) (lf 1157561459784024256) (lf 73733) (lf 73733)) (node (lf 128104447402121) (lf 1491089) (lf 128104447402121) (lf 128104447402121)) (lf 6644342851) (lf 7181475939)) (node (node (lf 1204243) (lf 3309867) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 126456320278586) (lf 11879702695) (lf 11879702695)) (lf 1663051) (lf 128108608659657)) (node (node (lf 2214830107) (lf 3490145) (lf 2214830107) (lf 2214830107)) (lf 35737953542185) (lf 1712209) (lf 139104396091627)) (node (node (lf 11476983971) (lf 1187973) (lf 11476983971) (lf 11476983971)) (lf 139101174472891) (lf 999920078253801626) (lf 141303419347121))) (node (node (node (lf 1122313) (lf 3178761) (lf 1122313) (lf 1122313)) (node (lf 58827831861283) (lf 15704662122) (lf 58827831861283) (lf 58827831861283)) (lf 112713432342723) (lf 13134568226422339960868)) (node (node (lf 12147925139) (lf 3359035) (lf 12147925139) (lf 12147925139)) (node (lf 62126769446953) (lf 125357748158536) (lf 62126769446953) (lf 62126769446953)) (lf 129207314800843) (lf 132506789159081)) (node (node (lf 12684894365) (lf 3441003) (lf 12684894365) (lf 12684894365)) (lf 12953526453) (lf 132506252353741) (lf 9298240007367613317292)) (node (node (lf 125905692565667) (lf 15301640197) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808193998979228) (lf 68725987057693) (lf 2039989))) (node (node (node (lf 1417349) (lf 3178773) (lf 1417349) (lf 1417349)) (node (lf 3288703019) (lf 128654135607336) (lf 3288703019) (lf 3288703019)) (lf 13490512067) (lf 131407277777063)) (node (node (lf 12416458903) (lf 3547567) (lf 12416458903) (lf 12416458903)) (node (lf 8855301943827497320592) (lf 131956428636256) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14027432139) (lf 13355938164705535475754)) (node (node (lf 14966595743) (lf 3424627) (lf 14966595743) (lf 14966595743)) (lf 11584834534455804051498) (lf 761925) (lf 7449927727)) (node (node (lf 127004935774371) (lf 11275395112) (lf 127004935774371) (lf 127004935774371)) (lf 864796144299327662) (lf 6510338079) (lf 1711436585126035516)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224751809) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89462576903014139050622984) (lf 15704580202) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115557105825) (lf 141302345490641)) (node (node (lf 1433759) (lf 3211559) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 15033876576) (lf 1433647) (lf 1433647)) (lf 128107132035271) (lf 66528037642341)) (node (node (lf 102815008792731) (lf 3490133) (lf 102815008792731) (lf 102815008792731)) (lf 12685058213) (lf 7449862223) (lf 68726792478797)) (node (node (lf 15101075617) (lf 3539325) (lf 15101075617) (lf 15101075617)) (lf 68723570860061) (lf 52232909905995) (lf 13577312605488510795824))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (node (lf 128105521225897) (lf 12886089792) (lf 128105521225897) (lf 128105521225897)) (lf 6644392003) (lf 6913024067)) (node (node (lf 5570256915) (lf 3326257) (lf 5570256915) (lf 5570256915)) (node (lf 12819226795) (lf 138550948364346) (lf 12819226795) (lf 12819226795)) (lf 58829979639883) (lf 132506789404841)) (node (node (lf 2214830101) (lf 3391845) (lf 2214830101) (lf 2214830101)) (lf 1405189058732695592) (lf 62128917192781) (lf 130307900350637)) (node (node (lf 55528088969251) (lf 12080685108) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021037) (lf 1810525) (lf 9445818464107210014928))) (node (node (node (lf 237585) (lf 3195149) (lf 237585) (lf 237585)) (node (lf 129204361732267) (lf 16644186232) (lf 129204361732267) (lf 129204361732267)) (lf 918844288368394372) (lf 15638241445)) (node (node (lf 1237015) (lf 3522875) (lf 1237015) (lf 1237015)) (node (lf 97318524526761) (lf 136352864600136) (lf 97318524526761) (lf 97318524526761)) (lf 1053962173398221003) (lf 8855486620552901755048)) (node (node (lf 14832607389) (lf 3309933) (lf 14832607389) (lf 14832607389)) (lf 12953526441) (lf 8855446076609906966672) (lf 62129856929871)) (node (node (lf 6641602578041397330052) (lf 15704342533) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4362592303) (lf 139103322218715) (lf 138555109966004))) (node (node (node (lf 918828892453732484) (lf 3195163) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094042157) (lf 12215287860) (lf 4094042157) (lf 4094042157)) (lf 15503794375) (lf 130857454854310)) (node (node (lf 12416458889) (lf 3211591) (lf 12416458889) (lf 12416458889)) (node (lf 3959840803) (lf 128658162139236) (lf 3959840803) (lf 3959840803)) (lf 14027432133) (lf 131407546245291)) (node (node (lf 12819095703) (lf 3252619) (lf 12819095703) (lf 12819095703)) (lf 11584834533905444192282) (lf 1531274456344330260) (lf 132507192090799)) (node (node (lf 100617059360931) (lf 1491079) (lf 100617059360931) (lf 100617059360931)) (lf 860289795624386718) (lf 15101321435) (lf 141304224653533)))) (node (node (node (node (lf 1204359) (lf 141303956250849) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678582280) (lf 16644104312) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9445602264933595545776) (lf 141302345474209)) (node (node (lf 139273) (lf 3408169) (lf 139273) (lf 139273)) (node (lf 7449485359) (lf 16107618416) (lf 7449485359) (lf 7449485359)) (lf 128106595131529) (lf 66527500738601)) (node (node (lf 120409073885339) (lf 3391835) (lf 120409073885339) (lf 120409073885339)) (lf 105015777091735) (lf 16040730831) (lf 62129722662957)) (node (node (lf 6644080675) (lf 3441023) (lf 6644080675) (lf 6644080675)) (lf 68723839311917) (lf 12765570287955624935450) (lf 132507192107217))) (node (node (node (lf 73735) (lf 3326211) (lf 73735) (lf 73735)) (node (lf 8560081976655523119240) (lf 14630920282) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624729795) (lf 1876069)) (node (node (lf 10403111059) (lf 3375413) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 125357211287616) (lf 16040583343) (lf 16040583343)) (lf 113813212455107) (lf 136905372803301)) (node (node (lf 6241361941) (lf 3539301) (lf 6241361941) (lf 6241361941)) (lf 136901614297269) (lf 114912858317001) (lf 132507057823917)) (node (node (lf 55528894308389) (lf 12483338298) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472877) (lf 6241869901) (lf 9445818464106941382832))) (node (node (node (lf 368669) (lf 3326221) (lf 368669) (lf 368669)) (node (lf 102816082649251) (lf 12215189544) (lf 102816082649251) (lf 102816082649251)) (lf 1026932878649892996) (lf 1892455)) (node (node (lf 1237139) (lf 3277119) (lf 1237139) (lf 1237139)) (node (lf 132503030849705) (lf 126458467762266) (lf 132503030849705) (lf 132503030849705)) (lf 6241755211) (lf 1925227)) (node (node (lf 4228128799) (lf 3342703) (lf 4228128799) (lf 4228128799)) (lf 9150449853405433594024) (lf 679955) (lf 7584211023)) (node (node (lf 8412526040113757855876) (lf 16643981317) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 11732417495893935505438) (lf 139103322218701) (lf 17249018041))) (node (node (node (lf 253959) (lf 3490077) (lf 253959) (lf 253959)) (node (lf 7315365933) (lf 119858847760436) (lf 7315365933) (lf 7315365933)) (lf 15503843527) (lf 130857387475110)) (node (node (lf 101165137297544) (lf 3162443) (lf 101165137297544) (lf 101165137297544)) (node (lf 31339638579237) (lf 128658296356966) (lf 31339638579237) (lf 31339638579237)) (lf 15906480325) (lf 130857723322538)) (node (node (lf 1318945) (lf 3449251) (lf 1318945) (lf 1318945)) (lf 104466222637226) (lf 1622166) (lf 131407411994799)) (node (node (lf 6715398561535624495238) (lf 12886007872) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11806208975238779568160) (lf 15101321375) (lf 16980484285)))) (node (node (node (node (lf 1597587) (lf 1157563659344281824) (lf 1597587) (lf 1597587)) (node (lf 101716705222823) (lf 11275477032) (lf 101716705222823) (lf 101716705222823)) (lf 9445602263833815416992) (lf 9445746397716005126304)) (node (node (lf 1187977) (lf 3162411) (lf 1187977) (lf 1187977)) (node (lf 4228243495) (lf 109963645616186) (lf 4228243495) (lf 4228243495)) (lf 8560226109437932765320) (lf 62129453998121)) (node (node (lf 120409073868947) (lf 3211615) (lf 120409073868947) (lf 120409073868947)) (lf 101167352037526) (lf 14966972615) (lf 68726792429613)) (node (node (lf 6644129827) (lf 57349) (lf 6644129827) (lf 6644129827)) (lf 95509714830349899919622172) (lf 122610379350171) (lf 141303419363537))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 15302008932) (lf 1400875) (lf 1400875)) (lf 55530505183301) (lf 13134568226422340206660)) (node (node (lf 3556941843) (lf 3522869) (lf 3556941843) (lf 3556941843)) (node (lf 62125695688745) (lf 136352327729216) (lf 62125695688745) (lf 62125695688745)) (lf 129206375243971) (lf 136904835899561)) (node (node (lf 10537361557) (lf 3457383) (lf 10537361557) (lf 10537361557)) (lf 12416639145) (lf 132505178595529) (lf 139104127590573)) (node (node (lf 95119098552483) (lf 14630469637) (lf 95119098552483) (lf 95119098552483)) (lf 7084401006900703232156) (lf 68725718605853) (lf 679987))) (node (node (node (lf 1286289) (lf 3260687) (lf 1286289) (lf 1286289)) (node (lf 837765199746654370) (lf 119858042454056) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630151012419) (lf 13208337187768711561254)) (node (node (lf 100615985488019) (lf 3408193) (lf 100615985488019) (lf 100615985488019)) (node (lf 132504104607917) (lf 138553095848026) (lf 132504104607917) (lf 132504104607917)) (lf 7315529805) (lf 59930565173291)) (node (node (lf 6375858207) (lf 3457393) (lf 6375858207) (lf 6375858207)) (lf 34638710399003) (lf 679957) (lf 61030076833839)) (node (node (lf 10846892702916925472774) (lf 139271) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 106115691372719) (lf 1135030266232406172) (lf 68726792364093))) (node (node (node (lf 647215) (lf 3293473) (lf 647215) (lf 647215)) (node (lf 15906218155) (lf 128654940913716) (lf 15906218155) (lf 15906218155)) (lf 5436416071) (lf 57731273498697)) (node (node (lf 32437539397651) (lf 3342667) (lf 32437539397651) (lf 32437539397651)) (node (lf 29140480991253) (lf 131957099724906) (lf 29140480991253) (lf 29140480991253)) (lf 5436465227) (lf 1941613)) (node (node (lf 10625756950164884652048) (lf 3187075) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 104466155389082) (lf 991329) (lf 1080995317645164718)) (node (node (lf 8486322024707295297670) (lf 14630838362) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691421873) (lf 1843297) (lf 7449862207))))) (node (node (node (node (node (lf 286739) (lf 210014103650366) (lf 286739) (lf 286739)) (node (lf 57727649128485) (lf 15435874311) (lf 57727649128485) (lf 57727649128485)) (lf 141300197744817) (lf 123710025212113)) (node (node (lf 1302663) (lf 3227941) (lf 1302663) (lf 1302663)) (node (lf 15906218149) (lf 12886392896) (lf 15906218149) (lf 15906218149)) (lf 114912455614661) (lf 66527500755017)) (node (node (lf 10404368998033204142098) (lf 3391829) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608667668) (lf 138555109113976) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6375989323) (lf 68726792478821)) (node (node (lf 12953329821) (lf 3441021) (lf 12953329821) (lf 12953329821)) (lf 33539064504349) (lf 52233044189259) (lf 13577312605488510992464))) (node (node (node (lf 172037) (lf 3162371) (lf 172037) (lf 172037)) (node (lf 97318121808009) (lf 12482723857) (lf 97318121808009) (lf 97318121808009)) (lf 5033746499) (lf 6778806339)) (node (node (lf 1543675923) (lf 3178801) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 128655343566906) (lf 12819243183) (lf 12819243183)) (lf 58829040083011) (lf 128108608659625)) (node (node (lf 1946378261) (lf 3514795) (lf 1946378261) (lf 1946378261)) (lf 66524816023605) (lf 62127843434573) (lf 132507057873101)) (node (node (lf 93469629776035) (lf 11274616837) (lf 93469629776035) (lf 93469629776035)) (lf 103916399665325) (lf 122060556427418) (lf 132507057660081))) (node (node (node (lf 9740205138888510980100) (lf 3211529) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994520702001000833058) (lf 16107044881) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907571876035) (lf 15906709733)) (node (node (lf 99516339626131) (lf 3391803) (lf 99516339626131) (lf 99516339626131)) (node (lf 91880723694654925561987088) (lf 126457259802696) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 129207314768067) (lf 136904835670185)) (node (node (lf 14832378013) (lf 3457387) (lf 14832378013) (lf 14832378013)) (lf 136902151184565) (lf 132506252353737) (lf 1957999)) (node (node (lf 99517413531813) (lf 15301910628) (lf 99517413531813) (lf 99517413531813)) (lf 1564735) (lf 8389369933) (lf 2072805))) (node (node (node (lf 1417373) (lf 3277077) (lf 1417373) (lf 1417373)) (node (lf 3020251173) (lf 131952670539816) (lf 3020251173) (lf 3020251173)) (lf 127007083520195) (lf 128108608413863)) (node (node (lf 12416376969) (lf 3391811) (lf 12416376969) (lf 12416376969)) (node (lf 3959857203) (lf 136354475212896) (lf 3959857203) (lf 3959857203)) (lf 13758980293) (lf 13355938164705535279146)) (node (node (lf 10671579287) (lf 3473779) (lf 10671579287) (lf 10671579287)) (lf 11584834534455804051482) (lf 761877) (lf 110620845065368920025317422)) (node (node (lf 100617059377319) (lf 12080021511) (lf 100617059377319) (lf 100617059377319)) (lf 864796144299327646) (lf 6376087631) (lf 17249050861)))) (node (node (node (node (lf 1204357) (lf 141304224686305) (lf 1204357) (lf 1204357)) (node (lf 89464347826477860678582308) (lf 16107044871) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197728433) (lf 123710025113761)) (node (node (lf 1695903) (lf 3227943) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 15302312036) (lf 3288719403) (lf 3288719403)) (lf 114912455614601) (lf 62129454227529)) (node (node (lf 120407194837147) (lf 3178841) (lf 120407194837147) (lf 120407194837147)) (lf 12148056213) (lf 14027448523) (lf 68726792478765)) (node (node (lf 8265006124671624773776) (lf 3359103) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738221977645) (lf 52232909905947) (lf 13577312605488242360368))) (node (node (node (lf 1220741) (lf 3227907) (lf 1220741) (lf 1220741)) (node (lf 128104984289417) (lf 13422362641) (lf 128104984289417) (lf 128104984289417)) (lf 97322144410151951708749891) (lf 6913024035)) (node (node (lf 82814444134824463330082835) (lf 3162419) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040452267) (lf 109964048269376) (lf 16040452267) (lf 16040452267)) (lf 58829979607107) (lf 136904835915977)) (node (node (lf 4093911069) (lf 3424613) (lf 4093911069) (lf 4093911069)) (lf 106115288719541) (lf 62128917192777) (lf 139104127639757)) (node (node (lf 55528894275619) (lf 1490949) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021021) (lf 6510321755) (lf 9445818464107210014896))) (node (node (node (lf 368657) (lf 3244301) (lf 368657) (lf 368657)) (node (lf 102815948431523) (lf 16912449553) (lf 102815948431523) (lf 102815948431523)) (lf 8412634141899923931268) (lf 128108474179749)) (node (node (lf 1252017190627065862) (lf 3277117) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 106114751783085) (lf 138551887888456) (lf 106114751783085) (lf 106114751783085)) (lf 1679437) (lf 9150634525732254580904)) (node (node (lf 8117414157133615939732) (lf 3342701) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184553) (lf 8855446076609906933904) (lf 7584211047)) (node (node (lf 8412490009117514285188) (lf 15704563818) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4362592287) (lf 123709890977949) (lf 2039929))) (node (node (node (lf 253969) (lf 3244315) (lf 253969) (lf 253969)) (node (lf 7315267629) (lf 102266661453876) (lf 7315267629) (lf 7315267629)) (lf 13893165251) (lf 1071984270166769830)) (node (node (lf 828750302433935496) (lf 3227975) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 3959840787) (lf 131956697071716) (lf 3959840787) (lf 3959840787)) (lf 14832771277) (lf 130307900137643)) (node (node (lf 14966579351) (lf 3375481) (lf 14966579351) (lf 14966579351)) (lf 105016045559963) (lf 14966907031) (lf 132507192058063)) (node (node (lf 127005338427555) (lf 12482723847) (lf 127005338427555) (lf 127005338427555)) (lf 1581121) (lf 123710025195727) (lf 141304224653501)))) (node (node (node (node (lf 1335431) (lf 141303956250817) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678565896) (lf 16912449543) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9445602264933595545760) (lf 1153045214564942032)) (node (node (lf 270353) (lf 3424553) (lf 270353) (lf 270353)) (node (lf 3154468903) (lf 16644489336) (lf 3154468903) (lf 3154468903)) (lf 128107132035209) (lf 57731139051561)) (node (node (lf 102815008776339) (lf 3440987) (lf 102815008776339) (lf 102815008776339)) (lf 105015642742935) (lf 13893198023) (lf 68727060930637)) (node (node (lf 2886000675) (lf 3473791) (lf 2886000675) (lf 2886000675)) (lf 68723839311901) (lf 12765561280206010400794) (lf 132507192107185))) (node (node (node (lf 188423) (lf 3350935) (lf 188423) (lf 188423)) (node (lf 8560118005452542083208) (lf 15033171985) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 111063963566275) (lf 59930162520101)) (node (node (lf 84672462880915) (lf 3391797) (lf 84672462880915) (lf 84672462880915)) (node (lf 8781505959783715651750) (lf 126456722931776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410416455883) (lf 132506789388489)) (node (node (lf 6241624093) (lf 3359079) (lf 6241624093) (lf 6241624093)) (lf 106115288719529) (lf 123709085573325) (lf 139104396091597)) (node (node (lf 55528894341157) (lf 12885426181) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472861) (lf 8389369947) (lf 9445818463007429755056))) (node (node (node (lf 630813) (lf 3162383) (lf 630813) (lf 630813)) (node (lf 129204361715875) (lf 102265856147496) (lf 129204361715875) (lf 129204361715875)) (lf 1630279) (lf 61029942616163)) (node (node (lf 12282224791) (lf 3309887) (lf 12282224791) (lf 12282224791)) (node (lf 132504104607919) (lf 128657491050586) (lf 132504104607919) (lf 132504104607919)) (lf 7315497035) (lf 61030211084363)) (node (node (lf 6375612447) (lf 3375473) (lf 6375612447) (lf 6375612447)) (lf 1531963) (lf 6107586627) (lf 7584210991)) (node (node (lf 1368103) (lf 16644087928) (lf 1368103) (lf 1368103)) (lf 106115691405495) (lf 139103322218653) (lf 16712016057))) (node (node (node (lf 647175) (lf 3178785) (lf 647175) (lf 647175)) (node (lf 11879686315) (lf 123157382692916) (lf 11879686315) (lf 11879686315)) (lf 8486430125394151096454) (lf 1908841)) (node (node (lf 101165808402568) (lf 3195211) (lf 101165808402568) (lf 101165808402568)) (node (lf 31339638579221) (lf 131956831289446) (lf 31339638579221) (lf 31339638579221)) (lf 15906611405) (lf 1071986469458493610)) (node (node (lf 53330676293663) (lf 3473785) (lf 53330676293663) (lf 53330676293663)) (lf 104466222637210) (lf 14899789974) (lf 1080995317913796814)) (node (node (lf 8486285992611741450374) (lf 13422362631) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11806208975238511067168) (lf 14967070927) (lf 16980353213)))) (node (node (node (node (lf 1597603) (lf 1157563659344281792) (lf 1597603) (lf 1597603)) (node (lf 97318121824393) (lf 12080021521) (lf 97318121824393) (lf 97318121824393)) (lf 1597507) (lf 1153045214564843680)) (node (node (lf 1319057) (lf 3195179) (lf 1319057) (lf 1319057)) (node (lf 7449468967) (lf 119859250413626) (lf 7449468967) (lf 7449468967)) (lf 1044945627757707400) (lf 66527500509225)) (node (node (lf 837756402579759250) (lf 3318163) (lf 837756402579759250) (lf 837756402579759250)) (lf 855785096552431766) (lf 16040714439) (lf 110016382146554406048989228)) (node (node (lf 87650737709102135901454371) (lf 1089543) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557187765) (lf 121510733373595) (lf 141303419347177))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 32438613270563) (lf 15435874321) (lf 32438613270563) (lf 32438613270563)) (lf 6778593349) (lf 13134568226422340206628)) (node (node (lf 3557007381) (lf 3178809) (lf 3557007381) (lf 3557007381)) (node (lf 62126769446959) (lf 138551351017536) (lf 62126769446959) (lf 62126769446959)) (lf 129207314784459) (lf 128108474212521)) (node (node (lf 12684861595) (lf 3539303) (lf 12684861595) (lf 12684861595)) (lf 136901614297257) (lf 132506252353743) (lf 9298240007368016167116)) (node (node (lf 99517145063587) (lf 14630821978) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401697964) (lf 6510321741) (lf 203416228479026))) (node (node (node (lf 1417361) (lf 3293455) (lf 1417361) (lf 1417361)) (node (lf 1053937981860438178) (lf 123156577386536) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12027628456416746422278) (lf 13208364209916567142438)) (node (node (lf 12282159251) (lf 3440961) (lf 12282159251) (lf 12282159251)) (node (lf 132504104607913) (lf 125359358771296) (lf 132504104607913) (lf 132504104607913)) (lf 6241755205) (lf 61030076801099)) (node (node (lf 10805829787) (lf 3482023) (lf 10805829787) (lf 10805829787)) (lf 33539064487963) (lf 6241804357) (lf 7449960527)) (node (node (lf 10847144907794593103878) (lf 1187847) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 106115691372703) (lf 1826911) (lf 208915598770268))) (node (node (node (lf 9961593105864873607174) (lf 3359011) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686309) (lf 131953475846196) (lf 11879686309) (lf 11879686309)) (lf 44535120453641) (lf 57731273498665)) (node (node (lf 50031738724379) (lf 3178833) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608782372) (lf 136355146301546) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436465223) (lf 62129722712165)) (node (node (lf 123705863954589) (lf 3219847) (lf 123705863954589) (lf 123705863954589)) (lf 1548349) (lf 991305) (lf 1076488969238724782)) (node (node (lf 1384489) (lf 15033171975) (lf 1384489) (lf 1384489)) (lf 106115691421857) (lf 53332690051153) (lf 25636487262))))) (node (node (node (node (node (lf 548883) (lf 141304224751857) (lf 548883) (lf 548883)) (node (lf 57728185999397) (lf 15436144742) (lf 57728185999397) (lf 57728185999397)) (lf 141300197744801) (lf 141302345490653)) (node (node (lf 1433735) (lf 3309861) (lf 1433735) (lf 1433735)) (node (lf 15906349229) (lf 13423263816) (lf 15906349229) (lf 15906349229)) (lf 128106595147973) (lf 66527500754985)) (node (node (lf 10404369013426501148690) (lf 3424597) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12685090997) (lf 7449731147) (lf 59930565189709)) (node (node (lf 15100813469) (lf 3473789) (lf 15100813469) (lf 15100813469)) (lf 68723570860085) (lf 52233044189211) (lf 13577312605488510992432))) (node (node (node (lf 303109) (lf 3187075) (lf 303109) (lf 303109)) (node (lf 128104984289445) (lf 12483436602) (lf 128104984289445) (lf 128104984289445)) (lf 5570617411) (lf 6778806307)) (node (node (lf 1812111379) (lf 3211569) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 131953878499386) (lf 16040468655) (lf 16040468655)) (lf 58829979623499) (lf 136905372803303)) (node (node (lf 4093878299) (lf 3162467) (lf 4093878299) (lf 4093878299)) (lf 66524279119913) (lf 62128917192783) (lf 132507057873069)) (node (node (lf 1351717) (lf 11275378728) (lf 1351717) (lf 1351717)) (lf 103916399665309) (lf 120960977551514) (lf 141303419314353))) (node (node (node (lf 13490266249) (lf 3227913) (lf 13490266249) (lf 13490266249)) (node (lf 10994736874783114616866) (lf 16107315312) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125907840311491) (lf 130307766132933)) (node (node (lf 12147990677) (lf 3440955) (lf 12147990677) (lf 12147990677)) (node (lf 91882494582086001678942224) (lf 128656283091016) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 981897982156300482) (lf 9150666052579048063176)) (node (node (lf 12684861589) (lf 3539307) (lf 12684861589) (lf 12684861589)) (lf 12416622761) (lf 8265082710607389065360) (lf 62129856929895)) (node (node (lf 125905692598437) (lf 15435874309) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244511) (lf 8389369885) (lf 2072757))) (node (node (node (lf 1679517) (lf 3227927) (lf 1679517) (lf 1679517)) (node (lf 7315234859) (lf 136350717116456) (lf 7315234859) (lf 7315234859)) (lf 13893181639) (lf 131407143297191)) (node (node (lf 10805747849) (lf 3178821) (lf 10805747849) (lf 10805747849)) (node (lf 3557187619) (lf 138553498501216) (lf 3557187619) (lf 3557187619)) (lf 14832738507) (lf 13355938164155175485482)) (node (node (lf 12819095707) (lf 3506547) (lf 12819095707) (lf 12819095707)) (lf 11584834534455803985946) (lf 565269) (lf 132507192090855)) (node (node (lf 127005338443943) (lf 12080701492) (lf 127005338443943) (lf 127005338443943)) (lf 864796144299262110) (lf 6376087583) (lf 17249050845)))) (node (node (node (node (lf 1335429) (lf 141304224686273) (lf 1335429) (lf 1335429)) (node (lf 89464347790445215167578120) (lf 16107233392) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 141300197728417) (lf 141302345490593)) (node (node (lf 1695919) (lf 3309863) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 15436529766) (lf 3288719399) (lf 3288719399)) (lf 128106595147913) (lf 62129454227497)) (node (node (lf 102814874558611) (lf 3227993) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163456660) (lf 14027448519) (lf 68727060930661)) (node (node (lf 2617548835) (lf 3383707) (lf 2617548835) (lf 2617548835)) (lf 35738221977629) (lf 12765570287955625001034) (lf 13577312604388730732592))) (node (node (node (lf 1351813) (lf 3260675) (lf 1351813) (lf 1351813)) (node (lf 6789194545579406164104) (lf 13422960712) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 7181459523)) (node (node (lf 10134659219) (lf 3195187) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 119859653066816) (lf 12819226791) (lf 12819226791)) (lf 12175256455500821782594) (lf 136904835915945)) (node (node (lf 6241394717) (lf 3457381) (lf 6241394717) (lf 6241394717)) (lf 101717107974313) (lf 101553310987325458780586000) (lf 139104127639725)) (node (node (lf 29140078370853) (lf 1491077) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138605) (lf 68725987057755) (lf 8892402629997261095088))) (node (node (node (lf 630801) (lf 3260685) (lf 630801) (lf 630801)) (node (lf 129204227498147) (lf 16912621692) (lf 129204227498147) (lf 129204227498147)) (lf 1026930679425286276) (lf 15906676933)) (node (node (lf 10671546515) (lf 3162431) (lf 10671546515) (lf 10671546515)) (node (lf 132503030849709) (lf 123159932829786) (lf 132503030849709) (lf 132503030849709)) (lf 5436448843) (lf 9150666052579047833768)) (node (node (lf 1302559) (lf 3285391) (lf 1302559) (lf 1302559)) (lf 16711688377) (lf 745555) (lf 62129856897103)) (node (node (lf 8412526037914533249156) (lf 16107044869) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4228341807) (lf 139103053766861) (lf 206716307046456))) (node (node (node (lf 385041) (lf 3277083) (lf 385041) (lf 385041)) (node (lf 4094009381) (lf 105565196386356) (lf 4094009381) (lf 4094009381)) (lf 127007486173379) (lf 127558852591782)) (node (node (lf 87970997764232) (lf 3342663) (lf 87970997764232) (lf 87970997764232)) (node (lf 11289668610479358230546) (lf 136354743648356) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 15906513101) (lf 131407411765419)) (node (node (lf 14966841503) (lf 3408249) (lf 14966841503) (lf 14966841503)) (lf 103916399583387) (lf 1818822) (lf 132507192058031)) (node (node (lf 127005875298467) (lf 12483354682) (lf 127005875298467) (lf 127005875298467)) (lf 96716463925156082222497824) (lf 123710025195679) (lf 141304224522429)))) (node (node (node (node (lf 1597575) (lf 141303956119745) (lf 1597575) (lf 1597575)) (node (lf 101716168335525) (lf 16912539772) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933595480224) (lf 1013431976714698912)) (node (node (lf 401425) (lf 3457321) (lf 401425) (lf 401425)) (node (lf 4228243499) (lf 16912924796) (lf 4228243499) (lf 4228243499)) (lf 1044949476249747652) (lf 66528037642313)) (node (node (lf 120407194820755) (lf 3490139) (lf 120407194820755) (lf 120407194820755)) (lf 104465954168998) (lf 14966972619) (lf 68727060930605)) (node (node (lf 3422871587) (lf 3506559) (lf 3422871587) (lf 3422871587)) (lf 68723570810925) (lf 12765570287405265141786) (lf 141303419363561))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 8560118009301034123400) (lf 15033573472) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1613893) (lf 55531981545509)) (node (node (lf 1220629) (lf 3424565) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 128655746220096) (lf 1450033) (lf 1450033)) (lf 129206509478091) (lf 132506789388457)) (node (node (lf 85837127663781805736280084) (lf 3408231) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12953526455) (lf 132505178595533) (lf 139104396091565)) (node (node (lf 88253503491431971867082756) (lf 12885991488) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100905971885) (lf 6241869853) (lf 811091))) (node (node (node (lf 630829) (lf 3211535) (lf 630829) (lf 630829)) (node (lf 129205167055019) (lf 105564391079976) (lf 129205167055019) (lf 129205167055019)) (lf 56629748359235) (lf 13208364209916567371846)) (node (node (lf 1302679) (lf 3350935) (lf 1302679) (lf 1302679)) (node (lf 106114751766697) (lf 131956025983066) (lf 106114751766697) (lf 106114751766697)) (lf 5436448837) (lf 61030211084331)) (node (node (lf 4228112411) (lf 3408241) (lf 4228112411) (lf 4228112411)) (lf 34638710399027) (lf 6107586579) (lf 7449960551)) (node (node (lf 56627600613411) (lf 16912449541) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405487) (lf 1008927827197264028) (lf 140754200363192))) (node (node (node (lf 385055) (lf 3211553) (lf 385055) (lf 385055)) (node (lf 11611234469) (lf 125356405981236) (lf 11611234469) (lf 11611234469)) (lf 1646665) (lf 62129454243941)) (node (node (lf 101165808386184) (lf 3244363) (lf 101165808386184) (lf 101165808386184)) (node (lf 33538661834789) (lf 136354877866086) (lf 33538661834789) (lf 33538661834789)) (lf 8707854109071898132676) (lf 129758144315562)) (node (node (lf 53330676293661) (lf 3506553) (lf 53330676293661) (lf 53330676293661)) (lf 855787295844155546) (lf 14899789974) (lf 1080995317913796782)) (node (node (lf 8486322021408760414342) (lf 13422878792) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 11806208974138999439392) (lf 14967070879) (lf 139104127525053)))) (node (node (node (node (lf 873787397950718084) (lf 1157563659344150720) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104984289447) (lf 12080783412) (lf 128104984289447) (lf 128104984289447)) (lf 4765294659) (lf 1153045214430625952)) (node (node (lf 1450129) (lf 3244331) (lf 1450129) (lf 1450129)) (node (lf 7449600047) (lf 123157785346106) (lf 7449600047) (lf 7449600047)) (lf 1044949476249747592) (lf 132506789404901)) (node (node (lf 981871590655615122) (lf 3342687) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465886920854) (lf 16040845519) (lf 110016824881924623630434348)) (node (node (lf 11208532131) (lf 1106053) (lf 11208532131) (lf 11208532131)) (lf 106115557187757) (lf 122610245001371) (lf 132507057856689))) (node (node (node (lf 1368199) (lf 3547567) (lf 1368199) (lf 1368199)) (node (lf 58827831877675) (lf 15436226662) (lf 58827831877675) (lf 58827831877675)) (lf 6778626117) (lf 13134550210374361710628)) (node (node (lf 10182836931262867980292) (lf 3211577) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 62125695672361) (lf 119860189937736) (lf 62125695672361) (lf 62125695672361)) (lf 120410416439491) (lf 136905372803273)) (node (node (lf 14832345243) (lf 3359083) (lf 14832345243) (lf 14832345243)) (lf 16711622839) (lf 123709085556937) (lf 9298240007368016167084)) (node (node (lf 125905424130211) (lf 15033171973) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808194401697948) (lf 8389402717) (lf 2072825))) (node (node (node (lf 1679505) (lf 3326223) (lf 1679505) (lf 1679505)) (node (lf 1053944578930204834) (lf 125355600674856) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12027736546106405347334) (lf 13208364209366475784230)) (node (node (lf 12282224791) (lf 3473729) (lf 12282224791) (lf 12282224791)) (node (lf 7084346957107568115856) (lf 126458870415456) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7315497029) (lf 61030076801067)) (node (node (lf 10805829783) (lf 3359091) (lf 10805829783) (lf 10805829783)) (lf 34638576115755) (lf 6241804309) (lf 7449960495)) (node (node (lf 96218610196643) (lf 1105937) (lf 96218610196643) (lf 96218610196643)) (lf 105015911309487) (lf 6510338139) (lf 208915598770236))) (node (node (node (lf 1302673) (lf 3424547) (lf 1302673) (lf 1302673)) (node (lf 12685025453) (lf 136351522422836) (lf 12685025453) (lf 12685025453)) (lf 4899512329) (lf 66528037642343)) (node (node (lf 50031738740763) (lf 3211601) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608782356) (lf 138554169589866) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6376005711) (lf 68727060930667)) (node (node (lf 12953329823) (lf 3375485) (lf 12953329823) (lf 12953329823)) (lf 35738222026805) (lf 8120967241) (lf 1974385)) (node (node (lf 26940786663461) (lf 15033491552) (lf 26940786663461) (lf 26940786663461)) (lf 106115691389105) (lf 6510338129) (lf 25636487230))))))
set_option maxRecDepth 524288 in
private def p2472829 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2104659c8b312520c042b3863e9963027404d890381b20cdc07a47f78bd628cc2a78607195617742d580a1013e0c944818841122226342c8858f0ffa200407c84a30e8a0f141e48a2706ea1fdc3d88a4714871d243788a42995f32bc511490392da240c050809d01361f3c33a857d145e127c250856d086e03bc05b856a995f027404d8331195b036407a4cab80be016c2ed85eb0bb132a61ba8a26994f027404d832101e932961be87e099470b0c1094ca185861e1a64fc7490ff932765ad863c993707bc3394c9983de19ba64bc4c90b41325626485a891c326641f9883f907e2382649c4c90b4d324658f8c82991f1d2463a4c8d83fe1e1a58fcb1f1259322e196841a991317742d04c878b7e1f72642c6230e0e10fc31d4c838e0a1f7a640c6230dfa1a2c31d482992fa20a25a7c52d0e921e12415c82b08722d3a5a1cb4300f931fe37386e309aa12ba63ec7570cb131ee19282e506fe0bf263cc1e9063d2126424805898ef06cc5bb4c75878a1ffa590cb2112e131ce348882698e30ba44124c6f878a0dca413c43d0c752096413882498db0e443f04c6b887a31a631d8b211259254603e876510ba24744a84c67847e090c2c8858f01fa040425684a7167523ce4bd88f2877f10c42728450877b0efc03283bc98cb18843118af70ece2bf2631c30106060c841be841a980b150c6024c61866a317e0f4823697530ed45d44c5d8ede316e0f6866a98b30cd418b4c578312175430c4c2f88e630ba62ac4f500d617543a04c53803a11c4334866f0ede07ca628c4f108a131366268c5114b21a3c5614c518d361a3452f4c4f8ede1eca626caed15921a545324c4b98962b1434a8a60989719ec33e8a58989316a42d085770166174408e4c4782be05ac20b4b4b8ba22d2a49fc46d0869162e3f1897f108224fc4af86e10b161ef2622c34b1887062c07a4c4188d219a261fc1d5042124663a287fc917722ec48c87ce987b0b742094c3b8f6a0a9c3d54c3983be08d261bc4670ae530d60f0831a986717c4618c4670ae930be3b68668985b11ac2b94c2b83aa19ca614c1ef0635309e4e5870513853096494874d108226344024c2383aa0c6a610c3210fad307e3ee8c1d974225fa60cc7bf13ae1f044e186750052009c60c86430e1e273a5a6cb4d0ff9306e5bc8928983319d435386b3125f30644e3483b925e1ffc41d899498332e5c4e148d380fa0f4c42d894f11a5305e0ea865c97df13fc5f74c1588d6127a48cc83f12f1217e4bd8918906b01f441a885e98270e1c1b24c1182360dea398c73100d5226641f8898981f1d843fe489592e62252606c80118172e844944c0998061f825cbc029004e2e5a603c7350f69301639887b497d71cd45f54c03963e22da600c74d17ff188432b4bfd8c42196a5fdc6210e9a19dc32c4bf987aa0c625fbc1e90cd52fd6495889297e711ac3344bf1855e02425a6cb4d13192fbe28087fc916b260c45a4bdb97b61ff25f6c5eb0ae124ae4c1892a97d71cdc0354be9962e1d345c04be797161ffa5f2c74d0ffd2f8e235857497c30df41ba4bdf8eae197a5eec83912e12f6e5d18b16914b2294434c97b10d12f664b8897311b92f5e400850b0ffd215e03e810510ae21ae4be886a97ab1c3c33b8b7496ff2dfc4594bd387460dd25e8c2dd08312f3e29e87b0979b0e043f048979076225a5e5c7bd1166263c4af4bc98bea130c2d4473b8e7601aa5e3c4710aed2f163f08bc392de2f064c18980977f07a418d4bbd8be615c25ddc32d06312ee62a2861c972b2e5444b4bb78bba20025dac2dd08352ece3a287fe97630dfc1b14baf867a0c6a5d6c4c50b512eae41f88ba96e7264c5b9883912c52ea61d9806a92170cbc18d483d907a242a41bc837125618fa482c98312092e9e5a888b8974b18a43ab8656974725b45d0c98f13192e7e5bc896c973b25c44b98958973716bc3f04b9988b2195a5cbc6210c7d2e564ae897497270f241f8488d92d622325c8c363118721044614b8f85ca2e360138025060123c641e88f0971725cc4c94b898f82270a5c3c46b0cdd23b64b588ec970b18a43de4b8388aa195a5c0c96d108226343ff4b5996b222d25bfc841131a20025bec86f1143253c4504b7b85ca0e1c17e4b79931e24d25bbc43d0c7d2dd6310863c96e7153c3de4b71851a09125b1c51d16c52dbe12c86f896db188c37e86e296d71d9c37c4b698c461c143704b6792fe2d964c7893e96c70acc0484b618c461b9a5afc4e90b4d2d76124837696b724ac5acc98312dd24ee4ae893a964b2c940054b5782160dd25aac11b0b492d4e1ec837496a320ec4974b4f9052002a5a6c84112052ce600581b516712d2e2e7806a96930eb459a4b478de61be414384e900d52d1615781a49687215c425c0591056212a5a0c7470cb12cfe41380bb104b20940054b3d898a1bda59dc00b16730164412897b10912cde345863c966b1cbc396806a96670e741ba4b318e1e2cbe1c887de965b11ac2b74b2b887a2b02594c461164f12fc21a4b2580fa20a44be88569647215c03e4b218fba2c7e41c8984963b10c43784b1b867603d258cc0d90ae52c5e33f87ce962b07a43374b138d161f3a588ca790cfe29f2587c32515092c365428b0b8652294a584ca85064a29aa583cb0715de2bdc33b8b00960f2c1c574867f15d92c1e33c868b15e9) (q (ReplayFast.packedGroup 6 0xfe01f801e8113022400f403d807a007a02cc8d700b1002e46b800a9157235c455488991ae2222448c8d7112101f648e807c9063247441848f9923a23e243dc91d10f5213e4a7884e9067253c419482f929e20ba416c96b105923d64b5890e910b25ac442486792d6219a423c96b108d21c64be887091cb25f447a489d92fa2272441c97d110518c64bd863090c325ec43048cf92f6233a44dc97b113521fe4b9887e833b25cc0ce48e39306347a216c983085904de4c181369197260c48948c59306231243ec98f10f9216e4c7885a9163263c488485d91c62172457c8e31195214e4928852815b249405648ad924a245a3dec9690f7922064b387bc90ff258c3de487d92be1ef2439c9650f7918c64938630885b239421642ef91620bba438c8af05dd218645682ee833b21fc0ce485d9102067242dc87d033904de438813690a721cc09b40ad90c202b203ec85d00f9213e42d807c80b3214c02c484d909a0162419c84f00b1002e419800a906320c4005482f905e002a416c82d001533a633b8d02995f1a546574c1b8c42306a629c01718a51a063408ce89a4f18846934bdf8c522f7a698c3511a9134860208d3099770d446aa4c57866e3492297c67d197503364088c56806b00d406642c9812e0b22163c097058d05e604a817882f702540bd42c5812e0b120dbc027036d06e601381b883b700dc0ed41dd806e077222ec03908b9117e01c845e888300a42204045813214ba011c023008914c604c8530817f009405f4c5184ee357204fc09f1b352dc60508d208a9b00c4628447581421532227c04108e90126018844e807700ec02445478142151a2a5c0a10a9515260508548819300b406442e1813e0b8216fc09f05bd098e1318b7096c701045b141f9807e07e20f9c03f03e5112e018844a85c7027c17141d3805e074a0c6c09d031907de01f81f683f700fc0fd41f5807e07d2228c03108a11136018844c88a700c422941d1805e07420e6c02f0399073e01781ce839700bc0e54d5f805a357a68ac4e51a290efe01883be9b3709d41714d998296176c6cbc069078536562998498970b11cc339498d931a1ffa4b0c98312c22e126c9c1850835364628f85110f65363e3d685130f6911e623c87849b1b130c2d04d8b89861dc43784d89808e127a4aec4c30a4125164ae89449b0f11ac24b4d85808e03da6c1c51f0a3a15da6c0c6ed0b4d35fe17e88b792e622da4a0c983128135f609c84149af705a41ba4d798e4a1c9c0354d7784a20dca42ac85500f935d613d825c9ae70e643f04d718bc620026b7c13305fd35b628a86f090a3016448e88509ad7052430b4d698dfe1f7a6b3cd3d0f0935960c48416905320a40054d6384ae0dca6b0c37d06e523a64be88e89abf02c409d80c89abb06840e84d5b808e03b26acc1a306e5355e4c687869aab011c07a4d538b5e1f724c0c98313021f7a6a8c7570ff9353e12c83729a9b17742b74d4b82720dd2666c70f1a7d24d666689349a931b143eb4d4788da15ba6a2c7210e461f2a6a1c4c10869350640c85450f6534fe3c38d3d8fbe34ee5e089568e7f0dec1b9813d168d1cc639987308e7b1cf4034873e9a7307a418b4d3783d2316269ac68f194134ce3ff8be787922a121f2c1ef063d0f8e1f2808b07c524e65f38938972729745718a9f05862e4a698c3e116c534be2e985d500d534b60338069077534ae0b783e69a5314b43a386810dfe1e12693c6790f9e2e7c32d4d2587ba035418c4d23954a0e0455b4d2189de151a68fc9610f792fc601f8bf09a3b0b945414d1b9426024268cc6210c462bca68bcbf5042121564bd88549a2b10c42644c1b8cae306c31d4d1385ca0bf2688c7050fb9343e37d87dc9a1b0b0c3c74d0b8cee18ea684c0a1013a1872483c973120d341e3c287ef12ad341660f8c9e925b25cc4964cab8c4219f46554d038e1e300466787dc99e7288c3fb8a3a98571d146154c95803602cc64a4cf1866a106a674c6210e1e209a521c70f0fb928ee06c8570944f1d143794971869610423f7c98319e51fae2bd8a3680bf1fdc050809d00b6017c6788a3b0bae176430e880d19d220443f787eb148e292c515868b144e290c3ff899312e625c43e78ca7994e33b606c8a229487020c02f874d148628fc67684c69a0311542b74cff97461ff267eccef100133ee310874d17171ef43fe8b8b12c533e633b8c01196a2002521c745148533de0f1866a99eb0f1418b4cf393021f72678c05b00be1f142ec4ca9878a0f246544cef97461f3a513c3c5144d33b6238856e944f01fc02d83c9144e0dd408f80b30ae133ae4ca878d12b725744ad4ce990121872673ca1b068e287a672c7c51475338e1e487fe99c31bf466e4cdf8d6a1ed266ec6230c79216642c807c99b71d143d84923924a248a66cc6ff0fb9335e00d811b192933565b386e299a70e1c3f04cd183460972590cb130e1e2c82667cb7912fd26364c68ccd931e2552665c77b0de1332660e87e0998f1f74662cc1d0ff9330e59087ce92432f044904cc1813a026c65fc0d9067e03d265ec7470c52195a65dc1b316e932ae0d9863e8fef32ac3fb8a370f7e15ec5254839927220e465cc9930ff932de37d863a8fef32ac3fb87bf149532d64c98cb192e624e2657c1b305fa2e9c5bb47f7995e287c3fb8a2b1962288a420c7bd12be) (ReplayFast.packedGroup 6 0x3a0e0ea80d9063918066e686011d053a462a8855310513a3e15b84189d1b068c12d4e8394d215ec5828e831d172af41e48e8b137a3872745c8b317422004744c5dd1d0f15c406c8a969d0b0d3c73f87d69d0715ec582834f149e3a063eb8a971cff315c06c85710ae60c6418d85f50cca0f6c00a81f49cfb0f146f78a968c0337343df86011c1939e606c8c2c8c03180419087bf064e0c8c54a8a4b157615e46f780d915960f6c1ee85710ae617d423180151cf139ee73581ef0aee17d47234e798026257a735c1ef08e6391a300c7bf0c0238342bd8e6a9cef00cc01b82109ce7024c04b82149cd739ac1e28df1152939ae7368e6b05ca15e45658e73100239d62ee8e689ce7264c4c888b70602156c471862115ee39c6235857301b22a5214ec293053a0832737c7c5147139b63e28aee9ccb03e41b246018f7e18047324e6797ba231a300c3c906fe1efc7068e671cda344c45a88db0c020fca736c7bf1c1a39ae0d987c50af62bba734ca3b1529399e2c18e4f10020f247324e4f9c9e39962bd8aba9c9f264c45b8ded1c9a0b945c68999107e264446283c906fe393c1f8836506c6344c17f82b9032202ec2bd8105142221b4437882d1142398e72982469cc333045114e5f887a190a72ec74d15692df60828b7d048d396e55b8c9f15713966576874915d5395e55b8749157139563c282050f15394e2a8862f10fd394612786f29c9f0dfc0ba83f29c9b0b941c28e4b817a0bfa724c163082d391e00b8013007d391637184d50dcd390e435889d048e0da405381049c830754106452b8e2214ac3c24ddd8c461d7c6ee4e3f82f2180a45dc1b30d2622ec6894e3d8366190a71dcb030e9a2be242bc29910ad38e628b8d149b9b373471aca7515021efc707c57b14fd37367078ae71b9a2b9452e8acf1c6a38de3e28adc9c6b0c9c2a78a35137e27f417281b30d261f3c4b7892b116a238c71483010c4a189c3108623017a02ec56f8ae1104a212421f86430afa1c445608ae31c6711ac3548e318ece19a26e6ce0f1b9938be45789989c5b2b7c3a68ae29c2f0adc3c64e0f9c1e15ec70b4e2b8f8a2b422dec5c10b7a212a714c3271bdb0b946f64e278f8a2b6a712c3011c431edc2b0863e9c2f385c56d8b050bbe388440083c507922a5c55e8e23867237ba710c5df0b5a153c4eb8a1505ca264c4c8899710fe232c491858f0b2203f408080ff1c2a38763e08af09c2f385c70e85df1c3d108e21184409c3f1efc56c4e1d90020f241e287bf1c372a5470ccdf11575385e17289931322265c46589230f8a1efc57789d314222b642a785ad0bbe21fc2c8858f01fa040407f8e158856372c31186271052002c43b88fb02f2180c26784fb0961384e2a885531049384634a8b769c1f29a43df8e0d8af6299a705c7c514bd382606c80f08aaf155c4164e0787920ca467e4e05947a28145a14e038a36315c2fc4e018c5e37fe2aa88e29bfb07640eb8b249bf71a743e74df98eae33fe67f87ce9bef31ec10283f09beb299c6f18b009be70b0c1f84df1866e37be06c83189bdb0e0c6f5c1af05f937a610a8213031e07726f3c8f31091379641f89989bc70b0c19183f0971718a43ab8b8a9bc326443fe4ddf8e8a1eaa6eec63d16461c1c4254ddb87a20f3c5a14dd9905a227c1234dd782022cea519ca33002e004c00a890e9bab0b944714dd391622d9463386e29b9337240814dd18246040a6e7c7bf14d137363df8ae69b8f18946e34dcb87922dfc4de4dc990d62c8a6e3c6271649371647284b09b87370c194832514a1370e52b832714dd3706529832714d526f61bf89bc9b7f2b942d78ad89b7b144428d849e9b77096439f45278a56149c5a14db995221c145464db794ba15fc52c4db5855a0ac40d24db383da19ca6d8c2591af21bca6d7cd790de136b604785170df2267c12d4dab8d5219a26d4c51b0a2e10d26d3c041007a15ca63ec62918f936965418da397ce20026d0ca93193e2a426cfc7470dc136760b4811c9b3734646aec7050c75347e311863a97a72f4c57d870515d9340e347869915dd314604d803a97a71bfc3878aea942f282c5e9870f15ba16bc56849839306285c3ee4c0181ba0c625e9ca0b142f1f7c1c38a750b5e29ca509c2e10502283e13a86f29417334c503c7dd0e1e29da501c3870e1e278c4ffcc030fbd27ee033811c93ef010401f867293e71bc44cf874293df2a544af81a3062d263e0d0898e93d71a643e749e7867e29aa4f1c1b316f5277e33b8a60939b0cfc546498393061f724dec2e5064606cc17e49a3898a10d24cfc6f104f61be24c7c2770395260e54f85af153925f60d88b7492f719dc600401f93a2007a4b4c9b712d1259e4d7896692cb27644b249639382258a4afc9d512bd253e4e6894e924f26e449349259356249248ec9c91239245e4e289169227269c489491193662442487c9bd121d25ce1ea8bd28123268c04848d79342235a4b5c02f18a1027e150809e807700ac01d4023812600cc0114091933e024200bc0170121005600a80908027004c048401f941e007a4b4c9f3003d259e4f5801e92cb285c00f496393fe007a4afca13003d253e505801e924f27dc00f492593ce007a48eca07003d245e501801e9227278c00f491193de007a487c9fb003d235e4ef801e810f021c00f4085810a007a020c041003d))) (q (ReplayFast.packedGroup 6 0xf2453787c114ee285c60cc98512fe22c42c8858f02020d842838dc710fd285e19c8a1d13ca26a41aa89830fc2285c1398c1906fa0e2c53e84150826212c16a817f164613e47704ef38af229c2778cecf100136fe271854691433a8c53f88a11b7e25fc5d088011ddf1774776ca3b14d536fe53a8ea31b7e29fa770ca1f0026005c00a89249b7f16fc5e68a6f069e15e453887c10fae282c35f8a7c98331c643e08a7691430f245378a6b143e3a1243ac8a10c0221d460c8a5d1432278452d85af1dce334c1e883cf079225fc4588ba10bbe1ff42a7858f0a0e15ec42a88bd06553066450860118323b845678a8b1d9e20042da8dbe9dc33b9c5448ecf1dbf16fc7704dbf983a334a60cc875064e2284172860107a20f3c60c89fd137e28d45678a8b15ca3b3c2da854f19a626144bf887f11622e842c785910ffa141c0808b231d263ada60cc87506460c9c19088a10c020f146df85bf19a626144bf89891162248c76f85df125a0f441e282e50a9e21fc2c7859101fa04042bc87c10fae306477586211c2a281435689f49dd737bc5464edf9bde2a22767c5dd147536fe1e783d105ca2b646df8a111492153c2ef8cd3130a25fc4c4887f11622e84491858f0b221ff428386dd085603f441a884f11f621e42588179099e180a43ac8a105ca18041c3887514ba28644d289e114b616bc2ef8ee719a60f441e7898512fe22dc4588ba11a260bfc3fe854f017621fc2c781931dbd21d6450860110ea2b3c75685b519a63b3c4c24ead959e2b9454585b519a626145ee8eac90eb228443a86009dd32a345618e7915d121d6172838710ea3b9c4dd89f9146216fc669897f11862e841b187ff10022f5c14c85e31d893b9e2d785df1dc3334c60e880090eb3b841e483cf07a20b941c385bf19a626144bf8989116e22c45d08923171a344c7268ded05fe278c0d480bb1dc6177c2a787fd0b1e21fc28386dd085621d44edc4b111f601644ed800a90eb013c267860302f221d442a8ee58f822802771c7c115a13b861e783d105ca0e1c2df8cd30af626144bf8ad913a6284452488b711622e842ef854f1a260bfc3fe858f10fe06a405d8edf8a0e10ac5924edd8c4219f431f4edb82ae383276cc0151225346e6f785f70bea0f6c68d4ed7802a257a5c8c2e517213b563ab8af69da306bc18144a5879e0f4417283870bc21fec42c8b23105a212c72184a50e1618bc3704ecd8db6091a75dc0d901e53ac66898ded03522cea706c2e51bda0bfc41980a710de0412450c6011c1a228451b8a5d1d423ac475d8ecd10023b3c4c94ecd85ca0e1c0ac8ed106c93ac67508a5d146e160c7668ebb146a26fc17283871da63ac43ff4ed385ca0e1c14c83631da3231c767c8b713c63ada766cea114ba28dc51a89bf13fa160c7638ebb86463aea765c2e5130a25fc45b887f11860d941b1819b0dbe091c02981af020a3b2605d83029d8f0b941c38ec517ae3ac64c98991116e2f044628e4d1bda334c1b285c51d6221a44244ec585ca0e1c427885510de3b1466987df0b8a171c4248b919bda099c5c888b29d8b0b944c2897f116e230c75883649d432974172838715ca0c9c629896f12da2f044628ba10fbe0d8c3ff86fb0dae08ec3a286f315c1314e5728a5d146e27043e786750d0e1a7434c8adf15822b8c6168c2f1cf22fcc06b80d318a61dbc00a803c9143160c17283870b7e334c4c2897f116e230c5d0836506c61ffc40082990bba178c2f08ebd0af2228450c89e114b2213c437856f1d6211ac1908a610fae1d3435f8a6491430a644c28583070e228419083231d423b0e51d8a8491430a6445b82e51a2637b417f8eb10352156c437887f11421b7c1234ec1817a0c0a75fce8513e13af62ee857b1cd13ac61728e4d05fe02ec0824e0d8c020f247068eb1146e3aee5458e8515613ae649d88729d6f1f0456e4eb58d7e1f5a758c3c91d62286c5298e8514ad3ace3e08a5e9d6316fc669897f130a22dc1e482e5070e3ac41908eb31d5e06cc181855b0af221f43eb8aad0c421ab455a4eb39d620c842df8cd3079e0f44750ce61130a22dc496897f05ca0e1c73f81b30fae0c0c33a8c19017a02ec2ad85671d4221f4321807100ea189c312871b0e322cea750c985125a25fc74287d713d2288433a8ea116453ac62df8cd3130a22dc1e489e31cfe3abe3e08ab29cff0d3c73087d70f8239fc5464e0d9d5e383452e4eaf879e0f442c18e1b13fa26fc51a8a8b15ca0c9c7558ead8f9e15f43438ac11cf22b7a755c32705ca0e1c4b7896d178222d44628cd30fbe38a46898e4d05fe13840d480bb0abe2124426882d10fa21a444d862f020a3aa612383689d4f0c841938e359bde2a5270dc3c9078a15ec70d46018c0238d2752ca7d0e9a29e2751c57b14e93a86710882a9d3f1aa45f94e9d91ca2c8a74dc46b0ce520ae749887d0c7e0bac4154e938c4e18944144dcd8c4e0772300cdcd0c022b9c3df8e929d332b7c3ab8ae09d2f0dfc1e482e51166230c5d0836506c61ffc40081590532142c48fc835123e17a2749ca5d1d262ac41bf832315ca22ec71b4e938f7e1f1456e81b315ca0c9c45d869306fa1f3c4ba896d112e2e8474988010bba2a2c62b8337146e270406c857706320c6c22a83db03aa39ec6938ade9d2b2b8c3a48ae09d272b9434983c515160cdc20982b7041a) (q (ReplayFast.packedGroup 6 0x33ae67587fe98a705e47078a74982f115460b4c038c5a075c32c49218862139422648078bbe29ca052c9210c0500d605280348c030a44109417985ca0d74300817913fa26fc51a8a5d100e2b9c1c38c03102a2ac41e4832318a620045eb87ff1da637144c2897f131622dc461883f1c9a0d941f981591e1605ea6e2ca3513fa334c2da8e97137a3ada629c323070e0b944c98991133222dc5e088c5107e3934669836507e616d42e281511c19300e0bc835d0c02201c573838714ba28d44df89fd05ca2b8c73e8c0310022f5c3ff875518a626144bf88b711860d940ac8b2310ee153c6e24c03870e26445e08c029d93066c7664e7d86ba18040bc880710422a2c19c8179151638de1e28dee9b8b21fc3e08add19f306cc7648e9298a70e1c601c7df0e1e3ada5c9c85111460e1c1728cf8901718ac6fe480794ba28d44fe82e506aa202c4038ab115c60f241bf83231726237446d88d9116e23145d08ded1a260d941b18801094b2f5c3ff81a902b20a6459187491ded05e6300835d18a605e42df8cd312fe2e84252880111d31774280ca3b14a512961e48a5314ae20545328ecf0ffa15e43a2874d14b239c4530417998a618041ae81791dce0e1c76f85dd0bc617842df8cd312fe2e843ff8501094a21de172897f11860d8c14c8365130a22dc745807d109e2c8c451886f1d96154c748810503523b023c1cbc11db5081e6018cd282f30f140bc8be7067e37ba0bcc81502f217742df84a5040e140651d89e8894b28ec51042078bba149c172838719a6261445b897f1186261c4a2895b0ff6140410384a50e2e0afc2ff878a894b0b94669897f11860e1c1e880bd0bc2228443585df017604141b48985116e3a2c4c38945094a066c2ad887e8a4f28ec54942078606081c10181b30bfe1e3477f450185ca0e1c74585df16f60bfc6f68e4d035202ec252423d98060bfa0bcc3871db626144bf898919622e8449187fd0e8a39f40bc85af047a00e45068ee512f615e45028e7113e908f64bf8ba10ffa0b944c288b71d16262449188b107920f3c1e8854f0b62306443f858f0a4e3c4421586dd00ae371445041799db60b941c38985116e24b40bc8a0d1dca1c3c0d9868f0606159c71e41799db626244918e7d12fe2e843fe88c3130a22dc44a83c9079e0f441c382e502f2014c02b81af1c6e16fc05d85790a02228441a88591e1a21ac4808847111a180c08280230a620da43a682bf0f0608f40ee820e8a031d4c3b08a931592108e73c8af482f33b6c4c489231cfa25fc5d087fd05ca0e1c4c288b71d1616fc0bc8055017a0c0c0d481b30af2108c78888a08847241c4748e9110fe108c2b541798ffa0b941c388b71d160f241e783d10a4e06cc18180bb0ab621fc7498877114205e428086028a4f3c442938efe9cfb16fc73e4f118ea63bfe3e08aec9db716fc6694cf996f63b6c67c4ed1800a029c71b82469d5b0afc38b87869d17009401383029cfb026404a86029c3b08ec3a28755048e228c42886f31481048e02982e50256048c1818cf986d206a41234c538c02373c300835d0f7e3a2c40a8b0318a6264c6588cf90bba3a8440a8b030ade11542358af912f6387267ccea1069e39f47568af9152e1f045788cf91d7b115458c4ead9cf22a5a629ce8918a539c63568bf298a7205458188010ffa0f1454b8c530e8a1d3457c8e711d4315e45664e71949e276435686690cd6119423481ef03e22594727ce4701b60c62293cb23109e16f443c85269bc70dfc6f14e3f8792200271bc2e507063b4270dc5150991385671f85a098a70ce44058a968c0318046298ae51c3616fc669897f17423af44004c538c0215ec4fe89bf146a29741938ead0b06314c75083d1079e3aaa68dcbc319a51806300899317ba346c5738a5d15ca0c9c3e786931c6d346e300835d0af6299c5828e4f06420c8c54a8abb101e3b3c68d8abb16022bdc3a6899319623c4268dca1113a6299c4cb89231322232c1728d1b15b2153c2d688e30b62385268dcabb1496346c7384e4f8c0215ec50889d3160a299c4cb89231322232c4c988b705ca39347278eff15b2153c2d688e31c2b163c2c8810101fe38547364e4f8c020d742bd8e4f160939c606c8337149627546f7857718ae0c6c1ed8e6a9c9f299c2c18e4f101e2c044c98cb11ce22bdc3a68a951e230cdc5808a6715ee1a0c06c8f110c4239b2788cc230cb139c62bc8e71159516c62d88f109e272bf43118aee9bef0dfc6fb4f1181fa1642787c59109a6165a71fc1690b4d149e2938e3e9e1b05e4785c84f10f13c260f886729e0f07ac18b4d6f85ca35ba300c6011e0620041e283c9156237c45454f058d462fca781c5dd1e01215e17282ff06ca0d8c05d815910ad3c0651d8a8a9dff177c77ec57b15b135be1c28d6e9df713844254ef996463bde44e82469deb101c6f746018c0238662bd8a949b8f06a418046019d9e20041e483c50c01285e1b4823b0de521d64de8e6c8c0315ec70c435d8c0221d41ae498387121f7c133836291430f441e78b228db31c6c4be435d943a26a453a83550b7e228453985df0a9e15ec53f8a17132626444cb8bc11196248c4c187e1179a16442c7827309aa0e2c07f835d00b220cc43f88fb10f210ac36c84b109f638fa50bca730a9e29d42ef85bf143a27944d488010ffa29ac1e283d1079e) (ReplayFast.packedGroup 6 0x382a733c3631cce1f3a6fbc37f05ca2c4c4b788b5118a31ec1b18365035a06d40ac8ef890f70dfc17289931322266445b8bdd118a20fc63d82ff16260d8c1b283f3032209940928151037205ec43d8886908b032c53388451a1315f452c4845819629a41ae881114ca0b941aa8d090bba37dc52d87c514be153c422856e9d7323f4022484588aa11ac4228a609a132994172835d0f8a297c52988111a121ff44c8818b1e2a296c2a788e30c42344e73c8a609a13269c50d87450e9a2984235867303e207bc2b78a1f8be617c47234977990221d66058c9e81970d7406588751e1a25dc78682e51a2512962528ef690eb032c1ae8a1f1e2231441ae88751a113a3e5a8887290eb0c9c34c89eb12ea225c3e28dcd12de15f443a4e89806600dc50081b3042121d617288b5171a24ac4fa8ac303663ba41808e2110ea238a73bc099012e1e32736c3cf0e771d543ff47398e721cea6e6ce73036628e26e2c18b066e1052684cdf51529314e2be8ac28fef342404e80a10fee187a50fcb0113a315f456448758c4a189c59f40cb81963c3443a897796062af462983c917b23bda43acf0d12ee3b4c43a8f0b1b9925de786897716023c6c55d49779e1a211c78d869913d626d451489f112de25b449588b5174238a440087fd0ea61f1455988bb070a3ba46ed48479e1a2ae41e48e071002264c4cc88b71b89032e50f82e506ba0d5442385dd13a2032c58287c515de37dc56c854f0ade11542358af7108b188475c897a9017188c43e40cb9d120c9c4f5896f116a38a41728b8d12ea225c495869908ee0d7472687c5019606cc7748e730602212c710884511c6008c3128627042200dc59f40cb864e27ac4b788b505ca2e344ba893b12ee1a642ee83551bee2b442f285e70a9e238c51c8a010ade15c422a846b01962ba4056880a9bef03342e58f150b4a060c08e80b317d9202e3a6880b0cb902b62a782e5017604040564c638e921ffa4e8cb0116060c9c4e8896f1bed274619389cf141a0fb423b82e5125622d471487c515da06cc34983010f9e388405d897512da20ac44b8845114e008c10a8211051e0b22423c477143e0d744e88c63142a29345828c53064e1a644ba896d112e2e8440087fd078a0f441e78a970e9a1d4c42c8847111a008c0c583371d1e37a2631c47705ca0d7473b818b1cda264c4ca892d112a22dc4ad8f1515b2153c631887e9e2b172c2f586189cdb292c4ea88010ffa327c54a83c50e8a2bf419b841508320ed45a382a11425318e63186331cd9318e0c58a491422292c4ea89d305ca17ec5778d030366189431086271dd22cfc1908ec11e2a212c4248845111623fc41280230176318c18182b706fa083c20a81dd078a01ec0228cea9e2b098415f87131a5e1e3c291861e9d830b941c28ec0967f0b946f68e4d06022cfc4244ee9887e1c4471e4e7788ee0b94193869913d625bc4ba896d125622d444b8ba1171a20043fe874d0ea61f1477481b31ce60c0471080bb1cee20ac4504e018dfa18ea4e8cb0116060c9c4e8880113262f746fbc7cf0d2637da4e8c9d1148e0f14549818b066e10541d98ba91a5e14fc30f4a1f85ca0d7450f8f15103a3c34689cf171c023c7c5088a4915760f246894f1f93d625e441f8f0b1dee3c762be8aac9c033c341728b01141a273c5228ab915920f241bf869d0f9e25bc4b688b5118a2e846f68c7b05fe0d941b18bd70ffe06a40ac80a7024a0a6403e884f164620a4451886f048e38040824f179e1a0d5478b8f1b157626dc51589eb12da2e8440087fd1b4a0f143a2874d156a3c7406c831f03e215c42f98e6a9e3b19a43e286d09e370f2477b8f199bca200278bcb0115722b2434e8e069e2b2044788cc51152e37d60c58902943f0d7450f8df5103a3b4c7858f0d10ea37365d588b512f2236c6e64f0d864e0c8c55d48759da63c2c2ee8f0d0e9a21d44bc883f1dee2ad4235857501b22a12786c7ff132626645ee883f1b9b27ac6e6487593d621d455d4f0b8bba3bfe51d8be69a2737341bf84a591ba236c46c88b7118a2e846f68d1306ca12941b14ef786fe37ca76fc9bd15a13b4e580832715720dfc45d8df78f8a2bb26e2c83f1b8937d64088e88943f287c4008993133222dc5ee883f18a620446e683270f9e0c9c34c8dc49b9b2aec1bf8df49b8b2c046fb8ab8943f0f2450f899317ba314c4088abb1b8627ac55c4c53960a2c0c19389ea943f0f241e783d108ee1ff450f8abd1576370c55c89b5145227c434c874d0ea61f3c42c896f12ea1f14423888d125622d444b8ab31c5206cc45d83851bb61c44011863d1b9a084250fc7fd0e8a0f3c1e883c508ee0b944088a15149a2c145818a97064e1a643a687530f9e2be442c896f12ea211c44688b5112e008c0c583371bd20adc208837d11760bfc57880b70d4603c4335866901a207bc232896486bb0d740bc8dc518a6287c777881514de0f2453a880113222f042df8bcc943f05e47778a1e99d71d5415d8cea9d9b170c765c38b0fc1287e1ae8dc50fb220840bc8c5314fa29d42bc8a1e9d2f0e24727c7170fbd287e5388a1f1c9e2002646cbfb0e1e32345ba4a1f878a29ac19c8a1f0ffa393e4c88bc10b7e1f045054a1f943e26ac3a2874d14f21ab4335866903de07c423284691c9e00fa73ec2710fbd383e38687de9b8b05e454087bf18a5)))) (q (q (ReplayFast.packedGroup 6 0x1f7c4c2892d116e190c2b3830280eb1f341c382e50bf63b9403a8985130e25fc44a895b11862e841b183651cda1ffc5eb81590e921d3443b8b2310aa21642a7889d121a223443f819b048e07740d78717057e160434d820f09021e3a03ac07506463b942ee858717223b0a03aca031d8a280c5c4838705ca01d41048a0317122774459856093bb334c2e38e970b8a214445183870fbe1bfc2da82e511862e8470e83631cda000c1234561942e334a03ac07900ea01ec2f28ec6841326144bf88b711862e845bd8ded06c60d9473687ff035205643a4824711463b9403e412388561fec422838705ca17ec5c989dd130a261c4bf892d116e256c5d08e8b024606cc347870f1d8239dc7748ead041238f44258bef087a23fc022412385ca0e1c4ee8985116e3a2c4bf8ba11186261c4ad898917260f3c3e685fb1dca3b1461087150e2e1bfc2b08ce10bca22846ed889d017a048c429c0fd10a533862ee8eff1723205c73f8ee28ac317742d58561172130861728387116e3a2c3fd83cf07a208245f788a110aa23f44868c21008a1a6c69f8ead04063b0442549dd870e1f7c38789dc97271fec1e787cd0bf6280c5c48ee51d8a27744c2898712fe22dc4ad88c3174239345bd8ded19c2395438a86ff1bb617945c94ce1879e0f445f788551bb62434610c5290b0127761e285dd06aa334c2d585b513ba2e461e48eae93bb205c30c818303121f045468ad106721694600811c8ac3205c2b0484588563a9c52289cf141a1774422832319c22ae2422c38705ca21144c2897f116e230c5d08b7b05fe37b41b183650ffe2f5c0d480bb02b20a6442c807d105a228c7314845870e0b9466987df0b8a171c5c888511096252c422871d13c622cc4618ba106c60d943ff8bd702b20a64591484585ca18c445b8e5305fe02ec7584631918e264c68d442b870e0b942fd8ea9085620044c98991116e32c45e088c51d16334c3ef8e9706c60d9438a870f0dfe04a4762883310a2212c424886f114623fc77285b5108a27741238e1300ee1d5414a887f020a001c31886830cba308423d804493bb22dc0d4819b0606157c43f484580f201ec768810488573aa477b898712b610ac04c80971d8a1a3c387878e88573aa477b897f17421ff43a98c9f05ca0e1c4c288b71d1621143ec89dd0b6a153c21589f113d23b940d98c1983160c0c05b84a4885725fc172887d1162163c21584a317421ff43a283cf07a22c8c60c88e509621f0426689f315d527764228cf913ba27c44fc89e9102e3afa67ccef712fe2e843fe875305ca0e1c4c288b71d1624b41e783d116463b4c0d9868f0e1e33e431e4ed3908a3b4a77bccd30b6a3bda77cc62b10fd3bde42283870fbe1c3c769c7c115662b4440b8e7e9d8b1f0451c4ea9870e0b9475388011326264445b8bc119a61f0457681b30aca0c0a753c3c507922a4c55c8339102e0c5c0c584190f031054151827f05c1149e06585270f01161e2f385e5070e0b946698e970b0e16e42dd8365109622bc59189991cd938761c382e511862e841b28e6d17ae056476242098f0a08243c54e0d8e1e1e12293c5271cea0e1c17283270d3227ac4b7897512da2f0445a88c512b62e8466987df1d2e3a2c17e8e6d1ade1bec38a86ff035238341b18e1d0ffd38366b782e5070e3a2c3fd8e7710922e4c44d85871d51346e1b186d70ffd149e2ee8526942f0b941c388478aca0bfa3c0c0cb1a363c344238845142e2aec51489eb12da2e8440087810ff9211e4238b009a37032c1c382e506ba3b4c68d88011326264445b8bdd1782231466987df1d2e0d8c1b285ab0e2a1bfc07c8e0d064e16d456c85eb0b49383609482e5070e3a2c5bd89eb03522924424889b048e16d403b8e0c9a370f14753838705ca285c17f80b71a362a546e7c18b0949346e1e783d113d625b45d087fd193e1d343c08d1b1b9d3b4e1c382e516020c9c76988011326264445b8bc105fe15946694ed3878a37c454947818ea61d346f682e5171a0f3c1c3869913d625bc4ba8bc1112e334c3ef8d6f0e2a1e044268ddb111a00cc6f44e818b7216ec6ed4e43978216d46694d1b949227ac2da8d1a9c1325fc458858e9b9f2dec0d48ded1492373c4f581dd12de38244454e0b915e262a704c2e5070e0bfc5e088c519a635bc7214a17870e0b944598bab11862e844c5897910021ff464f8cd30fbe3a5c4f587450ea62bf437d871513a628445248ddb0252285a6e7c093012e2924675c69913d62e5410944a5866e3822065c0cb094a373a2b0c18b0c31129606582e506ba158467587bf142a29345818abd07920dfc19184a499d71774670c56f102e062c1a786190c3a1f5c276848b0a1e1522657c487085e1132610cb23114233aa59fc68f19c127663118cae8ac3032c2b087bf16062af4422c3231e351586065835d0f7e21143e08af10d1e205c17289d91326264449688b71dd2158459f8f108ac306cc52788e30c7e153c2b08adb06020c847404b3f8366275c5268a150c4218943138af9167e1ab461049d9949e276440b835510021ff464f83c5152e1d143a68aff06722be418b81f1142610642098189078209e45a34ce1836633826fbc54f171521ee3fe8c9f0e9a2bca422c7bf1605032e1ae85fb019629a450c89e114ce29944228a571b860f2443d88011cda1ffc5eb87491bee) (q (ReplayFast.packedGroup 6 0x3ca6154866a9e4f07cc3394f258eba2152791c4dd0fb93c8605381029e3f0dcc154825c9c9f0e5c7274ec3806200ac76148cd8bbe20042c883c501f20dd21cdc39b1066233261ec80f18793c6e2e287dc9e2f10842574ca5994a0dd2788c39d06e53c2e15382e09ae30f446b8412d87ea04b41f84eff85a20ad277bc1e507b60c72769c2570de53b462be89b89d8f15a41804ec38a8a128275fc6930366327664e87ce9d77018c015802f046a08e415182e29d631d3469f4ead805a00ac75d49ff93fe0bfa755c43b003d3aa6387801e9d4f02f4747c43f08722cea745c5bf0fc139fe43e897e9cc703540764e5582c6063266ec1b519b91ca6395872900d51d0603380650e81387635f84a087730edc1dc806a9bdb26143ef4ddf8e421eaa6e2c545093d34f62a2861e9a370dd413c837a9a271e145ce87ce99f30a540ca824499d30b0c34c878c99c30e4419181b31755323634786230e9218ec610cd35183324ac4ab4bab925a22dc31e8b938f720bf25c8ce8f0c7528de51b80150026258a5c4c5a50b52052c273806a967306b459c4955872e17f638d87de88f3189c17388e288771c3c31086770e9a11e43fe843b0cae306c6748937196200a426e892b178225645ba87df1cee1e1409a826f00b22fbc2fe8901087a011221dc6770c421c3c21d895912ae24b45e0863b0ac61f7249ac039171110ee3a684790ffa142421d80390ffe24d40ad86770c421c3c73b878510aa20d447e88ef12aa18ec5a889870fba13642fe804492ab142423dc41f08b911e63a686770c421c3c4c98991132a24b46588bc112b62dd431d8b9717f632343ee87df1cee1e1c137818f09ba0a3c09a884b10a2229c44382c5165e06da21dc74d0cee1884387843b0ffa264c4ca892d12b611e431d443b8e9a19dc21d8e7712b224b4340443b8e9a19dc387843b08f61e1221dc0390e9a19dc310870f12b2255c4aa892d17822e845ba863b172e1f743ef87ff04de10ec09a89351713212c5ac49358e9a19dc387829b05222fec49a878696b314245a0c15b1645277635e8047093921163148b408e671a4c3e74123802a005c01e403b81960d741aa81230fb221141de8819070e0f143fb803b1176277201dc73301960d741aa81230fb221141de88190fee0f1401d8a8c8e67032c1ae835502461f6442283bd10321fdc1e2873313bb00ec54a473381960d741aa81230fb221141de8819078a1ccc628857d13ba2a1a399c0cb06ba0d543ec83bd1032151435a8b5912fe2e840c5861f0c3a052c2ee83c10ffa1ccc6ef4a03831603da4eec3370316106407b827f028e0f0243bc5e5181d2116091838707920f14065835d13ba211445d8876908b2acc40c884493bb0f241e280cb06ba277443bcabb103221da4eec3c9078a032c1ae8a030afa2ab440c89dc94070c9c09183c9079e0f445018be7172216d4669898517ba2e225c8c9b513e228a41938eab17131f3c3438e791569280e1938123078a032c1ae881916b226145ee87cf0d0e062c6e28415135e2a3c50180e518592d661ae80cb1032151466985ab121922ee19388ba942f1d9c3354a0390321fdc2a286b50942193c22487ab0f6a1d1416d806b0312187c30e85ab0bba331466949dd9b8a2a1a4eac6870f9d048e1e480cb06ba06bc3df8a97157a204c19c87d70d7e048a474cba71db90b262f287fc835f0f241e280cb06ba06bc4ea8a4b160a2aec40682c911d124360c5861e91d3203443bcdc5152906be1e483c506aa06bc43b8a4f152e2af440c803b83160cdc20c827f0782052c0a3861f01ee151401d4877864e0df445d83c90f8a20343fb8ab3138a0b261d982c9031634bc423c5430c3d0b265d4802b005a26bc0eec18b066e03da0d7c32707920f140d788bb03ba0b22422cab31b8a2a320d7c3c9078a06bc164482b885e112a0d7c77f079e0f241c181af078a077640687f70f8a2acc4e28a8d03ba34bc16d83370825077640687f70ff22fac0c481dc835f0c9c172863303661a4c3e7896f12ea25b449588b5112e2e341808e890176388441588e31116229c3138621035d161e16d84168ac3153c2c8452792de1f3a164ca97157a20646e242bf85b61ec20eec4170f4a187a0d7c1dd05920832065c35d019601d453281af057d10ae1328362857f27844d28a19070e0b9415f8a670a4e200473687ff17ae1d24215898512fe22dc461836306ca0564427807d164621bc451826506063b0405d81050a9e21fc7498eb288570e1c2154527870e26445e0842b8fbe1c3c75942bf93c228641c382e50856149c4c2897f116e2f744618ba106c60d9473687ff17ae05643a48b231106227415f82651b8630646e045278bba27844d28a19070e0b946698e970b8a171c4258527116e211c51d8dc08a4f231c4c983651cda2f5c0ac8b2289032d6417f442b934a28641c382e51002264c4c888b717ba2f044628cd31d2e0d8c2da85c50b8e296c4288887057e066c6e042658322099412342bf96260bf40c88265037106be47481ae84131a2c52f41af8792295c5298a65035e25fc5d081230ffa1d3468941af94a6334c2da8a5b033717ac51d4193832606e2091cc511be901d6065835d0a4e10ac4228123070e0b940cd80750132025c762868f0e1e34f43c7419b9d162e245d5870f13161f7a03ac38705ca01d40d9868f0e1e) (ReplayFast.packedGroup 6 0x32a203fc05f149e39845258cf300fe02040418a47146616d46768ca7132626445ee8bc1145e1f3c6368a3f0d0e339a676c09d013633b407a4c15815e0322517c0a10136329c2be87cf145e19d460a4b89857a2e227d7c3cb0ec61ffa50dc3810fbd1fde27f850b0f09017e3fb880d1012292c04e805f0142286c2ee86169f5b069c5ba4fab898a168258ac6a516293ea6339866904421b42672c4a30b41286e50d8ce4948f028404e85eb0c2d017e2e5805e9437291c4088a2b19e61a2c050809d010201fc04186170bd6329c3e7897512da225c5d088010ffa288c1e2874d147e3ea418f81d503d2286c161820d0f8e06cc7704fa980fe016c06e811f0fd232a27d3c26d07e13e9618f822106313e8e08d83789f431c1431e4f9f8b721f72634c70f18d13e762da87dc9eb73d6c1f94f9b8b7e3362413c68d104d3e6608d85a69f2f34a42df8957178233626e3c52d087a1e1460c863a98d716fc635482f85ce371a177c82f05dd3e5631f87b906013e4e378851d08693e461c08a829f1f0b743d64f8d876a2cd21d4c3a906e53e2e37e86e09f130c6c7b183189f0f096437b43a7874a0e9c0354b458dd20a145a2873e8e770a4439d4f838fba1f8438a838b10913e064568996904f1bf4413455789ea052c03545558aaa155a6e4c139023d361e09c811c8ce315143548a2308d6361c7c08f831b9211441df84f30ce23e147bc85f30c2e057c2ba4f858eda17c429046718ede19c415187ae9f073e0451186a908d615146c38dc90a993e06354846b1e0a30bc3b78f790be6035c2ba4dc9803a19a42b7866f0ede287a2cbc5970b1e055c0948dc89eff24b445b8b930c7d3df63558f7b83ce19aa467c387072e0f4c46788488dbb25fc45889850b22163c1b086dd10fd3de651180150026005c4b34f77901e3ab616e87b49cf71ffc5eb815505262c8a735c5451032187a723c029004e190a4a6c059129a1c726ddc635172532065898b5b19012e261608b42801b00345c443b9801a0ee250fc00d143d048e00681228e73003439c4729801a1ca26d8c00d1cd536be0068e469b4f003473d4d79801a36c2697c00d1b75021e006808698ab00346d74085801a021201ec00d007902260068088807f003401f4beb801a369a020c00d008127de00689f68e6300343984ba9801a34ba39fc00d0e7d2dee0068d789697003462a4b49801a2faa5a3c00d17512d060068b4a80d700340354b3b801a2d1a59ac00d16692ce60068b489393052c09f8376938b04f408e49c18e8a19ca4d5c00d135526de0a08416935f13fc5a049ab8e8a1d344fb891c805f10fc21c8b38805b1884017802d134e26aa016cb7512fa00b24d5cdfd16460834136884a934f076414e865880631d8c32c402f836200b60d58b3a80570cd41ea8d38804306b4173830080230cd418e400f8d821f5a006c9af001a26ac19889a6801b003419089a6801b26bc018802d00560044007800d16f6257c2be857b124e270406c80ef0042272423585750c1a1262010c02f138a0044007800d16f6257c4d78ead0676244c34981b3005615ec4e08df5136e1f3c4b7892b0042159c76e4b7b934e0cfc4d74207840e2dea7bac7731da53dce38d83930fbd3dc63b386f09edf1e4c30d4f6d8d562fda7b5c38d036a0c127b4c5f70ae13cde2278576804300bc4e281b3125622d42978edd060a0c04139838f004126862a7887c933b0e542dd87e0804300bc4e289a10042137c21c899d10913b462f388009d87105420887a710353aee3ab87fe97b30adc3d7499d933a008417482e710492f0e29e87aa93670f345a149a79d5a26ba487c4c30ed21bc2017c9af136600bc048c3211bdd00be008800f001a1f044af8ec3003e26bc015857d0af6249c4e08e791bea24744db8b17178600ba031c5a100c3147c378402f80c601843e487c507da0f0c5ec89b30022003c00689651d86007c49289a1133a00c4010802f165e31b472786fb0e2a171c2da86511092243c4d383cd07920f2c488885506ea0dcc27c8119055202425ecc9b3135e26e606c831e82ab054c0aa880093670f14008800f001a1f044af87c512ca3b0c00f87c9124a26e44d989b7064a0e4475d8913058627ac5ec83f09d77018c17189af005600bc75d831104650b8e15282e2936700bc01889b90ca21bec1e28011001e00343e289651d86007c3e48925135e00ac1ea89b3070e032c3ef833512fe08d45d081e91e6d26e61e28011001e00343e0895f1d861f2449289af134e25a41ea89b301961af476849a78cea0044007800d0f82257c3e289651d86007c3e48925064a0e443e78979107e0fc416189a70d7a26e4008800f001a1f042be895e9ecf0cdc7b2c0d917f13b0e008800f001a1f04761895e9ec70abc0fa4f6185860e4469f4f5f87e23d763ef8f5b9782236a7acc33703161042761c57d0af6249c4e086b51d853d5e17488e29eab07d418f4f538b561f727a8c74d0cb93d3e0c186169e970a6c7a54f4d832e063c17e4f4b851e0fc27a4c439017f02fc2b54f478b6a1f826f5c38d1bd53d161c682fd04d20fc27a1c5bf18d93d0612b837a9e7f15b424c4f3d910a06e279dc5090cad3ce646d8bc118d93cde5f2891c9e6b095c37c4f3385660fa2798c39107e13cbe12e83789c970e3c7254f2d90022f5c48f4eb5902a3ad2795c74916d9))) (q (ReplayFast.packedGroup 6 0x3b82779c1e304692d2e3e1900f14fa1efc54087c114ee1c143118b4b14ea16fc3ee8985125a3bcc538843d18d618ec53c86951dee2942779cef30f86403c53e8e9f14f21f0c77987bf15021f0453b8705169629d42df87dd12fe2e844c38945130a32c404583610eae3aec5b4901b078a128c2ef856f0ae229cc23185a10b5204fc05985db1fe601040348efe9de71f0c3df8a810f8229dc3828b4b14ea16fc3ee897f1742261c4a2898519620a2c1b0900f14fa188c50e89e50e8a1dbc3718a791d76406c0ad85e110b215bc4468455174a2f7c33e819503b52d2e1b087c3201e29f43df8a810f8229dc3828ef30e8a0a9c15682b30ede29e45a58a711a02306a5a5c05b0f86403c53e881306c21b4c3df8a810f8229dc35f85451ffe18543da8a6f0b562d2c1438d1106e625fc5368ba119c53bce3e1900f14fa204c1b087bf15021f0453b87050da615bc2b884551de629e43ab8c1b14e2151430a86bf00b61ecc3d582cf1695306e21e8c1a9de71f0c8078a7d0d4e11c462e80d312490d863e1900f14fa177481290230eae29e4353866b0cd2405c779808b1dee3174154902d102617ac539854f06c140b628d87c30bf211c41ae8925182229b2779c7c320461d5c53c9025201e29f48158a751d3e3bca815c7c3205317cc2f88ee0a04f07c433550258e8a408e80c85dd0f861efc54087c1203629da80fc8e3203b264440250198f861efc54085bf2031406e6628d10a01f1b4c3e1877f201e407c28f87750ef24074158901b0cde11ac538502185661f0c3df8a810b5616d480a8a730a3216940b38ee0a03f403c3a287c10f8629dc31187bf1502407c538843d104e1a344948c6916ca40542518b68a03f1b4c807877f165a1dd2807c7c10f8629dc3df8a81201e404621d8a78a01f40443e1900f20371f043e18a770c461efc540843d14961a3480d501d8f821f0c53b86230f7e2a0433a86ad14e210f4525901b98d2406653a85b50bd629ca80bc16f0cd619a4809c51b17e140463e187bf15021f0453b874920262da425190151a22261c5a89010a02b1f0c3df8a810b5616d42d08a72a0271f0c3e08a77128624b4808c827201f39c453850078eae29ea77fc2530f821f0c53b87bf06e60f0c77f81a5200207540ef8a79200e31f277fc19f1dfe074a805c05b0236044c08c84c3097a1314770806b124a095479486f3056636d41418372833306641234f2980b6131425e8113023601ac5a280868dbb016c3e18fcf14da38fc5358a6f06720c5c15482a3082610640a18b3a86c30a2c3e187bf150228744f285b5201640344bf8ba1116220043fe858f0b22141c25180f902ae2c8c1b08a7b0e921d5c36e8a7d14f229b43538f2906f50d863e187bf150216d44d487c114ee27947e786f114da1bec1b081011d263fda806c7c30f7e2a042da87c114ee1f746888f470df61c3c53d837d14fa3f3c3798a6d05422f343d68a6f0faa104a805c7c30f7e2a043e08a77078a0aac400899117821f7468886fb0de629ea804c63b200f19f452850059436400e60e8e3ea00307b40d24d5d8c463572621c34f18853ffe1a78eb49ffb387424f842f0a99306e33d8c1a9ff71afc24b4ff989ce13227fbce7f0fb93fd655081b314a93fce2d485a1027e04727f8c0650bb53fbe553870f15413fb6059811c9fd719ec33b8ac89fd3016c7f3c0130245342e3108d0a9fcb16fc2da8ace9fc7034c7f0c0c901ed1226244848d09ed3f7e12983729fbb3f6c2d485a1027e13b42ed4fdb8a1a138c2a54fd9877e16a42d0813f1faf13c42ed4fd581ae15c27e9c1e5062d3f460c68141008e03ca7e7c05b04ae1cfa7e6c14707853f2e233856e9f93016c00a8017002625927e3c49d093e13ac2284fc582d62d8a7e1c04704713f0602382369f170ac46cd4daf81be15c26cdc05b1b5d06be17881ae919f0e44467403b85e200ea03ac1fd00e931ae33d8c6a991b1bf4646417985e205e266ec6d31b351dde3848cdc8eeb1dd40478776919f0e64467403b83fa00ea6e3c68d1b8d292e3468a4a805f009c01740cb85e2032a6fec0371bf93afe1938ebe9c0b271c7024f7d8c463e2a6f5c3231bd53ba63478ee892fb19f44be4dad8a3e36b236cc67d0db1209e31188269def1dbc7be49af813226ba5acc03916b13b2619a8ef684cf099c7644e8d85523a3204dc51501353efe02d80150026005c48e4fbd80b60054009801712d131066208fbb80b6004c00b801513ed3ee60b6831e9f6f2a5c3df8a949f6b299c0f48af697e3016c5f84daf802a36ba7d9cecd1bb5020e39d80829f630364198831a969f1a6c5a749ff870e27fa730c5e1181d33ce1c387de98d718846354ced834207325c1cb830931116e416845b0cad339e12c86f299830e446708dec9953078418b4ca780320322527c3f307ee0a441634a4b887a16fc6344a478c4e063c31e4a3f8ec61ffc14d8a2a8bfb1d4c3c64389871217f2511ccc90ffd016e5118cc100b509ae13582c69467178c517c3cd100128ae3108658931b074c0d247eb86521cca050c713109102763a4898d1a69026e219844e80b7292c02d87ea81071d543c64081825e0fca03fc5bb0b72212a02dc05b1456026c6fa8a2280bf0e5402ec5c70fc1016e02f83ed0142027404d805d00b633cc30b85dd19da01fc4008a2301b20cc407783c31abe) (q (ReplayFast.packedGroup 6 0x1f2a6c6ca810c9e25bc5e0902f0df61f742d5896d17420f1440085dd17ca40d46c68a72a06b2a04327896f178240bc37d8f9ca05f193c4b68ba1078a20042ee87ff0e8a2f948178a7b0de240ce28a856ea0631a7c3e5502f86c21f2c1e2864f12da2e843ff874914fa3aec53c8be50d3e30ba814c69f0cd52f961b08a7f17ca281a812c80d0f5540860898378a02f09443794be597ca40ac7704be58c9e25b45d083c505660abc1558e9b14f23aec53d86f3202e193c4b68ba1078a3aec53d872117ca29f280bc64f12da2e841e28ebb14f625d449d836114ee1f2c3918a7d0e9a25ec4018fe788aa3532738c67914f1193e1b08a7f1ce21f3c80b864f14e215fc34b86850d3a29d453e8a7914a23bdc810464fa02e0d8453f8e710f9e19d47f38a7916221a1c33c8a5114ee011c2bd8a750a8a1284327902105660a943d750219dc240a48124fe780b62fcc5968c2d056605bc7f3501786c229fc73887cf204229c47e5836114fe39c43e7902114e219d428f8dbd202e011c53c868714a1408633a86970d0a29f46178a789ce30d8453f9021011e39c453884670ade40a47514c3781b230da816c5f11f954086810902b82de40960b58570a0430c845f88a6b2033036418d4fc18d863f0280ac16f02ce1692808c18b0c393c8644d88488b2b16542c781591e41402e36187b4a0030b6c20d4e7186c215f453f4d8780b61fc415f8ba8940f15f453846dd80b61eb43d582db0a862ea45a387f8899f05ac05a43618f861b7453e836114f6281c3b386a71c6211c4617866b099e15c406980d717d607b47704b678116019416f83d908122d5a503c7c3099e281c2b8856f08ce39c402d87c30dba29f4267856f08ce118c6c3836114f61dac37986f90e4e1c942638b6714da402c006837896cf016c3e1836114f61b7453e84cf0ade119c2318d870ed61be43798725098e2dec3e190010b4a357c09c8eff16ce0d72800c5cd028a05241ae8eff86a236126c3c4cf0ae21f0c1b08a7b01ae034c770825517d5281e6c386fb140d36fe2868dbe940f1f0c3e08a7706c229ec26786dd14fa1efc54085710ade026c3788a070ed239c606b8ee09b0f1f0c53c87c114ee29c433d843d0c42133c3df8a810c762d444c3856f0fba026c80a46dd8f861efc54087c114ee40446c387c3099e2cb436e900114e1361e77f87c30efe133c1b08a7b0f7e2a047388a71200216ac2da90151b0e29cc80585a4a003016c3e087c314ee1a343df8a810e1e133c1b08a7b0fba26144968e5f034e15c42b780d301ae11cc238812317d609548004d87899e1f0c1b08a7b0f7e2a042d585bf0b6a405453a8a73098612f46c346dd8f86133c80a87bf150216d4539836114f6130c3e08a77140e408477086dd14d5403e06780849b0f16942a48bed0c2e05940598d86a01b1f4430a4eff8f861efc54087c1202229da36ec4cf0f860d8453d87bf150216ac2da901514e616942628165022e0f9404244cf8f861efc54087c114ee177480c84cf0e8a1b7453e870f198d1b7636e87c3099e147c3e08a770f7e2a041b08a7b140e3b840b4816302de40ac3a290190bba20543fe899117821f841be841706ea0b741ae8a6c8dbb1f0c36e8a6a940f1dcc3b58a79087629f236ec7c314de133c28f874520321efc54087c114ee1b7453e870f140e261c4ad8d3514a20cf45a58f8b1dc20acc18b4b4b82da05bc18c4a07940e29f236ec4cf0a3e1f0c1b08a7b0ed63b840b6816f13ce0c62267c7c306c229ec3df8a810f8229dc26786fb0e1e1bc43798b4b14fa145c36e8ee102da3bfc53583190faa0ce419e87ad201309d416f4eff8f860d8453d84cf0df61bc428b86dd1dc205b45a587d3063229aa36ec7c30f820d8453d84cf0df61bcc4b587bf150229dc3878a7d05520a8412b8a6d0dba0d7436087ad0fa608c236ec7c30f7e2a043e08a77099e1c3c53e86fb169617741b08a7b10261b742f5899114e62f048064dd180b618340c48b7b0f61133e3e187bf150240642ee836114f61f744bf8ba110020f142678a7520563f3c36e8a6d102e0f2453744cf8f861efc54085dd20321f744bf8ba110020f141b08a7b0bf6133c2a78a730bea17dc7708fcf14da0f241ae8a6f14d6368e0f28c58899f17ec3e185dd0f7e2a0480c87dd12fe2e843fe8801053e262449188b1130a24b450e87c114ee27942bc8a711ce229e4310874d181e3fdc53e86bf1b46374430185231dfe3b840a785f710aa29cc47e858f099e14c277fc6210a3636f424b8047086e40226e8c05b0bba1f0c3fe8e7114f21d3453e8da30d7e303c400829f20320d8453d8a1d13ca0554591886b1ba23b8428b85f51b7a31545398047024215841ae80a9020537460b985dd02da17dc65d8a7306ba15840548dd09b471f0c40083c506c229ec7e786dd14da1f4c40a8def1b452d2e0b787c306c229ec37886f30a2e0aac770480784761b8a1b0ceff16960d843e1900f14fa15c42b784671dc2057c4038a7516cf204c5dc480786c23bfc2b887c3169615bc2338ee102ca2cb453c87570f7e2a043e08a770b7e406c5b388069dff0d843e187bf15021f0453b87050c4629c421e8eff14f21d5c33d863b12522d445b2898716d2128c80a87dca047338c60e8a1a96cf16a42d284a30b562da45b38d109dff1f0c8078a7d0d4e2d2c1b08c2f1faa) (ReplayFast.packedGroup 6 0x4526606863ea25f44bc8a3c16f02ce168a897c019225d451689e914386ba45065508aa308762a9a89fc13b023944f61ae8aaaa2770d74554513997423aea609c2e5182544de5e98cf314aa38f4550414181e603d40a080c8a26b18a432c5133890e15ba898c63b22121f72897c11d0b4d44b61df85a6a257264c40051299a32449e31f8cdd14f606cc53151259b821f3a6aecafd15de357458243ff88020ffc3d8512395fa2bbc57b8b051d76302c66e5121a23e1ffa76aced515f9447e575875715d1447635f86b30091446e16f881f0f61446657a883915f5445e575883915d1346668c8aeb0c522ba288acaff10722be2887c649221d444e7c387750a41444657d8a6515da2c0453e86231d7d443e1df910aa21b10ec56f510b8bea1682884c5bf15b9441e5818b0515fe25dc5785105950e2a4c5488a8f1a522a2a881cb2f22031f742df8ab0a1ff192422850fd875a01aa87dc4eb089543e6190831b1ef143de089814706f13aae7558916a1eb13d437850f389e210d2878c06b21df12f462a50ed8de61c945bd83a7204143ae0b5816506f543a615783e8a1cf2be42da8ad2a1cb019c03483c0842306cc1918210a02320648084b9f8cf228ac5cf87ce839307241a0830e8eb707643ad8658908f206442350e389d613c430f50e185a2437e1ed8418a1bb0b743558236a1b71da43b58fe8a1b31ec43d582a104ea1adc16f50d789c610d2779c1bd1de54356176887ca1a719a433986a503e543460e2830e9baf1a9433540fd81fa375a6f9c3291be54236235908c98432cfc37e8c20a19f05a41bd8d7b04f20972866c38719e6382c1b250cb82323efa864c0d9066e0c72863c3871ad143160f2831ea187079418e50c185a208ba85fc56d063d42f606a831ca17711c402050b99f1619ba853c47307ba0f6c85350b788e219ca85ac3d506e942c60f483350d5642c2859cb470ff142c67e28d36a15f0a943d850ad984218f2855c51f02de0acc00a50a987ba2fc419683db1fd20c6a853c015213542963b987711fd1428e3b6876f1fd142863d987ab05020b7a84fc8851099201e4038372a13b0cbc69c509b88e211cc0098040a1330cbc5df509783e236c42bb44b3896614842758434a12b0cbc7e9509395862b346418ac6a12319ac0f88c40a11f09f4170508d8d6219b2845cc5101e942263b582d30f5d421e0c580f0a10b0a8c1704f258ebe3c92841c33717f141f63e7857b064215f456e8ac320fa297c1948a8d156642067d880d91bde315c83fcc3317e141f60238a8d195a3ec406c818103ca30cc6cd507b8af62b7483cc19b15191e9e3d3879d051141de1d883af00d53e0e0ea8fb115193bee2d285a1022612f4035426d872223744c289931e620fcc5978c6d04da39ec0978efa9d2f0eac6bb4ba7974e278a740c6991a2520e63ab883918f92f2e4de8621179501fe4b7896d17822e84736807f1d021d4c1644e8187a23a5c74088551f0501fe4b68ba11cda25bc5e08e9710022f5c2f38855164601fc7c1507584aa0052733c3c91ccd41ce0f781e10d9d41c61d0839f00d541be1d683ab00d541b62538b42a0d70f5418b49518ffe2f5c4a84fa784e63e9a834c24d06e5419e3e78ba319c541963b4876b0025418e37886f7055a1da476c5061a0c2297c3438ae8a0c319e43498a609f1b2bc43498a6880b7016c7c64b4580b62d122abc05b0aad003602d800c8773016c1dc4a1f80b6287a091c05b02451ce602d87388e53016c3944e8580b63a126d8c05b1b61369e02d8da69af3016c6bc4d2f80b634ba62ac05b18a9005602d80148027016c009401780b6005a398c05b0e61348602d8d209753016c5d4473f80b61cfa5bdc05b16f52d2602d8b48968f016c5a34b4180b62d025b1c05b16c501ae02d806a9677016c59d4b3580b62cd259cc05b1671417e82e8af10f7e2bba82ec7c50f822c1282dc36114fe1f24577505980b60dcc1ba8251022601aa82bc679036a2dd413982fca0ab1aa43b684690cd9414e02d8d9b0026005c00a80410cd9414631086790c7532b619d8caca09f0c9458b4fa18c463e82826c28303a1412e19d8dee9daf016c00b8ed69bd720a442582e71bd5412630c861d09da15221d3c05b074d411e1438285061d41162df8d109edf016c59a86f28f231e447b74ed980b6005c76c4fc580b60c6c3378fc50cd5410e09f8c489c3338645454d7b82de35ea68bcd171db9410615881f2993b1a2c64e503f8dee1bc4156825aa07b016c00a8013002e244281dc2ab04b5003e1a68815001d40e60478257099540de28a8433098d40d62e685a4a0670074260825ca05f1abc3354b878d622e1a7f6c0dd063d36360df8db4989305947f64be58c321e8430b464f97ca193c28b90328c9f2f94327896d17420f148178c490a3a1bc453d8ebb08e629e2624d03514e640bc6c68be5011a193c4b68ba106c229fc1e285f5189216a41b886f714f63aec3ff874914f21d1453e8dab140d40d68178be50c9e25b45d083c50ffe20043a285df0de229d453d8ebb0e9229e453e8f8588e614f47c2502f8c9e25b45d083c5205e3534400502f9b1a1bec3e28a7717ca193c4b7892b06c229fc239846714f229c43108c729b1b2f94327896d17420f146c68a7b1d7629e42398361078a193c4b68ba10ffe363453d8ebb14f240bc3a286690c8a))))) (q (q (q (ReplayFast.packedGroup 6 0xc4c8b39187235610bc218844b184a124c8c68775231e46bc1eb80170bea14828d7cb4107560fa4155856f0b360de28c7c3df235d46368c7856e892746ac18984f108a6124c2178437231a15ba3f3caef15fa188c3f35187a35610c42258313236a2d048c391b184a21bda8c3d1b508960c4c5a083ab0b9613c422986c30d52459c8d5842f0862007421b8c2523620f5c8c380170f8e147c0e785a906e246da8d8c3ab0cea46c41e282ab054a0f7c14481a7152a3464546863f12522d445d0897522aa1fac8dcc57b14b946d68d5842f236a15ba8dbc7a7051242bc3cc8521002d46d68d5831309e2114c249843702de46348a98b1d0ed2005a8d9c6b70d861132612c16f184946c68d783e902d605bc2ba51af87c215bc2fa91ad802a44c28d5c313235319242a651a7a2a6094437986f709861dea8d2d19d1609468e1b885a8a34305ac7f4519f95221bfc549519d95fa299c57b8b01157629fc37f87471ec1112e324844aa3371664378851f0ef546665548cd314fd465e2e6806aa31f05bc2fa8bf1002e0acc339518b811a463a69dcafd160a2b945658af71602431c69d8d28a30b06940434dad8a3e005a225c44b0626462c2cc918502de153400e8dad002d46560b58167016a02128c9c387070229ba8c8caa1179a2aca857c2b3215d463e04783eaa28f26348a34c25811a059c68a85a88fcf2bbc5828c691601112e18984f1086e0efc8b091670a9a114c00d8493089630942d487bf02de1f9c606518785b644da3f3c5d10b962d0433a82b3055e0a9433987e70d92177415982af0ce6346415282ab078a461c1f18b470512069c4008993125a18fc83d8aeea30f05bc1ed818d19591f9e3f387b0984b0c4c2788453092610dc8c585dd0b560f1433a918d0d7e1ab468c9187160638046128af8a31b17741e286750bd6176c0a4814507fe0c8407b518b86260efc2a6801b089616a28c3c98d078a448668c87dd130a25fc4968ba10c7644828a3c92b17821f74700444b827e059c08e43138c92461c189844b077e451c7cc85a123161bc428f8017009202248c68ed70bd615ec51b518d8d7e1ab43bd518b85662c7404351838026460a8c4c9910ffd461e324844b230e0c4a8b7caef22de2c128c3c3bf228e46148c38dad0b41461e1df83f90b4d461615986f08627192418951838112257c2bf85eb146d45265aa91490b41460600985171f31431e5548afd160a2c048638a7e8c633aec55182e5070e18c467950cd85ca43328bbcafd22ee2c128bfc7791f7545f66e187cea2f72aa453f82e506c945e655580cb150145de5658ae515ee3e5c5805175996a2e928acc2e506fe0d925c7cb8f1361455655b8ebb1569452668a8431011144fe7fa8a6c969f2b0c5758a5f15ba2d3c5765007a00e29e2898c5f5225b005c0098beaa2571d5c57c4401954a2a845548c81154d0c4e18983bf0b4210048a3844b181a0efc2d3910b82362faa793d1550ff135763578f26981b17d400b4b0f8b4e046c3ea803d1f11101e4a7891712ee007a200c313077e0f1415982af07ae0a941ef85a108021f1c3df864f13f6177433a840693f72c3c54a4407a2562f743e78a948803459c8b084370cea10042ee85eb0ce644c2200c7b10fa2452a1ffcc0d1002264c5ee87cf1ab90c4e18983bf228e44b488583f9802e004c4fd84508627459c8b083bf0896022c15982af054a169c8b4849307fe0c4c89b87bf0ce61b2420087c70ff241341fc822e880310042035137901e1ec2189c3ff0f7e022c1df844b0b4e0ffc2d083e322d20a94159916722c210dc18985eb104615cc3fc890b827a3122189c0b1078a19d43d886a90d86203468c857306263124032813d039a0c3c327835d15423fd48a443ff81160efc2d391690b4217741e284370cea0ffc48583db226e1ab48ac5137855e0acc8b083c5086e19d489b40b1816244fa89bc5dd220e2f4c2f586731a32448c4008993125a18ec8b2490b877e169c2d0808b22d2177415782b3078a10dc33a890b0d5a1b1468c8801132626444968bc11c0244dc1b051438f860d848a181791555242e1f191610ce61b2448587ca87ff022c8b48493054a0acc8b391610f621afc8a583ff080f101c2b99173816644fc07b51319a3220044c98991125a2f047008bd3226138065788aff1c022c0a8b8cbd30fbd45be57b843b1601242e06c890aa2db15ec573516b8afa2b1a8b4c04908a6006c4fd5167892213ac22951658af62b728b1c4eb0f614586243842f0091457e496863aa2bb2acc1c88a76a2af0704144512f93262f74892510f85862aca4c6cbd322ae2bc2225d10f003a44bc4c6864d22ba005408c816f0b46345425e825908961bcc35186b50ef54576157914d84a606924c6d12f221e00741e284370cea11441df804900d213ac7c38493090e16840b790ab002a2fc412983df1b66453436286bf22b61f1c4c6515b8bba456668c8a8d1002264c496863b17a6455e57f86fd160545360b78015054a0f5c1298bf1229a1f1c0d281d30d8617ac2d3882306da1fe28aac36d0b4d45367c38d190bba0f1433a9123229a20044c98bdd0f9e15ec190822f0bd6069c8a48adca29b42ac8a6512f8c9244ba8a9c2b305561bca8a8ca67155201d453f512f803a11441df8067225d453e40c87b0a29317748a4514d8d921ec48a5c5eb103d) (q (ReplayFast.packedGroup 6 0x1d5c531527b8c92451c3e55275880e46fc4a78649062610dc33a8f71049a0dcc1be83ab14762a3454b8c91152147c62038649237e253c8a3831323e238e470a927506e635644b592798bea453293ad1bf0626451c2038649129e47c471c85a7022600643638e1524ea03241d186c90bd606342fa801503be3614114914ca4ef078418b8229034949d62ee8437220e33148b8837d24e70dcc12985f5002949c622587fca3e33dc4126837307560e7c8b786c90cea47c40ea81e1135541ce57e8b0519222bba7b8c5a10b4a1394089806a9bf319d4126926906e60754839839f152a26ae8de87cf12ea24ec2258a8f226a2a424a7c407237e0c4c33a91490bba38e47cc895f123a253c6fc831d807a00fc190831d12cd101e8df8313080e362c7ba86491ee226ac12c801521ff04641bd4f718d521aac7b849ab8c9246fc8a3867521fe17744d586b1009143fe2d084e521fd26ae4d583bf1f3126ae4af8925003e244c4d59240880f192420386a9009149be64f87491aad49b628d851f0ce5101e32491bf228e10dc2288049077e01a43588f991c2a16840e985dd080e17d4935d14d03da0052203c40712bd49a612681a4998b112c6624cd58dfe33546b452678d421ab40244cb983663c343ab8f7f197149962ee8cfea2434484534525f810e0224042917ea4bb0e446b4525984b20dea906d20d0de9495e5598705156d451e8d49146a48f00540ef914ca28f1f0c92b47479a3226348a3863b16a224ac4c3895722e229a457c8b0315fe2af43a38d34a28f34644c68ae915e22bb452f8ab315d644243a382c3228e491a92bc64922c201248df831324a23e6492b86a924ba497c7c392650ade17d492c5265811a022c08c877906f6068c3395259802a07b4129914d06160dca92bc649237e1f1c024831324a23e6421b867524ba4964361925f1f0e168470a85dd0bea0054129837306fa0e74931926524ae32466488cdca4af2c145348af9157a1d5c92b5265984a2bf2931caef14be2acc88f9256a4c300540f5914ca4bf257c2bd8962a4b319248df87c724a23e64364924f037a168470a85f524b149769289238a4b72bf455b87eb14c549668a681df1d55333e6678d68a29b453400a5257865233fa92acf870112494e37891f70ef5494632483bea49f021c04480851d55493621d8aa0a497032c53b524983e20c5a665d1f700c6332a474c1b311d226f2923c9570f0d491658185bf15c547e68fc8af8a37f19248df5003a0062f32921cbcd183a338a920c32719fd48fe3f0919314da31b454c5201a3264804536523d81aa3fa291dc7e10fba348c37f8aa7179a2ae2644c35d244e489452a8a6d0e920c9c6448cfea47317ac2d052379c7e39743fe523599c629ba919c757174a31f43fe8039053614240ad891ea4632a6c1e48aaca45b2004916915aa45f366c7f4831ca45b1d5c90e522b8dfe1e1a914c321061d44ce2f59132a44f2a9c0658a7ca44b2a940658a7aa44702cc01e522186ba2a7a90fcaab0b7e2a7a90ecaa307922ad290dcba123e747cc3fe5183a306249a90cc0cb14d5485e761822b082d018e2618062859b0b341445215a0ea4612909d0750349004601e803f0021018626180609cbb397455c43c184fe0f02908c419241f0c8467f520d8e8a33fa485c5eb1215482e5d08da4921716944858574a3b302348ec85f70b49482690385ef23b21692903c4c30bda16828c2c6f31f1646143bd520586c6055c082520386d20d9414b8246a4030e4454c4d7d827a35f28ffcae1108a2b7a4dbc147136d47f61a58412a3f7427c0db510fa21e297a6d9cfbb1b6627da240c4810f9d02be057803ca3f316fc56f51f78de20ab437b51f5855219ca8f9ca8f0e9a2a4a755c0131f923efc00a8eaaa3e306ec0d251d981161dec8ec51ef954e334c53e51ed822e02128f5c70f19e547a62f5856e87ff0ffc89151e7951a479621d8a92a3c710ec55c51e18bba441c54a857b221b2b748868ae2a3bf1b0c02451cf86ba2aa45508a55227e29b45518327239d47761c38368a3b741d437951cd9c2a12f404591d90b4a05b42f780b5239a446a8ecc10d022e473403551d7863e4756068803ca3a7370c67f51d1996a338a8e7c7cf16b72d6c76e51c78b42471c2d34f7192423dc436651cd9ca2021268ecd1d14d5472e18c8317007a07ac7f451c9868603d28e3c169016144ae1ff8321061e370a1ffc3ff0f9e456c8d7896f12da24ac5d08cdd22561ff28e2c76f05aa453a8e1c7cf152e25bc49591b6a38307c418f51bf8092121c2a68451077e169c0338c490ae546f64fd8a6aa3770d745548a9b0afe2a7a8dbca8d152236e468f51b595422a9489f86230c7d46be55083c915651136490844d09e216828d5caab07922af2891caa915760f24891515b954a0f2455b512183662a026d6c2d50f610476009811c984b15ec5704493a3221f846888d2286271924189444b88961d343a48af288972bd43ab8afa8627112c8d58dad184a10bc218801d09260c4c27885ab086e19d422991670d7e1ab43ba915b00ca1efc2ed91af078a0f7c89051af802e463e2f68520a24326348908a96a2b70f145a0806b0226052c2d48f2f22b5463635986bf0899124e3248492a30f0aac15282889e5f0f7c7974493889646ac2498dad88621bdc8a98b1d06e216a40b78dac8927) (ReplayFast.packedGroup 6 0x1acc2038431089a385436091671a32169c08985dd062610dc33a88150f8617d400b82d50d761f543d883730e8a3e2c1be8317152e1ff44c98991125a2f0489391090fc11e5e8b485a689230f0c1b943f98ffa1d5c548425f880e10c42d084070862007400d83130f2e12442d38e15089a36744e2806502721fe412f86490f8e10dc70a85a722d238e42ee86750bd6208c1fc86b1191221d21fcc7750d922c3c2fa83f89c73177433a880f101a1aa436192632275124620384310b4e1e5c00d8d9d0272019c2268e150bba0c4c21b86750c923c7c4c691071c72207422984910c3e17d400b8f0b0d6233148f09103190e425453a4f0b90ea15ec54f8a5d1c0e2ac271cc01b1b3a04e403289c5085e10dc71c86c90da244cc40d84171e1642143394e398cea38e440d92169c7317b400b82d11c713c7e18984070f2e10c422686490b4e006c6ce813900ca38544e291c70bba007421b8675174e3c7c35486c3039a44ac8914f1f880e1e5c21885a700363674324806708a52e9e33a90631d862e9c35486c30686473a5d3cec3064219d478f86ab22922aa45828afd15de299c54a8705065a347c5d38a7ea2930c848e1832d2375418e40c85ed082e0b5400b4f1f8cea1b3416e8e3988220c8419a91c315292c3e168841104420ad23d3d22d0ff91e5e20384310f4e19243e3844d1c2a10bc00e8313161e01a422187970d8e38e41d185eb1e3e2bf45778acb16022b9437e90318c461d246e34f1f8bba1b4436386750bea005c0f386730e8a3c7c9078d389e3f46f467f4e3986e6302e12e87e985520ab43394797880e2c3c03484310f4e19248b3844d1c2a10bc00e831318161aac3cb8e390ede19cc15187e90f6138e61d187e91c711e5e3fc87971e3e19ca587c4070862169c08987a71c2a0c4c03583ab161d21d657e8aef16021bf443a4c0b880e10c43d386490f8e113418986751816110c3669063074617ac8a3904b0bba40c2831c4071816110c218844d0f4e19243e383130ff220348319147959644762bc8ae4a0c71b34825880f0bba19d4818d1bd152233fc3ab8a8e9817101c21885a702261e9c32487c7089a177421b867500d60eac3fc880f08a61b0c9318afd15ee2bbc5338a7f0eae06cc3fe8c0b1db91e9e2038431089a169c0898e150bba10dc33a87a70c922634818844310ea48e484950318c9217d400b831300d609243e583a706e521d657e8aef160221d468f4f71873e0b3612482cc961f3dc41b947a7880e10c42268e150b4e2c3c3d3911d20c640c288ec7a70d521a7c3cb842f003a0c4c1b9845300d247d412e47a782261e9c32487cb20c70e748a547a786260dcc11d87a71a3210dc33a9063160a2bf457b8aef19ba1c143ab892916ca1b8a831c37320c6110c8a58819212715ec839c57d158141a6561857915b9418e0358f7184923032700d0070eae2be41c88ab49aef16fc66347a78c9a111c2fa806b002e09243d34b0f880e10c422685a70226385421783131c021aac5878d77074e0e941ce84eb1c721dbc3d882a30ce538e600b82df123135de1b98d770d770a8435d4d77803a09746bb80169c03101c21885a71c2a1134324811306262c3c700844300d60e9c1b9824904ea246400b4e018bba0c4c21b86750d9a17d400b82d30d760dcc1be83a720e613ac3d887450ffa26445e0857d212535de48c8cb984ea0dca587c6490f95248612483729233144428f87b08d770924156916300d5113670a806323ee005a203c40724a21682203c4070f7e101c35d844d06fa499c2ee84370cea24643248d1908961ff44c98991125a2f048b88e008ddf29e441c8a7a8d77113420391bf06261efc35d914920d23dc235dce391c2a44749398e391f321bbc7cc86a10d7624824a7cd5114c524865878966889b11348df925123e1246688e8406889b101c8df83130f7e11346bb8efa889b113418991bf1a9e101c32492751f321bbe933924e889b0c4c8df8d4f080e1acc8df86bf12423e6448b86c112261a9c48e8437228e24940d98edd12522e8422685dd231a01a40338918880f253c20391bf062619d465c86ef24f6253c03184070dde0c4c8df927919711bbe18991bf129e32e45ad85dd0cea418c37791b309ca3e642d3895f06de0c7490646efa0c60c4c8df894f19722d6c3248407228e19d436684910ddd2d6e7c3859f24b11bbe21b91f109ca41bc8f8859f06f6094412b86ef00d60e840a38b5b239a4602831ccb90bba253c8df83130cea353c83191b300ce01a42728f9912be0c743e7896d1742246648c90f0a0c732e44a791bf228e0c4c33a85dd20c6139482c527ba3e213948efd1f10b3e49642ee837b04a2095c035814724f6477c8c0527b92be247400f831d0e9a33fa93cd25324eb167c1ba50639f323854378906312be24943a29240a3e3169c1b786f6a3bf05b405a4cb9929e101c8df83130b42169477d84e50986094465c91b306e6094408c8b550506461265cc649228e253c8df8efb04a2169408c85a10986101c18984370cea0dcc5aa839f05062d6c6978db500292d6e4af8925122e2474489917d03662d6a4a7d1f10c92477c93d91bf24ea38e470a8407129e19248a383130cea32e41b98d59131e49e265cc5dd086e0df41d1926314fe2bf45338aef19722bda931d17d12de24ac68c91d324c6401c31f81b314c2))) (q (ReplayFast.packedGroup 6 0x1b3c35e844b06aa19d413081c71bf2346c08d811912be1acc1b9837d073e35a469f8cd5157626144bf82bd19622e8432c8cbd24e21ffc6678cf88d6708ec12486e32246251425f89871ea61682091c64b02461b3c35e81cd1d16044c08c806b127e33940d281df0d653396089806b0232094c359c015096a1aca49fc11300d604643778ce5127e0224707493f897224fc00b4ce5810e12e4359c5a11e6e424a091c6cf0d7a0c4c0e68675038e37e468d811b023233941be836f073e09fc0918221007e1acc89d81e5222648ba091c7750cea0ad488c913b1f4a048c889803ca27746f43e7896f17822a4c6b48a9099cb346c1b982490232046c67251199f922594889c4bf127d33962be89271a8e383a5d3c5ab19c91bbe08d8b551a360dd42d48f370296139c2ed46cf8cea0c4c36785dd24e226444a08bc1174e112c3778af716022c1457e86291ad21bfc1be88068ddf49c44c98bdd1962112c67f912506420c5c0ea91190dde0c9c530884514c51b3e33a8313174e1b3c78fc1191d17346c8a34ba788962e9c74591a48d9f192c3674ccf913a2d624d5cf370c311b3e18986cf039a19d44d58af716022c1457e919d1d163c7c8959147022601ac889914d03aa3564422837d199d44ae1cf8d5924d13c7e78f91470236044c89d895e9e3f01a40328d1b059a046c59491229d170f5454a49ab8d9e112c0e68675174e44ac8a3811300d63c7c889914d24c207546ac8a97224a26ac1be896f17821f8474585ab151614fc30a840f0c2d444e29984b508ce444a78fc44b174e451c8a18f1ea28f00341ba51438236044c043913b80d612e4899c46308693c7e78f825d182144ae33a844b174e1b3c3ba81cd00d2019468d811b2256023c12482cd06e609fc15a81d51356498401f912f88c615ba895c44b174e346c08d8f1f1f96005278fc1f516523fa418f8f7896532ca40444ba7878a2e9c3ff83d5225d0c4e1898e55121e3c7c89585f7224544ae78f83130d6a1adc33a87c90bee243c72a912b04b2005c0099182a2572cf437986f70e8a167c489816f06f5244e2ee801500263b849208912a20f05ac883512380263b5a883c14901693c7e78f8312a0c73cdc77d4f1f8d6a3c7a7f8c44f0add3f868a98d629e6f17248cb4f1f921e395470781191d2b2d3c2d44e55a2a638e63b58fce9c1f005c7f48f368d770f5c35d4e01872e383a189c6b5062617ac849914686270c4c35a914706261ad48494d9d897e005a6b0c0691fe132be5a785a0981b48cc75d4ba79b861f3c4b68bdd174245543ff9007174e3aec51e8a05138e09b457c4ba7948228244e5826d15fd0c4e18986b524722d3e04d856e938b0a0c1e14313938a17242e6806b0d6a15bc04d8b5d0c960c4a4e2c6b50d661f2433a86b70d6a17242e6806b0b5615bc22a809b169e26144c987e1090e2e9c1e289c4974f2d7422a8b4f130a35843f04b5d8b52046c1268249008211b43244b4f99622f748be8976938b38043ff497795ee2e9457e4875930a261c496895b161e2d3a324c017023216a212fcabb072229fa0e6c25f09e219240e68caf0add1f9e5f7878c8f2f2aa49218aba8d73184420b46b3960a15f4566448794f631b455b4431808200f42ba43ffa0e209446a781cf06270b6c8388288839b073412f859b09e20c4c21885eb0bea17dc35984870d721b1435685731fd20ffc3df914287ff1e5c1ff8b408f2f176c0a583748d67097c278864908a5124683883768863073412f84f10d661afc229440783663dfa0e6c43104be073420385cb086e19d432485dd10ea17742bd8add15c625dc570440788620c4c12f859b039a2d04203887b07fe0b3c2e5842f0bba13c421b86750c92114c35486c309221f1c4e24491901e2d1c20b841301c615ca1ffc3ab16b90736218825f0bba16ac21b86750bd60734324898d0fce441c3ee897f174215ec74a87fc839b097c27885eb0bb6052c0a2814900ca10c4203801d0b36177418984370cea17dc32484530d521b0c0e68375174e473c91483fe888f15f45624431880e097c2cc91f710f5101e8d4825f880e10c412f87bf0b42111c24884070862097c43d8c0d0c921e5c36286ad228534164c68f1f16053036218801b0c92459c2d38d9d02721f4430f479781161e5a43dc5f50bee005a3a3c5ed0bde005a223c4470bd6101c21885a7022612442ee844d04be0c4c43d86490e8e1b143578c0d067a3f4a606c98d15262a3c78f843b1a091d1e72a801b086e19d460684430d5a01ac3a382491ac1303662887d50f863f8243dc4311c2a3032223c5eb080e10c42d381131c2a12442ee844d04be0c4c21b8675181a111c4c690630d8a1abc68c8e3910f63c7c4c9915f1a09418e22384370cea1f443ea87c30c9a0df48388443131a38e478f8d0522e22c7c58750318b7e2a2a78fcaff159a2bc48188ae69e1716fc5704d0595d644246824e39959215e45714c89931a264c4c8892d17822c3c5788c8915d92c3e5878d1f14f532265758a7724ba2aca587cd1f1c7a298a326c3730542104a223c64d088e0b3683882cd00d51aee16a84168923101c218849104be1afc359801b0d7527163d3835d132624b48da46bb88a6019c6ce85a68923097c3df825f0d661afc2298069080e10c470a85a702260c4c4e285f5002e1f443e186bb092127162f5825f0d4e) (q (ReplayFast.packedGroup 6 0x441c8a39125927625d44ca912522933b3c3fe5147943227844d2875718fa07548a4914719fd452619090191b81451e5d2850918fa1f3c4b7896d125622d45d08777190a3aec0ad829b126a01f472688d507a5441e3ab83270f9e33fc5cf896f12ea25b44958941112e24ec5d08ba5220e3aea8a1c675228521c64388007095e1b84373870919f1441e3bb829b0a12373401d8ebf0366441a8a1d17d12ea24ec5d284550eae35348e951198b0644ec3a29118a27720642a285eb057e44e679b8614a2331f3c4b68ba112ea24ec67f86570ffe14240ad864499eb24dc4b7899118fa1f3c75d81d5064233d2889c1b31f41441e5ac863f0e0e2274472841f19f212bc5b04ba792822f046888ba716d143e609187ca8ad315a418250c781ba3fce23180409fcf17ac6124b81865a42048b649ef95ea31f457d464ba152104a323d0a90631048e3e2812288b348d453642bd9282168425186e0835f25144ca41238f92192c5c0833b17020af453f845902462aa458281af0c8e27bc4c88bc119e6466437d85ab183e332c03184bd23b2448c8a98d3b9802472a4f7cb810c96116415e8af7035e2c043a681231552191c3ff8ce30ffa0f1455d85dd180234ec4f79277002134ee2628c1f1f5616a409f872888b30af40d781230cea160c32586bd0f922b2c57b8b010e9a2aa45248a11218e34ec4c2897f0bf632c45d0897724e21ffc736845907a2247a5c0c2bd1529192e15e81af02462aa406587c914fd0af63e482bc8c8b15ec48f46318fee14244ac8cb117490af609181af0c8e18c415e86bd22f233bc5c0835d0bd619143258c1f00c12e0633a86bd19de489c3238aa314aa29b43a6832719fe1f3c2ee896f178219143258b8100c301842b84cefa4322a0a030c0dd01be00f490a84c300c23fca5c0cfab183e16ac6874631824606bc31886bd057b1fbc15e8a3a8c6319d48bc863119de489491386ff089626c45128aa314aa29b43148327162e344c67f896f12ea2e045e0893b02b635a466c875b09b2233a0d7c7c902461adc0d78aa906ba2d3e0cd8a94944f231c4c983630ffe08ec51341af824606bc39086b50d6e19d45a74db7870e0b941b14b4f969e33bc606c57d153518060ec8600969f44944b68ba115060d742f58c0d0e8a2d3c3784c0d8ffe294c01d8a6a835f1f240d747ef8afa2a1a323c647039906be33a81230d6e1ad42c181af149a2be45828aff14d22a0489e83270bf630343e741af835e1fbc57b8afd14ce29fc554803b06ba0e1c75d85eb1322169446280f922f51fbe31887ef14da33be0cd835c981b25d44b6893b174230323f7c6310fde1f3c193819b1b6d1fbe2c1896f12ea25b45ee8bc1116a231449d8ba119de0d7466985fb0fde3f9c50c8c0d14c53f9e1c3803b064e3aec3ff880117ae35bc5208a0910ad33be4ba893b1546295455283270eae2e947f38cfe8c6344944b7896d17ba2f045d08a830c6229aa3f7ca61220e2bca318ca910c6200ec52941af8fde2be45828aab15fe29a454081af064e33bc75d47ef8b561fbc57b8afd2332299c53f8aa912fe00ec89c47ef8b56160c889896f21f21fba889c7cf140e0c9c68450f992de25d44b68bdd178224ec5d087e121f229845798a791546441e01d8630a1f343e450e8a6d14f60d742fd8c0ca1f30e1c4d88a2514aa2a941938757181a18a4385875b1d7633fc2f188ce824719140914fa5a0e242d27c9c74d151d3b0e22587fe84f70e7c13d83729a53256c6944df997423682492c913159924762cf8435010d244e2df8ac082471f1409146cf87c20f7c00a431386f60ad408c80148247073433a831302462494367891300c2247469fd15302de448a492cf8704b2339425e84c30de6070c035877b0226454c92c4913983e24944af46cf8f92048c18986750d9e01849298599098a24748a9816f1f7e460400a801f0e9a244c35e9182923b018492984c50b3212f48ef92788d9f1b3c18986750f9e048c0e68c1f124a192c92a84c319ca0214043803d007e43e2367c123062607344b68ba10d9e307c492891d12ca495457c8b0304b2070c25e874d1df601ac3ff83c5139124760e6831302461b3c4b68ba112de2f0460f892524aa247425e84c304b2070c3798efb00d61dec8a989c8924b046c3778b550b52469c8a984bd098601ac8838012923b073460f89250112021c92a891d003e1dec25e874d0de61ffc128898f078a3bec0358f37045216ac0a5814518da3b0c4b446cf92da2e8467286cf15f22c0c3a687ff078a1bbc4b28c1f898a10d4378851d24a51b3e6728c1f0d9d33967c38259034a130c37982b10ef5307e4b68ba112de2f0408d86ef16aa16a41e291530c9e16ac26187ff002631b41ec8e5c8d9f1b3c2618f9301111b3e92986b3898a10c21b6cc1f0ffd048e3e486cf0d7a0c4c22586b302460f143ff8991178225041b68af716022c1457e86290dfe33645d386e086db0db48498f37195d33560c5861686db071c8498e9502320db41b8918705120b5c49fc19b07d11ace2ee9271132a256c15e8af715962c045828afd1a5217ac57242bd8bd6424a091c6cf0d7a0c4c09182bd0d6606fc49f8b5512be333e2d285a1022612e4035493f9e6e45da359ce8b0dde45dc08981191e6e01ac2d084b9096a491c4af42bd82462bdc57e862906262c0458286ff1492) (ReplayFast.packedGroup 6 0x457e3e38a74a2ab3a5c5a04007800e26928a5c57b15bd41f639281cd20f9001e09182010d9a001c8dc85dd14a644e62a28bed01be436c8a587270f3a44e2003c0070bba15ec7804d3b865a119c23190a91a75452e2b7857108ce118c06e91db08613f9e2bd8a3496b3170c1ca87e0800f34442ee81230d9a001c3f5865ba0ae3f9a003c1230d9a151468886210bba08044b78979125620fc65b8b5905e241f432d800719d9451e0ec8763145544ee1e291ab22330e9c82c4ced83362a5a4bec979107e25bc495897c91af138431d40078a8a41f4003465b8a8a192c19490111451192e510865b145220641969077220e1e643b4864a8cb7025c04a88d707e9001e4b78f2312da2e8433a8975127628fc3108f830bf617742c18ced0ffe2f5c3a2891f02aa441c00383291fcd001e2ee814f12de25d449d8979107e001c32d51078a8a20644d58727057d26ae035818913552e061b9886184a201aa32dc5dd17023f9a003c92b0db219d43108f83172e2f0423b805f07ea0fcc4258849070223ac46a8e1311c62184051800708ba196c0ff863d0df615bc233846323b6010283ec725097a172427b48d7812e02541e283c907ee28941be83731a9e0dd4128811b1e6e3eac46b408192f220fc4b78bc1072a02043f04f23978224ac38c8f2320a12d6633a862112ea24ec7c1896f12562e5c44b85dd0da61dfc7a98b5915022ca4016874517022af25acc6750c4225d449d8b591f0700e401b865a96b325b45d085830bf633b43ff87450bba2e046e18b589eaf18844b7892b0c8a1b645cb897512762f040d9805d0c7e212c424884d087223ac46a8e131eae20b25acc96d174225d449d8a3f12de24ac5cb8bdd0c422d647c18fe783362a127c1c26d033629aa676c62112da2e844ba893b147e1fec0ad8a2b0cae00dc6764f53943a0c9c6e64d1182463442722c7c706b9379e5a08efa9a23177451d8a8c99eb12f427b4ced8a12247a02ec39900b92e0640c8545227618543938f36840308045c04cb78cea10dc65b81cc99bb09dc6764b819fce2e025acc5eb16b126ce02f89b292fb3e9c4be4b8194762a425acc8190a8a2f0488c86fb1ea6185246ac00903ae117432d4645887e1c6431d42018c8a048c33a820115d226945c088d516b12e0633a896f13221f3c4008321078a37bc54748d592562f0446a4b598f8e2be24d2c5dd105f28ec54743578a0a3c5a100c64502461b3433a85830eae20bc10089a514320d5c3fe899319622e9440387c714d1201e3fe899112822f044c9892d20363e8466e8c8316d2137413781350a06379c78b43578f8e0d5a1afc7570f9e2e7c4b7897512da24ec5d08ba51d7614241e5815b00fa216444788ed03b6201c0cb88e286af17743ab8a69174e24dc6808ba4840334641ab87c70eae08042ee835f14422d64526420186521d5c3fe8839132608044968fa1152e2e0455e435f86521d5c68c84770b0633d4688893713222e9475d907d12522d445b2835e9a230ca467a892b17823e0c46accdd0ac634421afc50906be0a5c5b08e45084a117425788e511d50d7e284803902b601f442c88d511da0f4c403845d10e610941af86e6a0fb31f41008fa11f072e0454b4cf58bba1d5c55e8a8516b32e9c67a43578f8e1f3c4b68ba112ea24ec5d2896f12f220fc3ab8b9f06ae33fa403c509084e11721abcebb02b60f14284892b172e075c0ec81d50eae32141ab83ed100e2884438c32d062d201e0ad85091282075c0ec803716b201f474888d511c60f4c176835f1bfa10945b04357878a250401b82f10b060d5c5918095012e28a452683f719c61c141be880714490d5e4a08bc1006e3a44471887106aa0d5c64191aa90e3239444e8870905f048c3228675105e3e0c63e5057903238a60c58bb8905f24ec4ba907c8c8b048c68c877f0cea43e43ec8645148228244e58aeb15e629ec5318ebf03660c9c37d87cf12de24ac45a863f09be10e40168ab7101e20bc1308e2916822a94638c3a30ff120be193871f1292252c42880bd105e31c4180402d83660c9c3e7896f125618fc21c8ebf09be25d449d8897134e25e441f896d174222d45948761005a0f34883402d864e21544a4871f00a6415c174802ca20f3e9c38f89491296215442881551bbb0e3c1f94b2983660c9c3e7896f125618fc21c89751276225c4d383270f9e25d449d8c030cae19644b68ba112de33fc3ff850902b62d646fe8e911ead191609190f91a321b3433a910714c229e45748ebf064e1bec38487cf039a25b45d08645101e37748a38801078a00ec55183a30ff22ca41ba51478e8a203c2ee857b15be172c2a2914f0ff2102c30d4ddd864e1f3c4b68ba119fe1ffc2ee83c500762a8c1d18e8b0ff22ca61b9811902362d04124824d16523efa322ca7914c20c9c57481b3156a1f3c4b68ba112de22d449589c7140a28f48a3875d0c8a20041e68ddd017a0e3c18246458eba1d7c3e78979107e25b45d085830ff619140aa85e307e62b7c1be85cb101a1fe28a3cab50f9e25b45d08cff0ffe056c1e585dd0b0619142f08adf2287172c40691258a8a1852322ca05147a1912883c1231a3219d42c1875722860fb4883864f224a29444f28a1d0eae31f45d2875b03aa29ac18b83210f9e33fc4b6850917423aec0ad807d11aa0f4c1ae85fb123d441e83d87570b06)))) (q (q (ReplayFast.packedGroup 6 0x257609086fb0c42292450889d30cea17748318ae50bc2178c6438ecb06ce26144258cb1228e2c8a1ffc00715ee0ffc57e87570cea116c3fe8993152a32c475e897688b717740038e6887ff048c366845b039a432c003895d101e2d1c3e387f9121e29fc5a085cb02f20ffa4aec00702461b3422d895d14ce2bbc55d89b31552372c599c7c714fd26ce09186cd000e116c0e690cb13662a547ab816f07be243c89149b3800e116c09186cd039a432c54a89b31ead25762ee914312ba07348658b33101e2d1c3e387f906ba2d041ffc3ff15512cce2ee9143039a15a45998e4515512cce6f383ab04a23e8c4af8d4f1ca226cc1bc81191e65116e003812315de19d42c18b0508b6201e5998af715fa1d5c52489d3100e1ff465a89769667048c5778b050bba19d457b8afd0eae2e9c2b7893708aa25da4d9c3e107be448c261876923461bd24d5c11b0dde2f241bd85f704ae004a46acb230a620554301445b88b643e2432cf871a9e12f483843ff99160ffa36cc98504da196e1e589b288b7001c5828123039a2bbc57b8a670d9a19d432d89ab15ca2ccc55486d91cd20d9c3108ecb0b7e0bc45248a1113a611dc2b485f70bea448c3b591db12be028c65289931322241c6588bc11d9a0164419884d109223bc43288d50ec2300c22d48d58c4223544168e131e91329640083c5152a0cb460046d9800e2bdc0918aef14ce2c1436686210cb626ac572836716662aa433a8ecb149228444e984770bba17842f186d9048e019c25e85a9189215c236cc5e1149228444e983c50ff63ecc4c28a9519620cb47418a2a848f188412387631272451a123cb2310b223b412343678db21c6c7034247913a1b4c42581211d9a0e2c2ed898512fe169465888c301f22354123836696670e74652911916660dcc25e8ed70232095c4878016994b243c645c3d707b2448a4aec7690a76119c4ae49ab8a8a20644d585ef0bda448c3b58dac9357151483e9077103226ac88382db0ed21dac891818310c3322c54a465b960a2aec73a865b1552400c2df8ae5152a17ac89c465b94ce2c1455d8dbb0c4211dc3bf867510c22b942df8ecb1a7e446403484bd0a82196c3a287690ed61ff4891899102322f04652465b903e196a69fc5bf149228444e983c51002264c4c8899719622f04491914700be016442589011a7e13e454a8ed987c20f7c8914d3f964614c40ba860290c3151483e911910c217b469f4ed79f0e046c4af4ecb8e321914703cb1f190d36ee36c8b1f1ee506661b3819906c925f62ee9139152921861d3886116aa3eac2d0895f0986096472a837902323b5a430cf3704a22cf47d1837912be16747c3464b849e455a2b4c4c5226508068389058805b025404b83f4800f080409186cd000e00b45308ae90ad2452c39185cb101a1f1c8a187f914f217bc2f6837d11763efc72a8aa28ad315a42a0907d229515a657c86750ad22ad44be914a8ad30ca43f58e0712de25b4551892b178222d45d08801078a41641be83a70fbe1f8453c8dbb036615a431f402d800e048c10086cd0c9600b48b28723039a432c2e5880d0a8a450c3fc85ef0bda2d1c430876b20ca1d1c00a8916805b3d4c01691b8972f004c76c402d9ea61c8c0e68675005913f627e8656805b432c0168b9712da2e8483d4b979d961f3a016c6210fd625bc4ba892b12762e5c7c18fe70059432e39184bd0a82173c27b507b90020f142bd8ab1168e1f1c82c9220805b18843ec86d30efe00b42bd915e9eaf416474b90fc9ea71c8c33a85cb101a15143e391430ff241f42f785ed168e45f44b68ba110c21d143b590651f16200c3a38015078a475c4b348618f621bcc150827f05bd192e091907b0c9621848dc497d8bd6415a430c19b14a5192e3258fe712fa192c4308ecb86420c9c2bd8ab114ea2a2c7808def0bea42a2430c675000e33fc3a2820110c2019c87748618cea048c3668477000e192c4be8d110f9e33fc3b0820122da25b45d08801078a18844ba893b1f0625bc4958b9717823c8c36c8f570af629d44308a9f1bb6171c7654d118af62ac24bec64b000e048c10086cd0cea3f9c1f6881f0fd60ca43bf8cff12fa1d140348725097a150432dd11b0f620a8437a464b82461b3432583290bd6196a594c1891cd5192e2f5864a90c341dc4308b3292fb0fb4310897512763e0c4b7892b172e25b45d086d310022ca436c8d108c97048c33a87cf12f220fc4ba889704021b34003864b12fa19d43e7854520fa33fc3a29107157a25b45d08801078a303c33a862112ea24ec7c1854520fa11dc89c8f571b4a4464537486186e6044c430464b8a8a41f433a864b1ea525f61f686750c421f3c4ba893b1f0625bc4958b970a8a41f4369877f21961b64688897ca19719d43e7854520fa1dfc594c3ed12ea24ec8a386211f0625bc4958b9712da2e843698c0f10022ca4688d13b005a2a02594cbc11e4626ca003c12304021b342ee8d11000e450c59490cb1c8a2a8a865c7231bce09441d5890f1fc2432c1bc4b298bba450c59491631c8a29528b1c7231bce09441d58fa3121e3f841bc81191db12ca62ee91430cea458c59487cea2c7177419387c70c9e0d745368e971bcd2ca64ba88970cea2ca43e38f52965319d4310897512763e0c4b7892b172e17748a187230af61f1c1ae8a75153e2ca46f38745202d) (q (ReplayFast.packedGroup 6 0xa546ec42cb800e2c0457b874d02461b1c364804719da19d42e582cb0df62cd439783bb1552338c3f6c993132a24b4658895b17050eee0898efb0bda17bc891825706f10b2e67685cb15ee43e453f80071602048c36381cd0ff244e460f92072412448c7f08aa9144e24b4658822992f62c6c22a860b0add018667682290fe6001c3f682cb04520df403081230d8e1b2402390f919da19d42c181cd183e332c7ed84bd20de215c3a6890b22ae32dc1dd8143028e361265bc28304fe08ba485c0470cea0c843e7896f12ea24ac49d8b1a8fdb08a467687f30246001c36382cb04520df403090f919da19d42c181cd227241bc3f68857947a281455a8a79243a2a8c19282e50f9e12044b7896d017a22d44628ba119c6215c40047eda19625d449d897b08aa242a165c22900c243e46768123000e1b1c33a8af5157229f431083250f9e25bc4b68bdd12562e8465b90ef05961fb459a8b39030e2a9c30c85dd246d0b2e55c913920de289c553422980c233b4003822910461fe437d90ef2296048c00386c70d92011c87c86751cce1f3c19091bd1bde036465690151fa109560898d81204108a603090f919da048c00386c70d9219d416582291a66061c12a86fb22c640d455a8a79243a2a8c192837f05ca1f3c240896f016e2314732814ca06b048c00386c70d92011c87c86752196399e3a6867512de25d4495895b12762e0e3c28523163719d4310874d196e2e0a12acd33030e019c0238675039a307c903920916360954190833b0f9e25b45ee8ba11cce2ad453c8a271545399e3a6859c84ab03d407b8fe9018202bc12a91849637019c76b90591fd22c6c1f44d338cea2cd40e68c1f240e332c25e806b2412027c144823b04a2092c770903d1f7a0c9473342298246001c3648ced21f2018436380470cea25ac10c82291a66061c07b813b0bd640d2699cb3500c63dbc3a2877b1fc2454c18b91bd0f9e25b45d0859d9a662a0a165c6750b0629145068af5157229f419287cf12de25b45ee892b116a23145d082cb0b3a04848b18aa707920dfc671923710af2f5c42b516380ca450e2f58efa8b3b2ae459a8ccb144e12f4553806b04a2027c14442cb94fa19d40d3896b044e31ec5ba8aa70df63e8c59e801f204206ec403806a80c343e46768123000e1b1c3648675168217442e5872f0b3a01841d5827904fe2cf48b1832106761f3c4b68ba10596450a8b1d0ef008e08bc0ea9163132632c45ee8bfb0f9e45a655a832514f1458e1659157156a338c551515783aa011c5cf91bd03c200fc06880f5180205847e842cba2c643ba030c59d000e33b42e58b410e5e174409186c70d92011c87c86751eae43bc8b1809f03760a24030822f06420cec8ab4061800e33b47ab8b410e5e073460f82a903f6466c030409f8e5e027c1658f6f0dee14643bd51638e8a39743a68ea51ede2a8c192823b1ccf0dfc1728e669eaf2d0439785cf234e3d5a513c3c906fe0b94513459d800e33b42e58b410e5e174487c81230d9219d44b5821904520a0c7b786f70e8a14642ce877b06f2454c18b91bd22af1f3c4b68ba1228734cc89dc57b153d44e629f8cf486bf0d7c67f50f98f8e33b2859ca3b1f6237bc2fa85f717e141e61af8d5099db048c83c800719da45948b750798246001c8b790f919db33b4091907899db42cc89c8ceca183077c8605139800e10ec88dc19b1525441e87e916ea1f343e48a550fda296459487cd16d087643be2bd8ae2a1ab0a0c7f050cb8f9e066c8de50b383362a3a83ec5c90a7e185283dce1321aa2092802c45517f93efe39288069f670a843d84e4982de39227a9c553005d3d2670389369daf40840898ecb85560dd2741c2e510f9374616a876b1ba10476391890f1d061fe42d38e1523e247dc1da811c9d071c8c25e90b28e6f1cdc1d987f89ca3005c51b4e25a0e20f5c20b4e07925622d471288e29b970d040e2822e9b77226c67c4dad8afa34fe5628d51158d004619a8ca918020042527c37f064a0fc2097c12f149d2d3e5368e3f14dd25f67649130800f001c361897d159615e45a78ae492ab1ddc58f8954848f1c9c1234ca594761fba645c90f174f00543b591da966717144a6497d92fa001c3619092837706ec12782889653092c37949b38696062c20d497d800e1b0c0cd87ee92ef13144cf495d8862034c2b8492395462f3455a486190c22a6a46ac57d10c32f345564807897a3e1a301c4bd029201aa298c5bf12c5133e1e2837a88b71bbc267801287ff13144878e550c910d9e08985a8848f0e9416c8251038a0a22003c123000e2bdc5778a6707fe1bec123872315fa1d5c22d87fd132624b42978b32848f001c0918aef0cea160c5828807000e23545548b0502460ffc3cf879d0df6299c5778af71492274c36684770efe19d43938b7b0e4a0484123900515762574572835d10c205cc3108c870b7e3b2c1b3897f1312212c5d0892311fe180c607853092bb2aa48028abb1e6e2ca2430c3b110c1091e0908a670bba2aa45828621149228444e984770cea25f457285e10bc63b2c1b38ddb048d23560038b0502462bbc33a8583100e001c1ff877f0e4e2dec09186cd15ee2bbc5338b0512ba048437d8621149228444e984770cea25dc5728c870b7e3b2c1b3898512fe26244258cb11742248c47f9147181e23524bbc5eb20c5) (ReplayFast.packedGroup 6 0x2a6491f8391130a22dc51d83511a3a3fd417e4e6586a20d7271ac97d1c330d3c3eb4de19bb237842ed4dd989ea37626f0c14b028a106a6ecc4ed0f691a263448a5e9b3f29dc37e8a7a9b0329dc5288d3514dd25f600387bf12f9037606e8f8899eb0d745414a2786ba2a8a04ec6fd013925f667a897d14f2360467a8aa3144e001c06586c512c9360667a8aa312fa001c56f835d0d8a15e45624d339fd2004c0a04cf5800e1f0467a4d29887a2b2267ac00719ea1b144b14b8397064914682843b221133d6513897d244e45e458d843b24952e0e4c68d050fba2e0c4c38aed15862b746948aea99db1d345814cb78e9a2bb265ac4f50e85325628684e30a912e0e21d8ac918d62b8a5bec4bd0b92168258dd24d154d290e45989bc946f067c01f4a27800e1afc4b1c9630ae126961ae8a9f0af22a6a4bec7c3000d25a621e912892cb2fb44b1c56f013624fa4afc757158d24fe2d090430b5100be05e802e91af0fc41f9828d02a22df226ec4dd11ad249653b862114f1245e55c837f14f9022628e8519086a0222488c0b3192a16a427385a4921718a46cf48e18986267a452c16102d603d2430d1910fba1f847f7870f07022ae20ddc1bb0589107e20f865690af004c00a8ea9122d201e1a081bd061d1fb657a8ae923f2290a363c4bd21e914ce16b84108a63139c2d4444d96f6243a213c32713c50eee7858afe86bf2acc50d8aa08627124c90f91091e161c1450d904515610b2e0c4861a858f0d2c20c42bda3261f7a147c105114a0b1a12ac4c5089908a6566892510c1048e4b2853112222f344b4409f81a600f202dc93b12b61d44515828f0f0d00be05d802e800f048c00386c719da016c577916515d22bb41148aeb0bf61d345008a390cea160c04f8ab30f8e29dc827832512ea25b467f893b17422e9475d850902b60f2c48f422995da2ba43e38a770b961d3404f8ab3209e25b45d08ce3154208a439791428453172c0e6913920de416460f92091fc224fa0ddc8f91151018e4708eba80c309447d1405b8246001c36386c90cea011c030834b00b62bdc580806315fa39d437e9271107249bc4c981d5056e24b47d6822e827737546f040638246001c36486c719da018404f834b008e04ec00381230d921b1c67690f900c2016c0e681bb0ad20d2c6658063097a476489191531c6906ee2b4834b008e173c5a08b4705ae06ec4af80d301e603d46af817f1792004c7648a94814732d44bd405b99da018402d80a282771cb459a85d10275028e04f914a80b7001c09186c90d8e33b4030822900b6027c023857b0e9a2b8437e80a31e06354202dc123000e1b1c676806100b6048c00386c90d8e33b4030809f0696011c15e82550e5a2cd409dc18501ee03d409d8bc90a96169c2d283bf1e7d095615e8123000e1b243638ced00c2027c0e68c1f1996018c25e91d9069615ec12a8a3722a63c1c70c42bd8246001c3648ced00c22d0439782d70376073409180070d921b1c6768061013e15a412ac34b008e15ec4b180d301ea3864780817f12f908a60038ced0452018202dcb4700b6173c25e81cd09ee14cc9294229a1de027e408818b1e290186003809f1602018457e86fd15ee112c09186c70d92011c0518e751aa1028e33a87ec813f001c030844b21f219d404f8ab514f20c944d28cfe813f027c67687f3000e08a4411809f0cea048c36481fd0d8e11dc87c80611a32028c0238ced04aa2adc37e82bc84ab07f4023844b0cea11dc0518ea3209e0c944b7897512da2e7c495895b12762e840ea80371cee338c12a9079008e2a94837897b08aa073422587750cea2c6c2918fdb0a661e347938f990b4e10d415b836f06262faa12ac5cf057a41bc37e8aa4845319d400381230d9207f4363847721f2018468c80a30896160c2fd8229156a29e457983250dfa0952114c123000e1b1c04f86750d9207f423b90f900c23464051844b008e33b481a86fd156e29ec827896f12ea25b4495893b17422c6c671853f20de2a9204fc00702461b2436390f900c2346404f8228857b3a8c6888e67209d08a68a5867503fa11dc05180471d4634448278e670dfa309204fc675000e048c36481fd0d8e11dc87c80611a32028c22585830bf6027c37d8229156a29e4579832504ab32043e78d1319fe25bc26b84ff1282011437088fd11e63c5a114c6fb0246001c36386750d9207f423b90f900c2346481a80a3889629145068af5157229f457d832506bd027e67685cb000e018422581231a3243e433a87f92236027c55a8a7915e60c9437e87cf19fe25bc2ee82bc813f001c09186c90d8e43e4030911b008e40d437e8ab714f6413c4b78975125624ec1144061a1f233b409180070d9207f4363806115ee2c0455d809f06fa095459c80a284ab1d343108a7f1422274c55483c905ca338c4c98991196221fc4628bfb12f6109c8bd83630156065414a8831111e076a051c1cd20de173c25e880719ea3e64245843512bd027e003806116022bdc3a68621157643e453f8a49142233b433a82cb1046027c37d8b350242174412a8aa905ca338c4c9892d10fe2dd47a9863a813f001c5808af70e9a188455d90f914fe28444e986d319da048c36481cd0ff22d042e88f5704c2027c60f8aa903760f241bf82e519c6289c4af8991196221fc05188c517f625ec2138363032a))) (q (ReplayFast.packedGroup 6 0x3e5c7ee8fd31f9648f22a5c7c30a9543863f087df07761c14884454b8a961f0411487bf21c245ce5478a9718d72a345458a871b7231aa376c487208a1bb455950e18f7e0d8467accf50bba17d42fb90e1156a2be48fc9142a1c32a5c54585bf22862ab455990e11f79450e636897f174220047bc83c51c7133d676b8cf4a033074483c4fdd8ae23e5e19e8fd3227933d61b390cf1c1d1bb63ee8c6d090e1c1453b454b867a30d47ee43f987f22a3a247c49f093a13ac2a542298452123c37687c319e908a67a982288ab7156c17f4f539a621efc41042298f7e1bb40a285dd091e1f043d091f313222f042bc82288fdb1fb457c4e878af22a1a247c7bf10423d4c7cb80d9067e3a1c2b9848f0fad3e5e7a98c511d0d3d4e3df86ed028a17dc2fa833d0f823aac0f290189d0f3d4c06c833f01ba05026cfc7c117051bb63768e870f823e5c6cf4ff98b523fe42d24d9f951a1f0c6cf4f978dda1efc3e08b83104234c2743c6ed0f7e20843e08b8322ae0cf46a44b839a323e5c5c1844b1d0d44f62fa85f723593f4e1ef8fd2a1ab1bf469a4d9f889629ac5488a85152630845294ccb9b3e29f2376c7c322e61f048a187d90f4244f48c98ccb249e435437685dd0bea17dc8c180150df6465a376c5711f96035c7f48ce52202168437685a499cb33947f091858506074a86ad0d5220246742b88fcb0b42169406f86ed1fd145de88085a50b42046426186ed1c1d44f63e0917322861f643d08ccb227a45dc37d9101230a32bc8cec5f50bee49848cdc28503a5332e3e08ccb228545ce8a187d9104234c48b95197a2a62d6a8c9c9ab02362f248cb85f72326004a8cbc11b179215c45aa90cf1b3244047f08fe899971f642628ccb22023eac2d3887b0226095c37c82b306e60a1c1e1519384ae454c7d1918d850e2d7a8b9d1430fb21f043d0835122e644f461a91770df644048c2ccaf0bba460e6439181a43625fa8bbc2591f0e1bcc261809b0ef60acc5ad856e986b036461a5173898a332c8808fab0b4e385443d8d5f031a03c42b689a322c713cc229513da27a493a7eeca3b1bde0f7c7ee5143a2861efc8ab8a96a1ab332c8b1825919ca3e1c37981d3098643543bd5163a49e399c7ee83df1355455e51d80d9067e37bc2fa86cf1f11450e3e09142a28f2fc418d514386a21efc4108d49159a15e43d0513d81a6046c2b98bc9089d08f611e87e09f2f2bb45748add15e22b0c7cb8aeaa1db027452e4fbf84b244f48768769002a04641bc8fbf074d450606180cf016944f63b5825721d91b1e363806a96bf1d0c65a8b5e999713146658c1f23ee466c7ec51399a360972898c11306f544a62628648a21b131437c51019ac232d287ccd7b1a363f3405a50f590021ff41e287451a5d0d9e261836708993b5e72a872716f63bec6cc8ed6a1c34384635418d831a050c76b50e18df63952867c08b023216942d484e71b3235842ed83790292116c86584c9003a0972865c4c504b20212863d1e7152d42ce3c68711008942068f18ab2a0f308e411a82a303f5410e50d9100a06b0d343eb4c3b90261afc2a28c3a96e31ecc5b887aca067157c17f49278026005c00a8926a04309fc3d8501585ae071c7804ffd9322338a7fdc50b09fe1e2a6c4c5451b110f1e1e39158980f15046034ff58e2606d45ba40dd803203727eec5f722613ca60b78f2890eb313443a445b8236116a73dc0971cf53f6e31991289a2f19f468b405b8cee016a326c3d70c993f0e0b291729d57005c7554f298116433a376c6ed1e51361e40c8d86968b09645a24fad8cf228fa03ac2f100e9215e00b88569ba3183c6e84f998cfa451a3adc6290eb53d5e19890808dbb206436e49ff85ca27fa6d3c1f11b4d3d4e19890b2823b203c08e4dcb85ae372a79fc2e523b93c9e19a90e09e2f15147fd4db183e236c239bc80f0e6d0d5e26883569e2b023c8194dc989a23c5a0aec15d1b91155e14385569e0f0b942df8e7f19a53c061a58fc29d53025404b83f68ea31d447a58658921f1c8448741458f7e0512743cadf15ea2bcc71a8ac49c5f0f246718e2f22b1399e2b890c70add38d637e8dc699db1ed46c7854696fb3a0c45941458f8205124bec24318fd2596159877c86930d243eb419986a21f5a0a2c97d028a0664732856f08aa2bc457c8aab12fa2df44f3896496fb2af45818ced23a225ea4f3c8131c6a1f5a0ccc14512fa39940a289e72282399c4e18ae915da28e45598381196e46bc921902319c616ac2e385c50df62f4c37f871713223eac9038b7d10a223148ec88570b4a228c14580f90331324621e8c909ccf20bc4f38a3b23c9399640b8e1893cf279c0a2897d12ca38d64098545177218540758ffc93cf05144098e3492c720843eb47a1a21a2b9a1a2c345069a45120a2c1450f8645144be89630667011c7ec8fdd094105160a287a1153e39941998a8a8f4305143d089e706a244f24f3c333152d1e860a28f07069216fc73389e6828b3c044178e870f863c1c0a2897d0b7e48fc4c2892d0fae15c42b783610b4a3f642d089631abe02cc6248165086614542188067027213246458ea90df61e84550852f0942011c52a4f07869e205471ac97d0fad051671a87c30fa6258c2b8893f09ce176c0a481451d5228ec5414ea99b0a0d7271ace3506c21f0c4be87d70b56399e1908e651556) (q (ReplayFast.packedGroup 6 0x2694230881712d23f2c7ff907d1fd20f5c10049698bd615c44d28caf0136172479b907116ba0dcc1eb8e0f0316143c30e4461801a17ac3e0846112d21afc4f34969801a17ac2308fcb0ae225a43e087bf0625269608c816b1d1525a63e187bf1cce3e5c06f86cf24c2263c4d2837288c300342f5856f08aa15c43e087c306c21efc657809b0b56173479b85a916ba04644b4831318d62e0c54b846118970e44542496983360032230c6891a321f844c2892d196211844b48ac512be195a230cd1915d2447c32b4201a0e23a2c377820106e6046408987750e7a1182100cbaf0401123e625848e991714f430e495f92be2b12247cfe9091d31ae40986c10331312e19e8fd2975f01a42e48efa9707436c5bd86f488c325ac035912b1ee2493c2308eaa8ad33ccc2b483e896b718a43714b1b8d063282505caf116062af4534809d15fd118629c84611b3a463a4e5c5ef056926964c78967a2622712344cc4b0d122b0a488cd650e611a263448ae890f71d14511486585be09d413f83728fdb0a140e846b39e6e333a2b4c2a50f6514a63908e54810f2d541298249199e021a247c33d175e2fc418c444f869e421a1b3c7150a52341a1a2d08115690cce0aa83f28627431c54742b5845204643779259010908a6045808d2251048e04690ce801b048c00681450bea17dc1148fff0f821f0c3df85dd0f9a30748a286c5151e45143d091f3132626446588bc1056a417c581897b008e115424742b58b7e2c6c50591ee84531f0c00681230452003c4d242298f820d843df800d028a17dc2fa85dd02460d147558b8304520f6c600831723960aa4158910c84531e8475085bf23021fb46698b1a83ef0ac437c400d824608a43df8313001a07dc2ee87c11ffe2a2c4c68a970b7e33143ee41f7801a1efc18983330452048c2b785711ffe035c3e0845508ce118c4888fe91a32263492783d704a60dcc1be839d073e074c1b0914d03aa2a5c3ef844b130a24b4658865f15d22bd45308b3f15e5003618987bf066608a40918c51001a17742fa85f706ce20543e187c1152e21940fb844f003621ec1eb82d50ad20ad45b887d50c9a41c41d0836f0972032407985a70ada43ca2b4c745055a15a41b9444f889e1acc4b34865952e0d9c00a83d705aa094c1b9837d073e074c8a68db503aa2dc433a8d1921c2445c4c2897f125a2e84893843d1a7d1ace06985728ad30df48ab87fc86cf49c44ca895b220a2a5a006c7bf066608a40918caf1ac21f0c3e081d3001a0d9c1eb81f9034a0dc474a4367801a007418987c1066608a43df87c3152e048c1b38815195e3a2c089856f0bb6113c28e850f09ea1eac33a8a8b18d62ba45798ac5208a2c7c4b4454b939628245208b4287ff270c5008a39168500363df8caf1ac20c4c09183ff07b20f5c707825d001a351c218400d823600347d143ff86261f0411487bf152e048c1b38815195e35843778c1f1d1610c4089856f0bb611b400b82d51bb219d43ea864d06fa0ffa207c579158d0ffe6358ae915e6324456243678f7e367c189c12306263ffc18987bf0666048c1ff85f50bee0d9c3e187c11d560f5c12b8fcf04023e2c03484bd03a61bdc8a684f30ad22faa1ffc56f0ae2119c23183ff04b243ac3e187c11d560f5c6728fcf04f6074c6da43ff886202bc4d583d708b50c4e3df8123081e0c4c2fa85f71e6a0d9c5f5801507ae38e21b3c5f70bea26ac1eb80128627152c189801d06ce3fc2189c3130e4a15bc1ff8040881f1efc3e0812310ca1efc3594313862632ba199c7c302461efc1a687c1066617d42fb840f19161b1475a8eab07ae0b440238f01046e25ac0cf8b5a9917003c5c14b5ba09a0dca207c3330bee17d43e081230f7e0d345ad8d491d6a3aac1eb825706e60dec2078d5f1dfd2d6e19987c102461efc00788658bee17d42ee87a11d56371c1eb8fcf1aee2d6a199c7c102461efc1a68333195e219469943338f82048c3df834d0d8a3ad4199486582461efc1a68caf19161ace3e081230d6645dc12c8f8710ca1bcc26183d70ef5371e3d08eab07ae095c4d5924f098a2cf437c8d778df61d146bb8af923f2331a6bbcd7715e22c0c56686211b8d34ce5c18c8b902a0b743608de0983f02340458119010a192412e84e709211ace7ec8123195e440460f924f0a9726ac08d83d907ae2f2470743138bb6044c35985a88453048c1ea8e228247152c0a285dd0f861efc69987c106c217dc114812319160c4c54b4c8ba41625fa091ca97024626446d2412397822314881923f0df616ac90f8c8b04aa2f9c6db8123047641943794d338a9605142fb85f5183b036419f8c1c99eb0b4c0f28236983b451c6f746ed8b7e48fa2a5c2290f7e0d843e187c121ee152c2ee8cf5152e2a2c1fc8c1d0dd933d62fb85f50bba2a5c54585bf22862a122a5d0f70f7e1f043e1836119ea152c1148ed7152e2a2c3768985125a2a345478a531a662a428abcc1d21c11bb62df86ec9d973b2c1bc4f35898a21ec3b58f3499eb08a43df83610f861f0487b8cf522e543de2a591569a671c142974cbb8f6a1eac15382de8a9708a42a591830bea17dc3e18351008e34cc169818d1f8232ec07b82a901a643dc06451838f7e1f0c7e5856f0ae20d44867846301a63fa45f582d303be3f027eec70514f53b5e76b8fcb0ae2433c7f44f97867a) (ReplayFast.packedGroup 6 0x11d427b418d801a01840918c0b22fe1bbc6088ce4810f018400680870d4e1efc091818d003a317400a85ef023205bc6bd92590f8636644d28c92831b003403080870d4e048c3df87c3031a1d9c718844f21e2044c32085ef19ad19066058a0b20a506360068061010e06340458bae831b1a9c0918c0b031a0dc669f80130dde30420c6c6a70246006c67241238a36147c33440878f7e048c03085dd001a1f0c0c687c106e219d435786ad0faa021c08c816f169649644e54087801a018409187c3031a1f041b886ad0d5e19d41b085dd002a49ac1298d33230a0dcc367808686e30dc4045811902de49643bc896886e3302c00a926b04a634cc4b38370831b00343e1812300c2322433a86af0d421d1c0c68d330c82046464b8085098a385488086f1039a19844d146418026005c5cb418d8e8e003464486a100c21cf40e68f29001a1ab43578c51024601848bf86410ada1f540c680f48c8319040064747801a322435086af0cea1f0c0918061123a1d1c699cf750ee6095c37c859f231a3b2a3a3c5ef0e8e004c5cbcfbd1dc23eec7e48b97003e1d1442b8f60923b01842f7800d19121ab435086af0cea1f0c09185dd22fe247433289cb0faa0f7c18b49cb94d6021e54b89cb22e245740438da0923b322400686a10e7a0734320c12300c21fa43208c11123a0dea320c6490c81339685d84609913048c0068c8919ca118460589ab2175339664489f7001a1f0c030811919af05bc64b8d3f098a3854662cd9906e9325e0b6816f21f132463ee87e10e1e4572644c123001a2e0c644808b0dde302c60890ba99130034091806122fe2ebe08c816f16bb44e41bd4a0b8ee6095c37c8c11098a01024fbc5eb00c1279e15382a30cd5272e6fc897e8ddf0aa4156866a824717d40304087931a26446448bc1087a2cbc5564061801a2714043800d00c21a9c3778123003a317400a81191ff1048e0068061010e048c377c76720c6113e12887270de50dc60cf81a10cd619241b9406186e2007404387bf00c200343e187c1131a3fe408c801524d6094c0d3844f0cea1abc35687d10faa074c03482830a920dcc326900d078a16ac50587dd130a25fc4968ba10ffe39647d08c90889f00747fc8119002a094c93587c10f861efc6058373089e0a0c40b903503a5113e00e89a5099216842d485cd023233121b8c061001a048e0918ce480c3021c006806106e21ab43df844f20c61f448248161002a49ac1428f74889f0ad45ae437180c2096404387bf001a1f348318065089e0f1460583e1023216941bc85ab06fa2cec3a28370889f0ad44f3828524d5018600686ef0d5a1a843578675010e1efc5d790630f86152403289cb00c203244fb8c97214a113a030cb5500c2004c2ab8f74992f27dc3a287731dc23f247de8017172e215c7b0801e93ef27dc26289f293971efc4e581610fa21872377c0870f7e00345d790630dde272c0b58bec8ddf302c37789e71a7e1cac26280170ee627ca1b8ca231f6d048e08d837116a9021e00681230d4e30bc0434c1f8cce1eba4d2c0671b2d021e09187bf010e003435389a48a63130c298412382462dbe4e2800c8a631dc45b745158a32145464d43718a62335a091c08702460dc41ec83d700290dc63df800d183e1a8435781231a66007400687c306e249ac0e980691ac2325a699c00d183e1a8435781230f7e00343e18371002a49ac8cd8f74983f021c3df800d134b302c1ec83718f86433a091c087001a048c1ec83d718160dc48bf4123801a048c1b880870c92269408c811b17e22cf685d8672934b00343e1808702460dc432487bf0b5216942738d611b32132479784330c8226921b8c00d0d421efc0438c1f02360dc42188fab22022cf260fc00d0d421efc04385a90b4a139c26291010bb6454c0a4845b0861048e3df8087001a302c3e18122981711845f88b630cd519261598778835f1d2437e86230dc206bc3ff4641855e19ca043c00d010e1a9c61786410c9220543df86ef001a1a9c6058d3f1a66358460f8461002e119416a876f16e1190600686a70c82192662e8f1f002919063df86ef001a1a9c6058d3f1a66190421986490b521dbc089866b0bb60a8c27a84ed0f5d34fe01f80410cdd34ce2d085a502321184219804098171bbc4f3876716f627dc0898bac8c831efc6b0800d0d4e19bc334876f1f16097408c87c31b320dda043c00d138a003404387bf0f861f04605898d1a663a2c08c917f24d6094c0f681a706e60df41cf81d31a6e2e1c68290e1130a24b420790690c46190421e8a86881f103c5704d33801a1efc3778ce498171bbc0068d33220216847d586e91a5e10c2593c7d1082527262378b26810f00344e2800d0f7e1bbc3e08fd9010e440469989c90f86433c6cc8fdf22fd27266b0925f217610d427385db18162722699c6ef056a3dd4667c017002a10c2043c087138b11cc2b7408796aa16943e187bf02260464667917f010e0dcc4e2926b19cb42ec2b74ccf8b4a044c08c85a116aa3eac25e843120b233164e2926a9923397c56349e78dde0ad47ba8017002a01044f34b838cde19a4158877896bb34bc3b9801493cf42e46d949a58ef235724b4c66b03da068c87f905288c319bc7c586688403146428a8668828b19ac28e866e801b003410085eb028908063e087c30f7e00342f5856f0ae2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a7c06b90a29a7f2c5423881e90d4a05144b48fed1a7e0f946c6923c8eb312ac3ac86e0978b2f143e74b1f8fba2c7c71e4bab975637b26aac54700d20b7a699d0551fd132fe8188a9698c32a147c88a96989f0de41b981671e652f9e5f38a8298932a845558c831549307e6dc8a9696eb2b4456d870515a928de566843d15e11e6e2a18cba8e7b16d455e44cb93ce313a24ecd1b1f9a0dd224dcaa7154225ec55140a18e220282221cef5197d10c60f48b8684d306cc347870f175507fe5ba8787148e09a40ff91fa881f3f9456d85ad15cd0b1e51d831b063217cc2f88bf084ef22d44718479060a0ba410bc825071e21220fbc6af081d074674681f6838b08dc11a82d703a103865fb8b1507ba2d8a067c047069635dc16e90dd1e02366c0bf80cf050a09dc14188a5042d033e023808505ba0d2c86e8f0103c6033c0bf8c611aee01ac0e880e1146e1194222849b038a0b1c20d816b028e03b20e2c79b21a503861a580c11a65033e03380690a8207442248731183e126a057c34b008e312411b4085810a0d2c02380f3124e030c0bf80cf01c202bc2ba84630861038606780851861033e3e38085008e31140678dbd0d7a1b0c35886c5220d033e042892702fe011c1a580f3018602bc7f980850ae502be0de90c1002902163e380af01c2035c0698085019e1b1400384cb023e03641a58047038a0b44157822f1b9606f4035803d088612ec89941c59fd20fac233839d06f2094412c806b007a110c6ca40e1815e033c36280850d7a035c06986c30696011c39e80e1007a12740de916722c20efc8608fe922de1dd429085f121f9038626580d9010a033c36280070d7a011c00e846301c21264221907700d607146e5918703f5132e1a580c7030a3612070d167086a138c28684ca815f035c069834b008e02bc24e84630932435c070453396022bdc4228afc81c30d2c0708d85030a351a070c34b018e0384299449d807a06f48608fe908ce12642888fca815f021406786c50d861af4057818b220d02be06786bd22c21b1404280d70d860d2c0238d85018e14cc22180af037a43047f4916f21fa17c429f84990a9a185a067c0d7019e355424e84671fd112766aa82d11e0206f406984630ada10c2067c0850696011c06380e109d602bc0678463093913ae00e81bd0f9230e400a84671f8d033e057844320ee01ac16b8d5c810b0d2c02386b11aee02147f48469093e144c5f940858d620d2c0238ef3019e05ac0bf80851b0a1194063849f093a13ac299d0770a6601aa6bbc1e705a208da6aecd5b046e104418a81fa9ab7023c04582d1046e2fc42084d558696011c6c2849f093a06142758d47a0ee434403541e1837a078411a4d33819e05fc6ad4d299a7207a47e24d078a26147c30e4d0385be0a841528372967b034c59e40138ae2035c0094ce587220b0c79c83f099af2a746798a72999f1f1c53e4889808a06dc4448900941f1c9c50787ac850f0a041438416999304149014c978e2a3c6a455c2c511562402163c17f058d324e34f86688027004c6674c89820a06441b44c5d834607ca624cf01033e07ea608c10506d12ebe13b825c8e070b04381878692d307a46eb491d81aa24723bcc6970d322962104c209160225a457642099a060824533428985122c04576869115910a263bc828915952e5e565843d15dd2cae5958adc8ef31a2c3bc4b698d5e12225afc3212186370a560cadf0d0a2b025a5c857158a1a4457448bb86fe22ea593cb3f1565282e0f3902e93ef3a0c4b649cb8c463a0a296c6b10a5923864708ac50d2e2bd24e4c7a305421bca4d5d0610f9d08ce023823293470cec0238cf492e328746e68a1892d31a4c532496795e23b7453449278696355248ec3310631238633f8685159108e616c81c5047121d63308a8090af19e43428ac28fa319fc3e843c1882a0f0420c47d18d2e2b1208bc1171ff11de634b8ac285131a34577421785ae104410b828886bf26345e089410ef245c46918b6906bd1de65818aff1efa2bc23a3cbc1118a198459790cd153119865559159157919060bf89708b3f2bf457787051609166e348869314b114c649f84c91ff2019c624452d83ce19b2278c70f151912e63478c688923048c10085a889131dcc7bd440f83d20cf47e28d3886e30804219846086df1dcc37c40618c4638d200bc0610bee005a0c6c08b16b9005e0068061002e1a9c091818d039b317400a418d801a005c3538061024611842388c0b06e1005e03085f7002d046e66487fc810f13c4229401f84ea097200bc11b0f7e0184006818d0d4234cc00b85310029005e0068061010e046c3df85eb031a1a8469986ad0cea07347288fbb1f92005c00989270e8a16fc42b801f0a5a341a0e6c7bf0d4234cc357926d0a2e147c6c588e103e61be45098b5f07aa0ce41b78b26831b048c605846108e226ac5f587c11a66005208dc7bf001a063435086af010e01843e1811b0fa21f542fa917f24d64614326411b801a1f0c0c686a10e7a07344c686ad0d5e021c03085dd13ee3414244925f023617d48bf8ecb06fa43844bf88751742103c3fe8c9f1a523962244c01b1392005c85d83d70fd210d42cf84b90921063600680610246302c8bf86ef13ce118404387c3031a007493581ed06f60dcc3e0859b0b3e41c439e9185069a08dc24480490bd6) (q (ReplayFast.packedGroup 6 0x2b8437e8ae29e6f078c5c346ed957a1bb455844ab895641b2440c2e5110136a62e98b469b4f153c56947378a9e296a2ebc06900ca175c39b4ced881605fc7dd913699430b6c6764a439d06290a610c08d01161df206dcaaf07922a7205ac0b517d500f606d803c91f30ac415187ac90f71ab4359c46b165a147c5b141ab8d1e1bf4650895917ba1fac6108a7f14da06ac00b8a728357308404e83cb079a279450e868f0dfa32844ab894116da3df42558b23113a1acc0d881ab04890d5e2828245114623e403e85e706ad1ace31186fd215910360c5881908350dde7d880d918ae369a068cbc111961f842c8837d01f20dda048c0d11b82370c1ae8a5507aa02421b7c7af081a1eaa18eca630e0a297a13dc4f50aae09ea068ca511b860c846e0887b102229a440c8a65019629547ec818b19720df41cf90710742315c841831701a2075418e811f06de298c6b4898512fe32c45d08c9f0bba1acc5f581ef14c219fc422436f9e6e481c18b80151f163f3a18ec37b03460aa40fa8b5d063a0054852846f096e14d41b7852109e636a265cc4111972421418b487b8316294443d8fd90832105413f9085062e3f661ea8f6b8196295243dc18b1fb221ec692cf6b175121ee0c582171a4a005429e8fd90b562944534887b082a0f141ea8a5519a625fc5d088010bba404243dca690316085c69280150a7a3f642d5837d0aae37bc1e283fb10f6453a7ecc18b042e3f6400a80d5031639ac8454fd9831614f430f4f6b8766400210bc2d521bd00860108f6b042e0c127e8cac9158e48c46314d779aee19a27e6c97315293f2e40887f89f033e042c84fc984fa0b7a062c0c517d5121624290fa85c3105420d82a505c13f1e0b680149f7b0cec85e4fbb8ed21dac00a4fb79ed60c04010830505d20e3c7474277864606cc33e8621125622d4297863f1ed60c0426f84390f7609da704c16102be0c7a3a7ce090fb913f633b874f09fa1e126f2c08d1bc93eae37985190ded2e163b88b8489d31bcc37c84e9098d3e8e0b780149e830f7c7a0475185861a3c10643e7811a023c1f342f78c4210e421f80291962153c5fd874d12f621fc7c187fd032e26444ca88cb1282256c2b0858f1cee02a4281882d113e23dc25886fd24de2db4633826285e7065c33b86210b6616dc0ff884d1d1e223431f91fb05ee0bca0ffc6771fea1c4c0ff42f3832e47ec179875103b5292e3db854f159e2b5c56d8abf14962b427d0c579157d3e5e5648acd158610ec5624f91925a241c43f8b771ef70bec2b54f718af22b220b3c37906e6059c1f44f4f8bbe331a13dc37504f604fc0354f3987460dca5aacfab16aa2faa24ecd5f0939379e12c837888b7243c3908529089e1bc4379801521e2432c5aa8de70292116a794c763079e1ffa165c819059537fe81b86f49b3718ac6ff47978f2e2c126a1c5f31e9d07b60f68db50cd532d62388b838ade17c45b1c5731b3615ba394c15f0c2d0dbe85286f11eea12dc00a430d8d4608b6091846084333ce456841c989d240dc79440e79c8e270a01fc3410432030c01f81c917d6078c0de81a50dd619ac239907501ae05fc2b880f502de08b407341c988e200fe10c80c3010a1f1c0e4872922c60c343b8867303c6350c01f430d86820c34334867303ce088c7b888a500290c3610c80850f8e072439491630dd21bac061830d086a2fac0f181a4844b0f641b9421986820c3c112817f06de0864403c7710ee600521b7c22502fe062c1a087c70392351c274904708e6201c1a0801506de0b445b4881b082508961a087c70392351c27784e9061e1ca48238cb5010a458c5b1822501ed2d8e1a0830f100e106c2088b630f863dec1b787711036086428d8616843319a410c867286df2e0c1b780149ef7059c8a04b63868210444038beb086a11bc5c186f916c605ac0784b83a0760aac1d8c3d90029072603380650762031c0e48742811342ec33480891705039e20880e7045d3dc60f3821f0c820052113c227083526ce03585d705ae26ca79cc68b15ad3cc63a48b009e5f42a484e4f298dd219a278fc7670e4a1ebc78dc4e30de13bfe39285430f553bd683883d9082d3bce0c589269adb35b43394ee183d21aac50b4e0381b215cc70185709dbf1dbc3b680149daf287c2bb4eb590222d1c20a4eab9792130c2fa85a1027e1dc46c5899f089a2cd465a4d0d88d236aa26ccbc10d262c8c41a884b12a61c6479187650fba13646864e9582362c12745cad10d1e296a733caf10d1e29a2728c27505c138d600e806909e640fa711c3311bdd36ce0238db29c2b153c7fb404188c60102656c0471476036465681631fa10a7e3fe829f10012f461a58bd09c1f22744148101240537f640b87d69bf326147a349a18c4226826f6caaf1dbe296a6f2c08f07d137867f586589baf2a444138a8c9b971a4c889439b8b8a1c2c3ee413186020bf409882730735371e60787610a121972018c7b905ce0ba44168dfd006221626e2cbbb06b936ce2a286c3093d350616e86c31a81367e3ff8de51e612f2e1728bca9aab06cc5d549c18d7e371200ac01522591cae03282511edd13ae395901681a727043fe4041808e0d1c06b80d309d601025b8cb711aaa42826cec0d701a6073401e4d9b8ada05b42304d9788d61ab46cac56f024611840b685729aef41043374d5d985a) (ReplayFast.packedGroup 6 0x263437d8d4d0a6e206461b90928a6f3ec47118f63033e353406c8f3b05b60fec18780c7186e01ac36685371b061eaa79dcd8f123230c43664e858e0a2b82701c7050e3629045a18af2822b045408fc11f181a263418e8e03195d2b1e56387051585047e606898d14d2047c5408e03864e307c2cf8fff102a31446fa8e851c05047e60f8c0d131a04542cf811f103245b208fcc0d023e35326f5c3db07ba00526a6d0a91c45047e6a6898d022a167c7c686fb01b23ec461881d50bba147c08f91149a9b2b346288c0d022a167c6fa857f15cd30366a68a69181a2af26a6c31d1a9a2acc194832320b5353618e8705156e30361948323181932be7ee8a76981b0d842cf4b99903241dc20a841303120b6c035411f8d5214ec3d54019823e059400c411fa446059408f4493a47640a42494761981e1d8479d4a2f9f8a0c5a4d8ca9b1fda15f455440319fda2aa40188c0c934f172c2f58cae8d931d845cc46458ece165e50b8a0f1d19136635582dd1f1e1ebc40c8dbe806300c47b88aa28063136433a8fed155200c47d687ce80633fb426c8653000e2a7433a8aa9136228944f6896f12ea25b4018892b178224ec5d08a6d0f921f1c5508aab0c4216d47a386450fba09cc7538a830b2e3d5c54c459790ee2f0432d805f1002179c5a14031806229544b68ba112ea24ec26c86c3154e1af4329849b0e9a11546a687fc80630bc47f684d90ca6001c54e867515520c9c3e7896d17421b2435a8877006237ac098c5e7145d00c626c86751fda2aa419387cf12de24ac36486b5154214bc31082f103fa44fc31f84df0ca6001c54e896d174221dc4ba88971276269c46588b5136228944f6903102621eec17382e9087220b401888f70bce354440084b10b2d40c67f684d90d921ad417890348d932a0c75384d90cea3fb455483270f9e25bc5e081fd0ca6001c54e86c92062405c54c44d99fda2aa426c913aa077062c40c8bd0a06b1f643e544d989b23eb61908fac89b32a0c26c9017866e2dba26cc6b315463fb45549017154e13643e78687204b29546a2c33b16dd13662a286b315462a644b7897512da2f044ad8ba1147617742f585f10be635443d38c0f10021ff414f8a9d207a3eec1e283cd20622a845e08fed155226c451289ed1a8a1f1c84a8aab14aa017c7b984d89a8b1f2c6a29024a0631f243e28a6d155640be1c88f46a02f3fb45518aa90cfe1d34806cecf19fd1ace3598bf2a00311ac5c14ec78c6e3b1a7fcc1e91a6e0cd47e24ff58d4e3fce40a8e188397067c0e54ff188d647a27f6ca83067e3eb65418b6f1d4d1ede0d687b708f11a360c583370831142e285829310a906c634687130362397a50fcfb11476079450f4eb19c923ac420b4f71985a03645414f698be6035c5f14f538f0e1e2c34b80449bd725d449d896f116a24ac34381fd14da26c451289ed154244fc3108f990a5e18fc59184df04ee381c21c80bd1bd52d0e7918fad16850e36389838d036a2e4c59b4f4f8eaa3aae1e587fe9d4f44ec5548a831c170cfc22180d91bde00342b98a3b0a3605bc2fc40d38bba15b406946a5a3aa15da070c6a501c234da656c33b1959381e17480bb06011ede3db87bb1c0d37867058db68213042405a41ff80ae07fa0a0c4430281331e3ec8cc689fb188427e4ce5864633925afc6211bc11d66314875896132d7c58449c9854e27220c6c0c903192fae33b8ff4822b0bc41b0410f821e2faa084c10917d5032608a8bea818303045f540c381862faa00dc01b0191047e00d811e8033006408f4e6d8e7a2aba6d0c1730c2d35fe58b87cf0d0e29926abca7301962a72682c54f155d300620d8c010829331e821921e98130d8453f42559cda0aec6ab411182222faa0aece79212502ce1ea8f3912e60e8c3268413082a35f4728827500d62fe465480b317d609740ae872d22aa09522aec7b70fba157431d4c01854a423a505c7bf1415050606c833f01bb314406e87c30281282e3a3800d14162a4c70182c781b20d3c1634b6f81b20b1a505c36115260cfc71b8b0315721d1c0068ad70b6a31b4549897f12c72e84778493f8b5e3d3a100c20115c521ee75383048e8f110c54942fd98120bf2309ce1311c5124613683911afd110e19f8a3b16321244600844289232c642398a3b02de3072116d0a707ba19bc1168315212d110e85d856d07c90d7e0b78c0a840317ec1a88f711ea635240238443152506663e08089801a14c40448eab16d2005208bcedf0cd902c63578122811300341af8a0b002e00343578351011214c400a80b1185e045a058c6af06a206642f682010922168449f80b10c2603c21afc00d0e8a0d7c76f853181ae3da21afc00d03ee02241a8800d0d5e005c08b819917ce1efc4c683610b3a26441af8747094603e42d486070b4d045e3df89628113003435780170f7e39941b0800f03ee26340918d0501121d1408b85dd0ade15c45b784710a61045e6d08cc71322487c5e08cf2811300343578123001e3fa4335804903c6079c08b8088824721ec5f941178032045c00a909b024615ba08bc5f70036023408b4feb92522e846314fe988e219a20fcc2af03f12c7e34d843d163d09a61918b31072209a44c24b1f8e1e2c7a7f2c08d030617cc8244345868a2af2758c2b300291c5e38b83931d613f7e2da82069fb3042c1bd4f8b95ba))) (q (ReplayFast.packedGroup 6 0x492491e8318927337ac7ac4349803a0d2243dc70b17691d06141814700d5092e3b586f3049643c22b4cf990ec60f2c49c44b98b221c3c3ee897f1742261448387fd10020a7c3a981571646239425c84d1087212c225cc4b90ad6029c74944f38a7e11242504109a01e0422263c1b306460e446368cc105fa261438d82e905ce22dc43d8f7e892b060c77a40e59ffe0392228ce65069e062c20c841521ca09fc035814b028e187c501849518a10d2637986f70a32131a0e8c373189e059c157866a81d70dcc1f083df002903a60658fec81cb1afc409854501d2039403484f31975039607486bf10261f5c2a280e51a7a18540758181030e36f44e08015085e30ec398845081cb03a435f88130fae1f042a6842f138203942b940e98d7e204c3eb85450f7e3c5c70e80eb0c3e187428d87c1195e03a426590a1002a1d9c2f785d900ca1d0465d40e98d7e204c2a287d71c3a03ac30f8caf0f823c5c30e851b01ca03a419f83490f7e003481b85d900ca04fc65d81d30e82118c2f980b5002a15a492c81d1242532be03484f5197519b628d866c98bf1bfc6a94c4994161d242258443152130c656b874915a9145e06c8def1f1209643678c312156145c37c4c398ece1bca610c4390c7d307e3a48f7c872f0e5c73e8b92981b1ac462f42b986460ae41e5875f1b3d0b2609888551e4a0b225fbc6b117ed2f4e3a985e519fd2f3637790090f5d2ede616846b1e0a1a8c06b856f0a3e42e25b8cbb70aed2d6621d826914c12b1e61a8a1e933b16ec426490386fa0e1c1b98fec8fb70acc8d0460f8b6a2f32249c0d91bea30b4628431d9bc2334a093cac314b22ab46608a7081bb1f6406e859f024e2b1c5e986bf183e0cfc3eb88131c15045615b87b081bb037492b87cd024e2b1c3ed83e51a322f4c3ec890312de25d44b68bc112762e8408a8675000e1b0c3b08b75063a04c44ce8b70822b049c5638bd30926360c2a2890312f220fc4b68ba112ea24ec4b780dd24ae1f6c1f28d190df61f64307831d022a4184610876116e20f340aa87ff07ea1d145ec44938fb6037492b890312da2e847d7896f1782124c7308a3316b23032610c0dd24ae240c4b78bc100bd240e0938ac707ca2f4c3ec89030d86183a481c1151355183e3ec860f0676307a307c127158e2f4c2bd8d830a8a011c2508d8908c6114403480670df60f944818041184203cc07a8ca70c1e28ec80c4c218fb2036460f404188c6119c023804101e603d40618181037a30e400a41e1808e07842a28d89094210bc06191d501e5240e3d587b5093e308428e82a700291f4e2f98dae824f1f64093857d0b3d0cce1e6833282833d6c3f041278fb2307c23b8bd31e76050206ec7d9024e167c5e980dd1b061f4c35f8fac8fa71f64093859f1fe62f4a06ec7d9024e167c06e870507ca00345ba85b517a63ffc3e98ac68ccb011c4d1890302fe28ec6de8014824f049c3324c2790320b744b24bb58e1a354475d893517492dc61f28d190fb63e0c6138493181a380c3ad8aea92cb151480549098b7635ca3edc3e51f8914de2d58bc4824f062c5e9881907ca1bec093867520c23ab45e88f8f0a262592093c7db0bba062c5e988190fb217ac5ba8537024e25fc4b68f470f9e0df41908bb50229049e2a785b509262f4c3ec8ba111621ff4400829f0ac2163c3a281570a0e35046068115024d1f6e5e988191c5214da3e9caf30cf610f47ff834f0a9e31ac6288a03016e15ac4848b510f863f6a2c9c6390ad50f963ec83e5183d14ee2f98fd4885314ec00a4127809616ec5e281270b26164421485070daa12c45048e9c8ccb15ec6c144938e321c2c57543e5963211c42498b7101be0c7c0f4831d0cca0f9418c808b0fb611cc6dc8f8d08ee2f4c3e980df06320c843ec859f1bf625bc5e08e2318ae32bc92b8391007606346244b7189262dc458c47db89262c643ed8b719b6226e23edcb190926037c18f866503d20c6404584731b723e3423b8bd30fb61f4e19c8bbd0fa62dc23edc49301be0c7c0f4831d06320c847c687d90b3e37ec4b68ba1100217746d74493963211cc249801502de36ba249cb19214e0f146dc828b03e20f7c3358bd30fb21aac24986a70b3d124e3ec8115063a495c6dc8f8d1bf625bc4b6897901022f045d0883f09262f5c3ed84e10666303218ac3150ce540fe2f885f3002940d664d8fe923aa40d281ec6ab03d219b26dccbd31dbe037c81e8d830be615dc3ec8bd30886167c76f80df0e8a3e34333831b063e0c841e287ff13262f743e78dfb0d2236e452f503d8fb2110c2cf857f1f1940d633681f11dad34363b68d0c9f1b2b1c5e986a908d6326461680df1f1940c63d68d8f0ef93f16574870515e53eb62bc8ac681bb2f4c06e86a71f593ab633a8ead20c103763ec8c1f0f9a1f640068b750b6a03745598fc51fbb0e4482d40dd867e2f4c7ff80dc9f8b447c767811a81bb2f4c06c80dd1e7731ac7054bc390323b7c5e18f3a9f5b2f4c40c86fb1ee23eb42398fd51e753eb637d8bd31ee215ba7c6cedf1fd247527b8c8190be217cc79dcedf002a0b543d64db99b723a1619d8e849b3b11c42398d9c9d0b03645df4d839d0a2b72606c11f15d61c6c2a5411f8e1a1c141ff4115823e307c08a8e228a6f15f45634115983e303408a80d9214e15ca08ac11f022a167c60f8c0d0642) (q (ReplayFast.packedGroup 6 0x28922c4c1fd131e162452285c38e4230e22c4ca1d034e157c3e08a488abf0c9c34c855f13d5109e2138e6e8acb1f3c2afcb951ce5109e21385278f7e2922213c427064e120e3e38a1c884f109c522868f0c6607f43e78975112e1f1c4b84427815607f43df8a490d260b144078a29065202ac04b80930f9e25d444b82130783075450b42c58ece1c8c37986f10f5a1eac50782a10a1a138c16f8015168e01ac3fc813f16a61912055c0ab1cf22882055c04d009e01b40378071009602ac1ff82c514920da62be8a2c858b19d404b809301320d8435386ad0f7e06cc5228a2d149a1c3c21e8e3d126224cc49588f11132255c241820f0f12115461541578e8a39da094c0df214902ae3518a2d0d4215f452440778e760b1203ac003064e149a039c1830c223eec8a7400585ae01aa001cbc1000a07f402e8002800b01cc5e0838700021f8445a82f11b86109c44340039782000467983870fc213842b28271004e380c46282e510661bb443788e300ea0f441e489f10fc6000c0028c8880eb2f041c387e10aca23146db8c130322162400140739782165c0008cf3070e1f84270856504e2009c0998e03118a0b945088abb079236dc609819102522144424894b0c2609c431a86db0e3900062cb8133000228442b280271c0623145e0838719e61f8413884e100e601d46db819100ee06cc4a686db0aca009c5e08cf3070e1f8427082711c062124172861280ef2f0467983870fc213842b28271004e380c426859714220b9437687050006238a03ac565004e2f0467983870fc213841388e03000201cc41988c10b2e0fb445a82e500761bb419582ff0abe238a039c59702662c0446288b5070e1f6417282f106aa04842e181291ade2b941b283211032062c1e283c080030fb446288b517820e1c17287e100ea00042e181291ade0d9419083c51bde183a000cbc119e60e1c3f084e10aca09c40138e03118a0b94419884d10a221bc44288a30e8e05e40fe86ed11c600043f18003000a06441b1836907a20412001c565178233cc13883870fc21384701802710a2228c4268885106621bc46282e50372320c90180ab020a01dc0ab886880030004039800313fa06e45cd8c8319911d1e2b28027178233cc1c387e109c209c4701883310de212403a88c505ca0bc440c818b084e1bb43a388e301222f441e28db7182606440558589020a01cc70940758266283403a87e315ae1e0c88d8ae2910f35bc3a3c2e51c0615940138bc1070e1f8467984e10dda238c45a9032884f15945e08cf304e20e1c3f084e1004e04cc70188b505ca109c19382ff1ade25342af87468fc715945e08cf304e20e1c3f084e1004e380c382899c8f23062c206853d1b1e1ecc6c885570f211d1e5e08cf30b2e231417288e300761b6c6db4565916a0b941c38303178215943f0460f85e20c9c0488a8b20762a12133c8190d1904ce7218bc10efe33cc3878e4f070e35a43f088c5026601d413381291e7e1f8c0c88f3d113d099e0138bc119e61c3c1c387e109c2393c6b48e03118a0b9441988510dda21bc44388a311c606e43f180ab03224812099cbc1070e1f8467984e11c9e380c46288b505ca0c0c01281331066214443788a30abe02ec471860f079e0f441338c108c1f36dc609860f04cd1c165e083870fc216ec67984e11c06231417287050e8d21a61328db68fc70e1c17283651e7e0a5c13247478dda238a39bc5b515a11c6650889d316491c162c4855503223cfa376c271213e064a307c0770209165e5e086ed0b2e3b6c75b45978dda183c5e091eb0e0a20545e086ed23d6165c382c7d9248a334a2cbc705001a2f048f587190c661bb41c387d906aa33cc87086fb0ece165c37946ed8c1e205c382800d17820d3c37691eb0fae1c663538a0a8ddb183c382800d069e1f041788dfd0d4e1abc925460f8e0a003430788b517821f6417883550dda3abc8f58ab90d4e204c3eb832113c61d1c52b47058c1e2f043ec87051cda334a382cbc10e321c147218bc11cca1f043538ad123d62b5a382c7051c863b8a38cc7d9081e334a382cbc1070e1f6439b89c7140a2b4c8738da70fc61c1438c871b1c06231445a838705ca375423c86250c6a03f49018ec11e411cde307838705ca10ec31088e31a0a153c56b8869001e1cda434c8b5125606cc33e8e210605183e4628bc1165e0f2437d8db70476183c434863301ba0fb45e083871db63d1c4c18c390019260e45a8ded18d62b3a434c60f0efe2f0463688c50792304c0948b2f09c20b944c18e03116a21a45c6885112961c7436987c101b921a63078bc11db621a46358eb690d30c8c759460f978231b446283c9182604a459784e11b6e0b944c18e03116a0e1c6278025014e214442488a310d2183c2af810500ee099c4714c4f85fe0c0c19180270322282c4288b31189d39f63558f8e9c072f047018cd28e8f1abc6358e650e8e1c3c15e4e1d943207dc5104e038b6a28c42df8a350336288251eca3901c228f20c9c635032537862dd8bc49b730b5440c818b081a10642ab90ae80cb01a403285d88b2b16542b54daf9f623d8c6f74d9f87022f126c1c09f17d9243e7ba80148a53243c294801507b235ec15a4d73813e02d25cecb9d0f1d354e28185090b1d34f63138caf85d621f2627c887037130ee06c831f03e22ed63e980149383) (ReplayFast.packedGroup 6 0x315478f9036809f013c84d406f8ece1dc4027801480db32447368b310e6d013e3df80d70fae2ef4410404d92d61fb4379404b8e1e2b72016c093143200b45248351005a2924142800d1462012c51a822514521efc1b08a4d07220252025c369005a2924036806f009a01c4025804f050a38144048813149a29143e0843b07fd0da60168a4900da01bc02680710096013c1428e05012628643e083ff0fae1b043df8a4508762932112c225149a024c50c802d14920da40078a4486d300b4524806d00de0134038804b009e0a14702843b1d890a160168a4901263872112c02d0a4d084e3c9861e84171a2c37e8d12839f17cc30e402d805a2882055c2dd06963f0204bc10f00d500b60e78097145202ac0498a1901b21f4c51d85dd0be2005486283c51e3200b20e7c0970126286451a857f195a28b208fc18b066a1af477980471b0a405406a84f300d6051c0a48d5b002a14e46de8cd4812f025c049904b1431025e026804f00da01bc038804b0af628d405583c51bd6025c7028be9148a026629e85f12021025e6f583c50156024c50c8097013207a48588a45023e1f3c4ba896d12b62e8473b878f18c61d1437d8d6d1481072619a80b3074630f2052c51b1bd5025604a80990bbe16bc05287e0815702ac7f341578b5613d466d8a22828b1adc602411f81262864345867f147902ae1908093143202ac514832514422b1c50e40ab86d228840498a19008e37d2049c11f1492024c1948a2914420c9c0e48a1c812701b4037804d00e2012c02780ab1c0a025c049811f14921a1c0ab8a4d0f9e25d444b8213144207544bc883f012a05141fa8a29066e3ec47b28a1d00ea28920a2c06d00de0134038804b009e02ac70280970126047c524868702ae29343e78975112e084c51081d512f220fc1e28fb12192051450e41578906047c524806d00de0134038804b009e02ac70286870f8a0ffc0d98564823f055c08f8360828b28a41c88ea8823f047c5228ec500da01bc02680710096013c0558e050d06025c04c81b30e1e2f5460c878e823f01b4037804d00e2012c02780ab023e28a43e0836107fe0034518854f0b6a0894036806f009a01c4025804f01563814310867d036607f423b843d16ee31444988579069e20f451a856b016e280a08fc36100da01bc02680710096013c0558e0503fa0bc419183911d52237444a87c107fe19f44b840ab809a01c4027806f009601b40a2854b0156287408f8a49064e082c52681cf148a0dbc51c828512ea25b444b8ba107de1a74516846b1b561d143fe84278bba2cb21f7c04d00e2013c037804b00da05142a581cf148a1a7c04b809304260754337857d08d628b2142c04d00e2013c037804b00da05142a5836f14720c9c0e78a45050a37ec516436f864e06cc3498dcb17ea39ca142c57b146a3da476f8f04839f025c04c86990dfe073a105c0ab143a047c5248327050a19d40268071009e01bc025806d028a152c3e283ff041637340d98623148a224c354892b16ee28b2142c327009a01c4027806f009601b40a2854b0f8a0ffc0d986930c4639cc449892b16ee1acc516420b80e201bc036804f009601341ff8dcd17ea2cfa08fc11f02af1efc526411f828a02ac50e804d00e2013c037804b00da152c08f820b14520a1451a8ff5028a0134038804f00de012c036854b012e02645228c490f16255c5e08e0318be055a142c04d00e2013c037804b00da05142a5811f041628a404b8099041e2914624878b12b224b459f8ec4841f1a9c732420b87220c8c7ae8ea8823f01c4037806d009e012c3e0811e839315ec51a857d1eae28b20a2c145015702ac3e18a491fce15f48008a2c82af289400b8a30828b109c526809700e201bc036804f0096026402681c9148a055c1ff870f0d1e1e3c2138a4d143a0724522804d009e01b403780710096055c1ff81b30d1e1c3c05580970126256444a8ce11b9a083c514832103aa28840a28deb062d073e5ce89ea82af07245228a1d01561f0452483270d3227ac0e7897503aa256c0ab866a839f025c049832719d507260e78427015607f43b381c9050a082c51c87210ca240a471886ef0de22c740d184e5090a40dc3d78bcd0a520b6c12d420b850a072450e8427149a02ac0fe8a170dde07540d181f304160fbc514839106dd0fbe2138a4d0156285c0ea820b1126380c512889712ea0f5485a81d31492005c19c881517f20f066be801886df225c46f83231d510a160e481cf143a02ac0fe807100de01b4027804b009a0dbc14283fe86df1d9c39086511c622c74242836f17990a1613c80ab142e3a340558427149a0df450b81d50416225c4ba88931782074c52480171e8e28c20e9c3270e6507263b38a1d084e2934055807100de01b4027804b009a170c1ff81c903a60f0410541d386fa025c04a8893112e380c46f8a250e7e2cec1e283a114520c8c1f741c9809a013c036806f00e2012c05585c307fe1d9c50e8427149a074c0ea820b1126380c512837916d61bcc5bd81130391082e0d980970126082c1078323064e1a545148a49044b3ffc51641d38156285a0e7ca1d03fa01c4037806d009e012c02681a7131e16241ff81cf03a646140cf8285044a30e45224225884e2934055809701321c3c347855f149219ac0a287450ee61e2400a895912ae33842cb8a29044a)))) (q (q (ReplayFast.packedGroup 6 0x46c3a2874d0e922a3c54886f51d1a3a6a032c12318020b8420a918702de3de428885ed00ca187a0c7c18b010a0d0c30e8e290a7e14e483b812318020b8420a918720560052091c41b05020b8208ec08514a502562a290111b7240fa038c18b1cd500e62f98ede80030254508811d0072281400080a513c10006000809514221a744fa8699141a00e46ae8a04806f315c019cedf2121000604a8a11007228140008327065227a44f289f101b235347d8808f08e607bc76b815c8003025450887cf12de25d45e0889713d200cc4f28e89000227c43e28a151e8640bc4fe819b13f100067b389ed0002048a019c9e912da2e844b788cb178200e4502818f13da00cc4f887c7142a00dc1bb89f8806f153c2da8f471d9e01c2019c18f13da00cc01b8975112e25b45d08039140a02545088ca3079228343ff87451d3e04720c7c9e912ea225c4b68ba11c4600e4502803700660f141ea83df07c227c400a8ca308e6283476f831516e1029635886b2812b00e4502844313d100e601c80a5012a063c500867b0cfa27d469889e0812b00e404a86211dc9025601c80a5006e00cc7c18937127a24ac44c818f140206640e489e1012a084470c89f083933e0c0c78a01126e24ac01c80a5039235244fa87bf142a1f5c34086c11419072619e89e883330d8401c418f8f8200e6508803913d1058e2f88a3a81db0cec61a4039831e047406c8c33176a00e408e80ed03323b3c0b141998cea19fc3438a0d134627820b1c0a5006e20e467f8a090e8a1d3450685450d6a377a01cca01007204762be89f4807300e40c780ed864203640528c3301da06042f980f50c3a12342ba40ed81b2029400a80ed1c462c2486482a30d1903b66f58bf113e23ec408e4039807200dc69340a5814a27940b180ed1422063c0e48199102210ec50a41c9833203b4112419993e202944f280ed142200dc01c81991a4e0c8419489e113d22b1c0c74199814a27940b1c7c9140102960768a1102c624ec4ba81990f9e0c8419289f113d237bc51d80a5163106660768a110d0e27840cc8d4513d1058e0768a11006e266c01c8bdf02c6282450681c9178222d4100867914021f1450a800313da08944f8881f072207cc7a3865f13f21d142f5845a844b283440c81988403072445a8bc101da28440b18a0d007200dc5ef899b17fa3e0c50087c5142a07cc4f88819031d07ce016805d064a31b45978397166507260768a1102c6283401b803912de07243e78bfd064a0c9c50089f113d2278435b90170cca424a0e4c0ed1422058c5068039006e2f7c50486750d0a1a1c33c89f513c2280439081991b1215142339089002a1f4c4f441999422063e2bd89fc82c700dc01c867f1ea103b63e08a0102c603b450641639026382c4f441238f8a285208ec32513c903b621d80ec812b02545068a0113c214bc38780ed8f7e285204aca010c4219d435f86c113ea31dc4f040718b220d6c400406f84b20944064810b097601aa003c7230f7e203c3e38a7f012a01bc00380710ff203b4273811c81db1c8c3df80ed023b1bc47dd8c57152903b603787bf15ee1c8c40787c714fe025400380710ff216ac31084a301da387c2a7811d175201ac572813f0bbe163c45688811f9a2aa208ec80f0e461efc3e38a7f012a01bc00380710ff20b6c2eb80730a8a453c20b8fbb02de2ee2076c80f0e461efc3e38a7f012a01bc00380710ff22d042e8844d0496166416d8015188e15c2037c80f0e4601bc3b386f101da1fe4273811d1b162d042e58547057d047639187670de2203c07687f909ce1efc03784d90de640dc33981a3055207cc62b9123098214348ea82bf21063a32076c06f0ece1c8c37884d918a21bcc40787c707462d1c1d983b5096e138c3d882d50812102c12d8015194e035c07640958fb2417a003c7bf1596203c39180950ff2047400385cf1682172c650411d8f7e1c8c4078acb012a1fe43e38a7f1c3e153c08e82e5152a2aa485a8e5507aa04fc6a781c900323d5208ecacb15ee19ec21e862110fa24a42bc863f15ca06cc4d385d30baa26cc53340958f7e10f457b86210f8e29fc1d18b47155204741728e1f0a9e048c04a82dd10fa299c4948caa82471efc5a385432239025601687bf07462aa45a3811d1c3e153c39187c714fe0b94266837d15ee19ec21e86210da6274c50891370e8a375443e87bd126e24a445786c90cae196431f8457031e06d407e8e0f11420d92038cb470e461efc2a087c515de01c453386c31eed01be3b3806e80e306cc03887bf168e047470f854f07462aa4172887d1166025454a411d8b9e047204acb470a821efc1d18aa905ca0df43918303016e33b425240938d863e3a037c80f00dd01c640787bf18ca18843118af715fa01be35487231f1e0b12027c04f069a1efc0fb83610f822da435781231c32399440a82011b2a06642388473081e005406b817f0ae203d407885dd06be02dc0378a4b00e20df46bd8fed15160e1c7504071969a15ac08d8a3680df00b405b814f081e1b4c3a287550ea619ac0f1821d0182190459d837d04f201ac2668a4b00de1f844c2897f120e22c42b58b2b0af22afc4fa8ac30b1e20d421c88fb096101be7508ae6809f1abc02786690ee22d8a027cb690d5e0d44037866b03c6013c7f4909b0a62035c2b8816902c602d407a80c1043a) (q (ReplayFast.packedGroup 6 0x47ca3dfc52f11f91d3e7058a8a858f1efc16345c385ca2dcc671433d895a129c11f85c2858f1f3416382791c162a5a163ca971c160b1c54b833d16dd0b1e54b87cd1b2e1f343e18a810f822bc48908b031cce29a43a780e50a9e17ec23b89d715f238ec0658825125611e44b38beb1dd210e42488277058e2af2412c621126e255c4c887611f321ff43ff85e70aca0da469a82c311fa42ca2b3cedd0ace09da064c0c906e92086098829f06ed1f3654b833f159a2dbc3e64809901205ea40ac4e705c120261af88788fdb011402c8900814728ec58c85dd08aa028c3fe47e38a360c6c0b78bf08f9b15e4573474f9fe200323a3c2a918b9125644e8376827b04f400c4491817602f42e143498d861504250413981de04e405a4269869a22a212ac23504fa08da0f0c6c303c1083e2be8abe81cb03947f6874f14b61f0456887cd1376387c56d820f155e036c3e18a7303660b941918490841f1e0c56782c7151107ce3aa825481cb1e0c567874f14b61f04568874715b6083c3e18a730fc612545578a8904d22b5c40980e519821bec1a483e107be3eec00a853d204207ca1a4c495155e1e0c567874715b61f0456887c314e61d3c52d826915ae039466086fb10262a243f189a5041e20243f6881500d6094468d8b3b069200643b58f54902b1d1c56d8495155e083c3a78a5b0f822b443c18acf0f8629cc1348ad71026039466086fb0fc62a2440487ed027a49647a081f5067e0c5a404c27f10ca0f0c09e8f40892b1f8c1be874f14b61f0456887c314e606cc3a38adb0f062b3c40b839f092a2b5c745870f17560c84544906b07aa421434644958fc60e848388783159e205c107874f092a202420488151dfe35e435382d503ea41ac5444815902e1e643eb48098e4a150c40b914f1f76060c1a78418892b41c439283d907ae0fec7dd84948fc71f8c5444495a29e14f42a1849500291f8e3c18acf0fc60394409874f14b61f0456887c314e6083c3a38adb07822abc66086fb10120f841ef8fbb002a14f422781f29013204c6a7837306ea094412b8d030fda07d418f81651f762f3c00a47ed8d4e1d9c3d647e38f8629cc3a38adb0f062b3c3a78a5b0f822b4456b8269155e205c54483c186722fe41ea83c121690aee38782c31ebd083e1b087470f822dd456a8adb0f062b3c3a78a5b15a20aec56b80e522262d444c3820f165e2aba107c7c115a21d1c56d874f14b61e0c56782bb15ae0394889892916f2083c5698c7d1512075419c906a81cb1d3c52d87c115a21a540728abe85771f04568874715b60d543a78a5b13763a2c3a48b3f12aa24a45a8892b16ca261c4ab8b6d183e33646b4922b1c1a134c1cc82bb09f60b8444d88f3048a002425747bd8ea60dda3c1ca890bf6382a3a7c74f1a621e0c55f4789814a2afa3c1c7830af22b3a3a7c783159e3e843a78ad7102a1e0c6568a888e9f1d1c3a747838f7e31ac56b874f8f822b4456d843b15a607dc544473788661cda3a3c7cd1c3d1cde23692528e3b0dbc44681da8a17142c1704719968e3f2a382c241047e12aa376c16f20251b6e8ea8f888db323cc17046c98dfa2aca347c6c90d1e277a364ca650cfa2bd2360c74512d11afe04f80ee8d5f0da475c46ad985e3b7c81380148d4705d429846318c521d3431887fd1326264465889410cae140c48546a18e9a25d44b6895b17421cec3c346818ade11cc8244635989218d2337c32f0af62b1c570465f874e3b2a32dd0611985190606e87dc8c6b3cc457e46138e1a1c2c17045b18b6212aa308cdc11529183e127806a8baf0ebc1b745c3872e0b822dec36905c116be530843b14bd00b601687188b3700b43764599805a25322c4c02d10f50006000802d1e590b26000802d0591131e0168001098d12ae01680010955142e01680010a151596000802d11a5157e016800116851246016800109210d5e000802d06ad07fe01681fe85e7000401682f2814300b40504021805a00040104277800200b413b4555805a00047db454b800200b47474547805a47ea298c001005a2e22297c00120f500be0168001005d14a6000802d0db1149e0168001123d1446000802d0cb513d6016800112a103f6000802d01f909b6016800104d9139e000802d1e4901fe016800100fd12ee000802d1ba512e60008554894b00b4467448d800239ea241c001135d116e016893488af0004748444d8002384a221c02d0b79103e0008e9287ff00b40008dda87df0004418400b8002002a1f2c00110510ebe000882c872f00044124377800200b4591436f800200b442c4369805a000442a4365800200b441a435f800200b4427407d800200b403e435b805a20ca1a6c02d10a101660168058860700b442642ef805a212a170c02d10910a16000802d18cd0a065308a5f0876299213ccc6b01c9092e66387dc844b0004177421187ca330c100c59b18a507ce3d890af05bd07263618496812b062c04a419b8d321a1c57a41998186027c078418f85423942032c065023b15ec5454065823a019440c87c70f922cb4189411d823a019440c8a930f8e2a5c4d685dd0bd62a2409187c91519048e01680010b6a153c387874f0fba25fc5d088b1193e12e2032c343031601945498095812a39aa032c77f031e17741a187c7152e062c042806506fa41dc1ce83af0a7e187c2d584f509ce) (ReplayFast.packedGroup 6 0x14f42a287a90f4a296c00a8abf0dba0f6434e850684eb100c29183fb054a10140728ad905fe29cc13a82dd0a7a15143d487a514b6005410086dd07b2141e56d8075153909d656882b701ca2b6456b82190f9e25d44ad878f0f1a1bec3878c3115b61fe43798275175113a60728ad915ae296c4f5896d17421ffc5098c308807100c152903e8807100c202861c898f188c0728ad9040a1f3c4b7892b098d1346568867915a5131e56880dd18e511465c28c9b062a3b5a206c52703aa371a17fc0e515b215ec2068ace840b081414782ff081b039456c857d02a22afa17fc205051e114455742998c421d842af428f94e6039456c8a89064e296c1928aaf01b23b24102828da07e28ea102c0e515b206e62bd8ace82b30b7420641519eae0192095c51f03d21dcc7e3831e809b0fb41aa80db06fe039456c832502b225e441f83f305ca25bc45a82ff025601346f183f11e8a31ec46289bb06c645640c88151014e0a3446b810510da21bc442835b06be06e4292874b0415056602680e515b20c9482787cf13d62b4c34b878914b501360728ad906aa0fb406d820519c60dfc1928e3f17ae01341f8829307e605542638000809b0dfc17288dd11b622dc46282ff06c6456414c8159014e0494026420586fe0b9419289931322266445b8bdd118a20fc63d82ff0f9e0d8c8ac83f31e8a0fc4102812b051a0544053828e89971a1c56944c781ca3bf224ec62d075d123e3ec80e515b21f3c2be8675157e011c0528ad30cfe19e456b8ad10a8a36242798467091e00544d18a88891f17cc06b81810c2e03bc0a485d888a3039456c83210652296c5638a88888305b439442c784ae0052006c00d058d108621f8439125609dc5f584908783153c4b0439f8b6a26ec2e282ee82a70fc40a983f686c303942be8ad886a316d42e389bb0c250d3e0c58331073a0f5420a881919710cfe23586a9193232d48ea8572826725bc099807f14e50aae03e88a884f33efc5aa41f9894e16cc2c741f78696364a0d2c32d0a8614f46f58b98824f10443d184148207206435b82dd12223e3a074c94f14c10226058823d05d2040a036c13110ee0da2006c7c30019013e1608716803301a43cd40178de640243d8400f8302035407a400d801e005c4098019009e31441b087c10a7601b400680e501d20364044834f1406049c04cc0990029049e0c580d905aa103420c9185028e07e415581a50036027a074c06d001a0394007853b0032013c62883610f8215c42f88c1d188602262da854f0d122a3c5438a8d0c4210f46258f911bf101b6007853b002e204c00c804f18a20d843ec86a7185e3b7c73287d71706302c00a866b0642367426588f90ae2183437d80ef016e12744ff8fec802f013c00783610f820064505808903ee14ec19c8015002e0d3c3ea8cb518161bbc48184f100da049c62d8d8309d1005e007853b01120ce400a81f70032013c62883610fb209e400b80e904760aa4156833f167a03cc5f6849d01ca3fb45f385b506390cfe007853b01120ce400a80e90552013c4c787d9003209e43e0926b2426480406e8126867317c44e240e986c2005c48187d9001e0064027808904f207dc50587c100da03a437d86f301b903a600787d900321f041b0804f141602240fb827900da005c0938fcf01d1049e3ef8985125a1f0400c804f189a049c0fb8dd7141501b6626877301ba45c409383391309005e3ec800f0032013c044827903ee1f045058c5106c222946f28f3321d20f8c1f490b7002e0aac03684e9130a2a1c19cc92d1bad09e6628881703163f94501868101ea357c2f8856d002a1fa413c87db17e219ca13cc81706f611420fbc00f067e2dba044ca0b009e0d843e080190fb2003c00686cb0b5e3e5c0728e650b6a0d1458f8ce5139a0f14775404f801e31ac1a88a0b04f210ec0278b6f151d013e00787c1011203946358a0b04f21c3c7ce8985125a006402781f71bae2a1a13cc00f0f820d445b78a8c83eb10f434a8d1e80331f040fa80191fda0d84065800f0fb202941a88b6f062500660078279003107d613c800e80331f6400780191b2e40b418987d3091d00666cb8361002e03942da84770fb2003c2fd8019068a10844e78aed14ca1a3c2634019801e005c3ec8817073e0c4c19c83d507820c6418b83a1003249647a081f4873f003c40b801708820ce41ea83c106320c5c1cf83a100320dec1548cd088831f64189442198da25fc5d0898712b616bc1618b5919ca2ba465b83cd07961a0c58d887706d21e3438a8eb8844b03f411241c58bbe153c2df87d918da0e444c2897f0236241c5d088b110020a7c098858f0b2223341e2850701f226941b483771a36239c43588e500d602c4090856b020615e421084d105d2110440584b0801f382c00740b1814e0494081404d820a21ac1bb400f8e9e3a1c3e0874f001e365c0268fff0f862a3c54689ad0b7e29ac5298a850cfa131a026c7d90f820c4a007c74f0b2e005c07285df0a9e0d8417887c10b7e02c402689911782232c63687dd0c823d1c2c786fb06fa128c7c381c5001e2a120e2c6c50fb20d141a88047038a3f840fd404d81621d3c2cb801701ca177c1b087c107f243d42ef83f90ffa1d1417886c506a2011c02690788b2f0d843a78fed0b2e26443e685df0f06365c00647cd8f9a003c6d247cd9b2e))) (q (ReplayFast.packedGroup 6 0x2b5c03381b50206296c0728ad903a60b2c569868707060a3a1cfc5450d6a1eaa1c1c1d305962b4c107802b15ae019c0da810314b600bc56d82ff14e60fb40728ad912de25d44b6800312762e841abc6870eb618a43b08ebb1aa2056c2b242cb841e00ac56b8067036a040c52d802f15b6206417f8a7301ca2b6434f8bc30f561eb40c185450a860b6c20a8abf00d61a7403a8b671539074e107802b15ae019c0da810314b6039456c81d30d3a1a1c55f8e9f15a5074e0728ad9005e2b6c107802b15ae206403381b50e62062420b879f0f4a0b5437d86d30206296c10282ff14e61f3c03a8cc312da2a742d58ba10c3617746a88ad306e635ec6ba80151ab219b20dac02f15b62b440da81d3157e0b2c2638ad485970bfc539802f15b6083c56881b5051e25bc0018a9d00ce0b2c04bc3731a9e025c37842cb85fe29cc107802b15ae06d40e98abf051e25bc033892b10321bec5bd8189082e0b7452d81b31cbd074e0da806700562b5c0178adb040a083c17f8a731a82296c0d981d312de24ac5e088b50006444c54e8ad505961bec31e8e3d0fba1ee476342cb9a9e0dcc54490b5053f01bc37841d385fe29cc07281d315b106d60158ad701ca2b643488693157e350452d4067805e2b6c0158ad705fe29cc033854320e22a74001896f036a0a3e10280e50f9e2b620dac02b15ae019c2a28abf041e039456c869d051d019e1be802b15ae206403386fb0aae06d456885250e6106d60158ad7041e06d4147d03b14b506d60178adb040a039456c82ff14e61a4c6aa406786fa00ac56b802f15b6081440c80e515b21eac3d8867508162f142d5861e805f083c0158ad7005e20640da828f00ce18343d28416851f06d40158ad71032361c2cb87f8836b00ac56b8819168e174c2a187350f62102c30f402f903200bc5a385d30a861cd430d840b0f6100be40c802f00ce2d243d28d6480cf150c40c86dd0e321ea435c402f9032361c3fc82cb169100ae0728ad905fe29cc3bf828f00562b6c0338ad5005e0d541d187c515a2086431186fd18620a7c64e8c81162633fc0d681b512de25b44a084e91efa2db414b8356805f00bc14fc02b15b6204414782ff14e6039456c832714b609d4486402f953a1dfc17f8a7301960d2c017420b8f8a0862017c2ff14e62a74172806715aa00ac56d88110efe083c0728ad9137600142668c31053e2b4410c802f041633fc1be8383070a13fc1ff83fc853f00ac713402f95aa1dfc0728ad915a2086431186fd190212040178c9c80cf00ac56d877f041e0bfc14f8d570696001403380691ede3a3462c8a88853f00ac56d828f041e0e8c7e7872b175240fc201402b85fe29cc1fd896f17820174727839f051e083c17f89bb07f625bc4ba896d02662f044ad8ba1153a34bc01586fb0de21bcc12b8405053e1f841be809786ea01be12b825100de005425b8f15012d0a7e4dd871505c2217c17785fb0b5612bc03d85e9053d12be1bb84f91a860052202c25704a2053c00a8a89096e3c5404b8fa480572f041f685fb0fbe1f741d9874d15a60df43bf8a8900560dcc0c78f588767039456c820513761ff43ff85c505de0ecc47f807b0e763d4a1cfc0e515b208143bf82ff14e60fb44dd8ad50dfe0fec618896f12ea25b45e0894112b62e847278d6919b2318c64f8399073e0a5c2e283b382b60b841778369114e120c7fd8e8100ed0e7e37186e50c5e134c28286d9095d0a3e3bf80e515b20bfc53983ed0a460a3c56d820507f625bc4ba896d1782256c5d08e4f07662b5461886ff1ad233643c58e81073201dc1cf88a687670bfc1478adb01ca2b644dd83fb02662a74283896f17821dfc10783b30fbe0df434084050b5d1a065c084ef1e3516be29182ff051e2b6c1fd897512b6083c4dd8133153a141c1d9878f056e25bc5e087df06fa34bc3bf80670b5e023c286850f13e63d6486945af96ae358c00a450781ca2b64102852315a61d3433f8d130df61bfc56a86f10de614342718251207241c40358015021642d454443fb81ca2b64102877f162e141a1d9c6fb1eea1bc4379850d09c6094400a907116ae01aa1d8cad303ce296a147c28f151100164088b471d6a104c0c48004851f20443bf820f05fe29cc19b818b0d1a105475a83a30a6a2a7406582d11769083e17f828f041d09d640885d51752174c1d989b2841f09d41078ad70a7a0ec2107c0e515b2083c56d83c505fe26ec3bf83fa84eb1a0410783c501ca2b6413a8ad717d216bc283c50715a51a060728ad9041e2b6c1e282ff1376206456b83fb97d22b4c1fd850795ae03942838ad88b5f2b6c17f89bb07f704cc1fd8a9c84eb039456c820f15b609d417f914f0f661bec33a87cf12de2f0466b83fb87aa2a22107c2751022083c1fd8ad7229e361c2cbcb490a4b062430f43fb841e0f141fd80e515b21dfc5f48ad309d225b4283c7cf080b1a5c202821889d3039456c82ff17d22b4c40883fd0efe2e84631880115aa17742018ba90e56267c6ab90370ce607a4544440390221fe430d818916690ff60728ad900ce174c3fc8b350e722b545688c6317462c4a1fdc811168e0ff42e9861e841f083c1d8cdeb15110a961eb83b0841f039456c8539041d09d60728ad908060fec56b8275054a0f145f48ad309d225a454444059e0a2afa1fdc2a505fe29cc0728ad905ba) (q (ReplayFast.packedGroup 6 0x3458341c59d920f6c6e2414b801a2b9458285bf02962aa473a9002829700345728b050b7e0fb40a5802b0a9e177c11481c513222f0446587e10b220df407c83751af63b2c2fc83e90a362c620e2c00d15ca00ac2ef835507da200454a83c51c46071453f4229801a39a20a5c00d15ca2c142df814b04be1f844bf8ba11cd2177489e8f3521ea200412b910b099d052e7df814b1e6a442c0618d7282973efc0a582791f763584114428f81be30a20a5c2b5051e2d54148814b19890a3e6738d7904b2113c08983790aae3bea0a5cb55052235840a5828e856b09e47df8d61052216a425e9119074e0a3a148c1130522442a147cbc91d962eb4147801484530ad408c8229051d0c16656909285ff41848be42cb801a03143e542ab8f9e000c4b742a9801a32c45ee87cf0a650a7e14f86f2854f030405a429b86ca254a148c9770d8d0a3e0b7816b0b52180c05a4225815212b4253822480f301e4082428782ee1a8a13ac6e30e0a1b82113c003132104b646e8993025a0fd45eb8131101106860d08bae8433089c6004213892a0912107cdbb17bd082e52b8b27156d081628f85130c2d052e0a583c283a721dc41041c982ea0f341f941bb804a009c18241b99fda2aa20dacfe10dee1bcc0b3851901d505162338014827b0ba41d7412b83d22e146f58d36822f196432e862b08b9039614d856481b711cc08b402b81ca2b640dc802b14762a22069cd3d11c60dbc17683ae812f1cac5d4404d81be15da01ccf4d0e3900ae0dd80390bba00ac557903f009a2b5c04b896d174238fc64f8a9d1f9e2b5204bcad7040a039456c87cf13d62c5c1d88144809b013454440778f5a182c3d7404d80562abc0dd8077153a01347118a7280ef01dc81f81bb012e039456c90c5063e296c0f884ca812f01dc33a85f1207e06ec01c80e515b215b409e81b5206a094c5688ad323aa1a143438abf14b6151422281c880ef01dc56d820501ca2b640158aaf0be240fc0dd85dd0f9e33fc04b896f15120f3406d8bc101a629cc6368b2f025604f412b8ad509ce0d4209ec0eb027a0dea095c07701ca2b6456d820500562abc3e7896f178229cc59786fb037640fc2ee80971512036c2f88039063e07540f882a915a603ac2b98839134a37fc56a40d3837640fc01582050bba025c54480db0be2034c18f831905520c1c07540d3837640fc01580e515b208142ee8cff012e2a2406d80390ada38e456a87571e122b4a03bc077151200ac55780e515b240fc0dd80390bba0c940268a9d0f8a3f3c5688ad502561f3c67f896d0eae2e8456991c103e2034a095c1d303ca04aa0e9c0e515b21a4c33c869114b62b4c8468abe837740fc544802b155e0abc1ef8a9d009a3ec453941b581ca2b64349867914b640f4569409781ca33f456c40398a3e074c04b803914b504ae52d80e515b21a4c715403980562abc0728ad906521d142ee8cff0d321a1c56b803915a5025e54480e515b2147c3a285dd040a1ff467f89930cea2f740958097036a2b4c3be86790d0a2b4455f90c51b1a15142b691d5088a125a0dac1e91f723b7a095c1b502562b4a0dac20501ca2b6458b8ad70ed640fa04bc0e515b21dd469f821880ef1f1c539402b81ca2b640158745012e2b5c03b85dd036a06ec4088adb040a1ff467f89930d322f742478a5a83a70acc7d141bb8316025c0728ad900ee17740158745207e0ac41539211028b2b5c0728ad90d321a5c33f8a5b157e2e1c5694103962e25bc4958beb12ea24ec4ad89410cfe2cfc37e8c810dc21e1c27e805b0376372203bc2ff012e01dc56d81031ece2a22099c3371381040e1028ad701ca2b644dd8a9d1aae04cc3e78b170cea2b4c7fc8a8880ef062c4088077012e2b5c0728ad900560bfc5398103028a296c6ab89eb074625bc3e287f912562b445d48b3f15aa3a5c8d885190549051613a88110c31040e4088077012e00ac17f8a7301ca2b641938a8914b63c9c13a87190c3614d400a8deb0ef607a47de407781ca2b6417f8a730df6040c56d881100ee074c1938a5b031609d430c40778df6040c56d809715ae039456c802b0e8a0bfc53983ed12de25d44b681451256256c5d08189166a1ce456a8ad104322cfc64f8c630eee1e1c3fb815b05220aac03b41d38df6040c56d809701ca2b643e78219019a1ce20a2c6fb02062b6c408809715ae039456c802b0e8a25d44b6895b1742051430d852304161e120a2c811012e2b5c2ea8ba9166a0a1c6478ad48207025c56b80e515b200ac3a282ff14e60fb42fd81030d2e19fc55f8b2d15a5040e10280e515b2330c3e7896f12ea25b45e0895b1742393c3ef83990765025e0158819012e1e4c0e98adb028a16ac30a85dd0056025c0e98adb028a16ac10288190e8a039456c8213020633fa0e9c7930f2a206439a8b49168e17540c484170c3606d6159816f0a3e00520a2c2050056025c3c987950df620640728ad91986040c30f8d070c3a155c7584103812e00ac0728ad90312060c3988edf09a1025e40c8361157e38a40728ad906c22afc6138a5b012e1a1c56986751ee1025e0728ad905fe29cc1b08abf184e296c193802b0e8a499482b4067908e1c62017c2dd028900ae17f8a7301ca2b64107802b15ae00bc56d8067036a040c52d81d315aa1c841658ad30d0e0a3c4b78003012e2a720e9c20f0056) (ReplayFast.packedGroup 6 0x250c22b83c5059a10541e5837706de227447684c9048a06540048bdf18fa19ec22e44c986ee23943118b6118fe00242128ba517be19f438e42cd88060d4422b880f0f8e0e8c07d8f3906ea17442e7896b00d60b3416d824d206247f42fa912f0521115e24a85df1bed0e1651d80d92382075a1adc63300b21c12121c4151812123c3ff8bd7033a1d143af817505c21ca46ee419d9466139c3ff410582320dd207dc80f18e101e651d81d70ede409a02cc4950af235741b0400b8c66100c38285190e121c1c3118495091e1bec3a780790bba177c2f185e10f8e30240ce869501f622dc121845706ee090443f86230aa61544005805906b623ec4378c7f020a1ce44a3400b8aa2154c31183851d820d8c0d688c90016251447d8c7e88af22dc22182ef0c723b040d68456848722dc311875f10fe394c2a985b081f73024201848f118e250c07d83630dae0e1440a40fb98120d54201848f0482090c1bb82ef070a134c07c80fb0b4a16a401685cf083a271426446958f220ff20cecc09092a17842f185dd0806188c1a8800d033a203c34a89931d760ff43bc835c8daf0dac37380f9094616a234ac4030c4600340ce8351116e32c443f8e530aa616c41458f99092e0b7481886751a022ffa2d8c48f06ee00b417781ad1d81067620a8ce307920dfc4c9899110fe394c462855306c60904121802c80f3100c31985190e0a1d3c0ce80790e95113684e90990d5607a41f380df0fb6073485b91d483af17bc262801480f30ff436b80790e8a1c2438386230df61e4422685b10f12075c24b81b3139624a47088e9f06c116c63118b7c889b2dfc319848f0f12075c24b81b31d3e3b041b0852505c21a54226863f12520cdc06c8c2310b501e636b83fd0e121c1c311848f0f2216c43c985530aa21dec40281ad1326264445b88c512823b041b5805906b623ec437807918fd1e4e311901e8b63188c24a848f0b611b5e1fe86d70f230f2420a878b878a37c236bc2430dae0ff438487070c461dea3c4c415137a1dd23c1ce790eb518e605e8907116e15ac31c8ec08ef7123c80f8805089a264c17088b71d8206cc3bace85092d075e4078e7c833b0ff431985190806188c3a7800d06a21f1c6048775033a21cc80f893b078a1de424b867d14560754864419d87da123c3848707033a115c22688bf05c2075c24b8779100a264c45b832b1c99075e0d98ec111722d442ac8edc833b188c12181ad033a125c33e81d71806217449e419d84861de440289930e6a06723bcc3c520951dd624a835d0ed732b43adc57906c116c62a785ad10fe407c48a83cf07a216c42c7474f85ca1d2e3e38c088e7322bc1b547378cf628ac39ac1d50c1505d60bb81750b791ca66048507096e3db424b40fd919603f4256858e81fb232c471856105d603f2364cab90d922ada38bc77914ca1a74564470588060fec37e8306862b0c542bb46ff88061bfc1fd46f7a076167a377c54f1cfe3d1a372cb0b07f91b761a5841b028e03c236cc1ef145d136e3c384db0f19036e35581e901b51b468168014855f3ec41578e228cef18ac2ecc5af084335146e14053830e172c30b402980521082028c05300a1169e2388736853f339c14f45838b061762015c5a7005516962d2802a8bef47b401545f5a21600aa088c111005512fe25f802a8ba31744015410d821a00aa089c1130055046608c802a8b9f173c01545ef8bee00aa2f6c5ef005517ae2f6802a8b9b17ac01545cb8b9a00aa2e4c5cb005513b62e4802a8987130c01544c58bea00aa25ac4b5005512f6262802a85ef12f4015401d803a11c46bb415789da055a0ffc67705ed014602881fe80830d1c0204555805215520d5c74903551b3640c8790806f1aa401b438d864a0e320fcc54f03f1124601284908d970cc46d741e186620782332c6c30cc91b1e4088d24819f1ac4067454b8052152a2a3c0270a8d1b168b683828d730f6c6d141339bd604ca2cdc0270b35191e19686468d4f03b450f44e589ca38d2351c6bd202919c61a08d46867f1b0c4d14271867e19c2037c25900dd064e13881928d232b0424a468fa2d20d42344d16b08051a065888c08890b10bc24240918122125a222c44513b918be023800f0c5d19b676f8f6c8c5f07a4023862e84ab011c35882548c5718ac1928ab10cda15fc55645a18b4200aa2d1c5a3005519b66e18cad0b5d18be3588bbf04aa33d4699462b8b5e370c327904a8b5316a4015461187c20c62171d063005509560f48c0d04aa0b8c69c460d95020e0c1928abc8c17036419d831a8c07036486245f98f5e1eac16a83b2854f027c15345d5862e0cb419a835c801b003476a45af801a46f22cfc00d0c2108260068208805b00340164597801a3c4a29ac00d0f2d14ce0068e94851300341444525801a2e5a28dc00d22211466006859e8a27003476c425f801a097a283c00d13f513a6006916e89a700348bd4401801a1002268c00d24b5133e0069198899b00348a844cb801a3ed2263c00d1f5112de0068f0c8077003401d44af801a207224bc00d14cd12560068ae4891f00344e94415801a2aea202c00d1045100e0068afc86a700341a943fd801a2a521fdc00d16010fa6006881a8767003440f43b1801a1f2a1c1c00d16090d860068aca86a3003457b4307801a2bba15ac00d0da10a4600686cc84f3))))) (q (q (q (ReplayFast.packedGroup 6 0x125c34f87c9181212dc13e80690df6002c1fe81690116068404681a702c20e0c01081f10392072c07581e90b41072e34f8383082a072c03b41f181e214640b2869f0df6002c1fe826702d2022c0d08161070610540e58c9283d33f7c0dc416d82ca1bec00583fd04ce03c428c869f02d2022c0d08161070610540b681cb8e8a0234319905b01d607a20b4cedf1eda409c00a853d1f921eba0b2c0f10a320ff41ad80f10a321bec1c182670f92097c604869f0ca20ff420a81652052324c39481ef090a05a43d781b9056e0f2400188db07e1059607885190f9230240b0838307fa099c20a874503e2199c0e581b907c20dd40b2831e83e303c413387450a321a7c3e48c0907060ff420a8c9902d207a60dc81cb80063ff20b4c08b07fa0f840b4416181e2146434f802104ce0ff400586fb02c21f2432883bd134a072c04583e103d207c464c816883e312143338441063d07a634f8f6d1926219424287ae83971a7c76f8c93204e3104415416181e214641fe828302c23b7c0b6cf6d20521f240e5416187fa099c07885190506022c0d087c9011a0ef41e185131fb103c600583fd01e2153c0afc5cd147503c601086fb001620343fc83fd0ca6099c07883ab05060edc13f81b90f8a302418385970286125c26586ab067608c20a1ca43082903c637d80210016203413387f903f2100c1fe837d0fb2057c2a2854306c201ac83783b90286051c0dc8c0905ca03c40b08497096e05b20b0c33b1a721f6c7b640f198120b942a287d902c203c418d833b064230241b0849702db276482f40f1862203c20b0c31f03d23144077415f8df60084005880d07fa057c3d887b51dbe198c704861b02de3ee20afc6fb0016099c40680210ff207e41fe81f105a600540af816f02da31e20afc61b02be058463c41f18df6002c133880d00420ff465d82df0f3242bc0f88615217e3c220fcc08f0a7a1db43d887ab04fe1aac16f402180160ff40b1802081fb153c1e488051322232c0fc80fc8043002c11486050c0e17742d58267082a100c24786fb0b9a40fc2f9854f04922ea413082cf0f621d1476f83510c520f6c3e283070e0e0082124c6fb215e099c1fe84030a320e0c1ad8351001a354429a899101a20ab486c4021804206e41e480fd20390636657852e8043100c384870704ce10541fe848f0a260eac3e38d1b06e6302407c824d04920ba41738561002a24540c68165120e22dc20e831909220c842c9802087b721fc48a85910b1e03e436a901f078a0f2468d81b8872f11c421a435b8d3e1ab21a6cc8b1bd50bf627685cb00d5099e133822885f320643fc8ba90c1218146c382db0a3e37ac20b426780160ff417c83db04cd0be681f800a84cf0b54133402f903200ba17ad03f0c290b6608c85ed0b4904160828014859b062c2e6861884bb17342b842458a8a337a121d0770a8640420e4c4331c3506a62ee85a482eb1c1437f905c80b312542bc8bb706c1002e00581a900b205d20d4c6ff20bd05a60c68b5d08e205940b4857682eb002c18386fb0352090c0ba87c507060ecc37f86b703920b4c3d682b30c060ff20e4c495001a0c1c3e28383048a1adc2df83b320620b6412e81c906fa288c131c3c520960ff2122c0ed07f907260e48c6f144507267ee841482eb002c18387c502ea06a40e4824307fa0f5419a83191fa632a406f91d503ae2d7400a84bf022611b42d08fd70869090e0dc800b060e05d40e4840306a218a400684950f8a0e0c2df87c91812133c7838387130e154c2a8811b144625142f185e1079e0d9401688fb12f90726201845706a106a620181750016125424b81c9060e1f2482f905b04be1c3438585bf0fc212dc17e8985047a06a4729849083930724109c1370371072600583070f920d720cec297042505d60058307092a15e41b08bb702ea00343e4905f0b7e097c08d81959d9e0ff20bac00b026e06e4172905a826f3d9c1fe41078946168203cc7bb0bbe3e043fe400b8c661464382800b037201e440783a307fa007e19b83d506e641ac32684131ab2007a03cc1950016100c31987050a321c243838623092a123c20a824506b60b9c17483fd020e264c4c889991962250441f813705f20bec17a80bd092207241f883f3069a0b842a584e711463dfc13186750dce12b4254842500f205d41a88f4b17bd04de20a8495091e15e41b08059195a0d4413b8496820f0bc420a848f1d761ffc5198bd71002067416683510ebe05d42ef82e110d6110c12180bd071e041c09b88da86b718cc3a58518859b1ffc3af8a3317ae0dda122c40307fa1d2c20a83cd07960f143dd8495091e0b9c174857901b2412c6f7831f092e0c840ea81b3059a1d742f087fd1326264448388b7128209142e080bd0aaa15aa166c1b306d200b4421843900461e0c68b8350848b0d3417088a3072e09142548b60832b100c311835b06a200340ca83c507fa03648258e231bde0c7c24b8c090642075433e81b31e9228aa0cac00b03720ff47b383fd032a15442a984030c46002c1ad8351001a115c384848f1d76264c4c88cb112820b3424b867d180628ac5ff83af113e23dc67c8b610a0631fa166c35b001a0d44656873706c106561ad83510c66146400584030e0a1c2431186fb10fe264c75d8495080606e41a8800d171617842f185dd0c4618cc471893710fe) (q (ReplayFast.packedGroup 6 0xeac1288119002a17d41b982b323b506863a686fb1076342a0c3c33d030e1f1c2668d4507f9061e16981870672087a0c3cb35030e1cbc5d4833903421f9430f410f8772043c7ba828c87730f7c289877108e61142087cb351672353c1ba83730216043c3758257002a11bc33484c71a720ad2007c5c9001e0f0c2f685eb0e56081400a83ad02263b2a19ecf1d0f8a0ee44e88289078a15f4561833d150e25d46a280d91c46225c52c8dc3063e29c416181b31c810fbe3b88c3a87871dcc3b883c307b717b400a43b98f8a0ee219ec33d0f9d0f1e3f6878c801f17241e1872b001d0f0e3b987710783005408c85a48773314c1e0896d17420ee21e0c57d0fd60ef652c8d45150d0ee677887ee876f02841dac0450a621e3a1d7c7c70009081659a820487531734007c5c9001e0bdc25e906f00d600640898de687430fcc3e38916873b053c09885cd0b920c9c2d2817d05ee044c00a8b35165201aa14dc29b0ec90b4e1698688867725041e0890b062f128c19342d38f8a0b4c14483170676105400581b90a4a0c1c1e48feb1a3d0cee19d82890f9e15f4556833d86520c945438a590d4e29c219dc96d174225bc4958fd118c6209c8d7431793a20fea169c7c505a618d41fd8403001610541aa82890a4a0c1c2cb8d1f125224ac5b28957183e1c0c251831718120c9c2a78d1f1256255c4948b6517422e44173819c864f1734007431785a6100c1fd83070c6a002c14485251a3e24a45b28b6d04762e8464783a885a745ac3e282d28623011467442d385121f1c4e887490afa19dc67f8ecf150d067664f8c630e921fdc0ad819c859f2a1c5498827152106a64b68ba112de2314551921d22b238fc07c81a8827b0b9c09e40ff81fe0f1a148caa10e6619e452a80a515450a0e1418ab0850b0bdc0fc802a84ab0cec12a419d833a2db2141c3c9153d09fe1e48aa684fb38fc72d42758dca2c3420a426187de223a126c5df19fd0926369800b091e1b8419e86e2846f153c369800b091e21cc43f901f128a24541e886e304ea16dc14240fd8792201407e8991047e25045ad423582c6144c61d4231901a08c45a3818b046a1fe430f87a50a7a24e41fe423583161b1c19b83fc8463062c2e98846845f13b417e907705b61c9c039841a84571e7c3ce8412844b16d470a40c9873a03220e5c4bd0de1051e36186a300d606140a3417f82fe072a111c6bd0d46011c0c584f302ea01aa082c54f19f503c602380f0819303247ba8771054a0412110c4b91df20eba10fcf750025078e244866b03c640fc65a895c843b01ec2f440c99eea339c37884c3097a0bdc152801520e2032210dc7550f79038e3b880e2840b081437842198de2113c102c2f700d5004e81f801283f304647dd829e83e3033c049417582ea051a0f4c63b0c86189c137854682db0b745a4880f02d9079e2bc849483cb36746ca41278e6206141d08126828f011c49381cb01ee005460a81471ab5072e06b8926834f011c35e84a0834313bc2a4417d898616820bac0470d7a14e46c28dbd1ad505b61da81f682d7044c2d24169898617ac2d041658c2e152428682050de9058617b85a0800b0014543857d07f903c67f1892681c7130c3784005800a006a067c0ab0d860b7415880af0eda033a00dca8b0af60ff2002c1610a72038c00d859f008e16bc622818b0642001405280d7151e005416880f0800b167c02385af188a058429c832101c6006c29f800502ca035c00a416583ce077c1898169013d0586071801b0b3e011c2d78c4503160c840b0816505a2079c0ef8419151e027c40890c702d3118c2224165a07e011c0c580f719aa05240528ca703f505860b080a5151d0586023818b01ee03c416b8161218e1af4279849f046a128403581bf085e03020b0c8111752187a078c23708321af440890c680370c842cf80470b5e062c07b8c4502d6029454780f102ca127c24c801b0d7a17c481f90c717e20b4440890e302c105962cf85af064214fc29c801505a22fc40b0c237045e1af43a090c71022086200dc04719aa127c24c81490d7a006c2a640f18b3e011c19085af031631140b580a5151e118c233856d013e00545f882d1218208dc0df848b218e204430e40e38b3e16bc37b90571b661bb405540d1822600aa048c6830cfe125a034c2f1064e0242010c38315f22c0c3068bda8017002c0ba400f8b921682005c0690df6002c1fe8267001e1f1420183830e1a28ec3e2838306a21054201848f0bba40fc2e6800d1aa2264c4c88cb11782232c1e0854f0b6a40bc29a85610b1e0f7c11280d1032e0a8415691350cea01da00cc5f50b49003e010800b0a32003c2f8853d101a1852007c5190f8e01a437d800b04ce146440680210ff2038c3be800f0a8a1ec43d5827f0d860b7a007c06907fa002c28c80e30efa005437d8021101a1fe413385250032003c07885431a5a1eac1f0822b043e0c5a078c27f00d6182c0be814704360874731400f8df6002c13380690a32008440687f90a4a00641fe80e3002a40c430582210446003a071c06907fa002c28c86fb004220343fc8267011a149400c81e50c150066406830706a2105424b8291003241bc1dc81b911d23022046c80d0a8a42bc07187b105620232071c80d0a8a42bc151808d8a8a203418f831701c6187a034c26701e214640b2816d038e) (ReplayFast.packedGroup 6 0x25b45d0896f125624bc7a78bd302620da447e836f111a25d449d895b1f262a3c3108bfb0a9e015c10a88e2801f0024087826b0f9e25b45d0800f00b61d1463a83ee80b711ac7848260801f2a340878009055a1f1c235804304d61f3c4b68ba104fa3d3c5e9813106d223f41bb886b06aa25d44ad896f1196241449584770bf6016c3a287fd14d626b4007405b8ce61d1c3798f6f0df21bec09084a301ce0ed42a7843f0b661652021cab900862a4c192832900b629f2021caed1572043c135804304fe028a135c675200209e2051caa70bf61f3c4b68979174220fc71f85dd165a2bd405181550741028e31087cf12da2e843ff876312de00042a78dd5199d010e004810f04fa028c3e7804312da17945d08c0f08462a4a051c279055a0822021c0a3001209f42a78aed021e11dc3e78cff12de25d44b685dd0bce24ac49d8ba10ffe0f2c3e3836f14fa22344768b2d15ea18845ff8a2b11c611ec655804281472bb44e78009021e1d1413587cf152625bc4ba896d1256225c5d0839d01462bd46a28a650a2e0cc453e829b8366159a13ec3a90e5e0eaa051c10f00121d141358aed0da6194c3e380a3053629f453281b3053909ae33a8bf304f1061e1fa826b07e5015e1b480a100ae061a10ac04300aa0c42101c5dd02f906be26d83c681430ddc1b482ef014210fc68540b18eaa1d4c10d836910d6061c21f85b31e1e02c42b541ad891e24ac45a84791c0e103c610802c801f24ac45a838d120a1a2c329800f0a9e2f4c1bb836506de23bc22f81ad0f72103c7258e0701760bbc31b85b30ad506b62a789051256238c09e8439085a18fc2c28f7a82070bdc27b4043832e076a004c10f0012010c20a840307f618d418385970372040c60483c9035e170c18b4103821e0024021841503720f242cb83070c6a0fec201800b08ee17ec178809d0206125c13c83fd213a028c1f3864882070f2467181af013a264c4c88995125a25044ad8c85055218f2051c46b04f9010e081804315da46bc5508a770cee032c5f480a515d1010e10184770bf6010c4da8e57156e2ae4364867714de2a643118c9d1a261f3c67f8c81035a13fc4b684d708721efc022404380860b0405182151549028e02182c108ee17ec37e82d313262f748be80a501450b4e37e8f4f18c619dc1e6830085831d14225874908d6489413ec52d04c340fc5964043954e010c10ac67720cd040e0818ab31cb22a84671899317ba080c3e78a8d06521a9c52f41038206080e13c80a50411040e23b85fb0206395c55b8ab90d922a6410a8993132226544968bdd1282256c64282d31626307c5b687850f0e13ec120823f008a080c455410388ee17ec0818261154a456c179896d174209f42138ec284c30bc43a486fd04c2264c4c88995125a2f744a0895b190a0b4c3f58c1f05532db43c2870309f6064444442618e9208562ce8c63078a388a081caa70086338c4c98a9317ba1fac02dc6a714c9010e225805b13262f743f587cf0086299202dc44b154e109c13e4043864218bc5494009821e11dc2fd87c70086346413c844b00b6002c3648ccb0cee1f3c4ba893b020600245758af312f6115458c8a9080131f3c4b7892b125e25b45d089751276256c37e8cff0ffe0bec7a78ae9079a07f432c87610a4e0dbc38e854f12c2002409e4103801609e43e7896d174225d449d896f089634645768af5058227bc3ff87b71f5e07f43b083cd0e39016e08787c7008609e468c835508ee082c10a8103060e302402d83210a0e3f4c146405b88060d4424781fd067a264c4c88995125a0aa419d87b700b618ec17481db0872098219ec403032a327a081c20b03fa112c13c8d1902062adc5758af314f619dc8278c9d173e25bc4ba81ad1256256c49d805b0c7625ec27e843908ba076c44888ee8207112c13c8d1902062acc5748a770cee413c6898cff17d225bc4ba86a1090625044ad893b113a1b8c3818cf90cb1040e22580a3156a19dc5378103162e153c0d040a3889617ec19e899317ba1f3c34780a300090cf622587ff24e23d3c1e685dd060228ec00243019a2632045f7843f0d5d08561aa820b08960fec5768af50cee2e7c39a8a9280870d5423b85fb08d60ab4104820b00161b24665917d1b8625bc4ba896d125622d44ad889717420b0417d8aeb14c61c4c38882c303661d4410a81d5008619cc3a28ce90a46126421b863f1f2a189c312849085f71d2437e870118c63d3c88783cd0f1a2fbc35742c1916a24ac1048afb15da2994384862303661edc703863f0a9602f42aa420b8412146c0d5c20b082a100c18381ab092d082e8be8dc312de25d44b6892b116a256c5d0820b156e2bac53d8a63161e0e3475f81b31dd210e43dc862709220c02105c94112561d246c0878704160b0488787b703390ab62358b2d1e6e1ac42f9903f196a15cc296922323aa0ab4799837a85e713443378a9085a7188c59b41a192de25d44b6892b128211e44ad8ba10eee06720c3c8fd076d043e3e2833d07f610541698307030e0ff41e481b9021e0d443a680a2830f0cf4183852505120fec1b08415091e0b4c0c383510e9a1f1c60482f30b9217342d280f91c5e06e40d083aa85e718843a6854f0ffe264c4ca8999125a241c658887f12b620fc5bb8b5f05d20bec0d982f30ad50eae2e48327075217342d2817d097a))) (q (ReplayFast.packedGroup 6 0x2841fe40fd811a0fec004874d06a202c624a878307f9028604680090f061252046c7c500123444004808d0f8e18ac2bd82790f9e25bc495892f12da2e844ba893b15c62b7c7168add14ea3d3c3db8621173e2fa43b087fd17d60f3429380a1016202f413b40e78e5608142e883ad0226169476581d6811b15ec3e2800901ce25b45d0808d1e061ff2073cadd1562424c3f58a5d04aa2a2a046c74500122b8c56e8ab1011a424c3458e9b17ee075452e832905861fac4ba8897041a06cc8af408d80122a2a007c7c5001e100c04683510c52002431a800b07f6125420a848f060e09e4030863101ce264c4c88995132e24b4658894112b6347c642863d197a21145ad890b21aa1e1c381819108f60a1c4758883113a23941778443036e33e46e480bd071e214a073c009001e105404683fb0806125431a830700c20d84005827907fa338c3e38cad035502363e2800f07f6100c00484950c6a0c1c03083611cf20ff2007c7c5001e00240468d1104f21f3c194857b01cb2a2c1828a5c811b00246888009001e43bc2bd844b12da2e8467189751276256c4b78941125609e45708add1f1647fc3818a470339003e3e2800f0012344487790930af60a0c5708add014a43b2007c7c500121f1c007857b1f15003e1aa820b014a424a004c009001e045420a808d0f8a1f1c1838c0901ce0d4407e81b902be153c5e580e481fb0024148808c81cf1f1c60487c5082a1d9c087872903720f2417280e6811b045420a800f02520d44006815f011a06e476780fc811b0454094800d06a2002c00780090fb2417c04683611d7a306a094c1150806003c3ec81a90a9e08d40dc87c71d0a302424b812920bd03f62a784030c520f24005848f01fa407c40285b705d60bb44c88941049104a63118142822b1f143e3800f0afa0aa4156811515662ad454c8a6f0cee188433c82e51a8a295c0d9815f0a9e3a0c6594115801e15f415487c50f8e04546a282fe822b002400781290afa0aa4156815f0f8e1c8c369880d0efe25bc4b6897917ba22d44628ba1107e04c41498faf10ee0ddc44e811500620f2414e41158bf629b45388459079210842a28745022a04b2156c00902520a46391829117521fd40dac25103690a463918e55101a0a42154c00902521f143e3800f101a043c77082c50d5200c45388ac3155a22ec52c429d85ca0dfc2158c7a852748745518a7909ea1ffc1498a4e85231fe4837854305e909fe0c682e084d722d42ad88e282531f14094421586522752094c215035204a400780090f8e09ac13ed061169609c619f828c84d7153c68c826b04fa25bc1388a7b1baa2a9213ec6770f9d09c64ba893b1d7a2e92135ca790d1e2a8c4fb87ce842b04a40078009042a02345a54215801e00243e38421025215f410a808d8fa620342a2902d002a0f7c135861f011a2d243f98d4a84d72ea43fa8920842b257c80641a982be003a094c00f00121f1c09483c502c630ea094c0d50252258c4b640d58642370c5df80d50cd9039e18387c718121c8c20a880d0ece043c37981b9047619141bf83630cea1aa435588c70a4a101c24b400f87fa1f1454280090352085400787c70e4620340738be71a3a09ac54689a1151d09ae00288d912da26ac3e7857d04d609c452782b712ca215c56240e78f8e0014391880d1caa40fc5468a8f0cf21f3c07383c51d2e2ea489287ee81cf1c8c406896d12f22e8441f87ff0e8a113c5d480e684e30a4454d400f80121f1c3e281a9042a2a1468c8005151a26b45488a8f14d6153c3ab867919fe003c3e785e50bce15a475f896f06d21c243838277017a0b82135ce7114ed085640685c90b9a0c9c892809b014506a600482710fdd04a63e786750d6630bc1008ef70025043e3b38723101a3dd42278ba90ff241bc2a18eff0d56005a073c7f906fa41bc1f88543022900263e2800880af011c35f4043a0960f7c146400f8f9e33fc4b7897512da17942f3896112762e841738c7d1f5e1c72004c00f0012010c3a58029896e0392004c00f060e0fec20a810f0012010c02d83510e9a188401481b919c6264c4c88cb112f62fec22a81d50146153c6ea8fb1181100a6183805b06a218841fd848f04d611dc2fd835504fa153c3e38c09005221fc67d887d12b2264c2f285e7125222cc7a78e4b00ad00a6310874d0bf60b9c0728825005206cc41b40e59a8a125a058c13110ee3d3c38e404387fa003e00780430f8e1082021c3af001f010c087800904d61f3c4ba896d12762e840078ab30162016c55a8e5d12f62fec22a80e5153248dc2ee80d90ae903963e7896d17420d5413e8bd30ffe1ff40ad80e48163003c54240a38b9a15ba02dc05b01ce1dcc81f400f801e043c0048043014609ac3e7896d174225d449d80b119c61ff42ee80e71a02126a073c05b02522f8a058c26b0f9e25b45d08f4f17ba17ec3a2874d00b64874058812d0586351453040b18b9206a43e38ea4814709ac3e7896d17422f9c6d285dd17d22cb4547400f801209f4087826b0f9e25b45d089751276010c36984770bf62f4c0988f4f06de23b400780a301622ba465b8be9022e0f140ea89b881631f3c4b68ba122921f3c4b7892b125e2f4c4b68ba11e9e04c41bb88e506aa25d44ad88cb120a11dc2fd854f1d9e02c402a85b70b22163c09284b1087215aa051ca8d0f9e) (q (ReplayFast.packedGroup 6 0x14600383b0803f168425e8018803712f41cb40098b9a2cb2003c7c50f8e01e400f800900a2001c0dc801b00c22ea43f882511f55018602880b107f9001e00480511812001c065401f801201441838c090b2e01441fd8007092e100c59f892916ca01e431a8c1f16da128c11d801f0a9e0c9a00fc007092e2cfc4948e8307fa042c0dc4009803e01e4004807300610026004872300c101ce03c80090e4620441aa80a91b522ea416d8073082e454c072918b00250396004881105f20d32054c723001220443fc87190a86211c30a81831ba2102c48c801480e301cc20b401f803e04ec03c401f80f2039403c80070012062c00f8a53066e1b1c0388d08803f01e4004818b003e2a3419b86c700e2314a00fc0790012062c40880a907461aec00f857d002640b454340a980f200240c580a915220cdc36380710d1102a603c8007015201a407d40a980f2002407d80a90afa34741728a9b02870cdc04a40fb8012062c53583370afa1b1c0388a7080f303ec03c83fc8127024c20141059aba424a07dc57b00f22a2a054c54f03661a4c311884080f31f1c03c409386a20034314823680f300247b380070151019e51d8b1901b20cdc3f18df080c3006c07d853d0ed2361a003c7c500ce0024030880f02da04148498079000e0024030880f02da0414133840301260d42082c12903e1024e18383610a4a19ec68f892916f231f40ea860b07f9001e03080670126002484980068127002416e86c3101e301c5a38723012604147dd406780c200240c5816d06961b1c033413b8462002203cc0610d56002416e880f00f211ac6038b47020a3b7c3d9852d085104166238e490ae101e603c90931d0a0ff203cc0610d563bdc037cc2f002501863e3800900c2405c0a140618f8a01441fd830700de18d4201849500c20d840048129028501be037814300a200247b384cc80df1f14028814318121254004812b06a20c1c03c806f037203640e281d7147501e6310805107f61d3400485df0a9e16b4082813b00f206e407c8972828701441fe41058bbe041208acdeb138101463e38050821700241ea8f3880a3042c0288009022a0d74096d0930253036458c817f1d92051208ac05102163a9c7b3800880df00241ea89731d2e3ce412b806f0232044c00a8b3500d61bc428f8114824b0d64631410f80ca424a085c051023903f60eb817d078103465508c731535025e25e85a7086901463e280510012204404b818b066e37d406c8c51186637ac3468781219103363e986d0812f28ec00486b9207d01460288279001203f43e380d1000a03343e7896f0a9e062c04b80311a3a032c49288e2812f0024408801b0be2341c04b8618819b002407e87c7000a014413c88110f9e25b45d0818b069647cc2ee80cd0ade187459a80f10136143c92940fd80a209e4004881108961f1c0028a930f9e25d44b6895b1742062c5488cff01fa17746d4861880a3039c02887c70672006c677405181ce08243e380051526042c90c8050821700143e7896d174225d44ad800910220e8c0c58a9101fb1d2464f8c630bba0f1430e84170a46385a073c57d014a2a1a00dc00910220a9474b8f391752006a028caa114da2a94200868b1626156402840e5801220442e483270b9a028c30a84e3039102ce2be80a5159102c6004881107460f540598f390ff20cd40c780b08037006c16340d1801220442e482cc8163359459a40a1993e307c2ee810680a31bf40d0401b80120e8c1ec87f906ea042c59a400f9b36127447140098fb2002400780510142006c3e380b1082a125460485df0af203641b08e33195a0d4424b84b720be123c0d980d113262644496856681a319f40d985690a9e04c4400887703a601b41e281ad10860c7c4498023187d02c63e3801b001e014400490931c661f141828d1120c20bfc4b7892b125e15ec4958a7515ba297414d8ade8037002400d40a18f8a014400780090142105424a830701621f1c60480e701a212dc3b5849681a303440dc837f05ca0f24072835110021884135899081cf3b3c05840e581a203940dc40b187fa02862bd800f00a202c40688009153e0c141ae80a1147503967708e4481a31c8c0fc80d10b9e0a12068cf4120de0dd41bc83e104a2005403584c30ba20342058c009023902a61ae8ea680a31f140288403060e0024054835107fa12542bc836114762c6465685dd08aa125c6a8867d22e902a602880b0811b0234050c2af03ad014600480a9001225b45d08051014215ec5708d5115bd02a62bd80a8814315ec00480a081532b7455887eb01c902860ae8a8a811b3ec406c81d5200a15da028c57b00123c0a007c7c5011a02841a880fd07f6002424a848f001e1b4c1838279021e039c2d6854f0ffa33ec4c98991132a01e4054892d120e32c40ff88cb12b62fec4bd856b0b1e14ac02881971aa6049421289da81cf023400484950f8e039c266876b07f9039e050800f00121014073812d20de04a42e880d10dd21fe2096c72d05ee04542629252821f028413c808d060e0d4407e83fb0012125420a800f0bba177c2f085e30f8e302408781b9022a04a42e8816a825341bc0078b35036a01aa08ac5cf02c1043e31083c919c60b941bf89931322265443f892d116e32c4462895b0aa2154c5f58bfb06c614ac14a85b08163002405840a1811a) (ReplayFast.packedGroup 6 0x4102819f04be10541a88c09007601642fd80510b9a07ec201800b001a18a45978053130e236c4c8894506661ffc3fe86e107960512029cbc112821f7437085ab020d000600080590b9a3bb2000c059000217344174001800201c402c400180b21734652805100b200ec10980010f9e1a1c35a85450b9a28ec0298a531b66011c0d3846708c613cc68a806b0b52071c08c92470be9000602c803b033e084c1aa85fb12de25b45e08ba1000202c42438c6d0fc203341cd8ebb1aa226d4145815b094900064b78bc100ba25e441f896d174225d449d8941116a0fe45428391165e3ebc19981bb0002149c54887fb0a0a14243148e010c26083c37342138076016402881fb8e4201e42e685a50b960bf410c82511f7643ac2b8419f807601642e688190316404430c85430a7a0bf483882a50b0d00ee02c803b01c90516282852681cb17341144063840a000c4c888db070e0b9420a80e50792338c19983f317ae1d8c404403b80b201c4031803b140d049e7d38ebb0b3100ee02c803b00e2018c90085cd024e26c4001896f0f9e084c22341278bf600c46a2819e80e3173451d820a80c701642a2803b0b9a48040388a7914de29b41e48127200e29ec92180630b563682093ca6d00b2049c52886871b3e02c4535412780a21c8435a8545211236cc233801280e300ec90080590b9a17ec0388127046e1f3c0fd80030426236c4c88af314c22ad490e82b9028908de4b7897512da063c5e088b50006260449d8ba100ba2e3c5518a55154a3ebc3438588824f00ec90080590bf600c4138819e80e300ec90080590b9a1dfc36980710f9e049c0fd800311b626441098ab506660a4a109c6870a0107ee54c8aa3042a2952093c03b00a2480402c85fb0062049c0cfcbe7151e000c4c888db1e522a140a2c3330001049e2a286b50e424224066407180b225bc5e08003247e02c4541403b80b201440938a0700a20164093815500a20164093807110320fb42e68145031e1f3c33a89b11476062c00186191322172c17e82db14a600ec39882de831f25bc4ba896d000624ec5d08aa314aa0d5c552414580b201440a287310b9606245f2414585ba014435b805910323e3c81882b32075049e40c85cd224a049c2e5873080e3016440c80510e42049c0a281f914f229c434287cf12de2f04535864f031e16ac17e87e105b60df4038418f8b9a05a42d0809b097a15dc06f8ba723a9051602880590e42049c0a281558afa076a0a2c05100b217340a28675031d051e4b78003006105167ea808e824f20642e69125048a0b6c17e40cf8d0e1a1452c408f8e42051202cc0cf00a20164047411b82322f82089c6131f3e0b82067c08f015f0144055cbb72125023e047835d01560814604849506a206e42df8213082a097c0a58c6d0806002c00689870c520db449f811b128a0f142ee8b5b0dc208ec2518373046e1682055c0ab011e0d742bd8adf14ea078c4df8a9f156229741c882150d0e2f144b7897512da2a2c2e385b5178224ec5d091031f5e162457080791e82055406740ab811e0d742bd81131515023e0578205092a16fc04784150296002c006826306d9023e02882dd092a1adc2bc8361069602ac78080470cca067c0fd808f028e11241a440af815e15ec1828a8a819f3d0407e8015046e0f841ba40af85d20d5416e80510d6e15ec093899317ba1f3c34880cf02260f5c057412785d215ec1758e9900a21ffc1e280cf86aa0b7435b909302260d2c05780cf024e023c1658541028d0bae2bd80510d6e1c841aa82dd2126044c05780cf1da50ba62bd8a7503c62a7c001896f0f9e1a443328a8a85bf2ecc3d6402196f61362003c00700410b4e0038582859b001c30642cb800e17e20a5c00702950b2600382ca858f001c71d42c5800e0d12160c0070a650ab60038f968557001c39e42a9800e3182150c007197d0a7600391008537001c88a4295800e1982148c00710e90a1e0038518850b001c1894283800e1e8213bc007077509be003924484d7001c3624269800e13a2133c0071319095600391aa8493001c8bc4237800e366211ac00713ad08c600384ae844b001c57f4217800e0fa2106c0070765082e0038a96840b001c1c141ff800e2af20fcc007150107c60038b0283cb001c57c41e3800e2b9a0edc0071599074e00385da8393001c3a141b7800e2bc20dac00714d1061e0038aaa82ab075c26185a8825f19e43e7896d174225d449d8a3f12de3c8c310892b178206cc4bc883f025e05541e6808104d2061a097c6790c421d8451f829900fa0e54454812f178906ce38d87df04de18f20d7c6790f9e25b45d08975127625bc0d7838b1bc106be5e083890cf218843b08f230abe0ffc768414590323eec3d587ad0a7a05120d6c7cf12da2e8403682e1072a37820d5c2e5176106a638a85b9198506860f2825c833b0b640cbc0e3121d005e37d80dd0ece1bcc37881970d5236fc7d98016832f1bcc50787ad05420b7a0c7c2ab006105fe25e86f882db403c2b8416b8262139c75582c8828b0b5400a413b8a220bbc3b08bef1b8e222c3168ce903b501ee03d873b035d044e7b38a9e821720640c58217051903ee40c8c270df608947fb85cd0b564492072c3990b8e02f411e40b18b6a057a054c0d91d920a3203cc11316f607e2039c5630c7501863b386ab03c5)))) (q (q (ReplayFast.packedGroup 6 0xd6c23081cd1e0a3bdc4f38c5106a61a7c7f48d9d01e615c4060873100ed003e02c800100a214ec007402f81161a7c037400f90321a7c6178edf002a118460581cd1e0a3fa433582d51dee23e46288731136e367409c400180020164028800f005e0814604803b082a097c02187211caa40fc1fe80570fa639547dd801519ce1bc404d84c10d49015e3908e550199010e1a8848f040a100c005800d0c522cbc4c3897f128a2e845ad87590dc204c46a88ebb052e12b42c2836f027a162a01dc02f026e003a017c0590a7600ba01ac0df0c2100be01a8a07006a00bc000803b0086079455a8ac514c20e4434e85b51789010e01d8035005e00040aa85b51e3a0e440678bc4807700d4007805900861fba01ac02f001e0d540008035135207e453c8a6f0b6a153c01d8a510d0e08545e28cc312de25b41c98395120a232c5d08faf10ee04c40d6837709be13544358594807700d402c827114d500d602c80510d6a00bc0078001006a079455a85b50a9e40bc4bf8a8f11620364619801507be15cc18f8a3b08c60ac40f582a30bba01dc2c8873101f20a9a01ac05100b200040178035001e00ec0da820b0d0e0364619801507be0c7c51d81d5056217747e7829a8077014402c8001005e00d4007803b0f9e1a1c52b902f12fe294c5d080d9186600541ef831f14760ac42ee8fcf01d100ee2da835512de25d44b68bc112762e846368a5706ae063c24340358d6a15140fe82711b6611542338015051600d4547820b0a9e2a148178a91130a25fc3148cb110fe2e845ef82e710ee04c438e40358e424222017c00f0002016401783d90be6060c40c80d7202218640b88543027e0b4a017c02f02aa003c02c80511032062c04c82d50d7638941be8c05108e19d429b402f80b2014400786b5103201c404a802f20e210246ec402f9032415c0c586bb207d003e02c85fb005e30241a881b900c600bc007800100b2009c0c188190be6404406b80570c32150c16e86dd05a500be017800f029e00040478035046a07e40f281ff04aa0b9401d81db0d0a1f3c4b7896d116a23146cd8ba118f606ac14a8f2910ee064408085d6807700d40fc808f005e07fc1bf82e504aa079411a800f000201642a781450be60fc41f9818101ae00ec34381b51476011c1f180ef1abe05c201ac08f005e000402c80510c661dfc9008035135229e453783c9012629c434287cf1b3e25bc4b68979010216e45e08ba1107e049c15e4093879201442a286b50b6a3d1c921898b0e8a401c41f872117b20fc201ac08f005e003c0a7800124021dfc01a80031322236c1729201156a487414985b50dde338c36f831c806b000c4c882e510ee16d47a3823d130a26240128034811f00bc0008059016226c2017c00f00b200bc0138a06805f003c02c802f011e009c0aa408f8282009e0c18819004d00be0c188191362009e2a281ce801f01642fd800f18120d440dc806300a201640008c09005e08141c382e506a216d402b86b7004d015e6288df507f900be102838705ca0d442fd86b50b6a018c013c08f0806002c00680930c52162a007c02702aa009c5038027001e16ac02c802f24022f140a08aa30d0a2a6a017c5ab00620b941c3823d178a02dc2238dcf0d0a2a1a013c05900a21ad40078001004e08d40fc81e5030e0b942a7802f03fe09541bf814507e60fc40b982b700761a1c0da8db3008e119c23184f3002a0b4c0a4805703be06fc119403b8a9e0b943e7848112de25b405d8dd51b362e8431683e5091900be2a782e503ca1ad4047822512c225bc08387ce804f016400785ab0002009c53c8a6d0a9e00bc9008a6f247e2f1492189850d0e195443f8a5104e23472017c0510a9e29b44d486b50b5620640478a7b0c5200ec3438a51005e0b7461380fb05a6155c68e818919e100ee3e78cc3178a25d44b6838b12762e847948588804f014401d82e500060e1c6698207047a26445e2898512fe262401388c30286063c3d385e70bca00d45798ab5243a1bbc92186df035500d600189911e520dbc433838705ca00d405686ef0c5a08820c7c6b50a8a1c847dd839f0f5e40b44e480148287041c0a18a8e820f1a1c0a180950696294a01dc05101622a8c35a808f00761f3c3438a550696025201dc3ed12de063c5e08d0f184d003e01d800100a218cc3bf8107001e26a40fc8a7914da29c4537868507921f3c6cf896f12da25e404085b901ff2f045d0883f024e286a007c107007600040cf823503ca07fc0c3825503b60b9434287cf12de25b44628ba1052203fc43b8f291c7e1634080800f06dd067e01d805913620506223800312de1f3c34286870779041e01d8a070076055402c8819007601444d8800312de26440c587cf0c3219d42ee808f1b5900ee02c80510a8a0004038810703f229b453792010b6a0f24801803b0281041e028805900e20004058810705ca1ad42a281e503fe09541bf854f028a293c1f982b702e6185c2ee8b8b044a1c847dd8076828b237446c8bdd10fe2e843e7865519c5041e02c800100a201c405882e52402000c4b789910f9e041c2ee8e3f0ffa2ad432a86ee820f01c42a2861702e628ec00188db17ce0fcc54240b1830e2a8c90085b5178a1a1c541827114a901c62a288191cd618540c4903f0e620b54122403b8bba3682000c0590002014434f81a08003) (q (ReplayFast.packedGroup 6 0x10e0018042804b000c68e800b17ce013c1c886770f9e12045ee802504d9000e038800300a2001c000805d0d32018c03a8e790e2d01d64b48b151a4234fa038c007000239e44e8405d809e0e4400586770f9e2f144b7896d12f216ec5e088b5174220fc72781bb06663d3c0174003800e000c02e86990052018e03180699d0a001a031c0011ed501760038029000e000405992268007001c00586770f9e25bc00180290061013e005800700022ae40278697155a1a640528a56809f002c542800b0cee000455c87cf12de2f040018a9912da2e84465804f05563d1c2a787dd19b20df437d8ab7000e3dd400588cd051a2ac2027c00b0cee1f3c4b78003153200e6003802994760e141ef81d6800f001c1fe80071812002c01c8029010500e6003800106a209a40058c09010617ec03181b900020fec3a682050016097c20a8019130a25fc4c58907116e32c45d0883f0ffe0ccc1e280392096024201cc00100160fec3a684151e9e081412f8c09091e013c0af85b50a9e21dc1bb836f00720bbc72580bd0f7204f420f856a80730dbc476871506ce3d8401c811680330814005825f082a302400087df18da40bc37f85ab0b9a023c00c4007800e01a402e8007041629ac5478391001616bc3a6867f209e013c5f48cff178a25bc4ba83cb0b8a171c5e088b512b624ec4d6830305de116c59788850906195c6748193172501a60058a8480bb001c02140198b9a024c07e801909d6070c6da40078002002c02e81e5058e001c00582cd000207c45f481ff03f2413c4ba893b0bba0f1433f80d901510176041800b0bb20174000800b13521a0453c8a6f14fa3a943e7804f17d20f2c4b7897512da2f044ad893b1742325c02f813a80bb020c005809b016201a44b7897512da25e45ee8bc112b62e8441f8e4f00ba271c55a8a6104da0e441998c9700ea0b0c34c851104361f9a02ec96f1782393c4b68ba112ea24ec4ad88b50e9a19fc5f4805d072231b459781bb09c2144402f8bef0ec233a4057405d8002002c4b78bc11c9e25b45d089751276225c4ad80cb0bf626d452b805d00ea01c40af40b19a8a020a057c59b1725026e041800115ea026c6a28d7e813700040058ab9010625bc5e0902f02bd020e04183fd0002020c1fd83510e9a1254102800b04be16fc76782c081070474041809b015b15ec0f140a9863e305c2bb409b801618ac000809b0d023a94806409b800246e40cd800b0c5600043e7896f12ea2f745e0895b2206026c7278715015226fc5588e2d19d233fc27f852881531f3c4b78bc1201a002c0008f431cb9026e005800115c63d0c55c4083801618ac0008cad11c21f3c4b7896d17822e8482583c50ffe0b1c7168e5d1e863a92005c00b026e020a049c5cd05c5020e00580010106133405483fc811f12f42d040838002002c04181370999020e00584950eb6002c09483fc80f70f44768403b965a11ac2f9830c801700ec0058051176e1fba01dc00b007601440708492807702bc005402f97a606a42de400b801600bc7b3820a801700040178249005e0144005803b02a900be005802f202e001202ccdeb1be100be02c802f1ece29aa03bcfcf0e7e01be02b825105f900be03b8a8f00160164037807700f600ba038c8d100e101ee58b896f17822424727896d174225d44ad867f06aa17ec1f6874d17d22f4c3fe85e7135a15942be807a80df01dc547800b00b201dc01783550bf60fb45f4867f0e9a33fc58b896f178226b403a806e80ef3d9c02c40759c9e325c02e82ee80df056c468891b043a0f4a02cc05900021a047528eef19fd0166017805900dd01c633f874d17d233fc2f383d30106076403d860108fa1972037c14700d327ac58b8a6080b30144017800b00d20164551800312de1f3c01d87d080d30144017800b00d22a8c001896f0f9e047c3e84069962e25bc00181fd2049016658b896f00062a0a02bc2d902d2005201dc34b044500be0008a7d005e00ec7b38a92805f002c02880010696062c4e886bd02ea03c2005c00b07da00bc1ae8a8b00862a3c2cf8001012235fc3a68be912ea25b467f895b174217842f185ff01061592021c001152500ee57a8aa714ca1a1c03a402f80160d7401780691ece29b2017cf670002002c9138a270f162fa2005c12d023900060008005005e194c01d82cd0086302420a8729096e1d143b38edf092e132c0058fbd07c2408c0dc4043800200ec00280d5005d00ee021802f0002001401d862b082a30241918774807700ec000802f000a0c84028869f00ae06e409990830db21db48ea846f1925015e01d8001005e00148588179181100ee000802f000a42c4034832106ba29b4099906b21061db40f791d508de324c028402f80020014017803b181200a4021c001000a0c84085403b80020c8401785d902160012017c05100760d446048205000200140178057082a097c0a5804280af125410283ed1ece06e40bc8ee7000607f41e783d113220cac7308369117900be24a8205064216fc01784150296002c0068e3706d900be7b38057037200bc0bc405781b23d9c0e281b88023118c2338deb002100ee7518001000a18ac0348665212500be07682dd0d6e03640eb85771bde37ac28e846d0a1e1ebc3988111054d003e5e08ecd1ae20a62000c05100020164007802f00a21a7c6178edf002a) (ReplayFast.packedGroup 6 0x31c168814d021a0052014c00120ee01ac33882d70c96030a010c09709ca114a00bc005004200a401d82010f9e25bc5e080170ece173403480710df60aa43ef40718f9e25bc5e0800501c61bc437982f700ba16942d582a90fc101a60028021005200ec10087cf12de2f040af801680bb072c02e806b1652093c2fb801480bb072c08691db0221005e10680170495013e0008e231f6207bc5f880c3232900a600286ab0ece19a47f48ef719ee426c0eb816c804300ec00280210402013c02e86fb198600a4150405d800a00843b386f10de6072c17b8cdd000241dc1a1830f0186031c307404f80021f3c4b68ba1065a014437d8725198641dc2d58007045630bc4e040218ece1aac77b8cf71c623fa40eb909b201e17dc05a85a90592008201dc0010f920014034803b08d6013c02e87cf0cea3652027c00500d200ec0278009014a08243e7896f17820a84430406980d200ec0278005086208243e7896f178201b62da886080d300ec0278005001210c410487cf12de2f0443080238046092c387826e80c719048b88ea7221209bc78581251e55017e1048cc280bb25bc5e0802700ab3fbc7ce405180020cb40718114809f000402180648097131451d40439cf2001201ec5b5198500ee6ae800480730004354832d0db238c4686803308ca00f4323403180962b8a002c0010f920012017c00103164722013c9ad00fe2a4a012c001068602543f740198f920002003c3c51bd6080c4004005800a00640038be7004a2ba45598aa113862fa40178aed0cea41845a5857b15ba00c400040258002001400c800717ce2a0c01289c7156a009c33a827920c22d2c8a58031808236ca012c0050032001c5418be70cf21f3c4b7892b125e009c5424019800a082a003c005151a0014003800100ca111a003c019000a10ec0128a930cf21f3c4b7892b125e3c8c0d7800700520372012c005004900a600085cd1032062c1a1822f0c310096000806513610066000810f000b00640db81e50cf218840c38235000a1f3c4b7897512da24ac49d8ba11e521d8401281ff04aa00a4828843902be153c03d80d28053000c0db81e50cf21f3c4b68ba11d762fa4310897512761d847948979107e25bc482892b046a3e9c0af854f00f601b469e88e306ee218c4a482ed07ca1c7c21c805509ba02fa012c001036e079433c87cf12da2e8401482c7173e1ffc0ea83c510e100660008005003200945748ab31542270c8d7802f0d4e4182017cbe90f9e367c4b7896d12f202042e280fe804b00640028025138e2a8c55a921d004e09f413c402787021f3c6cf896f12da25e404085c517822e8441f83891c7e338c199850b07e1006600080050bf6009c00c8ae91542270c3e7897512da24ec5d08f2900522bb465b807f17d21ff41e283d1081a21c200cc005004e009400c8aa2804f09e48308b4b0d72009c3684019938e1f3c0148af500fe0064223402980020cb408540258cf21f3c4b7892b125e001401881af02bd006600087d31a76028a007c57d0559001e33c87cf12de24ac3108bc1036625b43ef9051071610e4170855d03190016056800720c226ac4b7892b178224bc0028019004600044ba893b1d4e06bc0464005a2ca001c83089ab12de24ac497896d12ea24ec753914b17820e245d0892b1e461884002800f035e1d1474c8e2d004a1bec5bd90510aba048421c827e804b000419681cb0db61bc437984c3034637ac2ea4007800e0c12011d1092321006656f85bf1245001e00382790cca2d2a008c57b0505001e8b28ea70f9e25bc495892f22961f3c4b78bc1071225b45d0897512761ae40d7800f03ae001c2b7400b89861482003c01120e5001633c87cf12da2e845cf87ff03aa0f142ea400385e200060018c090016000425b849700d20012000c00307fa000c000801907f6001c03484970d3639e41b0401980060ff4028800100060fec102800b04be105460480070ca6008c24b84cd01960b0c00c889311b6255c4c8815307ee3d3c01c854f1e8e16d44c2890700520dbc012888d11ea05dc05e8de90b0211fc2b540298002000c1fd8bef0bf900960058003040a097c7a3897f116216d42a7835f10de21e401285910bbe05ea012c003040a002c12f8089181100660058003082a30241028bc118da00642df84948047000c6048205000e25a469f80750e8a0f140dc82270ffd000e003800b000600147428dc28007000c003800114fa008c34b8a710d3202945284023800629ac000800314fa002c53787cf12da2e847a7896f178207e44d4805f004604c47a38393005d008e3e7896d174225e441f80030046294401c8003000229f40058a6f03f22d3c22c92010ff637ca011c00300a21f3c4b68ba114d6000c003800b12d201d43a284588007000c1058003000207c400380230d321a5c0da843103b5008e001800103e2002c0ff867700a2001c32987cf12ea25b444b8ba11e9e009403a81b5058600a45e9813106d20dbc421888d1bd215f401140298016000c003867700a21f3c4b68ba10052009600581ff000e00040c382490d82338a001c043000600ec0128697150d009601280430006013c1c8800b0cee001c00087cf178a01744b785ab17822cbc7a186fb00c6467a01dc0070006014401d811c804b010c0018051000e009434b80ab00762a1a031c19d1515))) (q (q (ReplayFast.packedGroup 6 0x12e196800080830e94000403f837a000201dc30b000100ce1978000805f0cc4000402b86860002003c019000e0554003802b007e082a015c0ad000f008400380330402012c58687cf12da2e844ba893b12de2f040178003005616d45e28cc30c820df437d827300761d9c14f83751bca087a01dcc53125624bc0108f1d088e04c401d402b8402008458687cf12de2f04001802b00822f12015c20100422c343e7896f1256000c2d5802b01ba314c34485631a3d012e017804980020cc45b7404783de36c476b4033800e00cc0238d5d00422c3483089ab0b6a25bc4ba896d0cb624ac49d8ba1125e2a340108b0d178a09cc5428131072a0a645474047805e00fe001800106623ec46f780d9006a41fa015c02b000100ce0178007006600846ae8b0d000641844d5896f12562f0401f87e1008319041be80791d9601bc1bc403f800216ac01f802b80f200aa01fca8d01ba3464039403382be00be8498007005e00cc08e403b872a0a62019c001000600ec3548032807716d400083310042000c6f78517078a0374612836d0cb61d5c024402f800e00bc08e403380660f8448e402f80020cc400181051bde1b2c02586ce800f001c0aa802f000e00ea017c0ad000f001c013803f008200bc3f740419a8a07f43bf8021009a3c743e7896f12da24ac5e08ba118a63dcc020806101ba19043448e470b7605ac089404198a61f3c4b7892b088e24bc097403f8082009a003c007015a055401dc00103c2082a003c027007600fc02380071695011e0038003008e03740108d190b9a013422386890f9e1d5c029896e808f0004123807905fa00ae015805705ee197a01fc001004e0d1c02386c30a8a08e425082fd077e17342d0403b82be009a017c001068e19d46948b4a804f047418280218002009c0018021069e01943f7402780020214001857d1ece2a1a009c03f0001000e00c80010006004c0138b0d00760c8401f8043058a0ca41404027805e009c073402f8002009c01d87c90509009e00086a7060a004e00087c9000200ec027802700ca0ad4628800306420174010818b196a00bc07b819901ae0ce400080151816279c0f6830908210016000800501460bf423981c103da004a031c7710986267a02ec001004200ec0a8800e80ab15f43878ac2809f000402780850fdd013e80b8001021e3a1400087c9000200ec04282830afe0ab201fcdef055e0f9c69580d9178e013a014c44d0001009600081150eda11cc2f88c9b005200948ea84b3173100ee01d803f00060474026cb0d0fde01060008db30d860102024ca6106522ad2021c1ff065206d201fc03b00020abc7118d2b147500ee01d815500020544135403d8bd60f6a01dc0010042206400183210076009c032818b18a203d406b809905aa106c20c837d20ee0f140ab8846807700840018321004e00040c5903b02b200ec0b783eb20ee150c6dc8846807700041218158804f405c010c06700b9006e011812b0569000e00181550006010c105401788d617bc0264005831617340248617192a168a001c019000600ec00b82890f9e25bc00d800301ba005c01d8289198616d400b800300760a243e7896f178225b45d0894100c624ac06e8cc30b5600045d080050b9a009c1968021056a1b6401480df23aa0dc42d0402980020cb418d8bbb0aee0f746d84027859e2a32010c001213a0f145d98024802f000c01d8005002e006c4b787cf04023a143f7401b81ba24ac5e087df1a4600841c08aad00362aca010caa10c46034200bc0030076005c00282110b6a001401d8003002e080410885ab0042009c00187cf12de24ac01d8a87151a10f48db40278002173440c832d034a186c0c18edf004a27045cc84b51f0900968538314804303743e7896f1256442448982770037188c6394017800200ec00283410d560b7484980170d9a3cba00bc00105ba0014355834102b2000483b810f1032062c2a18dd90c3d001e35581a10209000e00b803b05121f3c4b78bc1000e000c0364017800e000c01d801704021f3c4b78bc1136216d446a4017800a018400b4003800a006c01d8003056a008c14487cf12de2f04003802100a9008e000832d0db208b45dd89c123aa1dc47f44003800a00ec00d82890f9e25bc5e0892b03fa04ac001802180760a243e78027000d006e00280070076006c37d8021040200f2010c00116f61d9c3558ef7185e33dc7f48015018a042200dc01b004a005a00dc001000a1d9c19680171032069415f91c50de21bcc12d828f0a2a476a00bc03b2125001e00b803b05121f3c4b78bc1000e21842d582310036008a001cfef0005006e2e685a1192a1852001c0030fba1f7c09a8289154e2a6c5508c97087a07a2003c01700760a243e7896f1782001401086fb0fba16ac01f80070b9a01a42d240078002005c01d800505121f3c4b6896f1782008437d87dd0b56458c00d803f056a2e84014832d000e0c6436c91d4807f000437d87df06fa00fa010c005002e00ec02880210052173403485a50b562a4c5908a8c80d33144024c0010686062c7e1802e805300ec14487cf12de2f040344021800a014400b803b0042012402e84ed0b9600a202ec10f00010126024805c80d30a843ee84f11525017607180690b9a004c0c585a502c21dcc02e816480d3000410b8475020641dc01481f7030a) (ReplayFast.packedGroup 5 0xcc0dc8497000a10541e4838105760c845b78274800b000c006802906c215e424a8033056a314400d801d005200340c5802b000a01a201bc003007200dc1fe80290006003c0128021060e00cc24b805b092a00ee2ef81228073003c0148003004206e41838033092e10541e48381057639e413a40378052000c00483fd005200340258051022a0a74262817c806b00a4001851300b900ce00183fd1d0a00a2018c00f0042000c3878019060d00be0018021001e0c1c29285b518d100a60068003003209a2007c00d00060fea006c01900060ff40108003060e00c4007802f00660d8401a85b5001a00a43ee8497130a24b40fa8013080500d600181e6806739e4006402f8006003c20a800d050e052c009c003005e01941dc8012801f0084001800f006216d43ee8985006600d41b040338006241c0198403125a003c183800d03ea42c424b4035806e0032019c021000600c42da854f001a3b8401c8c5106c214942bc856b092a02dc0ee400f80060034143803906c2003c0f3402980060034030805d0052037c06d85128063000c0728003092a1d6c6ae800d80320032013c0330fa63f4c368400d8006003402483fc801b00840018495004e1054183814b0b7e065400640278006009c80b83fc804f000c24a83fd0af20d8461b8058801b000c0108403001a406a012c003091d00860018204802b002404982b50082094403180eb03a10046003800100ae09ec17e80630549003e0258024800f0f5c12b806a8007004410580190022000c0108007005e07c40278def01b201b401a83c5001e010c5f481e5008e0572007c021000e35147428cad001d004600c8015004e004401885b500bd00c6018802701cd00460188011000e000c37d82671eea0984003805513a100c60038285004f0044001802f009e37bc01a816317e1005600880070042000c0af85cd004e2cb42b7825d067211c406b8015013e49ac129803b007e0ad40e84027800e00440af82848023006401385b500e20044037802700e2004401080070df6099c0189093014a2c34104824d0e8a1bcc3a38e9a804f00640388011009a009c037d093014a017e0108007161a017a013d109000e09bc34585ab009a008400180710022009c58687cf12de25b45e0894117421f7c050837d1e1603f404582570ee63f3c0e890e91d360ad2026c0070006004437d826700de3dd408c80fd0bde035c61680870b52025c17b804d03a6379c153407182ba0042037c6fb032e099a008c019000e0042000c0c9000101b6157800080d73c44000406983320002032ce230001018684c800080bb4274000404f9f620002026c3a70001)) (q (ReplayFast.packedGroup 4 0xc1c31a804b022a13e42a785b51f3a26144c3897f125a251425d88270dc63df42f385df06c2090411f84a709560d94218838b120208240228d66801700040188021001a000c0dc8635000e00a40258115098a2712003d0230829001600080030805000600c800307fa000c0068029000a001c24a803300020ad40118012800b003401480050066002c00880148017000c00081e706c1000600780250042000c0148001060e00cc24b84270245001e001800f0042009418380330076125a000c003001e008400283070066125c0008415000e005c1e2800b04ea0aec1be801b007a059c128825905fa007a00dc0290ee600a40068f7504ae3b2c0bf86f90bea0bdc5a281c88017000c01483df0a2600f423487710a72002a00bc00d000600a400780210066125c1618209060e01dc3a2880702363332003c0210006003c01984970002105400283070e1e1254643898712b634d43a283fd0052003423580171e12006c0cb4001805200340028011000e000400dc29d01f900160068003004a008400783070e1e00cc10484970da606e401b83610a4a00142a785b51f3a00bc4c2897f0f721894313812303e624b448388c30bca179c0d88e5f0ad60da403e802d014e02e417088a306ce09943fd836a800b00dc007802100060c1c1b08579092a) (ReplayFast.packedGroup 3 0xc1fe8019001a000401880210052003c0028003000e18d41838067082a0024005805d078a3e744c2897f125a2e84413880306c2177c013849480170004001800d00420094002800f060e18d424b82090586435404e8ccd12ae0f2c1e68393072a25042558f7c801300340008031005200140018021000e019c20a85970c6a002424b805d006a0f1426280532311002600680010052003c010800500060c1c31a90d5191a255c2928bc100123e6c24a4007803200c4010800d000600040dc8635000e00040018005004a00a400680310042003c0dc800b0b2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472829 : (runProg 6 (evenMask 217) (s2472829,get4 s2472829 0) p2472829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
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
  intro h27 h42 h44 h58 h59 h61 h63 h64 h76 h107 h122 h127
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u106 := (R u42 Z2117 42)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472829 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z953,Z3965,Z953,Z953⟩,Z1620,(R u44 Z2442 44)⟩,⟨⟨(R u71 Z302 71),Z3486,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1099 70),Z4061,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u44 Z1817 44),Z2653⟩,⟨⟨Z599,Z3696,Z599,Z599⟩,⟨(R Z1293 u58 58),Z4162,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1968 7),Z2756⟩,⟨⟨(R u76 Z772 76),Z3874,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1485,(R u44 (R (R Z2248 u12 12) u43 43) 44),Z2863⟩⟩,⟨⟨⟨Z35,(R Z3314 u127 127),Z35,Z35⟩,⟨Z986,(R Z3985 u27 27),Z986,Z986⟩,(R u1 Z1647 1),(R u57 Z2490 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3522,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1139 71),Z4083,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1851 u108 108),Z2675⟩,⟨⟨Z633,Z3759,Z633,Z633⟩,Z1375,Z2005,Z2780⟩,⟨⟨(R u65 Z824 65),Z3901,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1510,(R (R Z2323 u105 105) u125 125),Z2899⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3341,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1019,Z4005,Z1019,Z1019⟩,Z1716,(R Z2566 u58 58)⟩,⟨⟨(R u76 Z448 76),Z3585,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨Z1178,Z4105,Z1178,Z1178⟩,Z1890,Z2691⟩,⟨⟨(R u70 Z670 70),Z3803,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1412,Z2049,Z2804⟩,⟨⟨Z876,Z3924,Z876,Z876⟩,Z1532,(R u42 Z2342 42),(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3408,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1057,Z4042,Z1057,Z1057⟩,Z1773,Z2626⟩,⟨⟨(R u76 Z554 76),Z3619,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨Z1212,Z4142,Z1212,Z1212⟩,(R u6 Z1925 6),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z720 71),Z3835,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1440,(R u42 Z2126 42),(R u63 Z2823 63)⟩,⟨⟨Z926,Z3945,Z926,Z926⟩,Z1572,(R u63 Z2390 63),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3302,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z969,Z3969,Z969,Z969⟩,Z1624,Z2465⟩,⟨⟨(R u71 Z310 71),Z3496,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1105,(R Z4068 u27 27),Z1105,Z1105⟩,Z1829,Z2657⟩,⟨⟨Z607,Z3712,Z607,Z607⟩,Z1312,(R u7 Z1976 7),Z2760⟩,⟨⟨Z781,Z3878,Z781,Z781⟩,Z1490,Z2283,Z2882⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3319,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z992,Z3989,Z992,Z992⟩,(R u1 Z1658 1),(R u57 Z2499 57)⟩,⟨⟨(R u1 Z385 1),Z3550,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1148 71),Z4087,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1864,Z2679⟩,⟨⟨(R u6 Z642 6),Z3775,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1393,Z2023,Z2785⟩,⟨⟨Z847,Z3907,Z847,Z847⟩,Z1514,(R (R Z2328 u105 105) u125 125),Z2904⟩⟩,⟨⟨⟨Z190,Z3372,Z190,Z190⟩,⟨Z1032,Z4009,Z1032,Z1032⟩,Z1731,(R u122 Z2581 122)⟩,⟨⟨(R Z472 u106 106),Z3594,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1187,Z4109,Z1187,Z1187⟩,(R Z1901 u69 69),Z2695⟩,⟨⟨(R u70 Z677 70),Z3810,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u76 Z1417 76),Z2060,(R u63 Z2808 63)⟩,⟨⟨Z886,Z3928,Z886,Z886⟩,(R u63 Z1538 63),Z2357,(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3441,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1069 6),Z4046,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1778,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u76 Z567 76),Z3633,(R u76 Z567 76),(R u76 Z567 76)⟩,⟨(R u57 Z1226 57),Z4147,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1941 70),Z2729⟩,⟨⟨(R u71 Z727 71),Z3841,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1453 u61 61),(R u42 Z2135 42),Z2835⟩,⟨⟨Z933,(R Z3949 u27 27),Z933,Z933⟩,(R Z1585 u127 127),(R Z2404 u43 43),(R u122 Z3197 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3306,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z975,Z3973,Z975,Z975⟩,Z1634,Z2476⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3506,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1118 7),(R Z4072 u27 27),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1837,Z2661⟩,⟨⟨Z613,Z3733,Z613,Z613⟩,Z1353,(R u71 Z1993 71),Z2765⟩,⟨⟨(R u1 Z798 1),Z3882,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1494,(R Z2299 u61 61),Z2887⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3325,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z999,Z3997,Z999,Z999⟩,(R u65 Z1673 65),Z2511⟩,⟨⟨(R u65 Z399 65),Z3559,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1155 71),Z4094,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1875 u5 5),Z2683⟩,⟨⟨(R u6 Z650 6),Z3782,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u76 Z1404 76),Z2034,Z2791⟩,⟨⟨Z858,Z3911,Z858,Z858⟩,Z1519,Z2333,Z2909⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3378,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1039,Z4032,Z1039,Z1039⟩,(R Z1744 u106 106),(R Z2590 u113 113)⟩,⟨⟨(R u76 Z503 76),Z3608,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨Z1194,Z4133,Z1194,Z1194⟩,(R u6 Z1912 6),Z2699⟩,⟨⟨(R u7 Z688 7),Z3824,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u76 Z1421 76),(R u57 (R u42 Z2072 42) 57),Z2813⟩,⟨⟨Z896,Z3932,Z896,Z896⟩,(R u63 Z1550 63),Z2365,(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3452,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1076 6),Z4051,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u107 Z1786 107),(R Z2645 u123 123)⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z3658,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,⟨Z1269,Z4151,Z1269,Z1269⟩,(R u70 Z1949 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z735,Z3860,Z735,Z735⟩,Z1468,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z2844⟩,⟨⟨Z942,Z3953,Z942,Z942⟩,(R Z1609 u64 64),(R u107 Z2413 107),(R u122 Z3201 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3310,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z981,Z3981,Z981,Z981⟩,Z1638,(R Z2484 u108 108)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3515,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1126 7),Z4077,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1847 u108 108),Z2665⟩,⟨⟨Z622,Z3750,Z622,Z622⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z2000 71),Z2770⟩,⟨⟨(R u1 Z809 1),Z3886,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1500,Z2304,Z2892⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3333,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1003,Z4001,Z1003,Z1003⟩,(R u42 Z1701 42),Z2560⟩,⟨⟨(R u42 Z428 42),Z3568,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨Z1168,Z4098,Z1168,Z1168⟩,Z1883,Z2687⟩,⟨⟨(R u70 Z661 70),Z3787,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1408,Z2042,Z2796⟩,⟨⟨Z868,Z3916,Z868,Z868⟩,Z1526,Z2337,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3385,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1048,Z4036,Z1048,Z1048⟩,Z1752,(R Z2616 u59 59)⟩,⟨⟨(R u107 (R u76 Z510 76) 107),Z3614,(R u107 (R u76 Z510 76) 107),(R u107 (R u76 Z510 76) 107)⟩,⟨Z1202,Z4137,Z1202,Z1202⟩,(R u6 Z1920 6),Z2706⟩,⟨⟨(R u7 Z701 7),Z3828,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1430,(R u44 (R u42 Z2119 42) 44),Z2818⟩,⟨⟨Z905,Z3936,Z905,Z905⟩,Z1563,(R Z2380 u106 106),Z3158⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3472,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1091 70),Z4057,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1800,Z2649⟩,⟨⟨Z580,Z3668,Z580,Z580⟩,⟨Z1275,Z4156,Z1275,Z1275⟩,Z1958,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z760 u12 12),Z3864,(R Z760 u12 12),(R Z760 u12 12)⟩,(R (R Z1479 u89 89) u125 125),(R u44 (R u42 Z2234 42) 44),(R Z2856 u127 127)⟩,⟨⟨Z949,Z3961,Z949,Z949⟩,Z1614,(R Z2432 u127 127),(R Z3208 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z962,Z3966,Z962,Z962⟩,Z1621,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z303 71),Z3489,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1100 70),(R Z4063 u27 27),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1822,Z2654⟩,⟨⟨(R Z601 u5 5),Z3707,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1294 u58 58),Z4163,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1971 7),Z2757⟩,⟨⟨Z775,Z3875,Z775,Z775⟩,Z1486,Z2276,Z2865⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3315 u127 127),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z987,(R Z3986 u27 27),Z987,Z987⟩,(R u1 Z1650 1),(R u57 Z2493 57)⟩,⟨⟨Z368,Z3524,Z368,Z368⟩,⟨(R u71 Z1142 71),Z4084,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1852,Z2676⟩,⟨⟨(R u6 Z635 6),Z3762,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1386,Z2011,Z2781⟩,⟨⟨(R u65 Z830 65),Z3902,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1511,(R Z2324 u105 105),Z2900⟩⟩,⟨⟨⟨Z141,Z3351,Z141,Z141⟩,⟨Z1022,Z4006,Z1022,Z1022⟩,Z1720,(R Z2567 u58 58)⟩,⟨⟨(R u76 Z450 76),Z3589,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨Z1181,Z4106,Z1181,Z1181⟩,Z1892,Z2692⟩,⟨⟨(R u70 Z673 70),Z3805,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u76 Z1413 76),Z2051,Z2805⟩,⟨⟨Z878,Z3925,Z878,Z878⟩,Z1533,Z2345,(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3412,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1060 6),Z4043,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u107 Z1774 107),Z2627⟩,⟨⟨(R u76 Z559 76),Z3620,(R u76 Z559 76),(R u76 Z559 76)⟩,⟨Z1213,Z4143,Z1213,Z1213⟩,(R u70 Z1935 70),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z721 71),Z3837,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1450 u61 61),(R u44 (R u42 Z2128 42) 44),(R u63 Z2824 63)⟩,⟨⟨Z928,Z3946,Z928,Z928⟩,(R Z1582 u127 127),(R u63 Z2392 63),(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3303,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z972,Z3970,Z972,Z972⟩,Z1627,Z2469⟩,⟨⟨(R u71 Z311 71),Z3500,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1110,(R Z4069 u27 27),Z1110,Z1110⟩,Z1831,Z2658⟩,⟨⟨Z609,Z3713,Z609,Z609⟩,(R u122 Z1313 122),(R u7 Z1978 7),Z2761⟩,⟨⟨(R u76 Z784 76),Z3879,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1491,Z2287,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3320,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z995,Z3990,Z995,Z995⟩,(R u1 Z1659 1),(R u57 Z2502 57)⟩,⟨⟨(R u1 Z386 1),Z3551,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1150 71),Z4088,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1866,Z2680⟩,⟨⟨(R u6 Z644 6),Z3776,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1400 u12 12) u27 27),Z2025,Z2786⟩,⟨⟨Z849,Z3908,Z849,Z849⟩,Z1516,Z2329,Z2906⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3373,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1034,Z4010,Z1034,Z1034⟩,(R Z1741 u106 106),(R u122 Z2582 122)⟩,⟨⟨Z474,Z3596,Z474,Z474⟩,⟨Z1190,Z4110,Z1190,Z1190⟩,(R Z1902 u69 69),Z2696⟩,⟨⟨(R u70 Z679 70),Z3816,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u76 Z1418 76),Z2061,Z2809⟩,⟨⟨Z892,Z3929,Z892,Z892⟩,(R u63 Z1543 63),Z2358,(R u122 (R Z2998 u106 106) 122)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3443,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1071 6),(R Z4048 u27 27),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u107 Z1780 107),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u76 Z570 76),Z3644,(R u76 Z570 76),(R u76 Z570 76)⟩,⟨(R u57 Z1234 57),Z4148,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1944 70),Z2730⟩,⟨⟨(R u71 Z729 71),Z3854,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1454 u61 61),(R (R u42 Z2142 42) u58 58),Z2836⟩,⟨⟨Z935,(R Z3950 u27 27),Z935,Z935⟩,(R Z1586 u127 127),(R u107 Z2409 107),Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3307,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,Z3974,Z976,Z976⟩,Z1635,Z2477⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3509,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1120 7),(R Z4073 u27 27),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1841,Z2662⟩,⟨⟨Z616,Z3735,Z616,Z616⟩,Z1354,(R u71 Z1994 71),Z2766⟩,⟨⟨(R u1 Z802 1),Z3883,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1496,(R Z2300 u61 61),Z2888⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3327,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1000,Z3998,Z1000,Z1000⟩,(R u65 Z1679 65),Z2541⟩,⟨⟨(R u65 Z405 65),Z3563,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1156 71),Z4095,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1879,Z2684⟩,⟨⟨(R u6 Z651 6),Z3783,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1405,Z2038,Z2792⟩,⟨⟨Z860,Z3912,Z860,Z860⟩,Z1522,(R u42 Z2334 42),Z2910⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3380,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1041,(R Z4033 u27 27),Z1041,Z1041⟩,(R Z1745 u106 106),Z2594⟩,⟨⟨(R u107 (R u76 Z504 76) 107),Z3610,(R u107 (R u76 Z504 76) 107),(R u107 (R u76 Z504 76) 107)⟩,⟨Z1196,Z4134,Z1196,Z1196⟩,(R u6 Z1914 6),Z2700⟩,⟨⟨(R u7 Z694 7),Z3825,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1423,(R u57 (R u42 Z2074 42) 57),(R u63 Z2814 63)⟩,⟨⟨Z897,Z3933,Z897,Z897⟩,(R Z1555 u27 27),Z2369,(R u122 Z3091 122)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3456,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1077 6),Z4054,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u107 Z1789 107),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z3661,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,⟨Z1271,Z4153,Z1271,Z1271⟩,(R u70 Z1950 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z739,Z3861,Z739,Z739⟩,(R (R Z1476 u89 89) u125 125),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z2845⟩,⟨⟨Z945,Z3954,Z945,Z945⟩,(R Z1610 u64 64),(R u107 Z2415 107),(R u122 Z3202 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3311 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,Z3982,Z982,Z982⟩,Z1639,Z2485⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3517,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1127 7),Z4078,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1848,Z2666⟩,⟨⟨Z625,Z3752,Z625,Z625⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z2002 71),Z2771⟩,⟨⟨(R u1 Z811 1),Z3895,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1505,Z2306,Z2893⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3335,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1004,Z4002,Z1004,Z1004⟩,Z1705,(R Z2562 u58 58)⟩,⟨⟨(R u42 Z431 42),Z3570,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨Z1170,Z4099,Z1170,Z1170⟩,Z1884,Z2688⟩,⟨⟨(R u70 Z664 70),Z3789,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u76 Z1409 76),Z2043,Z2797⟩,⟨⟨Z872,Z3921,Z872,Z872⟩,Z1528,Z2339,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3386,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1051 u69 69),Z4039,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1758,(R Z2618 u59 59)⟩,⟨⟨Z512,Z3615,Z512,Z512⟩,⟨Z1204,Z4138,Z1204,Z1204⟩,(R u6 Z1921 6),Z2707⟩,⟨⟨(R u7 Z706 7),Z3829,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1431,(R u44 (R u42 Z2121 42) 44),Z2819⟩,⟨⟨(R Z919 u27 27),Z3939,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1565,(R Z2381 u106 106),Z3178⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3473,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1093 70),Z4058,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u44 Z1804 44),Z2650⟩,⟨⟨Z586,Z3670,Z586,Z586⟩,⟨Z1277,Z4158,Z1277,Z1277⟩,(R u7 Z1962 7),Z2753⟩,⟨⟨(R Z761 u12 12),Z3866,(R Z761 u12 12),(R Z761 u12 12)⟩,(R (R Z1480 u89 89) u125 125),(R u44 (R u42 Z2235 42) 44),(R Z2857 u127 127)⟩,⟨⟨Z950,Z3962,Z950,Z950⟩,Z1615,Z2435,(R u63 Z3231 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z964,Z3967,Z964,Z964⟩,Z1622,Z2463⟩,⟨⟨(R u71 Z308 71),Z3491,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1102 70),(R Z4064 u27 27),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1826,Z2655⟩,⟨⟨(R Z602 u5 5),Z3708,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1295 u58 58),Z4165,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1973 7),Z2758⟩,⟨⟨(R u76 Z777 76),Z3876,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1487,Z2278,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3317,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z989,Z3987,Z989,Z989⟩,(R u1 Z1653 1),(R u57 Z2496 57)⟩,⟨⟨(R u1 Z370 1),Z3545,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1144 71),Z4085,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1858,Z2677⟩,⟨⟨(R u6 Z638 6),Z3763,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1388,Z2014,Z2782⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3905,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1512,(R (R Z2325 u105 105) u125 125),Z2901⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3352,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1025 u5 5),Z4007,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1722,(R u122 Z2578 122)⟩,⟨⟨Z453,Z3591,Z453,Z453⟩,⟨Z1184,Z4107,Z1184,Z1184⟩,Z1895,Z2693⟩,⟨⟨(R u70 Z674 70),Z3806,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1414,Z2054,Z2806⟩,⟨⟨Z882,Z3926,Z882,Z882⟩,Z1534,(R u42 Z2346 42),(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3417,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1063 6),Z4044,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1775,Z2630⟩,⟨⟨(R u76 Z561 76),Z3623,(R u76 Z561 76),(R u76 Z561 76)⟩,⟨(R u57 Z1223 57),Z4144,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1938 70),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z723 71),Z3839,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1451 u61 61),(R u44 (R u42 Z2130 42) 44),Z2829⟩,⟨⟨Z929,Z3947,Z929,Z929⟩,(R Z1583 u127 127),(R u63 Z2396 63),(R u122 Z3195 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3304,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,Z3971,Z973,Z973⟩,Z1628,Z2470⟩,⟨⟨(R u71 Z312 71),Z3501,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1113 7),(R Z4070 u27 27),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1832,Z2659⟩,⟨⟨Z610,Z3725,Z610,Z610⟩,(R u122 Z1315 122),(R u71 Z1988 71),Z2762⟩,⟨⟨Z789,Z3880,Z789,Z789⟩,Z1492,Z2289,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3321,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z996,Z3991,Z996,Z996⟩,Z1661,(R u57 Z2503 57)⟩,⟨⟨Z391,Z3553,Z391,Z391⟩,⟨(R u71 Z1152 71),Z4090,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1869,Z2681⟩,⟨⟨(R u6 Z647 6),Z3778,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1402,Z2028,Z2787⟩,⟨⟨Z854,(R Z3909 u27 27),Z854,Z854⟩,Z1517,(R u42 Z2330 42),Z2907⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3375,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1035,Z4011,Z1035,Z1035⟩,Z1742,Z2583⟩,⟨⟨(R (R Z496 u12 12) u43 43),Z3602,(R (R Z496 u12 12) u43 43),(R (R Z496 u12 12) u43 43)⟩,⟨Z1191,Z4111,Z1191,Z1191⟩,Z1905,Z2697⟩,⟨⟨Z682,Z3817,Z682,Z682⟩,Z1419,Z2062,(R u63 Z2811 63)⟩,⟨⟨Z894,Z3930,Z894,Z894⟩,(R u63 Z1544 63),Z2359,Z3052⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3445,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1073 6),Z4049,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u107 Z1783 107),(R Z2643 u113 113)⟩,⟨⟨(R u76 Z574 76),Z3645,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u57 Z1235 57),Z4149,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1946 70),Z2736⟩,⟨⟨(R u71 Z730 71),Z3858,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1457,(R u107 Z2214 107),Z2838⟩,⟨⟨Z937,Z3951,Z937,Z937⟩,Z1587,Z2410,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3308,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z977,Z3975,Z977,Z977⟩,Z1636,(R Z2482 u108 108)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3510,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1122 7),(R Z4074 u27 27),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1844,Z2663⟩,⟨⟨Z618,Z3737,Z618,Z618⟩,Z1365,(R u71 Z1997 71),Z2767⟩,⟨⟨(R u1 Z804 1),Z3884,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1497,(R Z2301 u61 61),Z2889⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3328,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1001,Z3999,Z1001,Z1001⟩,(R (R Z1687 u105 105) u113 113),Z2548⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3564,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1158,Z4096,Z1158,Z1158⟩,Z1880,Z2685⟩,⟨⟨(R u6 Z653 6),Z3784,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1406,Z2039,Z2793⟩,⟨⟨Z863,Z3913,Z863,Z863⟩,Z1523,(R u42 Z2335 42),Z2911⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3382,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1043,Z4034,Z1043,Z1043⟩,Z1746,Z2595⟩,⟨⟨(R u76 Z506 76),Z3611,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨Z1198,Z4135,Z1198,Z1198⟩,(R u6 Z1915 6),Z2703⟩,⟨⟨(R u7 Z695 7),Z3826,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1428,(R u57 Z2081 57),(R u63 Z2815 63)⟩,⟨⟨Z898,Z3934,Z898,Z898⟩,Z1561,Z2371,(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3469,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1086 70),Z4055,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1795,Z2647⟩,⟨⟨(R (R u76 Z578 76) u108 108),Z3663,(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,⟨Z1272,Z4154,Z1272,Z1272⟩,(R u70 Z1951 70),(R Z2750 u125 125)⟩,⟨⟨Z749,Z3862,Z749,Z749⟩,(R (R Z1477 u89 89) u125 125),(R (R (R u107 Z2221 107) u108 108) u123 123),(R Z2853 u127 127)⟩,⟨⟨Z947,Z3955,Z947,Z947⟩,(R Z1612 u64 64),(R u107 Z2419 107),(R u122 Z3203 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3312 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z983,Z3983,Z983,Z983⟩,Z1640,(R Z2486 u108 108)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3519,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1129 7),Z4081,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1849 u108 108),Z2667⟩,⟨⟨(R Z627 u69 69),Z3756,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1373 u123 123),(R u71 Z2003 71),Z2776⟩,⟨⟨Z814,Z3897,Z814,Z814⟩,Z1508,Z2311,Z2896⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3337,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1009,Z4003,Z1009,Z1009⟩,(R u42 Z1707 42),(R Z2563 u58 58)⟩,⟨⟨(R u42 Z440 42),Z3581,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨Z1172,Z4100,Z1172,Z1172⟩,Z1886,Z2689⟩,⟨⟨(R u70 Z667 70),Z3792,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1410,Z2045,Z2800⟩,⟨⟨Z873,Z3922,Z873,Z873⟩,Z1529,(R u42 Z2340 42),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3388,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1053 u69 69),Z4040,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1768 u43 43),(R Z2619 u59 59)⟩,⟨⟨(R u107 Z516 107),Z3616,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨Z1207,Z4140,Z1207,Z1207⟩,(R u6 Z1923 6),Z2712⟩,⟨⟨(R u71 Z714 71),Z3830,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1434,(R u42 Z2122 42),(R u63 Z2820 63)⟩,⟨⟨(R Z924 u27 27),Z3940,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1566,Z2382,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3477,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1095 70),Z4059,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1806,Z2651⟩,⟨⟨Z590,Z3689,Z590,Z590⟩,⟨(R Z1291 u58 58),Z4159,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1965 7),Z2754⟩,⟨⟨Z769,Z3868,Z769,Z769⟩,Z1481,(R u44 (R u42 Z2237 42) 44),(R Z2858 u127 127)⟩,⟨⟨Z951,Z3963,Z951,Z951⟩,Z1616,Z2437,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3301,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z966,Z3968,Z966,Z966⟩,Z1623,Z2464⟩,⟨⟨(R u71 Z309 71),Z3495,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1103 70),(R Z4065 u27 27),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1828,Z2656⟩,⟨⟨(R Z606 u5 5),Z3710,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u122 Z1308 122),(R u7 Z1974 7),Z2759⟩,⟨⟨(R u76 Z778 76),Z3877,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1488,Z2280,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3318,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z990,Z3988,Z990,Z990⟩,(R u1 Z1655 1),(R u57 Z2497 57)⟩,⟨⟨(R u1 Z373 1),Z3546,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1146 71),Z4086,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1860,Z2678⟩,⟨⟨(R u6 Z641 6),Z3765,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1390,Z2019,Z2783⟩,⟨⟨Z845,Z3906,Z845,Z845⟩,Z1513,(R (R Z2327 u105 105) u125 125),Z2903⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3353,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1027 u5 5),Z4008,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1725,Z2579⟩,⟨⟨(R u76 Z459 76),Z3593,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨Z1186,Z4108,Z1186,Z1186⟩,(R Z1900 u69 69),Z2694⟩,⟨⟨(R u70 Z676 70),Z3809,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u76 Z1415 76),Z2059,Z2807⟩,⟨⟨Z884,Z3927,Z884,Z884⟩,Z1537,(R u42 Z2348 42),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3425,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1067 6),Z4045,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u107 Z1777 107),Z2639⟩,⟨⟨(R u76 Z564 76),Z3632,(R u76 Z564 76),(R u76 Z564 76)⟩,⟨(R u57 Z1225 57),Z4145,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1940 70),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z726 71),Z3840,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1452 u61 61),(R u44 (R u42 Z2132 42) 44),Z2833⟩,⟨⟨Z931,Z3948,Z931,Z931⟩,(R Z1584 u127 127),(R u63 Z2398 63),(R u122 Z3196 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3305,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z974,Z3972,Z974,Z974⟩,Z1629,Z2471⟩,⟨⟨(R u71 Z313 71),Z3505,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1116 7),(R Z4071 u27 27),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1835,Z2660⟩,⟨⟨Z612,Z3727,Z612,Z612⟩,(R Z1316 u89 89),(R u71 Z1991 71),Z2764⟩,⟨⟨(R u1 Z795 1),Z3881,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1493,(R Z2297 u61 61),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3323,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z998,Z3992,Z998,Z998⟩,(R u65 Z1670 65),(R u57 Z2505 57)⟩,⟨⟨(R u65 Z396 65),Z3555,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1153 71),Z4093,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1874 u5 5),Z2682⟩,⟨⟨(R u6 Z648 6),Z3780,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1403,Z2033,Z2788⟩,⟨⟨Z856,(R Z3910 u27 27),Z856,Z856⟩,Z1518,Z2332,Z2908⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3376,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1037,Z4012,Z1037,Z1037⟩,(R Z1743 u106 106),(R u122 Z2584 122)⟩,⟨⟨(R u76 Z501 76),Z3606,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1193,Z4132,Z1193,Z1193⟩,(R u6 Z1909 6),Z2698⟩,⟨⟨Z686,Z3823,Z686,Z686⟩,(R u76 Z1420 76),(R u57 (R u42 Z2070 42) 57),Z2812⟩,⟨⟨Z895,Z3931,Z895,Z895⟩,(R u63 Z1549 63),Z2363,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3446,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1074 6),Z4050,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1784,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z3651,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,⟨(R Z1237 u27 27),Z4150,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u70 Z1947 70),Z2742⟩,⟨⟨(R u71 Z732 71),Z3859,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1462,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z2839⟩,⟨⟨Z939,Z3952,Z939,Z939⟩,Z1608,Z2412,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3309,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z979,Z3976,Z979,Z979⟩,Z1637,(R Z2483 u108 108)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3512,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1124 7),(R Z4075 u27 27),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1846 u108 108),Z2664⟩,⟨⟨Z619,Z3739,Z619,Z619⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z1999 71),Z2768⟩,⟨⟨(R u1 Z806 1),Z3885,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1499,(R Z2302 u61 61),Z2890⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3331,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1002,Z4000,Z1002,Z1002⟩,Z1693,Z2551⟩,⟨⟨Z421,Z3566,Z421,Z421⟩,⟨Z1163,Z4097,Z1163,Z1163⟩,Z1881,Z2686⟩,⟨⟨Z656,Z3786,Z656,Z656⟩,(R u76 Z1407 76),Z2040,Z2794⟩,⟨⟨Z866,Z3914,Z866,Z866⟩,Z1525,(R u42 Z2336 42),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3384,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1045,Z4035,Z1045,Z1045⟩,Z1749,(R Z2615 u59 59)⟩,⟨⟨(R u107 (R u76 Z507 76) 107),Z3613,(R u107 (R u76 Z507 76) 107),(R u107 (R u76 Z507 76) 107)⟩,⟨Z1200,Z4136,Z1200,Z1200⟩,(R u6 Z1918 6),Z2704⟩,⟨⟨(R u7 Z700 7),Z3827,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1429,(R u57 Z2083 57),(R u63 Z2817 63)⟩,⟨⟨Z902,Z3935,Z902,Z902⟩,Z1562,(R Z2377 u106 106),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3470,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1089 70),Z4056,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1799,Z2648⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z3665,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,⟨Z1274,Z4155,Z1274,Z1274⟩,Z1952,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z755,Z3863,Z755,Z755⟩,(R Z1478 u125 125),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R Z2854 u127 127)⟩,⟨⟨Z948,Z3956,Z948,Z948⟩,(R Z1613 u64 64),(R u107 Z2421 107),Z3204⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3313 u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z984,Z3984,Z984,Z984⟩,(R u1 Z1644 1),(R Z2487 u108 108)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3521,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1130 7),Z4082,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1850 u108 108),Z2674⟩,⟨⟨(R Z628 u69 69),Z3757,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z2004 71),Z2777⟩,⟨⟨(R u65 Z821 65),Z3898,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1509,Z2317,Z2898⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3339,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1013,Z4004,Z1013,Z1013⟩,(R u42 Z1710 42),(R Z2565 u58 58)⟩,⟨⟨(R Z442 u12 12),Z3582,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨Z1176,Z4104,Z1176,Z1176⟩,Z1889,Z2690⟩,⟨⟨(R u70 Z668 70),Z3801,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u76 Z1411 76),Z2048,Z2801⟩,⟨⟨Z875,Z3923,Z875,Z875⟩,Z1530,(R u42 Z2341 42),(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3390,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1055 u69 69),Z4041,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1771 u43 43),(R Z2620 u59 59)⟩,⟨⟨(R u107 Z519 107),Z3617,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1210,Z4141,Z1210,Z1210⟩,(R u6 Z1924 6),Z2713⟩,⟨⟨(R u71 Z717 71),Z3833,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1439,(R u42 Z2124 42),(R u63 Z2821 63)⟩,⟨⟨Z925,Z3941,Z925,Z925⟩,Z1571,(R u63 Z2385 63),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3481,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1097 70),Z4060,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u44 Z1814 44),Z2652⟩,⟨⟨Z596,Z3690,Z596,Z596⟩,⟨(R Z1292 u58 58),Z4160,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1967 7),Z2755⟩,⟨⟨(R u76 Z771 76),Z3873,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1482,(R u44 Z2240 44),Z2859⟩,⟨⟨Z952,Z3964,Z952,Z952⟩,Z1618,(R u44 Z2440 44),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472829 ok2472829)
