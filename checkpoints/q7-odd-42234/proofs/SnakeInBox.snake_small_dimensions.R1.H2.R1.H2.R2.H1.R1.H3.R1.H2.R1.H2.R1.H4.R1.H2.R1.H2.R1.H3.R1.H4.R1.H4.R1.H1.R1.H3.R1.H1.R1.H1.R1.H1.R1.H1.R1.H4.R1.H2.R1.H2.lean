import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 130857723297968) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 3473779) (lf 12013887651) (lf 12013887651)) (lf 9298023808194401632412) (lf 52232909905995)) (node (node (lf 1302673) (lf 140204310388927) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 1187975) (lf 129205167022243) (lf 129205167022243)) (lf 15235326147) (lf 17114587343)) (node (node (lf 47830433718291) (lf 3359011) (lf 47830433718291) (lf 47830433718291)) (node (lf 483379) (lf 105563317338136) (lf 483379) (lf 483379)) (lf 129206375243971) (lf 1062977070778040484)) (node (node (lf 4093878293) (lf 3424585) (lf 4093878293) (lf 4093878293)) (node (lf 136902151184565) (lf 16912449608) (lf 136902151184565) (lf 136902151184565)) (lf 5839151123) (lf 68726792478821))) (node (node (node (lf 1089541) (lf 135255098540210) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 3473789) (lf 125906229502117) (lf 125906229502117)) (lf 8523341855) (lf 999920078253867162)) (node (node (lf 1319057) (lf 3219847) (lf 1319057) (lf 1319057)) (node (lf 11879686315) (lf 14362402902) (lf 11879686315) (lf 11879686315)) (lf 97926090784102505085681668) (lf 14832836817)) (node (node (lf 13745439023113) (lf 3162411) (lf 13745439023113) (lf 13745439023113)) (node (lf 11363464596172608782356) (lf 14362001448) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6241755205) (lf 135805324288199)) (node (node (lf 4228128799) (lf 3490133) (lf 4228128799) (lf 4228128799)) (node (lf 103916399648939) (lf 139652339056726) (lf 103916399648939) (lf 103916399648939)) (lf 1531274456545771588) (lf 139104127639757))) (node (node (node (lf 1368199) (lf 136905708339384) (lf 1368199) (lf 1368199)) (node (lf 95668720124038) (lf 10201636888) (lf 95668720124038) (lf 95668720124038)) (lf 35738356260897) (lf 16980353243)) (node (node (lf 12013756563) (lf 3178765) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 10201735192) (lf 3154468903) (lf 3154468903)) (lf 56630687899719) (lf 6913024067)) (node (node (lf 7969714099905612644488) (lf 3522869) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228325399) (lf 128654940913716) (lf 4228325399) (lf 4228325399)) (lf 6376005711) (lf 57731139051561)) (node (node (lf 8191210140627843104918) (lf 3318163) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311931) (lf 136355146301546) (lf 68723839311931) (lf 68723839311931)) (lf 52232641470487) (lf 69826438291535))) (node (node (node (lf 1679505) (lf 8389501021) (lf 1679505) (lf 1679505)) (node (lf 1400875) (lf 14630821978) (lf 1400875) (lf 1400875)) (lf 869299194305118384) (lf 52232909938767)) (node (node (lf 117108257235091) (lf 3162391) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 14630920282) (lf 16040583343) (lf 16040583343)) (lf 57729259986953) (lf 59930162520101)) (node (node (lf 120407060603027) (lf 3350935) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362543129) (lf 116561118134336) (lf 4362543129) (lf 4362543129)) (lf 14966972615) (lf 109412288176133265261609002)) (node (node (lf 1335331) (lf 3391851) (lf 1335331) (lf 1335331)) (lf 106115557187757) (lf 9076798002144061472918) (lf 140203773485263)))) (node (node (node (node (lf 548899) (lf 1007699) (lf 548899) (lf 548899)) (node (lf 55528088969251) (lf 3375481) (lf 55528088969251) (lf 55528088969251)) (lf 4362592315) (lf 104576584825608357357961242)) (node (node (lf 1433735) (lf 140204243271870) (lf 1433735) (lf 1433735)) (node (lf 1053944579064422562) (lf 1105960) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14161633475) (lf 122610245099679)) (node (node (lf 2080563219) (lf 3195173) (lf 2080563219) (lf 2080563219)) (node (lf 3959840787) (lf 119856968712216) (lf 3959840787) (lf 3959840787)) (lf 129207314800843) (lf 1892455)) (node (node (lf 12684861595) (lf 3195211) (lf 12684861595) (lf 12684861595)) (node (lf 136352328261812) (lf 125358553464916) (lf 136352328261812) (lf 136352328261812)) (lf 14698586323) (lf 68726792478765))) (node (node (node (lf 565253) (lf 17114783975) (lf 565253) (lf 565253)) (node (lf 1026919682631049348) (lf 3441023) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 140200686117051) (lf 1810525)) (node (node (lf 1543675923) (lf 3293443) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 15301927012) (lf 11879686309) (lf 11879686309)) (lf 125908377182403) (lf 122060556402896)) (node (node (lf 10330428896601853558792) (lf 3309867) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916265447603) (lf 15704342568) (lf 103916265447603) (lf 103916265447603)) (lf 13758980293) (lf 9076843046387410583718)) (node (node (lf 6375596055) (lf 3424599) (lf 6375596055) (lf 6375596055)) (node (lf 105015911276699) (lf 136354072559706) (lf 105015911276699) (lf 105015911276699)) (lf 1531274456545656852) (lf 15906676909))) (node (node (node (lf 79791760533807327459983364) (lf 8523849851) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31338833174565) (lf 12080685108) (lf 31338833174565) (lf 31338833174565)) (lf 4362477601) (lf 121510733455517)) (node (node (lf 46730922074131) (lf 3293453) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468967) (lf 12080783412) (lf 7449468967) (lf 7449468967)) (lf 98531217821735768159698950) (lf 15504023779)) (node (node (lf 7969822190145161560200) (lf 3473719) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228177943) (lf 105565599039546) (lf 4228177943) (lf 4228177943)) (lf 7449731147) (lf 16712016103)) (node (node (lf 10625473221738958618640) (lf 3391845) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 68723570860077) (lf 139654620758136) (lf 68723570860077) (lf 68723570860077)) (lf 1540282755446358038) (lf 16040943847))) (node (node (node (lf 1417373) (lf 14020088513050138345532) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 15436128358) (lf 58827831861283) (lf 58827831861283)) (lf 869298094524989600) (lf 69825364451359)) (node (node (lf 99516339658901) (lf 3375385) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416622121) (lf 15436226662) (lf 35737416622121) (lf 35737416622121)) (lf 12101532530700077023240) (lf 13134568226422340206628)) (node (node (lf 120409073901723) (lf 3473729) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639513) (lf 126456722931776) (lf 8120639513) (lf 8120639513)) (lf 1712209) (lf 131407546245291)) (node (node (lf 6644080675) (lf 3178861) (lf 6644080675) (lf 6644080675)) (lf 103916399665309) (lf 119311441764505) (lf 9372022478413690945710)))) (node (node (node (node (lf 1597573) (lf 679987) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 3506553) (lf 55528357437477) (lf 55528357437477)) (lf 4362592287) (lf 122610379350219)) (node (node (lf 1695919) (lf 8523849849) (lf 1695919) (lf 1695919)) (node (lf 4094009387) (lf 12483354682) (lf 4094009387) (lf 4094009387)) (lf 46734143692867) (lf 140202699579551)) (node (node (lf 87421443301523) (lf 3211559) (lf 87421443301523) (lf 87421443301523)) (node (lf 12550824099) (lf 136349643374616) (lf 12550824099) (lf 12550824099)) (lf 1053962173398221003) (lf 13208364209916567371846)) (node (node (lf 14832378013) (lf 3178833) (lf 14832378013) (lf 14832378013)) (node (lf 34638576115755) (lf 138552693194836) (lf 34638576115755) (lf 34638576115755)) (lf 14430134467) (lf 13429788191944845393964))) (node (node (node (lf 1613957) (lf 2039929) (lf 1613957) (lf 1613957)) (node (lf 56627600613411) (lf 1105925) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866527) (lf 68725718605901)) (node (node (lf 1812127763) (lf 3449251) (lf 1812127763) (lf 1812127763)) (node (lf 15906218149) (lf 15704580202) (lf 15906218149) (lf 15906218149)) (lf 1026937276495052932) (lf 122060287901856)) (node (node (lf 101715631349911) (lf 3244337) (lf 101715631349911) (lf 101715631349911)) (node (lf 103916265447573) (lf 102266661453876) (lf 103916265447573) (lf 103916265447573)) (lf 14832771277) (lf 66527500755045)) (node (node (lf 12819112095) (lf 3359067) (lf 12819112095) (lf 12819112095)) (node (lf 855787295844221082) (lf 128658162139236) (lf 855787295844221082) (lf 855787295844221082)) (lf 121510330671253) (lf 139104127590573))) (node (node (node (lf 368657) (lf 8523833451) (lf 368657) (lf 368657)) (node (lf 57727112241161) (lf 12885991488) (lf 57727112241161) (lf 57727112241161)) (lf 106115691421857) (lf 16980353237)) (node (node (lf 46731190542357) (lf 3244303) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 12886089792) (lf 11879702695) (lf 11879702695)) (lf 127008023109831) (lf 15772475619)) (node (node (lf 50031738740763) (lf 3391803) (lf 50031738740763) (lf 50031738740763)) (node (lf 1396149973103722518) (lf 119859250413626) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 100949364644900102929465414) (lf 61030211084363)) (node (node (lf 106113677910169) (lf 3539301) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311925) (lf 122610110882003) (lf 17114718439))) (node (node (node (lf 253969) (lf 16980345020) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 16644087928) (lf 102816082665643) (lf 102816082665643)) (lf 5570601027) (lf 12913288357382577569822)) (node (node (lf 6641530511650192507012) (lf 3162395) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953460911) (lf 16644186232) (lf 12953460911) (lf 12953460911)) (lf 58829979639883) (lf 128108474425541)) (node (node (lf 981886983818403986) (lf 3490115) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339638497305) (lf 139650862661696) (lf 31339638497305) (lf 31339638497305)) (lf 1712333) (lf 131407411765419)) (node (node (lf 6644129827) (lf 3211631) (lf 6644129827) (lf 6644129827)) (lf 106115557138605) (lf 16711885013) (lf 16040927441)))) (node (node (node (node (lf 1335443) (lf 2023603) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 3375485) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8523341883) (lf 122610245066907)) (node (node (lf 270353) (lf 211114689265728) (lf 270353) (lf 270353)) (node (lf 7315267629) (lf 1105992) (lf 7315267629) (lf 7315267629)) (lf 46734412161093) (lf 14967087265)) (node (node (lf 963853893275631750) (lf 3424553) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339638579221) (lf 12482723880) (lf 31339638579221) (lf 31339638579221)) (lf 7315497035) (lf 13208364209366475784230)) (node (node (lf 8117414157133615939732) (lf 3375445) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 94905178124557991190806554) (lf 126458199326806) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 8043744303020015894674) (lf 15906726061))) (node (node (node (lf 319495) (lf 136905775456441) (lf 319495) (lf 319495)) (node (lf 6912532515) (lf 1187845) (lf 6912532515) (lf 6912532515)) (lf 1144019871287591070) (lf 12839352759550854397980)) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 16912539772) (lf 3288719403) (lf 3288719403)) (lf 47833655337027) (lf 7181475939)) (node (node (lf 119307817394325) (lf 3391797) (lf 119307817394325) (lf 119307817394325)) (node (lf 828761849185206420) (lf 117659824472116) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906611405) (lf 66527500754985)) (node (node (lf 14966579355) (lf 3277149) (lf 14966579355) (lf 14966579355)) (node (lf 1548349) (lf 128658296356966) (lf 1548349) (lf 1548349)) (lf 990909030104334484) (lf 61030076833871))) (node (node (node (lf 630813) (lf 8255266875) (lf 630813) (lf 630813)) (node (lf 89464347790445215167578120) (lf 14228168788) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115557171377) (lf 139103053717709)) (node (node (lf 83418980732527781374738436) (lf 3490067) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226795) (lf 14228267092) (lf 12819226795) (lf 12819226795)) (lf 1035945575865442438) (lf 15772442787)) (node (node (lf 87421711769747) (lf 3178813) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825639465) (lf 136351925076026) (lf 3825639465) (lf 3825639465)) (lf 16040730831) (lf 59930564976683)) (node (node (lf 10805813401) (lf 3457383) (lf 10805813401) (lf 10805813401)) (lf 68723570810909) (lf 9076798002144061571270) (lf 17114718383))) (node (node (node (lf 385031) (lf 8523735135) (lf 385031) (lf 385031)) (node (lf 129205167038635) (lf 17046741118) (lf 129205167038635) (lf 129205167038635)) (lf 97322144410151951708749891) (lf 14967070879)) (node (node (lf 7822230220957885309060) (lf 3178785) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 434227) (lf 17046839422) (lf 434227) (lf 434227)) (lf 113813212455107) (lf 130307766132901)) (node (node (lf 4093878299) (lf 3211591) (lf 4093878299) (lf 4093878299)) (node (lf 66524816023593) (lf 15301640264) (lf 66524816023593) (lf 66524816023593)) (lf 5704933443) (lf 1071986469458493610)) (node (node (lf 12013838499) (lf 3482023) (lf 12013838499) (lf 12013838499)) (lf 139101174472861) (lf 1117012018962530456) (lf 15906709681))))) (node (node (node (node (node (lf 548869) (lf 130857723101360) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 3506547) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9298010295745849426076) (lf 52232909905947)) (node (node (lf 1433745) (lf 140204310257855) (lf 1433745) (lf 1433745)) (node (lf 837765199746654370) (lf 10200743943) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624729795) (lf 17114587295)) (node (node (lf 2080579607) (lf 3391779) (lf 2080579607) (lf 2080579607)) (node (lf 417827) (lf 10201137176) (lf 417827) (lf 417827)) (lf 129207314784459) (lf 1044961022799544484)) (node (node (lf 6241361941) (lf 3457353) (lf 6241361941) (lf 6241361941)) (node (lf 136901614280857) (lf 17046683720) (lf 136901614280857) (lf 136901614280857)) (lf 6107586627) (lf 59930565189709))) (node (node (node (lf 73733) (lf 17114800375) (lf 73733) (lf 73733)) (node (lf 810742502000967812) (lf 3359103) (lf 810742502000967812) (lf 810742502000967812)) (lf 96114251527134608856825886) (lf 999920078253801626)) (node (node (lf 1450129) (lf 3227907) (lf 1450129) (lf 1450129)) (node (lf 11611234469) (lf 14630469639) (lf 11611234469) (lf 11611234469)) (lf 97926681079912863791333380) (lf 14832836769)) (node (node (lf 31338296188951) (lf 3195179) (lf 31338296188951) (lf 31338296188951)) (node (lf 11363446580124630417428) (lf 14630469672) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315497029) (lf 9076870068535266394310)) (node (node (lf 2080595991) (lf 3539285) (lf 2080595991) (lf 2080595991)) (node (lf 103916399648923) (lf 125358956118106) (lf 103916399648923) (lf 103916399648923)) (lf 1531274456545771540) (lf 139104127639725))) (node (node (node (lf 1630343) (lf 136905708208312) (lf 1630343) (lf 1630343)) (node (lf 126455045701766) (lf 327685) (lf 126455045701766) (lf 126455045701766)) (lf 4362592317) (lf 14832853149)) (node (node (lf 7748434236364146507923) (lf 3195149) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243499) (lf 327697) (lf 4228243499) (lf 4228243499)) (lf 56630687883331) (lf 6913024035)) (node (node (lf 7969822190145161576596) (lf 3359031) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825524759) (lf 136351522422836) (lf 3825524759) (lf 3825524759)) (lf 7449747535) (lf 66527500509225)) (node (node (lf 1318945) (lf 3342687) (lf 1318945) (lf 1318945)) (node (lf 33539064504365) (lf 138554169589866) (lf 33539064504365) (lf 33539064504365)) (lf 47834326425623) (lf 69826438291503))) (node (node (node (lf 1286277) (lf 8389500989) (lf 1286277) (lf 1286277)) (node (lf 58827026571307) (lf 15301640197) (lf 58827026571307) (lf 58827026571307)) (lf 869299194305118368) (lf 69825364451415)) (node (node (lf 99516339626131) (lf 3211543) (lf 99516339626131) (lf 99516339626131)) (node (lf 8781505959783715651750) (lf 15301640209) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12101532530700077023300) (lf 57731139018789)) (node (node (lf 120409073885339) (lf 3375425) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120705081) (lf 117660629778496) (lf 8120705081) (lf 8120705081)) (lf 16040714439) (lf 109412288167125515646877738)) (node (node (lf 2617548835) (lf 3441003) (lf 2617548835) (lf 2617548835)) (lf 106115557187741) (lf 9076798001593970114710) (lf 140203773485231)))) (node (node (node (node (lf 9518817198302440767492) (lf 1007667) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078338083) (lf 3408249) (lf 29140078338083) (lf 29140078338083)) (lf 35738356244511) (lf 104576584825608357357895706)) (node (node (lf 1695879) (lf 140204243140798) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 12080021511) (lf 1417261) (lf 1417261)) (lf 15235375299) (lf 140202699612367)) (node (node (lf 5838659603) (lf 3227941) (lf 5838659603) (lf 5838659603)) (node (lf 12550840499) (lf 125354526933016) (lf 12550840499) (lf 12550840499)) (lf 129207314768067) (lf 61029942616103)) (node (node (lf 14832345243) (lf 3244363) (lf 14832345243) (lf 14832345243)) (node (lf 136351858458776) (lf 126458065109076) (lf 136351858458776) (lf 136351858458776)) (lf 14295916739) (lf 68726792429645))) (node (node (node (lf 1122437) (lf 17114783959) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 3473791) (lf 1368103) (lf 1368103)) (lf 140200686117039) (lf 51133398294605)) (node (node (lf 1812111379) (lf 3326211) (lf 1812111379) (lf 1812111379)) (node (lf 12685025453) (lf 15435874311) (lf 12685025453) (lf 12685025453)) (lf 125908377247941) (lf 999920078052524192)) (node (node (lf 10330428900450345598984) (lf 3457327) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 101716973740197) (lf 16643981352) (lf 101716973740197) (lf 101716973740197)) (lf 14832738507) (lf 9076870068535266164902)) (node (node (lf 86441664369572614550798358) (lf 3473751) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 105015911211163) (lf 138553095848026) (lf 105015911211163) (lf 105015911211163)) (lf 121510599237829) (lf 16980484301))) (node (node (node (lf 79791760605864921497911300) (lf 8389615723) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 12482723845) (lf 22542605918217) (lf 22542605918217)) (lf 96716463925156082222497824) (lf 139103053766861)) (node (node (lf 29139004465171) (lf 3326221) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449600047) (lf 12482723857) (lf 7449600047) (lf 7449600047)) (lf 118211393151171) (lf 15772459235)) (node (node (lf 1269787) (lf 3506487) (lf 1269787) (lf 1269787)) (node (lf 1396149973103820838) (lf 12482838586) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 6375989319) (lf 16712016101)) (node (node (lf 10625612834976808796176) (lf 3424613) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 68723570860061) (lf 139654889193596) (lf 68723570860061) (lf 68723570860061)) (lf 1540278906820018198) (lf 17114718443))) (node (node (node (lf 1679517) (lf 139104127525053) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 15704342533) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1597507) (lf 69825364418639)) (node (node (lf 117108525703317) (lf 3408153) (lf 117108525703317) (lf 117108525703317)) (node (lf 11215908654132681342992) (lf 15704342545) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 12101532530700077006856) (lf 13134550210374361710628)) (node (node (lf 120409073868947) (lf 3522881) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953542185) (lf 128655746220096) (lf 35737953542185) (lf 35737953542185)) (lf 1513254010252525584) (lf 130307900334251)) (node (node (lf 2886000675) (lf 3244397) (lf 2886000675) (lf 2886000675)) (lf 139100906021045) (lf 16711885015) (lf 16040960233)))) (node (node (node (node (lf 1204359) (lf 1666398938913718322) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 3539321) (lf 55528894308389) (lf 55528894308389)) (lf 8523358271) (lf 122610379350171)) (node (node (lf 927837191354318982) (lf 8523849793) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234859) (lf 12885426183) (lf 7315234859) (lf 7315234859)) (lf 55530236715075) (lf 9371950412022486253726)) (node (node (lf 118207768879251) (lf 3227943) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550824083) (lf 138548666662936) (lf 12550824083) (lf 12550824083)) (lf 1053962173398212802) (lf 13208364209916567371814)) (node (node (lf 12684861589) (lf 3211601) (lf 12684861589) (lf 12684861589)) (node (lf 94905178124558541550665770) (lf 139652204838996) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14430134419) (lf 15906726117))) (node (node (node (lf 1105927) (lf 8121032761) (lf 1105927) (lf 1105927)) (node (lf 3154452519) (lf 1089543) (lf 3154452519) (lf 3154452519)) (lf 864796144299262110) (lf 68725718605853)) (node (node (lf 3422773267) (lf 3482023) (lf 3422773267) (lf 3422773267)) (node (lf 15906349229) (lf 16643981319) (lf 15906349229) (lf 15906349229)) (lf 8412670172895966150788) (lf 120960776274080)) (node (node (lf 119307817394327) (lf 3260721) (lf 119307817394327) (lf 119307817394327)) (node (lf 101716973625493) (lf 105565196386356) (lf 101716973625493) (lf 101716973625493)) (lf 15906513101) (lf 57731273498697)) (node (node (lf 14966595743) (lf 3391835) (lf 14966595743) (lf 14966595743)) (node (lf 855787295844155546) (lf 136354743648356) (lf 855787295844155546) (lf 855787295844155546)) (lf 990910679573217476) (lf 9298226494919463764140))) (node (node (node (lf 630801) (lf 8523833435) (lf 630801) (lf 630801)) (node (lf 31338833158153) (lf 589829) (lf 31338833158153) (lf 31338833158153)) (lf 106115691389105) (lf 14832803997)) (node (node (lf 46732801155093) (lf 3260687) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819243183) (lf 589841) (lf 12819243183) (lf 12819243183)) (lf 963883583311200390) (lf 15504007363)) (node (node (lf 50031738707987) (lf 3440955) (lf 50031738707987) (lf 50031738707987)) (node (lf 1396149972701069334) (lf 125356808634426) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 14027448523) (lf 61030211084331)) (node (node (lf 10805829785) (lf 3359079) (lf 10805829785) (lf 10805829785)) (lf 68723839311917) (lf 122610110881991) (lf 16040911055))) (node (node (node (lf 385041) (lf 139104060407996) (lf 385041) (lf 385041)) (node (lf 129204361732267) (lf 16912449541) (lf 129204361732267) (lf 129204361732267)) (lf 6644342851) (lf 14967070935)) (node (node (lf 7822122132367603810436) (lf 3244315) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953460909) (lf 16912449553) (lf 12953460909) (lf 12953460909)) (lf 58829979607107) (lf 130307497681093)) (node (node (lf 981886983952621714) (lf 3195205) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 66524279119913) (lf 14227767368) (lf 66524279119913) (lf 66524279119913)) (lf 1728595) (lf 129207851638955)) (node (node (lf 87650737709102135901454371) (lf 3244399) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557138589) (lf 14564368537) (lf 16040927409)))) (node (node (node (node (lf 1597587) (lf 1859795) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 3391869) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705583) (lf 122610245001371)) (node (node (lf 401425) (lf 3162371) (lf 401425) (lf 401425)) (node (lf 4094009381) (lf 14227767303) (lf 4094009381) (lf 4094009381)) (lf 55530505183301) (lf 14967054545)) (node (node (lf 963857191877664902) (lf 3457321) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 33538661834773) (lf 12885426216) (lf 33538661834773) (lf 33538661834773)) (lf 5436448837) (lf 128108608643271)) (node (node (lf 1302559) (lf 3391829) (lf 1302559) (lf 1302559)) (node (lf 105016045559987) (lf 128657222615126) (lf 105016045559987) (lf 105016045559987)) (lf 1744981) (lf 139104127639781))) (node (node (node (lf 581639) (lf 136905775325369) (lf 581639) (lf 581639)) (node (lf 6912598055) (lf 1089553) (lf 6912598055) (lf 6912598055)) (lf 1144019321196232862) (lf 12839492372788972978204)) (node (node (lf 14161191059) (lf 3178761) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 17046683655) (lf 3288719399) (lf 3288719399)) (lf 56629748359235) (lf 6778806339)) (node (node (lf 119309428007061) (lf 3424565) (lf 119309428007061) (lf 119309428007061)) (node (lf 846776247694688404) (lf 119858847760436) (lf 846776247694688404) (lf 846776247694688404)) (lf 8707854109071898132676) (lf 57731273269289)) (node (node (lf 12819095703) (lf 3342685) (lf 12819095703) (lf 12819095703)) (node (lf 35738222026805) (lf 136354877866086) (lf 35738222026805) (lf 35738222026805)) (lf 990910679573102740) (lf 61030076833839))) (node (node (node (lf 9887797121271134814212) (lf 8255135803) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826474012186542088) (lf 14362001413) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115557171361) (lf 139103053717661)) (node (node (lf 83418980840616371454885892) (lf 3178773) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040452267) (lf 14362001425) (lf 16040452267) (lf 16040452267)) (lf 57729259987013) (lf 8634112179769926238370)) (node (node (lf 102815008792731) (lf 3195197) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639449) (lf 138550948364346) (lf 3825639449) (lf 3825639449)) (lf 13893198023) (lf 61030076604459)) (node (node (lf 12953329821) (lf 3506535) (lf 12953329821) (lf 12953329821)) (lf 95507501207548606221221916) (lf 8191327264458147414166) (lf 140203773485287))) (node (node (node (lf 385055) (lf 8523735103) (lf 385055) (lf 385055)) (node (lf 102816082649251) (lf 139271) (lf 102816082649251) (lf 102816082649251)) (lf 13356277955) (lf 14967038159)) (node (node (lf 1237015) (lf 3211553) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 10200875032) (lf 3959857203) (lf 3959857203)) (lf 120410416455883) (lf 128108474179749)) (node (node (lf 2214830101) (lf 3227975) (lf 2214830101) (lf 2214830101)) (node (lf 66524816023577) (lf 15435874376) (lf 66524816023577) (lf 66524816023577)) (lf 5704933395) (lf 1062978719843958954)) (node (node (lf 15235063971) (lf 3359091) (lf 15235063971) (lf 15235063971)) (lf 139100905971885) (lf 1794139) (lf 15906513073))))) (node (node (node (node (node (lf 286739) (lf 130857454665904) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 3539315) (lf 1351717) (lf 1351717)) (lf 9298023808193998979228) (lf 50033349713947)) (node (node (lf 1695889) (lf 140203773386943) (lf 1695889) (lf 1695889)) (node (lf 1053937981860438178) (lf 10201653272) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14161600707) (lf 122610245099727)) (node (node (lf 47830836387863) (lf 3522851) (lf 47830836387863) (lf 47830836387863)) (node (lf 417811) (lf 116558433779736) (lf 417811) (lf 417811)) (lf 120410416439491) (lf 1062975421309026468)) (node (node (lf 10805813403) (lf 3490121) (lf 10805813403) (lf 10805813403)) (node (lf 136902151184537) (lf 117661971955796) (lf 136902151184537) (lf 136902151184537)) (lf 6107586579) (lf 59930565189677))) (node (node (node (lf 172037) (lf 16712130791) (lf 172037) (lf 172037)) (node (lf 1026915284114751620) (lf 3383707) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 106115691405487) (lf 990912328639266970)) (node (node (lf 1712273) (lf 3260675) (lf 1712273) (lf 1712273)) (node (lf 12684992683) (lf 14630838362) (lf 12684992683) (lf 12684992683)) (lf 117111747289283) (lf 14832771233)) (node (node (lf 84626873552489231146975240) (lf 3244331) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11363464594523139899412) (lf 15301640232) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315628109) (lf 9076870068535266394278)) (node (node (lf 6375596059) (lf 3359063) (lf 6375596059) (lf 6375596059)) (node (lf 103916399583387) (lf 126458467762266) (lf 103916399583387) (lf 103916399583387)) (lf 1531270608053633044) (lf 16980484325))) (node (node (node (lf 40134926082057) (lf 1121531562716496056) (lf 40134926082057) (lf 40134926082057)) (node (lf 126455515504774) (lf 1089576) (lf 126455515504774) (lf 126455515504774)) (lf 35738356162593) (lf 121510733455565)) (node (node (lf 1220629) (lf 3244301) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 1187880) (lf 7449468971) (lf 7449468971)) (lf 56630687948871) (lf 7181459523)) (node (node (lf 7969822186296669536392) (lf 3408183) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4228276247) (lf 138550545711156) (lf 4228276247) (lf 4228276247)) (lf 5302214727) (lf 15638257893)) (node (node (lf 35736342749209) (lf 3514795) (lf 35736342749209) (lf 35736342749209)) (node (lf 33539064504349) (lf 139653681234026) (lf 33539064504349) (lf 33539064504349)) (lf 52232641372183) (lf 13503516619794991923246))) (node (node (node (lf 1417349) (lf 8389369917) (lf 1417349) (lf 1417349)) (node (lf 58827831877675) (lf 15301910628) (lf 58827831877675) (lf 58827831877675)) (lf 869299194305052832) (lf 52232909938719)) (node (node (lf 117108525670547) (lf 3227927) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450033) (lf 15302008932) (lf 1450033) (lf 1450033)) (lf 99135754491495030974873608) (lf 59930162274341)) (node (node (lf 102815008776339) (lf 3408193) (lf 102815008776339) (lf 102815008776339)) (node (lf 3825541145) (lf 119859653066816) (lf 3825541145) (lf 3825541145)) (lf 16040845519) (lf 109412288176132714901618730)) (node (node (lf 2885984291) (lf 3457387) (lf 2885984291) (lf 2885984291)) (lf 139101174472891) (lf 14564384981) (lf 140203773452495)))) (node (node (node (node (lf 1204357) (lf 811091) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 3449251) (lf 55528894275619) (lf 55528894275619)) (lf 69823350956091) (lf 104576584816600607743361050)) (node (node (lf 1433759) (lf 140203706269886) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 12080701492) (lf 3288703019) (lf 3288703019)) (lf 8338874188302428700867) (lf 140202699612319)) (node (node (lf 5838725143) (lf 3260709) (lf 5838725143) (lf 5838725143)) (node (lf 12148170915) (lf 126454038577176) (lf 12148170915) (lf 12148170915)) (lf 981897982156300482) (lf 61029808365607)) (node (node (lf 10805813397) (lf 3342667) (lf 10805813397) (lf 10805813397)) (node (lf 136352328261784) (lf 128657088397396) (lf 136352328261784) (lf 136352328261784)) (lf 14295916691) (lf 68726792429613))) (node (node (node (lf 1220741) (lf 16577781975) (lf 1220741) (lf 1220741)) (node (lf 25841275035683) (lf 3178881) (lf 25841275035683) (lf 25841275035683)) (lf 140200686117023) (lf 68725718605909)) (node (node (lf 3422724115) (lf 3350935) (lf 3422724115) (lf 3422724115)) (node (lf 15906250925) (lf 15436144742) (lf 15906250925) (lf 15906250925)) (lf 954875284410613892) (lf 122060556402848)) (node (node (lf 10330428900450345582600) (lf 3178801) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103915996995733) (lf 16912449576) (lf 103915996995733) (lf 103915996995733)) (lf 15906480331) (lf 9076870067985174806694)) (node (node (lf 10805829787) (lf 3490135) (lf 10805829787) (lf 10805829787)) (node (lf 102816351084699) (lf 139652607492186) (lf 102816351084699) (lf 102816351084699)) (lf 121510599237781) (lf 16980484269))) (node (node (node (lf 79174032212100) (lf 8389615707) (lf 79174032212100) (lf 79174032212100)) (node (lf 57727112241189) (lf 12483338298) (lf 57727112241189) (lf 57727112241189)) (lf 106115691421881) (lf 139103053766813)) (node (node (lf 46732801122323) (lf 3162383) (lf 46732801122323) (lf 46732801122323)) (node (lf 91277957943850287122169894) (lf 12483436602) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 127007486173379) (lf 15369789635)) (node (node (lf 32437673631771) (lf 3522871) (lf 32437673631771) (lf 32437673631771)) (node (lf 1396149973103820822) (lf 116560715481146) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 7449731143) (lf 136355080093924)) (node (node (lf 88521357631641) (lf 3457381) (lf 88521357631641) (lf 88521357631641)) (lf 35738221977645) (lf 1540282755446259734) (lf 16040943823))) (node (node (node (lf 1679533) (lf 16980476124) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 15704563818) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 4765294659) (lf 69825364418591)) (node (node (lf 117110136316053) (lf 3490073) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783085) (lf 15704662122) (lf 106114751783085) (lf 106114751783085)) (lf 1663051) (lf 13134568224772871192612)) (node (node (lf 837756402579759250) (lf 3547567) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953542169) (lf 136352327729216) (lf 35737953542169) (lf 35737953542169)) (lf 14027448525) (lf 130307900137643)) (node (node (lf 3422871587) (lf 3309933) (lf 3422871587) (lf 3422871587)) (lf 139100906021037) (lf 14564384921) (lf 16040960209)))) (node (node (node (node (lf 1335431) (lf 2023651) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 3187075) (lf 55528894341157) (lf 55528894341157)) (lf 4228341807) (lf 121510733373595)) (node (node (lf 1187857) (lf 8523817025) (lf 1187857) (lf 1187857)) (node (lf 3288703013) (lf 12886007872) (lf 3288703013) (lf 3288703013)) (lf 46734412128323) (lf 14967087321)) (node (node (lf 118208171548823) (lf 3375401) (lf 118208171548823) (lf 118208171548823)) (node (lf 837768498751226002) (lf 139648178307096) (lf 837768498751226002) (lf 837768498751226002)) (lf 1679437) (lf 13208337187768711561254)) (node (node (lf 14832345237) (lf 3244369) (lf 14832345237) (lf 14832345237)) (node (lf 94905178124558541550665754) (lf 119861129461846) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14698569923) (lf 16980484331))) (node (node (node (lf 73735) (lf 206716307046456) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 1106053) (lf 56628003282983) (lf 56628003282983)) (lf 1144019871287689390) (lf 68725718556749)) (node (node (lf 82814444134824463330082835) (lf 3514795) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8707709976289488486564) (lf 16644104312) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1026937276964839556) (lf 1859683)) (node (node (lf 119309428007063) (lf 3309873) (lf 119309428007063) (lf 119309428007063)) (node (lf 846777897163571364) (lf 12080185396) (lf 846777897163571364) (lf 846777897163571364)) (lf 14832738501) (lf 57731273498665)) (node (node (lf 10671579287) (lf 3440987) (lf 10671579287) (lf 10671579287)) (node (lf 846779546229620890) (lf 138553766936676) (lf 846779546229620890) (lf 846779546229620890)) (lf 990910679573217428) (lf 1957999))) (node (node (node (lf 237573) (lf 8523833403) (lf 237573) (lf 237573)) (node (lf 89462576903014139050622984) (lf 1089608) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691389089) (lf 16980353229)) (node (node (lf 46732801187861) (lf 3326223) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 1187912) (lf 16040468655) (lf 16040468655)) (lf 1035941177349128326) (lf 15504007331)) (node (node (lf 10404224882845128286226) (lf 3506491) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1515577) (lf 126456320278586) (lf 1515577) (lf 1515577)) (lf 14027448519) (lf 59930565173323)) (node (node (lf 12953329823) (lf 3408231) (lf 12953329823) (lf 12953329823)) (lf 68723839311901) (lf 119311441649815) (lf 16040911023))) (node (node (node (lf 647185) (lf 139104060407996) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 16912523388) (lf 102815948431523) (lf 102815948431523)) (lf 5570650179) (lf 14967070927)) (node (node (lf 7822230218758660702340) (lf 3277083) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 864788446912544912) (lf 16912621692) (lf 864788446912544912) (lf 864788446912544912)) (lf 12175256455500821782594) (lf 125909316706469)) (node (node (lf 1286173) (lf 3342661) (lf 1286173) (lf 1286173)) (node (lf 66524279119897) (lf 14362001480) (lf 66524279119897) (lf 66524279119897)) (lf 5839167571) (lf 1071986469458690250)) (node (node (lf 11208532131) (lf 3285391) (lf 11208532131) (lf 11208532131)) (lf 139101174472885) (lf 136903762026649) (lf 16040730801)))) (node (node (node (node (lf 1597603) (lf 1859763) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 3416479) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705567) (lf 120410684874907)) (node (node (lf 663569) (lf 3187075) (lf 663569) (lf 663569)) (node (lf 7315234853) (lf 14228185172) (lf 7315234853) (lf 7315234853)) (lf 55531042054213) (lf 14967054497)) (node (node (lf 963857191810515078) (lf 3506473) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 29140480991253) (lf 589864) (lf 29140480991253) (lf 29140480991253)) (lf 6241787981) (lf 135805726957799)) (node (node (lf 2214846491) (lf 3424597) (lf 2214846491) (lf 2214846491)) (node (lf 105016045559979) (lf 136353804124246) (lf 105016045559979) (lf 105016045559979)) (lf 51132995624981) (lf 130307900350669))) (node (node (node (lf 1122439) (lf 136904835801273) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 1187973) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1581121) (lf 14832853205)) (node (node (lf 10403111059) (lf 3211529) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 17046757502) (lf 4228259887) (lf 4228259887)) (lf 47834058006599) (lf 6778806307)) (node (node (lf 119309428072601) (lf 3473717) (lf 119309428072601) (lf 119309428072601)) (node (lf 846777897163456660) (lf 125356405981236) (lf 846777897163456660) (lf 846777897163456660)) (lf 1695823) (lf 66527500738633)) (node (node (lf 14966579351) (lf 3244383) (lf 14966579351) (lf 14966579351)) (node (lf 35738222026797) (lf 138553901154406) (lf 35738222026797) (lf 35738222026797)) (lf 1761367) (lf 69826438324303))) (node (node (node (lf 1286289) (lf 2072701) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678582280) (lf 14362386518) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115557105825) (lf 9298154428528259072156)) (node (node (lf 86321931657363) (lf 3227925) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226791) (lf 14362484822) (lf 12819226791) (lf 12819226791)) (lf 40136939708425) (lf 1876069)) (node (node (lf 120407194837147) (lf 3277117) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639541) (lf 139650460008506) (lf 8120639541) (lf 8120639541)) (lf 14966972619) (lf 58830516477995)) (node (node (lf 12953329817) (lf 3539303) (lf 12953329817) (lf 12953329817)) (lf 95509714830349899919622172) (lf 9076798002144061571222) (lf 131407411994831))) (node (node (node (lf 647199) (lf 8523604031) (lf 647199) (lf 647199)) (node (lf 129204361715875) (lf 1187847) (lf 129204361715875) (lf 129204361715875)) (lf 13624713411) (lf 17114587351)) (node (node (lf 17044108140563) (lf 3244321) (lf 17044108140563) (lf 17044108140563)) (node (lf 3557187619) (lf 98966247473176) (lf 3557187619) (lf 3557187619)) (lf 129206509478091) (lf 130307497435301)) (node (node (lf 4093911069) (lf 3375433) (lf 4093911069) (lf 4093911069)) (node (lf 66524279021593) (lf 15704342600) (lf 66524279021593) (lf 66524279021593)) (lf 6107619411) (lf 1071985919098699946)) (node (node (lf 11476983971) (lf 3391859) (lf 11476983971) (lf 11476983971)) (lf 139100905971869) (lf 52233044189259) (lf 15638077617))))) (node (node (node (node (node (lf 548883) (lf 129757943038128) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 3252619) (lf 29139809902627) (lf 29139809902627)) (lf 1564735) (lf 104576584825608357357961290)) (node (node (lf 1302663) (lf 140204243271902) (lf 1302663) (lf 1302663)) (node (lf 1053944579064430763) (lf 327687) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15235342531) (lf 140202699612375)) (node (node (lf 5838675991) (lf 3178789) (lf 5838675991) (lf 5838675991)) (node (lf 3959840803) (lf 117657945423896) (lf 3959840803) (lf 3959840803)) (lf 129206509461699) (lf 1062977070777794724)) (node (node (lf 10537361557) (lf 3539273) (lf 10537361557) (lf 10537361557)) (node (lf 105565532881048) (lf 119860995244116) (lf 105565532881048) (lf 105565532881048)) (lf 14430150867) (lf 68726792478797))) (node (node (node (lf 303109) (lf 16712130775) (lf 303109) (lf 303109)) (node (lf 1026919682161262724) (lf 3408255) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 106115691405471) (lf 999919527894007962)) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 15906218155) (lf 15301640199) (lf 15906218155) (lf 15906218155)) (lf 125907840311491) (lf 14564335777)) (node (node (lf 10330428900450345598996) (lf 3260715) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11363464596172608667668) (lf 15435874344) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027432139) (lf 8781695141208057757862)) (node (node (lf 4228112407) (lf 3408215) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276715) (lf 128657491050586) (lf 105015911276715) (lf 105015911276715)) (lf 12544200348022960848916) (lf 15906676941))) (node (node (node (lf 79790579942186610048679940) (lf 136904768684216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035923583015338118) (lf 12080021509) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 4362575921) (lf 139103053766869)) (node (node (lf 29138736029715) (lf 3260685) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243495) (lf 12080021521) (lf 4228243495) (lf 4228243495)) (lf 98530627489893313900199942) (lf 7181459491)) (node (node (lf 7969822190145161576584) (lf 3424567) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3422871575) (lf 139650057355316) (lf 3422871575) (lf 3422871575)) (lf 6375989323) (lf 136904835916005)) (node (node (lf 35736342732825) (lf 3375461) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723570860085) (lf 138555109113976) (lf 68723570860085) (lf 68723570860085)) (lf 1540282755446358086) (lf 13503584176538449985582))) (node (node (node (lf 1679493) (lf 68726792364093) (lf 1679493) (lf 1679493)) (node (lf 58827831894059) (lf 15435874309) (lf 58827831894059) (lf 58827831894059)) (lf 869299194036617376) (lf 69825364451407)) (node (node (lf 117110136283283) (lf 3277079) (lf 117110136283283) (lf 117110136283283)) (node (lf 26941189365801) (lf 15435874321) (lf 26941189365801) (lf 26941189365801)) (lf 12101532526851584983048) (lf 13134568226422340206660)) (node (node (lf 120407194820755) (lf 3440961) (lf 120407194820755) (lf 120407194820755)) (node (lf 8120639529) (lf 125357211287616) (lf 8120639529) (lf 8120639529)) (lf 8781650092566125297862) (lf 131407546245323)) (node (node (lf 3422855203) (lf 3539307) (lf 3422855203) (lf 3422855203)) (lf 103916399665325) (lf 136903762043093) (lf 140203773452463)))) (node (node (node (node (lf 1335429) (lf 811059) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 3473785) (lf 29140078370853) (lf 29140078370853)) (lf 4362592303) (lf 104576584825607806998102042)) (node (node (lf 1695903) (lf 1148553160883421374) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 12482723847) (lf 3020251173) (lf 3020251173)) (lf 1613893) (lf 140202699579599)) (node (node (lf 84023517438318590189256710) (lf 3309861) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170899) (lf 128653061865496) (lf 12148170899) (lf 12148170899)) (lf 1053955576194228418) (lf 56631493189671)) (node (node (lf 12684894365) (lf 3359055) (lf 12684894365) (lf 12684894365)) (node (lf 1531963) (lf 136353669906516) (lf 1531963) (lf 1531963)) (lf 14698602707) (lf 13429720636300764741676))) (node (node (node (lf 1351813) (lf 1144050661371723990) (lf 1351813) (lf 1351813)) (node (lf 2751782947) (lf 57349) (lf 2751782947) (lf 2751782947)) (lf 140200551866543) (lf 51133398294557)) (node (node (lf 5570207763) (lf 3416479) (lf 5570207763) (lf 5570207763)) (node (lf 12684992677) (lf 15704342535) (lf 12684992677) (lf 12684992677)) (lf 1026932878448541828) (lf 122060556337312)) (node (node (lf 101715094462613) (lf 3211569) (lf 101715094462613) (lf 101715094462613)) (node (lf 103916265447589) (lf 17046683688) (lf 103916265447589) (lf 103916265447589)) (lf 14027432133) (lf 1908841)) (node (node (lf 10805829783) (lf 3539287) (lf 10805829783) (lf 10805829783)) (node (lf 855787295844221098) (lf 126459138850916) (lf 855787295844221098) (lf 855787295844221098)) (lf 119311307415701) (lf 139104127590605))) (node (node (node (lf 237585) (lf 8389615675) (lf 237585) (lf 237585)) (node (lf 31338833174537) (lf 12885426181) (lf 31338833174537) (lf 31338833174537)) (lf 106115691421873) (lf 14832804045)) (node (node (lf 29139004497941) (lf 3211535) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 12885426193) (lf 11879702699) (lf 11879702699)) (lf 127008023044291) (lf 15369789603)) (node (node (lf 50031738724379) (lf 3359035) (lf 50031738724379) (lf 50031738724379)) (node (lf 1396146674166186006) (lf 117660227125306) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 7449862223) (lf 1925227)) (node (node (lf 10805829789) (lf 3506533) (lf 10805829789) (lf 10805829789)) (lf 35738221977629) (lf 12617996332616565440534) (lf 16040943791))) (node (node (node (lf 918828892453732484) (lf 16980476092) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 96218878664867) (lf 16643981317) (lf 96218878664867) (lf 96218878664867)) (lf 5033730115) (lf 12913148743045081579550)) (node (node (lf 117110136348821) (lf 3522841) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702701) (lf 16643981329) (lf 11879702701) (lf 11879702701)) (lf 58829979623499) (lf 13134568226422339960868)) (node (node (lf 981871590655615122) (lf 3457347) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524816023605) (lf 138551351017536) (lf 66524816023605) (lf 66524816023605)) (lf 1712335) (lf 131407411962027)) (node (node (lf 3422904355) (lf 3342701) (lf 3422904355) (lf 3422904355)) (lf 139100906021021) (lf 136903762043033) (lf 16040960177)))) (node (node (node (node (lf 1597575) (lf 2023635) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 3219847) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228341791) (lf 122610245066955)) (node (node (lf 139273) (lf 8389599297) (lf 139273) (lf 139273)) (node (lf 4094042157) (lf 589831) (lf 4094042157) (lf 4094042157)) (lf 55531042021443) (lf 14967087313)) (node (node (lf 711652314142883974) (lf 3408169) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1482805) (lf 12080021544) (lf 1482805) (lf 1482805)) (lf 5167996997) (lf 13208364209916567142438)) (node (node (lf 14832607389) (lf 3342673) (lf 14832607389) (lf 14832607389)) (node (lf 94905178115550791936065562) (lf 125358687682646) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 14698569875) (lf 15906726093))) (node (node (node (lf 188423) (lf 136905775456473) (lf 188423) (lf 188423)) (node (lf 6912548903) (lf 139269) (lf 6912548903) (lf 6912548903)) (lf 1144019871287689374) (lf 68725718556701)) (node (node (lf 10134659219) (lf 3547567) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 16912449543) (lf 1433647) (lf 1433647)) (lf 1630279) (lf 6913040483)) (node (node (lf 101715631349909) (lf 3375413) (lf 101715631349909) (lf 101715631349909)) (node (lf 846777897163571348) (lf 116560312827956) (lf 846777897163571348) (lf 846777897163571348)) (lf 15906480325) (lf 66527500755017)) (node (node (lf 12819095707) (lf 3490139) (lf 12819095707) (lf 12819095707)) (node (lf 855786745484361882) (lf 139653278580836) (lf 855786745484361882) (lf 855786745484361882)) (lf 972894631594852500) (lf 69826438324327))) (node (node (node (lf 368645) (lf 8255266907) (lf 368645) (lf 368645)) (node (lf 89464347826477860678582308) (lf 14227767301) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691323553) (lf 16980353181)) (node (node (lf 83417800140907063963435012) (lf 3391763) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11745452199) (lf 14227767313) (lf 11745452199) (lf 11745452199)) (lf 1035945575395639430) (lf 15772442819)) (node (node (lf 10404368998033204142098) (lf 3522875) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362543157) (lf 128655343566906) (lf 4362543157) (lf 4362543157)) (lf 14966989007) (lf 59930565173291)) (node (node (lf 106113677893785) (lf 3424615) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810925) (lf 122609976533143) (lf 17114718415))) (node (node (node (lf 253959) (lf 2089087) (lf 253959) (lf 253959)) (node (lf 129204227498147) (lf 17046683653) (lf 129204227498147) (lf 129204227498147)) (lf 6644392003) (lf 17114587355)) (node (node (lf 7822230220957683957892) (lf 3408159) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466419) (lf 17046683665) (lf 1466419) (lf 1466419)) (lf 12175328513094859710530) (lf 130307766132933)) (node (node (lf 1946378261) (lf 3162439) (lf 1946378261) (lf 1946378261)) (node (lf 35737953443865) (lf 14630469704) (lf 35737953443865) (lf 35737953443865)) (lf 6107603027) (lf 1071986469458690218)) (node (node (lf 11476967587) (lf 3342703) (lf 11476967587) (lf 11476967587)) (lf 139101174472877) (lf 16711884953) (lf 15906709713)))) (node (node (node (node (lf 873787397950718084) (lf 1728691) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 3441021) (lf 125906229436579) (lf 125906229436579)) (lf 8523341871) (lf 999920078253867210)) (node (node (lf 1187977) (lf 3195139) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 14362001415) (lf 7315365933) (lf 7315365933)) (lf 55531042086981) (lf 14966988961)) (node (node (lf 1253401) (lf 3522857) (lf 1253401) (lf 1253401)) (node (lf 11363464596172608782372) (lf 14227767336) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315529805) (lf 131407277777095)) (node (node (lf 2214846487) (lf 3473749) (lf 2214846487) (lf 2214846487)) (node (lf 105016045559963) (lf 138552827412566) (lf 105016045559963) (lf 105016045559963)) (lf 46734814781461) (lf 130307900350637))) (node (node (node (lf 1237127) (lf 136905708339416) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 10200743941) (lf 127005338427555) (lf 127005338427555)) (lf 35738356260913) (lf 14832853197)) (node (node (lf 12013723795) (lf 3227913) (lf 12013723795) (lf 12013723795)) (node (lf 7449485359) (lf 10200743953) (lf 7449485359) (lf 7449485359)) (lf 56630151028807) (lf 7181492323)) (node (node (lf 6789122479188201341064) (lf 3506485) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3825623063) (lf 126455917625396) (lf 3825623063) (lf 3825623063)) (lf 5436465223) (lf 66527500738601)) (node (node (lf 14966841503) (lf 3277151) (lf 14966841503) (lf 14966841503)) (node (lf 35738222026781) (lf 139653412798566) (lf 35738222026781) (lf 35738222026781)) (lf 52232641470535) (lf 69826438324271))) (node (node (node (lf 1417361) (lf 8389615725) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678565896) (lf 14630469637) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115288670369) (lf 1826911)) (node (node (lf 99516071190675) (lf 3277077) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 14630469649) (lf 16040452263) (lf 16040452263)) (lf 44535120453641) (lf 59930162520133)) (node (node (lf 102814874558611) (lf 3162431) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362543145) (lf 12885491776) (lf 4362543145) (lf 4362543145)) (lf 16040714443) (lf 109412288176133265261609034)) (node (node (lf 7084274890716363292816) (lf 3359083) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187765) (lf 9076770979996205891734) (lf 131407411994799))) (node (node (node (lf 9961593105864873607174) (lf 14093884496544365527102) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167055019) (lf 1105937) (lf 129205167055019) (lf 129205167055019)) (lf 14161584323) (lf 14967038111)) (node (node (lf 1677910035) (lf 3277089) (lf 1677910035) (lf 1677910035)) (node (lf 3557187603) (lf 102264782405656) (lf 3557187603) (lf 3557187603)) (lf 120410282221763) (lf 1062977070778040516)) (node (node (lf 6241394717) (lf 3408201) (lf 6241394717) (lf 6241394717)) (node (lf 106115288703129) (lf 16643981384) (lf 106115288703129) (lf 106115288703129)) (lf 5839151171) (lf 1941613)) (node (node (lf 12013854883) (lf 3424627) (lf 12013854883) (lf 12013854883)) (lf 7084401006900703232156) (lf 51133398278171) (lf 130857723298000))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x94011812d11d223ac45c88af1286266c68b8d1d1a3e29cc44b8a6f1a52101c1a5882b147228c4014802510220c046934d1f880e10f40a58029004a347c53b8895069629bc17b881105f20c0441385a5148e292c52b83eb076a314416c81bf0871349e2d28a4b14ae30b43478c509a3b03ec0a58d271a3934b63148d2b877221c2693c8eb115e266c68fc82b0052009433e8ceb14ae321c2d285a914be15cc31486209a2f23a445c89431a3e345c6934d29912629da691c82b1a45345e0a58cd114ee104c1a582f705f20c0468b8a469a4f29cc44b889314de29dc692c8271a4719f44454d2186160ec268fccd11a3b29dc44a8a6f104e17ac68dc83f1486346611b874914cd334651c8a311056222444586910d1e3342091c1070245345e5258d1587d60ec2689cc1b0e29344601480251a0d30de51c8021186d343e3eb8d0d8ade200a685c4ab00dd341e2ba85a499ef24f412d891b9166246a676c813126e28944fd4ce58d0a14243134c75894a16ca517c7b100dd233e4158cea824733b452d8ce51a0e28bc09181a301f60d1463a8a4f080e052c02b8055146e009c01280230002233c53b8419083e292c0aa88f1113a24b45218bdb148e0c8c49c88af122e0bac12a48cf904e070c01380250046233c52f8a431a16291c1918939115e245c67b825a9a17209c01380230702210c67b85e704b6295c48f8c871a1322dc4d14d0794b6070c07d8a31082629dc6388cfc99cb28bc0918ce514dd34163e888889a07196443648cf947228c42c786870c42189c2f181c1111e120c295855b119e143a680ca1d143533ee43f8cb1126d33b652d8ced14de28bc09180fb19f533fe2f3884299fb209c2f5867d0d6217742f085910aaa1352643c029004a321a67dca4318ea33dc4138029004e0094011825b122a245c45c88af1286274c4cd834b101e204438a85a5096e295c67cc5e70b0e177a67bc73b14a533d6013802505f20c8c1a58cf397be24da678c42917b533be45789d499db28bc0918ce499d7161c2f28ce98cfa1772673c73919c533965218c8d19c7009c0118ce19906096a66fc7a507d621ba659c029004a282c457899b0b4a295c2c385e5196533766668834996722546594cd98b12336266dc50b0c4d336631e8620928322dc4a04cd78cfa33563e8888699a71a44668c7d90125333e3d28806999b1cdc5294ccb87ee01ba517ca2f1485332645a89a0998f1694662c9cd13f2267a661c9a11983271449f4cbf943a266a65ecc11127932ee2f58cb9904e20fa65bc82b112a29da65ac7a510dd32ce2ee867d14ed32c65128a22995f31845044cad984a20d2655c6870bc532a625f8710994f1adc3754ca5930627e45074a2f820e28ba61bc871076a21bc32b8539186d244e5038912945f28bc52d8c8d14de209c3978c90945f041c5174ca39172253a642c027004a0c8a641cc83123531de2738c9f123928be11b8a2f18ee29ba635c3810646291a634c747107d28be0d18123046608dc6348a53190a28dc5178c6a9943139c64fc8b5130932160918c84993b1e6c4374c9b898a171c2a78710993326a45068a28992f299c091810714b620b4634872f191a32445374c9580fe233444e89910ad5324e1c08840992317ac41f4c8f8cfe1ac2646c74314a531a651b8029004e008c0018a2f04be247445a898514a631a4273807f099223444bdca0712f5322e35f8812991315f433084c50b8d31ae03f8c6b1199321e2bb85a4990b31a44c18c839166283c41a4c81917231fe504883498fb1f444024c7b906a31e6611893898ef296c63acc7114cd31a6014802318d131ce1fa846898e320b46384c6b913a31aa638c5eb18df1d2441f4c6d87ea21ba635c92d00ae28dc22482ea98d3139c29f84ea924f27d44934c6785f60f1c18f4c6585f20d6411b83230e2a318e49b8c61944a274a62fc819102e16d42db8337032e14d40374c5d893a1baa62dc6b70dd131664118c578bee210a62ac4ab0b5e0cec1f983f100dd314e42b8577102530c62958c3098a3161c2f385dc989f0ae41354c4d8e061c0429b87a900dd312e38187010a6e12b261ec56318793126140877c988f1f243be4c45933627242d286eb018a081419d4c43904a2082620c6b90f021d7a61fca2513bd30f617080929877208c4434c398a5a30de153806e986b274c619ca25122930c6296886c985f207c1d18620985b10c4217809298570fb4614c7ad10dd309e3eb8886984b2724611ca1d14153086086810b1831307e1a58713183b252460dc9f913b1306611c823b17b32f640054c17818a168a60ac3b1037e1882609c16b0c41304645989cc981f041c1a64c0d9012302e24e85a0981308dc1a54c078b92168c5fecbfd1349301629c877498070ec440c8888980322bc49c832097ff22bc4cd85a297fb22e44cc4bfb8c9601ba5fcc3ef0f412fde3bb877d056614b40374bf58f4221ba5f9c2dd04052fc63e5877697df208c4454bed840a080a467c7e30fc2024a461c8cf1143016c45088c297d722740668be99136002a5f3c6d70a161dea5f2c00b17c7016c44d8a1511812f8650a889a97bf28944a147a18f461e840374bdd8a121a2c30f4bdb86160f7c1d84bd980fe227c50b88ce97af233c03f4bd59162287a5e9c9fb144a28225e8c48108fa1dd25e7c0ed0b6d2f361ae83631665) (ReplayFast.packedGroup 6 0x372606983209b8f12743738cc50b4133962c78ce49b8b099413486090c0e053c0a984f309de2f926e1ccbd0dd1370623e8529096536fe2c486209a0736f466587ab1a0536f6438886f0cb6354a6ddc6b70d722eec3e48bc09aab15c46aa4db9817e045a665c3f9199536de299852f0dfd36d62c785870cb936ce3ea823f0e4936b66d68db18caa1ebc4364dad945e36b26d7c1db0cae1ab26d6c86d10de195c6654dab910e222c2168c3c9aeb13446ba4da98a7201bc32b87b29b4f14d42564da5905a007426787230e521f541204da38bd62e5a6d0c5eb16e9367e29a84b29b3b1f544024d9b8142029456e85eb0d6136666cc87d70fa2024c5448aad0e762a626cccac515aa1cec3e88ae89b2f00fc02185e31541365602f8061014a1ecc4034d899b0a1ebc3d88d889b271e945724d918e5e00bc0188a550e761d046c7ca6914ca363636487029b1736143d687ab1b13277c0378d8787f221c26c2c86d10de0fdc4ef4d8386e23606022812c9aff35f45bd8741164d35f6399873516392fee0d781bb08c9277e3268bfa8c0321a450c88b913be27ec3af86011025308e61188349af719ec354414381da17cc0a14d35832214e469a4d7985aa1ffa6bbc9f9130535d63e987229ae729ac3c08a629adf32fc5054d6b916a28426acc2af00dd34f61c1884299eb0e0c4204c5f94de317c67a4ca199421c4262fcd3d18be291c1ac8a4298bf209c62f8a5a9a7f22e4511887e9a7b015451f8d3d1a7e35261aa88429a7f17d42f78a571ab2296a69ec35500aa34f451f4d3386aa210267accf514dd346645c89d30e2933d66998a47004e009467a882514ce0be41918939115e245c5298d6b148533d602a8a3f1a66291c6b78a5b19ea21044218d3f1a9133d60138025070a293c52182f9064624e449f88af116a245c4d08d191a9220fc412882314ce29dc11b841319e935262fa8d489ae31f2c61d4d6f904e015451f85ef1a66291c013802514860be41918939115e245c41f8d19804e008c3978d189adb28944e34d6b804e008c11b873b04b526a650689a89ad32ff42e34d67944a2692699cd3318bf015451f83831a7a17dc4218c5f14ae35666888d3f933e22cc4e68ccc9a7b17dc4234d199a32096a62fc819147200840768c5f066e0abc19c4d3394b6209c02a8a3f1a3f0e0c673c5ef1085338e63089c6999b1cbc3a4874b196f32dc5334055820e015265bcca714c532ce2b486ae92b7285c4ad4c978f5a32361fd886e92670ff41fd8cb6914f130438841238d96208202ac055024629bc1ba8027004a0be41918939115e282c0918d3e80af15cc2f14055824629bc1b48a5b00aa20b468f8a6680ab048c537805514ee296c33e8cd51a66299a02ac0fb024629bc52381031966293c1b48a5b00ae015451b80250046333409681cb11fe229c4998a4319ce3234671823305d6325a666c029004a23ac457899b112229cc1fa8ccd14ae16a466ec62910e1333651c80210b0e179432885b510ea03bc6a94cb78f5601ba659ca5b196e296c44a8a770cfa221c3da8cb30fa2299a659c36919ba282465988b90ae620344e985e3096e33343884d3b86160f7c19a4d3386d2347e5218ce7846e339a46ac9c3115b01fc45688d48247041c0914d1b878e0e52675c9d3144a25f2643c81d0eed048e07d8a5b0246209c2f58d1f14ee214c52f8c778b1e34f2091cd3b14b617ac52d882701f6009c0128123149e350c52382f919d60d2463b8a57064624fc45a89a1190d31de4138029004e008c2c385df107e294c25b872f148631dc12d4ceb9a3634ca091c0fb024633ac52d4d1f904e28e4518867d0bc220fc4458887187a1c7c0d88cfc99d733ac52b8827107e1cbc5298c87005200940118999133622e445789b111d625fc09684e709d6070c25b85690bc2177c359865f0ce615cc3148d5899d7209c2c38c510bbe15846758a77107e28c468f4d6588f613526b1c2f90645321e0148025190d35861f588729abf05ac1db4d5d8f4e01ba48fc8b7123d24665068918986b30d438a4d5b926e0c8a6acc60914bd355e6638c5c8247041c0914ca78052009c6534d558f4e201a6a9c7ab1a692f565ea893a994332844ed4d5197aa26726a7c6b70e2135362608d4b8d6e1c526a4cd1114ad351e69b89169a2f158c4024cd38d1e33463f28886986f2224669888a94970b7404943418cce1ef443f412394b6048c0a580250046345c5278c37080e0d041a2812d11d622bc49c8a4b19a229da525c4070832292c013802506462f6c5234d4592b20f726a1c381108531ae50e8938986f048c0128023186e0d0c1a3812d11d623b445788b5127228446358d3f9a7e29ba6a0c737106934fe41a8c8d1485321e2d28c870ae6297c69ec6730bb931ae2f58827004e00946358842986f048c0a58c371a770d945214d3992fe34de50e89c8986f00a40128023025a23a447588b9115e250c4cd834b10220be418085a5148e292c52b83df1a6e29bc61b8cf114ed30de0118025025a23a445c894306960c0452582f7112230dc5394d378bce34ca69ac7ad00dd34ce0138023104e210c41f83810e5e291c52182f904b60d2c698cbdf122934be5088d29938a23b2693c82718a1345e68b8a5a9a3f224c53987490ca2135423d85b29a3b1edc38c48f1942a23c268dc8271a35345e1b0812301f6)) (q (ReplayFast.packedGroup 6 0xc2c19c80c50bd62b742fb83771581389e6a888689c2b1ae4562821315922b445668e27018a17ac56e8e15158217d456c8ad50aea12742d28999117227ec7044e1595a22b145668e27018a17ac56e837786ee041c70a4e27840a028404f833905ee0d7c204834d01f604fc5608e271c7536567088ad111822bc444d88af128a0d5471a8ac907062b046ca8acd08120c041a681071c7717ac56e4d9591822bc444d88af1c6a2b241c18ac1158a20f41aa88eb040a0c2c71d8add020e3854062833b0dba028c6ca4e3b918217ac5784e3584262b12708c8c115e238441c08ac504262b22708c8c115e208145628213159234ec708872f1c69384610288c115e22b141098ac91a76384471ac0a30142020c040884108ce208c21d4e1191822bc4562821315921b7405180a100c2017c23483f50f661d247084e2f820e38b6180834c9c232b1444d88af13aa2bb435c80a501462ba44018e078f6a37f611b87129183226c4578a0b118137ce260871497c719f444348ed8f6e1c4a460cac50e7e22761b3883491372bb435c89c913fa286c562821315923844578873f11822f8c44d83b90662227456883f507be2bd4566884b0f02382437388690ae638ba44ece1111822f8c2f9843d0719226e7088af11be62b1439f8be306aa20d450788b31306282445c89431182084c56489fd040a2bb435c889b158203b41bf833b15a22b5417b881f0616381c566857d0812225c570834d06962bd42e1824b0c8e38b4273489b9c222bc46f98ac50e7e2f8c1aa8835142222d44768a091172250c460859b04262b2410489fd040a2bb435c8a7d147238ec19d82f71c0e15fc2c08107069e002c71a824b113604ac44e817b1bf938ee7088af11be62b1439f8be306aa20d450888b511da03140838e349c73126c3734e378afe2fa271ac3551c2b04a40228ad497c723047088af11be616f4562873f04262b241028e1515820df441a8a09142222e445a894311da2f8c19a833d05ee0314083834f049604a25f1c8c11be638445788ac514362bb41dc8be31c6a2bd4425878110d138d639f820504262b242de8e1515820df441a8a11116a23b450488b912860fd41f58ad1159a2b540228e27067238c606281070251389e17b8e1b820e3866204834c97c72b141098ac91be623047088af10e7e27f44e48aed0d7218a470683f507d62b44566837910b220d450888b511da38645f18e309c2b028404f8081150203b419c813f061e04725f1c62904262b24102848f0a42385406280ed17c62b0270cc5810612204a70ac339103e16e2706c6dd014a028c050806100be2bd43d9889711222b4457c86af08ce22144014be386fa084c5648209042229f451c809507ea2b4456a8045092604b400581c717c523066f98ac504262b244fe899b040a2bb456c88c11c32127456a48c195da266c4fe8ac5042208241098ac91c2237cc4e48af10e7e2b6471186b90aea381c1028a7d14720254042806100ba28f470d8af51c1a2b0470a86291c4e0cec62280f3092e006c05380bb0172002c287889b113a230402d862f1c6718945704e159c4638542d184971c25389e57689c9158a084c5648e1115e21cfc6f986b913fa2b642ba8e231c362bd41f58acd10b2204c18483f515a218a47138e318dce38ae3bf886c9c4f18a4104821114fa28e405280a1012a125c005889b113a230402d862f15c22254357867715f1386e56c86b91c4d383609d8e0d067537ce56e85ed1c222bc44e48aed0d7237cc56c8e1b15ea389e3c08e269c3727247088ac5042608441048add1c3637cc56c8ac913362b045628af10e7e2bb456a849d1c2a18a471588709c5f18a4716c48f0b7138ae1fa838c9c5308dc38a4e279bc22b5270dce1b0bda2b02712c5790af62f9270dcac51c222bc44e4899b15da179439f821315920824108820515b2388c70d8a81147a0314709833908d60c34187801e9c471ae43c1849f0dcd386e05280a115aa12742d485a50c5215dc357867315c1385635c86e70b5216843c18e229c232b141098ac9041208444fe89c91336081457686b91c22385470d8add0bde179c56a8ac115b21d04373877f0f021e0c57a886d0c5216a42d08e238af2384a70dcaed1c322b6456a87411c3538863a488409c3f04ac70ec943144a23a270dcaed0d721b9c3bf878115ea21b432385ad15c20ce42be8e069c331ae42ba8e070b4a385e06283389c2b2bb435c883d1ba21b9c3a08ad49b2b0fac6ca4e119c222b52709ca7d1472025406480d117c9384624e8e0f8be22b62706c3eb1c122b32705c74918f9382642c83011025381e17b830b102621645664e058bce2b5424e8ad89c071cf456a4dd1814a028c6e84e018b961374094489f942e227a461c8c300fd37fe08385ca9bfb236c06d4dfb820e0d3a6fcc2f9069937de06783209a0f034c6834df594fa28e404a834b06a2079c182810317b137ce2f28adc9be30dbc17d83bb063d31f605280a318f937be460805a9bdb0d5441a4deb8cbe1aba6f4c21318b9379e32f887e9bcb15d46f1c0d30b45378639e8ddf893a1b9a6eec407075d376e66386e69bb32b546ebc73718fa2ba25f4c89d17d1375626085c69ba70da441a4dcd9b9a28426e8c77f100d373e39780a31b29373666485a29b97028c050889715a221a444883b9078e2be423284291599) (ReplayFast.packedGroup 6 0x384a72fc0a301420d541b18c7315a1345668a8acc9cbb02fc030805d0ce6197272dc7a50e0139564d68e4f938a252a724c34b13fa28744a24bfd934e28744fe48b18e5e22c245ac575098212742e38bfd0b411b6e39a8ac4817f2b6456e85750cbe18a4050809f0d2a02fc45a86db15e22b447278e491412282c45c88af134a266c71f80c50282394e2d68ac09c93225444b8af91c922bd2727c0a1013e0d541bd81471581392605280a3106a34263978805100e1f443d28ae90e622b9236dcad915ba22d457880bf0cbe18a4030805d1a122b0436d8e4f0cee0da432e88351c921cbc05280a301420fd423288851009393e042808115f21a4c3208e4791222bd236dc5750db62822684c0a1013e051c0a08355018a2b1471f8e4f133522d656c809f017e028445a81471582210c56e85750cbe18a405180a1010a020c040881910462be434985ad0c82269457a88b9133238fc0698e471592224c568846707be10ea45ac0bf15ba2b6432f86290142027c1aa8e53159239545608141070a03145628ad105f222d441f882510462ba457c823708260d2c4a68d091c7d22d656c8add1cb62b941098323127e22d44d08e3e9cb715d43a38ad515d213046b4cd691c7d39567298e499c922b22729c3550aea0e0c1c08ac1158a2b4408385c9134a26b445c88b51332252c729883f104a208c5748af9046e104c1a84e5395aa1d2c6058ae49c9315d4603c0d31c9102fe07d8ad915ba15d432f86290142027c72a8ac9017e2bc42e48e53134a031406988b91582282472d40bf95b218a432f8e55159203ec56e8575017e2b040698c06817f2b2407d8ad915ba15d4050809f01022a0408e82f9003202dc05e80bf02920d541c28ac515a239744a588b5135a172272ec08300be0d3c1a68237080e104c2048ae915f22b344128889076e1f6c1424e558142027c0408a811caa3974578811b0706052272ec0fb15ba15d4050809f01022a042e489a51172282408d8e5b8292395e1aa8e569cb30df47264e57906a2b143a18ad49cab03ec56e80c51ca715d46034e519ace2822727c8af14162b54726c7431069392e45c89a51c8939267218e3e9c8f03140698337159139162ba85ac9ad726b46b588349c871b6c4cc4e41917226942e44dd19ba20c8270ac3eb0865383e05280a30f961e54401496b87720c7a458c37715da1ae44588af912d62b543748ce31c29373e33b86ae91630ddc57686b911622b5462e8e0e9163271c45c874915aa2ba445885730aea15f456c8dcf15c138ae2ba85a09c1b1ed43884dd19ace24da6e7c8230bea2b0456a832d06ee1b74576808100c2017c02e8a3d1b9e1ecc32385b910e212bc23e84810036189441083a302d9373e35c80a50146201c40187490f6a2b14574804509821c444e988b912fa271c27386e9091e1e042dc864715e91b6e45c86da92d70294051808501061dfc6e887490fd2200a458c4c110462bb435c89a513a6171c388865f0f6a221a36dc9a50b5b041c2e4432d86ee2bb435c80c5065a2b042d68ad90db617bc56e8ad50aea12742d2899f116627343768e0d18b91b6e5768377065a2b042d68ad9018a1ae457885ed15ba2b542ba873d093a355a2d6c0c50db62bd435c85f501da16b45788ac915aa1cf444d8a0b115e272471586e891370d7441a46db8d721e0436d85f315b11b6e44d8af10bda2b7456a857512d50cb6062837715da1ae419688b10db6373c44d8af09c7f15d42d14e3d914e2ba26e7caf50dba2bb435c80a30142225c6e78ad10dd211a44e48355184538d650588349b2b309437446db8dba047c1968d951c6a2bc457686b90106017c02e8a3d10e216b456c80f901e6006400d80bb061e02e414283b5159a216436d8821105620a456e8ae906020da42ba873117a7204c5e988348db7205436d87d11c771a544434e3580ba28f441188710b5a03e40798019003602ec18788211c161b6a70ac72f0e9238545744d9595da0ddc45886b9065a36545708e338c8221c26cac0a50142021404085fb1b2a16b42f286930d5d3656062889b15e22b642bb896b15a9226e2f5889b15b924e6287862691630cb43bf8aed0f0221bc57a432d823e031457686b9014a028c02e8a3d065a2bc4458877f0f022bd449c83f51c062b446ca8a09141622e445789d31336225457c886d100618a42d687b50fa22b640798ae90b4602ec05b87110aea15dc25b8add15c232ae4158caa927322c41968af1077203141bb8ac906ea0c9c49c88af141620d4706c72f1ba122c61968af1077203141bb8aed0d7222c45648375064e24f445989cd1c061ba2458c3b915da1ae41988e030dd227244e588af1162282c50f8d951c1a2bd4314884b10d136561fa8ad106f620d24b5cde1093a331a196c11f018a0ddc57686b9010a018402e8a3d12d62b7441385e71c0a2b6407c80f3065a006400d80bb0172143c6ca86ed139a22cc4cf85a50b5215dc3148e329b2b1b7405280a30efe201c3a48e3492d7047c36e80a50146017451e8d9512d61dfc403886d106e1d242d680f901e60cb400c801b017638d636d882092d703141bb8aed0d72226a45bc8b712d538562608e118f6e1c426cac0c506ee2bb435c8af50f02226e2f88ad515b215d424e8cc70dd90dde5768205113622bc475894511822bc47088ad11b2a2b141098ac91c2a))) (q (q (ReplayFast.packedGroup 6 0x294051874b100d017602e80bf1287029405086b08633161c2ec405d95c202fc041808100ba0184314831915ba366c2f285ed15e22b6432e8ad5158215dc1b4894315ca395c415894f11161e944378dcd159238561fa8e149983268466083209caf15dc72b8af89cbf123c2d04e5786d2029405187a5100e21bc3978dcd1ca72b241fa889515a1308e415888692871cf424e85a10db7308c4cd431995c202fc314857d06322bc42f885f715b22b0456a894315ca12742d08999144a26944e986db15f2198c2d646db9046221c3da87d115d2130436d8d4e9c7b041c1b085ad0826345672a834c92870c64578806100ba17c432e85f715822b64570857d01060204314894315f2214c3318c07159231cc5688439020e0d842d68413134e26b450e89c51366252c304834d02960bdc1808d1492870c6457885f71582018402e85f10cba2b6405f86291046222c203894318e62b241ad8dd898e7028c050838118e5250e030805d06322bc42f8865d017e208c44584070bee2b0456c862915a2250c56683611bb2337c5644dd9820e034c17c8e3f069a2f7c4cc4943817e208c445808301020e3c219431995c202fc02e80610c5237643318af912860c6432e4e2f877221ba6ebc6b90dd10d261a4871686332b646eb888710522ba4684831891830d34610834a863302940518e0f10062bb43bf87a50d7e2b9446086e9138e27244e68a25143a27e44fd8a0b133e314c41a8e3f0632397a6ebcad90afa028404f8dd715aa253c71783550fa238f457489d513b2130450e89f9133626ac71f8e530b9538be56a894f106a283c4fc89d91c792346468807e9baf20c42de85f892872b846ec866315f202fc05280a30be6194456a8ac115ea395c44b8ad112861cbc6eb4943906a283c50489f9144a27644a18e2f111a38f63da87d11b9638f2717c407085238bc5664e87820e380e26085ca9bb32b842be8dd915f23a1c4488af50ca22b643148ad51c06282c5048a1d144a266c4d285a10b8e123c24e84c115ca2ba436487a51d231d1437f4e879bb22be405180a106aa391c44a8ad108d20fd4564837315893a061ae8e5f9cbe2b22729c0c501f604fa6ecc0a501463a04729872f1bb13a061ae8ac91cbe395e02e80610cba17cc1b48ac09ca72b842be805d00c220d45048a25134a395c32e85f31ca5395e2be8835141228944d285c7017e2b542be84c11cae2ba4730c829110d395e3da80a501461f446e58ae90982171c4d589f913b21c4439787331cc1342605280a31a1131f63da8802986b32044a1494f8e5e1cdc63e8ae89173006c0b58938916720ac2ee48af8afa16b205fce8715ea3a0461a8add017e197c31488b315e2225c568863d15c215f44a78e57117221342be88af1d21395e5048e569d271cbc41a4e91936227ec304881302960be41808ac919e22b32457c355014a028c6e58805115e1cbc6b54dcb8fa21f2c57486bf15d922be1aa80a501462014401872f0efe20d42d68a0b158222bc1bf8a1b1b962b224a7c84d0cbe029405180a108ce11a4203888508520ee44018acd0efe0c044348a191172253c4d889fb0726181c40982610eba13b435a877d15d93a3e2f8884291673a044118e8715ea02fc2f880bf107e30d456e865f0c7a2b84426857d0e5e1d243a58ac515d22b54572823709821adc38a89d513b222bc45989fd1356204c2e782f9020e2b2469e8ac097c3002c5f088f89867204c12d8c3313f53a0661a80bf010a020431e8692986b02fc2c3867d15f23a1c57a889111262bc456885f1104e20fc3a48d4310861cbc3a58ac515d22b545648355070a2b9411b86b704262b0474080450bbe096c25b8c3499ff209c67f4e8d8d6e38a2745c0ed02913a2648f825e9d0f194405f4e858d7e1c42741c40706953a060408a8100c228f408b801b016e12bc2db4e7f85f20c7a73ec14b0c1139ee20388889c1b12dc7064e75818a39d273cc0e7067539de1c480ed071939d624785b69ce7084c62d4d6d9ada250a738c8351412288e45c89d31bf902fe05f867d144539be3b783b69cdb02940518749100939ae3bf86e69beb16846308998999f034c1914a2395f202fc56c865f0c521a543398ae10aee214c5118af1104e210c41f8ccf15d237d4564874b158a2ba457286b70e5e084c56a8e6998ba399e4e38e65917227ec17c88129cc70be4677c23710261c4c67789fc928f28344a34df586aa34f46a18ac115a22b146fa874b15c937d611b84130e5e214c2bb86b715aa127402285a11332266c51288af128626c44e989170c0e1c4c38a825b0a921f0c25d8df49cbb28a44ebca0d13ad333e4138c6e988b084c18f8cbd18b9288e57c80bf0ce62b844298ad90aee397432f8629014a028c6228ac9112a2b4417c8e63141222e44d889fb1446181c40984ed0d6a39945748e6715da1ae45728745199d399e72e87950f921dd2732c6b50d6e1afc5728aed0f3621bc3ba83e50f6a2b3420c887e9cc739746228ac906ba380e05280a3106a1cbc40387a51c062b92730cccf15c937360698dcd1069311605f867315c22b6472e862915f2214c2bb865f0146028404180811cbe225456883f510de11942348ac50efe1e943ca843b06fe2b94576830b15821ae439f88351412282c45c88af136227ec4cd89c9188a181c62985a31c461ba423783030422) (ReplayFast.packedGroup 6 0x10d2702c2db0509371e32d865900dd349632a865700dd312e035806d07fd30de19c8335032603ca616cc4b159b00c438149c98d6e371a4d0c9c91c0a26846168c37010e022451a8a8d1a4a3854438886f1b7a1dfc3ca87ad1aa606543d28a35002a2aa4112833b05ee2b32724c35f19fb0c04204834a986f209c72489c9186e33f476ac7d91cd93b4e4fe881299fb27244138e491c0a33f40494ea5846e366635f8c1e9b2f08dc60f4ca1808a328269ccd3909cd314e11b8a1b0e2130b64138e49139216f4343858f1116221c6b88d970fb2024c0db81bb0c42189c2f1864b1db9268670288271c9227242de831713421a1c2c7888b110e365c61687d9012606ec75249a19c0a209c67c8c5313422aa44e6c74b192126864138e49139230dc7028cf918a6209c72489c9185a27346cc85e70bde21c443786290f4a2ebc5d18bb116a62e2458585770d7e0bec06989a10b4538164138e4913921f447568c6f0e92222434885d30e56292e0208a4a99f31f2c7364c53904e39244e48ec518a6179c41f8e05139a1cbc1dc83e51dc20be467c8ed298a73b144138e4913923b543bf886d10de18a46cc8ee105f23b4c54c8aa515622a7424e85770b4226864d08c53138a280a76ac8271c92272476a8edf1dc31f6421788889dbf0be45668ed29dab17ac4e64e498d1e309a566cec5155a2a645528ab1153a1ccc5664e0f80820b7412049cd9b3221bc3d287950efe21c431489c9104e31bc41f872f0fd6308c44486870d1e1a4470289cd01262ab454c8aa515122ac45548a9d04261afc2bb8ed8939b101c21582f91c923b144e64e058b0e36f4605c02d006216da4e6ce051c1e084c37489cd13f2267c76a83bb16ca2d846058b5e9dab2d345a58b51181715dc6054e4996a62d9c1dd82fb1c91366673687d90fae1f2c4e488270b7a3b546cc86870b1e192c4458d97012606dc0dd86270bc63b76241850e9b333b544358827139239b43eb87d905f21f2c3e883b91b32019415783f71dba005c5568ab10d7e3b7c554874b1dae20fc2d58da69dbf35f467c4edd904e024c348888b19fb06c40dd8cfc99f3209c01f8043152a2a6467c8a889b333b5443581970c5239b43ec87d70f961f4418b89c907fe36643488093002a28d45568a99154a2a2455882231996340c39d86bf0a6a2a742bb8ed715523b6e1098ed9893a384a76bc74b0e0d366641389c90fae1f6417c87d10772222c226842d108621040498d990bce1d2c5568a9915122a7455486b706b2311276ac8271cda21b43f58c909d43163c3104e6d8cfa308a67cc36b188a33e454e4e499c1e2ebc5d88b8916ce2e8c59282370d7e314c1ab8e489c1f3b1470283591d9e2e2c6228b7a9c0b3b1458e8b2316522b3458f4c738b0e179c2da4acd893a314c3738c111401272641385bd014602940308e571c1e21b44388ae50efe0ee476a8acd13922224736880515d21cbc5628c7315920bec1ac8ece98e7020c0408c73086527263bf8aed0d72209c3e887eb15d2210441f83550bde38141bb8ac115aa1ccc37689c9143a245c7508ac49dab16f40308871077221b43bf8e5715ca383c57686b9104e0f941f58ad115923b543f58841107e0d542f385ef1c0a0ddc56c8ac10dda034c17c89d112820c8276ace5715ca02940518e6d100a2ba43978ac505f20d5c7674ed3812630b4768c69111153b3e1098ec11ce53b3655a80929d9706ec2f14ec9904620ac5ce4ea59d4a178a763c6210c4612242874ec58d6e1ae45dc4e09831218925fece0917fa16b2761cd4704b52fb65f68c5a919b28544664ec1997a0c7a75fc47d0a1d3af63888ce30dcd3aee01681931aa53ae64098bfd0b8d24ce532893316793ade01680310b71393e17d831e9c27168466286ea9bb33a9c2e34a1b983a0d2a02fc05d0c82017431e805e83df208c41f405f95ea018402f80bf014a02843148ad90d6217dc56081ef15a9266e1dc886883df2ba42ba84c11bb22b9405280a30e96201c402877f0f261ed457686bf03de28744d38dfe83df212c4cd8a1b13c227f42d085a310d21d844098499092207bc1488e129bb3127439985a1133628744bf84e7008a2b124d2ca25134a172a458c7c90e45017e03080bf116201743a485bd0106017c54080850f9237624ceca0d1339376636888250e46134c00e85950a161df43138283075a2082458c7491162301e412883e9163018445889d9180d272e50689ca980f20944208af500c2017405280a30c5220143e88af90c7a17dc56c8ac1180e0d54449887d15a20e046ec8ac8980f15d46038ac911260e0456848b18e8e22c457249859c9e26126cdc21318c901860308af1017e366a723c7730c4d2606506898080c32b744ec80611c8e2be275ac6bf0f6e37f26e9c33b15912766320805c929b25b44a64061905601742c780bf014a02840408a81010a01843588c230bda1ed43e88dcb0f962b545608ae90e6e374c50789f913b21c4425b85e3022e006c05e89389d6720b400d84cf022e178a758c7b50eed3abe10983229d5b1f447304eab89823aa62e387111d4f306c4d54c818e22274e64089d29d4b135400d801d090e3a8e18a882098df20946374ea1846e011412d4983941e01144fc898309cd3a7e18581229d3b12dc2e34e9b9ade168274cc82b0bb13a5e18788209d2b14343bd4e578f4a)) (q (ReplayFast.packedGroup 6 0xcb61968ae49ebb3b147adc7810dcd3d664ff89c11eaf1ae43734acd805e2b32746cbb7165e3a345df4f55805e00b419c4f538db20c344104f51909e21245ae4f4f8b161b5c4104ed3837a0472767c337067a0c34112404d813e0132759c35f06c22bea6d2c00d001e0c5255ec10716112ae62db81950b652ad6187858d10412ac6426884f16a12ab61508776952b00641878a94955301ac0b64aa5805e00b419e4aa18086010439645c392e21c542e1834e953b1c1453ac1f714e92a661098c66952b039c548c339066e0abc1124a8d8b12142c2818611095e16ca544c2fb06d62a16109831e9503142c2464a7f8eea0a9c3be4a758546088a51acbd10d9612ac28687749463084462d4a258e6a3b3a50ec6d31b49285e2c88eb2942b017c436401f94ba007a506ca591419281e5288a06940b29d45024a0394e2280a500ca79140127fe53689fe93f729544fd49f9949227e24faca4113e9271653489c4938329944e049b7948a26da4d9ca4d136526c653089b0812728f404949ad947a26b24c7ca3b131d00f6015803c806728cc019496180422582026c02b0099012604b8048808f025c023404b812e012a024c0350091011e01a8046809700d40254093946a024a00bc0170125005600a80928027004c049401f9542007a506ca9d003d281e54a801e940b2ae400f4a03956a007a500cabd003d27fe558801e93f72a6400f49f9951a007a4faca85003d2716556801e93832aa400f49b79512007a4d9ca91003d26c6552801e935b2a0400f498f94fe007a044c089003d021e043801e8087010c00f40418082007a01ec03d003d00ce019801e92c328c400f408b8116007a01fc03f003d016e4b0805a8017258400548a9938222a203fc9f500fd22ae4fa88aa914b27d4452490d93ea2432451ca071145242e503890a91cb281c47248dd940e237245fca07117d262650b89889247285c4914909942e24224afca1512bd248650a892091c328544704901941a24024b8ca1d1da507ce50e81f2816b287405a496f943a26ca4a8ca1d12a123de51288f68aa328942a848cb944a232a4b6ca251361234e4b688d292af25b44ab48ef92da23ba46bc9c511ad231e4e288c6925727144db4905938a26b223cc9f908f10b364fc82cc9027281440949039406204a480c9ff102523de4fd881291b328044094551931e154223cc96f08f1235e4b88478859b24ac16641f3920607ca469c90503e5232e48081f2835723dc0d540b591ae02d2463c8d9016901fe469807e80b7232c02d48c5918a016a455c8c700b5002e455800a915322a400548a5914a002a451c8a30015312636c8c488c03212c3004dc590b2371262ac03118a931163a08c449d7b1adc75e49c98e6627226d2c0171b49308601b8c20983300e460c4d35814234d26e6c3751b993ace00b8eb29173165c45c4cd79056335a6d5c0431b553cbe3658f2e92671e944994d1d8d7e3472682c8291a0939ce39a8e729b671b546d9410f806e043a175c09b05d5311e3688c46839702640e541c98132072206cc02501b1036e01280da842f009c10b4219804e086211ec0390479131e01d84c6899300ec26444a38052128a250c029094101260118048808f008c023456b813a15aa025c0230095035e01280d69883212c6204437904e10da7a6c3811a7535960218d649b4f00c46d34d9f8062367a6dcc03f1b71134e02184d289af010c26b44d98086136226ac04309a912c601884b0809b00f402640f1805a03c207ac02d01e903ce01680f281ef00b407b42f581460bd20efc0a103bd313e1468c4e987b010c61e4117807e045a08dc03f0235046601f8118848b010412242418082090208ec03f023912b601884ac81f300b407c4229805e08a2121c0410485091e0208246896700c425944af806212ba25ac031096908960178224844f00bc1134223805e088a77ec02d1df93afe2948ebe9b8300c46e04f4b80da10127a4c5090c3d3d1e268872c9e8b07743594c8b8d5e1aa40ee85f893fb28744fe8c8a9e8719ec3584f418f2a21ba79fc8010ab2201a79ec35b181d3cee1f28cb493cb27e44f24d75905a35d249dca0d12753ce6416882093c328744f04f37830a118a79ac82911113cce41188889e6309c41714f2f8f3a1dd429486fe9e5b06e41d84f2b8afa2e12794c5710d5d34d64378d3510e13c9e3cb879900dd2336466807e9e4b13f43ba4f23854e0a12790c82911153b9e2608ee69d0b13047424f1f8cbe2232165c2cb05920d2a78ec0cf07b20c8278dc18306413c660fb83ae9193016c4e088c89e2f198c2be85c69e2b20343734f13903e0ec2788c6a7100d3c3e400853310093c3641188409e1706cc2334f0985f2041c1ad834f1caa1732783c1db08c93c1635b8b88913f227c0054c87990e0eba781c2bd05760d2a780c0c5064125ce50b89729dff0f944374efd8172061c07b4efb83fe07f41d74ef9903a1b2c3678285075d3bde0838b049deb0a8c1d74ef384721b0c3894ef198ee17742c9816e9ddf0a041d745db902e176a776c82710893bae0ea816903813b9e77387109dd315f45c34ee7901a172a772c3b7075e06245fb4ee38efe1dda2e2c5c5069d35763d48d5c92ef28544bb4edf860210641ca4edd8b12191c4388dbf18a3187c1598189186201ba21bc1bb037e314221ac437011a) (ReplayFast.packedGroup 6 0x1aca890c7a510d9447e1798464a23b15dc304511b816e03c288cc2f3100531e663c8320a22f0794147826c98bf034c0944023804a008c62f8c8520d228fa88ac12b222723bc4d7511183d6095a887c5a5221b3324481510b83ba1ab2884c36d1b91441e2ba8b1ea20b31cc2db864f220711ec25751018b1218f42da50ff8aea40d60699034a1fb3a1452a48d591aa19ba634c82518d143ee241855b09a543e632b8870a1ef193c25750df9986169250ac9430f3628527cacf950cae437a87acc1111b143ce109825aa1e3034c6c140618142029403086ae945f1ebc51750efa066084c57150db8932138a4a1d0db0d961e6c01780310e0902fe05f8942a1db00b40188a590ca216ea05fc0a1014a02fc35950eb8ca243a62c385b4a1bf3e545fa83f71a4936be2bb82fb019a054c4634a619b5e003453086410b1e437c31081d502d9439e3288870a1cb00ec01b85caa1c72334024c8bb0091438612f825b05760baa86fc6410ce61ab286ec5690d65417617d83c520b9436e64e83f91b5943660ea8464a1af1c4440685c6a1ab20943a48844857f0afc164825ca1a7097412d829505d543461848394a19f08dc7c550cd8d8608c438950a5a14a1dda865c47d219314a425750c797a212b2862c5770b41430e36288a2a18312e485b50bf8152043a15ec2bd04b941be0f8906ea17b14a431250bb895a1c1285cc3711b9142de2bf85c6a16b359c4be50b38f1a37ba858c57d12e13bb62f78eeca15f15d42e350ad86e237dc7e488a0a157156c2875099a132187a854c7930dfd429e53a877aa14b29d43804e5b8e8a1b2472d50a397821ae45d950a18db2208284fc2610725427602284e6a13706e406150998372189284bc187017203c284ac1870b71424e7dc8ba49e370bec78d50918f3621ca78dc3c51e35423e25b84e8a11b081c1914df785f60f146fb508b84c21dda20dc41d08362f5a844c78d14613ed61808fb4a10f126427550859592004c00b801513f1420e2c385b6a10313dc4c6805b14f6002a83fc1a30162055a83ec1a7034204aa4dcc6b70e6a1baa31cc639115626e283dc35b15f541e600a89b6a0ef00545015075928a25441ca5073815216042e450718f6e2eea837c75704d941b6012802300aa04a2835cb8f0b1216d2834c93f1a5204a2833ce4f1f9241961038be4a0c712a42d9506198d6417e78085b4a0bb0354192505b8af603342d150599836236282bc6b7188941562a685c6a0a71e343c58be4a08f23348238bd6a0a32094396504f8d722d02826c0d10259412e438886f0f62277a824c6b718b9411e6f78495113d411635e86bb113d410e2bc857b113d41062478702a07f1b2c380501d83fa0a0a6c2d01d0f42361281ec575174140ee6608e3ea07323dc4e386e8a06f30443745035893a1692819c0970136097a818caf114e2362a817c49d0e8216844068c5ca05b0afc1648256a05711cc4b844958af212542d048e5869a0b2c472810ea053168435a848f0e09409e2b988f6a04b127437750238d722e6a810c49d0b51407e2f78a40a03b19346c3501b94ba290480cc38519cf209c67350178f4a299280ac5790d8a2402809c6d904ee1dda808c5750b91403e17d83c5201b0354190500b83661192804c01700260102803c04504b93f2e38186ff03ea3f2a7ffc6c90f263ffa802c6cb0f3e1c12801c04509d540063648fff8e8a1c027f0c2130d6e39cc3e18fe09ffb084c3774c5190e221b462886209dbb375c5c64e098c8e21c443682b30b123adc76e8e090f361ebc0378189032618942dc8ffb8aba3afa704c64710e221b415985891d6e3b74704819300de30c431280b91ec1382615985890c8e3adc2dc8537095e01bc23e8e089ff31b043618bd89fef18ac7c94ff586e63f2617d8fc89fe70c8c2cfc80d0b3e1baa7f8c207041e38927f7ccbd06453fb62bc857b17d13fae3a08c5c9fd3034c57d4fe781f6349a7f2cfd512e23f8e2c288a29fc31bac5eb852311411e463c8805b13dd07ce13481f29fbf179c65c4fdd95ce2aac4614fdb842639d27ecc74316f139d669b8c6b0dd639d41914fd7818a16da7eac6c51fa7160c4b84fd1846a08c45ec4fcf8bd216ca7e6c7030dfe3f2e15882229f930f0c7e3c20f063d3f162c2858302a22f627e1c953136a37141c94fc184823efe00e81f518593ef6365879b0e0221b443782af1b8d3eee3a587009f7310646044fb7870a211a7dac41906993ece2b184d29f631b243a388250e453ebe2c584a909193eb636486fe91bf036445288de9f5716b458a4fa982a62f927d3c79510d93e962fa8f9a9f470be44b84ae195c2005c009801513613e86251800b12e93e7e4a6834a9f3b0bec4b84f9b870a210a7ccc85510b62eb27cbc54917ad3e56436887107f21e82472c8e511a13e4e24f85a09f2313dc451898a9f1f0d9c1ae8b1695130eec5444f8d90aa214c5a84f8b86020d2a7c4c2730ef13e1e7b484870bbd3e161408ee49f07041c2e64f8186d20d9c57d4f7f837205ba7bec37d008a097a7bdcbb71ef31cfc5974f779aba01bc25587049eeb0b6c16f82029ee70a0479387769ee33c9c3ba4f6f812215747b6c77d14fe0a0a7b5c84f10962d5a7b4c043007e177a7b3c1bd02353d96426884b174d23b635f88ec9ebf3d7c7b1cbc50f022eda7b0c1b902d93d7e5e28f57176d)))) (q (q (q (ReplayFast.packedGroup 6 0xbdc008800f001a0c5c6e883150cbe30bc8ca89b10cc629e26e8c57501a637442d6518986aa003c006801110d621c419489f905ee0ee48c48a65136e21b43bf8a2514d245dc8cfc387217717dc637486b8022003c00689fb0ca2296452e800d0022003c32089b110d6462453283550aea18a440c82f7093a16844cc8bdf1ace42ec41f85f70d2a27d42d6866314f2222c2038c0ea17729743288a592312299431490bb0cbe467a85dc86b107a1cbc3148a5d0ca229640068011001e19044d8918914ca206485d91a398de29a285dc575093a16844cc8c610d6e130445a87110cc61ed44438a7890d729743288a590aea0034008800f0c8226c4314881905ee2074033802f1082210c2fb869513ea29548d18a6521761d1c435879b138a2a9453689f910ae1afc8868de4a3472064420919f0cc629e48ca871ea343084c4db519f916a462a8ced0172175466e3cd90baa33308dc4db5197812210ca8cac819111630ec170843123271f5c04951918982314a8c7c4291115463638a81051fa1462e3a48a68a3132074018802f230f1d2c3814cc3998616828c2c011001e00343a489c5136e415c52a518380ca018c185838308022a928c0c49f092e2f928bfd17710e145f635f8ea8a2f71574312517994920c2c4d95177801e00341fa83e5062943f640f85e718151c7e6d28a4d05ee0044007800d154a0fd4528840906c21c7c32f8e091342007a704ca3d0022003c0068107069a252c48285ad202215f45068e0913611c7e6d28aa507ea294452684091032210417b881f0022003c0068c3b11160b84219808f037643f400f85e30e3e135287ecc3b0f6a0d843978011001e0034083834d1292306c7568d71138a43f4536517583be1a740d8888aa1d31794874479f842a375a3cec79f0f3a01ba8b9c2370d820d3c08588a2a2e30e0c8b7c0ed066d438e03580690f65431e2e58ea79d4e1c5282fc4c10e76011438a8ceb99d613a2222c237020e130439d80451bfe26ac4d7891b11de253412e812b088a0d427dec4c3098a2f626dec3fb07fa01ba4c2c825177e209c5d0883910760d546de848f130a2cbc11b8fbd21c62edc82f8b829ab321bc4368701032e356282fcb93091e130439d905f0e2a1c5c35f87b5178a3cbc3cd90c6a0bf15d44ea89db197e327c482916e9f7b2efc5978237091e0be457c8a7920be2eb42be90e3176e3ef45e28b830d7e215c260873b12e2275438a44419332268c5ef88ef069a110409350a587da0fbc852515d869a456e4a68812a14b371c037853710d9417e704864710e221b41f683ef0a6e01ba4c2d05f214a26145c150a5862e0e1a82fc81522ba2edc41c905f0efe1c041028bcb05f20c5c4128bbf10320d541c28b2f14ea2dc411b83d1063e24dc5ef834b080e10245ae83b7075e0abc8ad505fa2ba2edc5e58dbd091e0be418b8825177e209c5d088391076205c40a8355170613044c28b71165e08dc39d90a513aa276c65f905f193e24145c9857522df38ac27185c70c52455e2b4865f0d51429638b87150f6a1afc5e287932149417e1e88d0118d6455c82f4985904e2e844128bbf098236f424782f906aa0e1458a8b2f020e08dc39d8045069e2614273516d83b21aca8b5c57501a645a666085a4a2bb36f42478825104e2e841aa90e2a2af18a4434884d0c7a2eb2871cbbf0d6e1b7417c8af715762cbc11b82130e6a26e44e389d118c22f7c48f8e8d0e260d3c12d84c1098a0b2c086810721c536f617c8317104a2efc41c8819102a0d546de8bcb22ae0e145978b71046e45741e8831f127a24dc48d8c1b17be0d2c203840916ba45a45db86b7144a1cd43bf82570e260b943da8800a2d31c0c7e6821d14ea0ebc1db915b831210126dec2f9104a2efc4138ba1107220541aa8b2f046e36f45ae915b0efe1e945db8a251ce60eec4e38b7117be0e141a781071629459e4ea8712a2b72cbc8ae8bbf05f221bc37f83b9176e0c7c39a893d1836456c7464dbd95f229e46de886f10da0fb46924dbd965e0be44128bbf06aa2be453c877f1b7a0ee41f78a25145e2eda6dec815107220944138ba110322be453c887122ce36f45c951678c521dfc2ba82f9062e2efc57c8a79165e459c5db86b71ce6271c4e788f7199230345c151678e0628bc53a916583160ed28aec205042645728b1c34d180330044a2515d8e062eda8abc81710762c548ab88271742041c17c8825177e0d548ae893717be0d3c11b8b2ea2c32dc42048b5ca2bf20641d883b7054a10128aec2f9107220541aa8323040a1c0c5db8213165d456e2608b82a2b30ec415283b6a2af031406985b7172509ae16081eb04d5455669083b505b23c8a8a9c34d058e104446651518dd2453e407831e951b1624880863d212e18845468624a29b06cc0ef514b893a15dc8a4d0f50dcd22c636888b0a28f1af417e89709b5736ac2ec514597be23dc1a6834b0d8203fc0818c18a2870f1c31691418642330c2d1513f86fe34ea89ec1b5022d0b1e1a682c7069d44ee2bf84b90b9544e606382ff0641342e2da85b7032e342a89bc6f90df614ea7b6c81d1ed944d600a8017007d44ce0ee8148a2631f24392512f840a319a896c02d006216ea6bdc56f1af544ae2ef85611ac944a62558e90a24f027404b84eb15a53b763bf87951db944963318b969ab723dc6ad51238ae2) (ReplayFast.packedGroup 6 0xb440f86510b711c7e38f8819235e46ac8da8031005a207c0068011001e2a9450685b9181620643eb8e3a954b1c7c40c8aa5195a29e48dd8da51112222c3ec87d70fde3c2c0494da5885236928ddd1bf103a00c4017870514ca003c00680110e3e27e418a8a0306ba46ec008800f001a0c5450182f7106a282c6358c2f063d46fe6568a79154a003c00680110e3e27e440c83b910de28141e389b308523b84444888b08c61f5c0d98092995b46ec008800f001a0c54501871f13f20bdc40e8031005e224450289b706e632b4382886f14ca0ee410991bd98f60c7a656c011001e003418a8a030efe1e54536901706e6084c35c8cad0dd146ee008800f001a0c54501881d0e5e2b3453291b78e7e2912552c011001e003418a8a030e3e27e45288aa507720f441dd8a05136646dc8dcc89514f146a60df91a8a36f21bc3ca881900ca003c77082852366024c218888b235306e41d94aa58022003c006831514061c7c4fc8a5106de20648d48a79235e2a9452091b1236646d60498ee11b4946ce3408c26a36300b401581d3037604fa8d7c8191112222c3ec87d7235b1a0c0494aa5801e003400889f910320bdc5528887184e1f6404991ab88623692552c65f0cfa374452e471f8e3e29e45529192a3530044007800d062a469e44a8a02954b1c7c53c8011001e003418a8a03154a0fd48d0c8911409464e008800f001a0c54501918b912a294238fc71f0cfa1c7c0088819103e222c44387d10fb21f5c04981bb230b13542f1471f8e3e0044007800d062a280c55283b90616293440c82f7103e28ec519802d005600840338a5d230a222c44387d10fb21f5c3e589c5012629b4287819b085a06c40dd81b710b2189c528813f13620d8c4fa857d020e0d344a2894b12a224141c983950b9609a413381531f79461652e871f005a00ac006865f1da634cc52081450d3a04fa87ec7d9232534ce008800f001a0c5450182f7103e00c4016810706d20d344a589050b5a40445fec57d141a26c4511c63d0b711c7e1858a4d0022003c0068819005a00ac203841914f2222444587d10fb21f5c3e5865f138a024c53686910d1a06cc0de86bf14ba26c409f857d17fa27d218ac819062a1c7c524830b149a288c203841914f2222444587d90fae1a440494a2394461c7c524830b149a0c5487e8a5910320044007800d1082210c397874b0e9217bc52a89b714ca27144fa83651a65460e2f58d4294470c542f58a22a2ef1c8c80dc7290faa0902511c71f14920c2c526838114a21024008800f001a26dc1c189f506aa0c5487e8a5914461cbc3a5874914aa29944e28d33808a127463ec6b7046e3e2c4a289491a6e246c6bb8c1b0dce097427587130efe2a16172856918f9288e40c883e90d71aec35e8be88e3f206438f8c9106291c7e38f83150b7a288c80d8d3314aa0c5487e8a590b7a288c80d80d3093a1cbc006800f002221ac50282f7150a30bc80f50dfa2ee21ba80fc49d18ba0c8c40690de9447295418a90fd14b21274397800d001e00444358a0505ee294480f89a1232a1d2453c83b9138a26dc43786b704261e544dc8a6d138e1edc511501f862a20641aa836d203e210a696ccc10b512a1617b89cf13a233244a083211a5a16a2435c011001e00344fd831521fa29648c58a65093a21ac542872f0b7a0bdc008800f001a46141e88a072036034c4db91830426219c7f786eea30b0c5487e8a59231629944358a8505ee4612760cec11ff9462e3a58a849b57206440f867d1b55460e24e85a9134625048c14d3386e22912542c8191a662a1449e893f182233248c58a45103a2b34532831521fa296452a849d04263644375880d0b49462e18a90fd14b220640698a410bde20fa542c81d159a299418a90fd14b2206417b8011001e00348c580d3148217bc422838514a226dc1e88a84a31720745668a6505ee460e1918c2f8426291218ac2f70022003c0068a5d185e462c52c8575230627e418a89f501a6469c5328a55093a16944d1894123420c8a8d3c00f001a00448c189f92316296418a89f501a629742ba8c2f103a00c401787030e8e29544e289b7008a13040838dff2227444c09451898ad2197c31481c30d5d41a68348322862b003c0068011230627e48c58a59185e0c54502881905ee17dc8c4838514a20f448d2c83f232b1d2c8c28a64a31317dc40c8842a3070c54016802b231229042fb9183070644ca8c4d18b231229628c5c81f0be2302a8c4c2f714ba041c617830b149a462c1c08a5108120d344a58905129a0044007800d136e0c54502884f103215d440985cb096e465441f918914ca1d1c52a844513894626008800f001a46244fd51958022003c00689b7185e297440c881d107a2b3452a8a65088a1ae453489ff0e461ca43ef8240a31700340078011062a28141858a4d109e297440c82f71082210c2f88a5914aa1c7c8c4c57523161adc2608c57920624146ff4c2f801a003c008831510320194031835510d629241858aa50802350c2fb89f506ca2912435c35510320d6c62b8a40862b297440c8011001e00344359189108617dc18a89f48e3f1d2c532431590e20ee417b881f0022003c006810722ee29441b0831514920c2c526871f081229e4704834d0cc6215432f894513622544310814b1dbd0c568bb8a5106c20ee440f8eb714b2)) (q (ReplayFast.packedGroup 6 0x25c466489411416169419186e3106930be2c485b892bb0f74455895c94c32ff4526917f14c230bc5208a790022003c0068a03140a46e44fc835d23b647844a68a13136e364441a51e183ba003c0068011237227e41ae885508320c0451d8a33005a00ac010834d069603ec0a08a550bda26dc52e8d91045e08cc2ba810d021620d45058a0912e232c46b391e110fe171c2a684b917b1478651d8a330022003c010800d0cc619ac4d88bd70c82411480b886ca3b70034008800f141a17cc8764c2f8022003c0068a03140a29e420c830106d230bc50690ed0ca2179475b8a5d0ae6162408389b1069a4666331894b120a16b2617ca79001a003c0088a0514060da48dc89f908320c0401780d323b60d2c6178a650f4a40048cc89c4a3b7251465f8c6b23b530be617832318d6282c8db883494c30034007801122fe28145fe8a6114f1477e2f391dd8b0e302a8ebc6b71d712986007800d002246e44fc8a4d10aa106418091cd239e29848ee85eb0bee475c52e89f51362041c0698e33069a0ee460051dd801e003400891b913f2473c8e6913313ea034c50a890311ee332449b91db86420ee486f8870942b003c006801123b227fc50a8a650d6e468a8ecc6b90d7e29946348a68a3af293420c83010022003c00685eb0bee29744fa86631c1144ce1c2913294c3473c008800f001a15d42bb801f136217ac3398a60a39f0044007800d141a17c4876517f949a2ff48e78a4923ae45fc53851d797fa224453c51cf94f20044007800d239e47564488a02a39f47341e38a7908320c04008800f001a473c2f585f10bee297452c89f5020e034c8b151cfa39a29e442a84190602473c008800f001a26dc1c289f5239a0c048ea8011001e00344db91cd062e0c040188cbb107e297440a81071f9a0d34532894518d62a628eac3c7006200b4008800f001a1d2c8ca874914ca28344e28a990b6e1adc8138936a39f0f1c018802d0022003c0068847232a28342db8817108544ce016802b22654736016802b06aa0d6c1ae8a4114e23b462fb913297fb3b448e78bfca3570ce4226833a89eb11bc27a4bfd801a003c0088bfd1da23ccc50191ab111220a441591c1138a297441a8a091ace197c008800f001a19dc8e651d3929a0d3a8e8c1071a2b34542d651cf885610b43408092a39b26c42be8dd513f53b465fe8011001e003476889f905f222342038c3b110e280c41491ab2382271441a8a0917be470c1a551438aee450a8e5c38518b1464e40b88869da30c54016802f06720cec226888c97fb0c540168011001e003401790fd085a2ff48c98a031da22924691868314ba222c41491c123560ce419d89c506fe0f7c4db89f5149a08dc0838301106a47165048bdf069d3b46008800f001a43f421691c5003e20ac76851c99b1a29a28e0c011001e003440a8829238227128e3c7110e2e1b0461051c5a1fa2ff4008800f001a464c501842d0f6a1a0c4458815105227148e0835d106a283c60d8a5509821c5c8e1c23714894706018802f0e5e1cc43818a64a37f1a0c4455193885a0044007800d1046222c32f8691037a06cc52e919313ea16b44d7894d020e0044007800d22fe27e417c835b069e291411b87d114d1464e016802b070a04fa8a1c0d3228545fe18a802d005e464a5fed0fd17fa45fc8ddc42d11152ff62b98031005a0044007800d105629742ba8bfca2ff0044007800d0d1a1a448bf51af91ee2822566c011001e00342bb85751599307e11b91af183d46e618a802d005e46d61fa833aa3570c541aa835d235546be18a835506b246ae7aa8a48a3270e0419c517f936215f452e517987be0eba86fc011001e00343148641136215dc2d150b18a3614747154f0b8022003c00686b90d6e27fc3ed8a68995b15dc6e64acd803e1a1c4d8471f903210a41cdc67711150ca613f8776862b1c7c1aa8011001e003418a8a032162299419491b721bd0ca650590b114ca2b3440c8f0b14f2221c6568a510022003c006831514060bdc44b8329140a1e5433e867714da29744d886b90735437e008800f001a0c5441a8a02a16332b45288011001e003418a8a03103a00c401787050f4a3f9644b8a049e1732b48c94da588260d2a566ccad14a20044007800d062a280c8dc871f06aa2b34194439b90ae42c2194ccad14a21c7c008800f001a0c54501806500c6225c502886f235e0ca41cd83fe959b1f643eb809303361f2c5368011001a003c3e889c5062a280c3da881d0efe1fac5668a650e6220d45058d371eb2316c4db8da5042621648bc4da58022003c0068315140620745668a650e621afc41a8a0f18361c4c5058d3718b6078c38889e105ee28ec51980211b4a1d843af84710582151428b8bd711a226247f284f49b4b0044007800d062a280c40e8acd14ca1cc4699c2f717a532b638f8cad14f234cc3ec87d7012610b48d74d3390320044007800d110e222432f81bf080e3694215837f012627d43478d3314b938ee5ef8c08995b0044007800d062a280c8d0917f195a0044007800d062a280c17b8891140a19443208a59136215dc71d8a6d21be1dfc3d28a650d7223dc4e38de113f538ee3ca90de995b0044007800d10a2212442a89ff140a2a964d987951dfd1b7e65f89710dbe168238fc011001e003418a8a030e3e29e48d0800f002200345528a0d0062) (ReplayFast.packedGroup 6 0x29a441488bd039223ec47e88bf19b922f6008800f001a112c1dd84431365082e17c8357082204341a64021942a29441ab82f914462964008800f001a280c1268a411a56363c41a8a0b18d60f3c5048d67141e35dc52a8575062e28ec519802d0056082c45e8bd7097a171c2e5854101f6042c27184e9093212440238389027e1a8c0108f3b063d008651d8a3300424036107906484172854528835705f2288c52c8011001e0034501824d1b1e20d45058c6b079e28246b38a0f1aee29542ba8a3b1466008466e88bb117e233425e85c70b96150408584e309321244462889f079a082c18f43cf879e403266ec835141632fc51d8011001e0084006908707720f441e68a0519ba22826c7ca55006200bc397873d0e6e363a843c8351416283c6358d7706420c7c0668a3b146600848ab889f040e082c0239086a2af28ec0108491097238ac27184e70a3a479402351338022003c006916699bb126466e8e2aa25b19ac25e85c6a10f228485890869a570c5c50a824d148216f41c48d2aa1bf20d47288dd49d6f0ec44d94c0b9412359c5078d77098237548ab84e2944709345208011001e00342cd85f323b62814896863d136221342be8c0b225a18a450a8a5107a20be41ab80310022003c006802f1036225c5388a23063e26dc109918714c934ae016802b001a05140a48d15835e0472511c0310022003c006802f126e24ec47b8a1f10d21dfc3828c6f0883299435b89c4849b0034008800f142a29441ab84411406093431482f9062e29440328063006200b4008800f001a225444b8a79140a34ac43883ff0886205c8e085b914b2034c63c8834888746cc7708093086246fa126c011001e00342208a03142a0be45288357144629640698d15136215dc6e685a31332268c5ef894106420c8c221834b049a291268ac00d001e004450a8a5106ae0be42208a031446296444b8a05062e01940318641112a29e433b8e3307720ffc660801f0b1e348c1cf862094470044007800d006200b468a89b10b12288a68ac011001e00342208a03023e0c5c50a8a511a2a104c53c90df0cbe3ada86fca1514a234542098a79001a004400784091366101c2208a03023e0c5c75b85fb0022003c00682f9062a018c340867d0d063dfc0498a5d076e15f416d827f0b5a3cd45368905138a215c35f89029a2b0be450a8a5106ae44cc8b58a7921be19f452e81070afa34528b5c011001e00342209167940628548c551338022003c006865f21be29e4331801f0bca477286fc011001e00342208a03023e0c5c50a8a511d6f3f942cd806500c619448768eb710e2205c8c983ff22ea222c357842f08623c262ac809297fb3dfc04982db076d110617c8a1514a20d5c008800f001a2ff452e81071e12473c2208e0113f511065fe8a5d1e12473c069810705f22854528835720a6110486f4f0997fa297408382f9142a29441ab8011001e003450283d11e1217c452c8a551c03034c2ba916b064224dc49f8d671a523802784ca1514a200340078011140a0f4418b8bfd14ba047c17c8357006200b48998629198228342db88171e1133060698cc11bc944ce50a8a5107a22ff452e810705f20d5c018802d0b7629640698dd10642197c49f8d29024e070c35650538022003c0068f3b87720f444388a049e1328545f04e2f85f20d5c8d24bfd8bd6209c08f8a15062e2f861c3884294c31dfc7174a158022003c006802f17fa29e45308f3b14e23d344fc82f917c228141f288710c5247348e78e33234226c44fa88530aee034c721801f0bd6285447b89b7126e0c8c10991e29c8715dc6f286631c852f86007800d002200bc5308f3b14e23d344fc8bfd14f23c24506884905f210f45198031005a00440078021001a47342f891330b6e44b488089f50ae6161c31489b114ba198c08389b714aa01142d689a7135e31ac4b7897111de253478e86090c0e04a4095917f069e11dc05581cb045e2f82784c00f001a00440178a611e7629c47a689f917fa29e4424885d05f2414c53291e713ea0d6c0698a551e12197c8b38747136e2714022823723da03ec083801f0bd6209c031801100ce17742f08db509aa155435451ed825238741a751678b3600c4008800f001a00bc6c68c2d1976271435a86cb14ba29b42ba89b70f6e25c46c8823722cd3c2652a80310022003c006802f136e1d2c6c68cbb138a297411b84c11e1147ae3818815107d47a62ad85e2a3cf3cec8d08a70a0a7003c0068011005e298479d8a711e9a27e417c905313a225044db835904260c8c06991a11481414e007800d002200bc5308f3b14e23d344fc8a5520a629128d0c5f72265414e24e82f9147628cc010835904261d0462e901f1ffa1af435d80d5019a414a80fc2130e82407a79dca61062a00b40178f3b14920f7c19d4f3b94c22ff453c8011001e003479d91a0a3cb083c45051e18f7a23328e4c031005e1cbc39c91c89e770044007800d136e478479d8a64a3c7405c43751e186ba0be41c7843d0022003c006873f0426224450283e523c2256441a8a0b1a6e31ac191831f03020f7414f879f1e8227fa8f0c35d05f200340078011140a1cfc41a8a0b23c2084c51980211a6e31ac7fe86e9064611cc35e8be9018e03348ed8a40a3c300340078011140a1dfc43751b9815605528bfc42102060d32371c9031026))) (q (q (ReplayFast.packedGroup 6 0x127484e4a41941634dc62e4031808a00c250ac3d9019e0c9a032c57d00c91a56109901f101e31720f1c4930d761baa049c64110d9019633185c880c715bc3ff40318976139a017c57512e100b62ba85ca8043187c2b28774802304b427481c31965003e0f681e3063d00365228011001e00340168a03004229240498a65239201940318a1514a200c40178897112a281453c8bfd0f4a2934382900110da0c0435a8815138a1a5444387b5183d024e0328011001e00340168a0314d200845248a1514a2225c44a8a0514f22ff4526830114aa29048ed89b71b1e20d45058a0901262f7c86789c494ab0084524800d001e00440168a03142a294444b8a0517fa2934180889514f201945348a550e7a20d45048bdf069a03ec083801f0cfa20ac7568c2323661f2c78584d514da178c42c9026947b0d34499ce550b9520ee182857b12e1110e29f856a862b12445f240658022003c0068064805b0044006800f0042292418a802d005e0ce41c189f5136e0cec5348a1514a228f441d8a7908263adc50283eb149a0c042218a5d020e38241a68663128a473c4d88d3714aa3644320886d0efe24cc3ca87a5093a3d6275bca151126294252cc1b9076d20ee008800d001e018c41d85eb003d20ee008800d001e20ec4e2802114920c54016802f06720e0c4fa89b700c629a450a8a510be2296452a8575088920ee008800d001e00845248315005a00bc19c838313ea26dc031883d107629a40188d8d0fa229942218a5d020e29c42f88a5914aa364424e8deb06a208ac39584d31c5f1a044434deb808a25144a4894b197e35dc69489051c56400c0959189202134ae0e18dea94e3101c68244438bd6018e0108a49142a2944008800f001a018c18089b317fa2814449889714f229c4411844297fb0c54016802f159b0fac19d40638022003c006806300cb01945018a1514a210244d9802114920c54016802f06760fac7f24441909627f2032ca1514a2104c53c882317f9018e0108a49142a294418a806500c600b4008800f001a00bc19d8d2b14e226dc5668a050802224c53c8c6f088236444118ee1138a299435b8c1f0f6a30ec34091ac959b34ac53891cf0042292418a802d005e29a419d83eb149a0044006800f06720e0c4fa89b718de11046c889c514ca08dc35b834b183e25144a4894b0f6a306c4828acd14f223b442a89ff12e21e542bb886d0c8226c2566c9a11876297432f8acd0b5934ae0108a49062a00b40178a69067628545288a3d00620044007800d112e281469588350e5e46dc53289330e0d34ae5348a1514a200340078011112e2814876889514f2282c5048bdf0696024c8e189c48127166c18a8011001a3ab4414867d0cee2b34049859912e21ad44104a698042292418a83551ea91106018802f0e9647aa126c5770c5a168a033c3cd1f8d00ae2f490828043093452082f9142a29441ab8011001e0034010801f0bda00ac50283d100ce29e4415889714e2477c8d28a5880cf2854528800d001e004445e802b80ce29e40068011001e008400f802b0ce626c4429824d1482476c2bb8a1514a2104c2f682f906ae2254538882718de11044db89c51447204c38dc2371f3d00ae50a8a5100ce29e40068011001e008400f802b104e469a015ca1514a2019c53c8413049a29040068011001e008400f85ed05f20d5c01580fb069a252460d8a230bb212dc38d89c5234e0c54008800f001a20fc41089b70e5e1ad4714471b862a2254538883f0e362082511c2f900ce29e450a8a5106ae104c01580fb069a25141268a41001a00440078021003e17b42b9858f1362214c4b884418022003c006889514e220fc637874b088100ae0338a79049a29048ed800d0022003c010801f0bda0be450a8a5106ae0c54031802d0056050463b85e103a605bc5118439112a29c441f919507720eec75b4a2380ce29e40068011001e2854528824d1482008400f85ed1446469a489c9130479288e0488011144528ce13f877c944731bc26a48b785c210e2033c24d14820034008800f0042007c2f6882b0cfa221c44582e100ce22dc09881151e121ac245bc5ed147a00b401581410bc2074c61e4067849a29048d890fc8043093452082f90022003c033800d005e288c01085f7136e22dc53c882314662ff4695888714d21ad478591d914ca466c4ff4d2b85f209345208021001a16f42fb88b714f2208c41f8a2314b228545288357005a00ac76981410d32414c8ca4bfd942a294418a80630022003c00684070812222c44489b30d021a0c33b8bfc81270c540318011001e003434086830cee3dfc04989b110ae216c4ff89b319bb09fc21783b694d317dc411883f0e5e221c3da8c1f234528ee0e986b094670044007800d140a285452883d1004222dc53c8823049a29042fb8a231c5e296245bc011001e003450a8a51116e22f64498a04916f285452884130022003c006824d148200842fb89b7144629642ba82f906ae019c01788b71362214c63789c5046e0d2c4a289710d6a1adc8ce8a64916f008450a8a5108260044007800d049a29042fb89b705f20d5c45b834b046e468a45bc64110da414c4a28c6b063e084c80b40219446296412682f9142a29441ab8011001e00345018a55226629e46c78835141628245098c6b17be22dc1e7820b0042103c781834b0476) (ReplayFast.packedGroup 6 0x28c05288030efe1304397857513922b943c986f915da2b1419f89d51c510cfe4258cbf1a0211042d1886905ee031418d83b91ba5027e02f80bf15aa018426080950e5e17dc5788575014a028404f87b51b963aa4388865f13aa276c60d86af197e241450786290b9620d42d180fb06aa031409f409580c2017c05f85f715e22b542ba832d15ea029405188050f6a1f443e58dcb15d22bb426087370e2227544ed8c1b0882241450785cb067e20d202fc59b1bae16f405f85f91bae15d4560832d15ea029405180a10106021402f86af15aa197c5228af911262b4404a8807100a1dfc53e8ae90fd237543c989a715ca34dc35b87331bbd29f62ba8083010202144128841158a0d541c081070b5a011484289af01a623bc0944a458cbe15d441191ff0b5a269c65f85a11bca12745648ae5148a382c5744a458e9621041aa8381158a11145684a398e8e210204ac72f1bae2b0453e809514721d2c3a48ad515ca2b145748a45098246344be505583ee0cea740c36101a60f4417c8c0113b1270e45689c30ce1394e082866d0b91392e2a790549827165c6094e41843e0cea6ebcadd1bae47bc5784d519aa2093270ac20504b5375e1968af500c2224457c4d93903e164c684c0f3067527662098c0e86ef142c30f432d93b20294050809f017e1abc32f91e70efe392c5788d0906aa0da456085ed0be62b7456a8ad90aea1e943ca8ae506ee0cb424e873d027e1bbc07d8e41138d34268f589d91a1221c47258af115f2394c7258af115ca276443883b923ce1dfc05f8ad50e7a20d45058d3718d645443ca83769a13276443880610102020c04289d91b9e2b842be80a501421abc7258af123ce1dfc05f8d9323d63a045728d090cbe20d45058a091a6e2f7c6b385c7096e385457683771bad385653287db1e1208ac20380830102021470a834b1caf0be48424d93a3ce364c7258af115d234240308081010602144ec8dcf15c215f405280a10d5e197c05f8e570be62b0456a836921bd395e57486b700c20204041808513b2373c570857d1c962bc48f3877f014a0284357865f15b22b546ea91f31bc1392e05f85f115b217ac56e85f715822b548f380a501422764357865f1cae1e54572849d0efe2bb41bb86b90dda392c4e34487890e1352902c16b0769480e3c086e8a40304ec07c51ff81060204042862d0cee2b828fec5751d5547ee24084b2a3f305ac31251f7890212ba8fac359144947ce69b89a6a3e312047bf51ef8bd602fa8f5c7a523cf276443651e5984a37828f1c30120b1018656e867d00c1477e4b891dd928a303a8edcefb0481423617e908ca3b3162c83151d7891e1bfa395c8150e55473e0a38149016e04728e6c0ed0b694726375880f0645370e3a082131b862a22532c82914c943265e890c8a3872d7475a8b56a383006c07951b785021dea8d8c30b066a46b61f383e900dd469e18686cf06720cd43808703032614dc159806e97e71b643b382b117e63b928d2c88f234720543bb51a190320ec41db8197054a01ba8c6cc611ace435c2e385cd0f8220342bf85812319435e6308d6721ad466e2c3919aa33b1b3c382519b8bce16ca8cac539032e01ba7f1c5831fc5462e8c386571a4a354c8c4c3ed10dd461e438886d07de354a8c1c57717a545ee3d083fd10e145d62dc86fd067545ae8a786ea9c731e2c71c51678fce10ac4445157904e460a4f3c95713cd44d631e90e8a26743f45b78895179543f6448889716e143b651f8abf1191433e41d8303114527be02d89ef0f1d42de370914ea14b039c077816ea10f16248bd8dbe93eb2b0400a8017002627d2841c2f923ad419617c83570695414e05d80f4a097409c1a5834d046e041c58650279732433c5a7501f90b625c280bc577093a376a804c46d216d003600690a49b7b00346de4fe5801a44d2517c00d145d1e76006879c97eb00345fa4d59801a3562685c00d1a1531460068c509f8f00348254d85801a36127cfc00d20113dde0068f769ee700347b94f85801a3e12044c00d01113dc60068f70810f0034043403f801a00fa045c00d0115010600680409ed300347b44043801a010a550c00d15413e1e0068f869b8f00346e34d5d801a3572692c00d1a493b960068ee49e4f00347934c37801a30da6d4c00d1b51354e0068d529a0700346814d89801a36226d6c00d1b59332e0068cca9b1700346c549df801a277a61cc00d187131360068c4c80df00340374bf7801a2fda3d0c00d0f412fe60068bf89b9f02940508dce9f2b065c0c583b29eff14dc2574f59895e16e27aac5290a193cee0c4816c9a6b19444364c2985460a0a4d6c3f518520fd44d688709a67063423249ad801a34d41c08a03136e0d544d68d8b13620fd46e38a0d0aee21bc3ca8d530f4a27fc0ca89c1044a215c35c873f1a660cea785c18b02dd34d64d683f51a6a0bcc437800d1aa61e94767819510e134d600683f51a6a11a2784c6d110521cb2769c225067538f62ba8e3c9d6f20b43964e09801a3e526c8c1df0d5d363e2e5854b0b9134ae11a902d0e25049e2e48d2b024d35be108820917c932ce10682fd0645307e083812697fb35bc2d24a798aea29b60698a4c94d31b443ef832894cb1f6c4444a5d9326295602290030886139a528c7ed0d5d29363a0849d198e1a52524c1050cca4042522c7350982)) (q (ReplayFast.packedGroup 6 0x3822006c05d001936f602e8dbc945f0174517479d80ba1e725fac05d17e9250e02e89429b5701746d54d5980ba3562685c05d1a15314602e8c509f8f01747e34f7780ba3dda7b9c05d1ee53e1602e8f849ee301747b8401580ba0052009c05d0025005e02e80169b8f01746e34d5d80ba3572692c05d1a493b9602e8ee49e4f01747934ebb80ba3aea6d4c05d1b51354e02e8d529a0701746814d8980ba36226d6c05d1b59332e02e8cca9b1701746c549df80ba277a62ac05d18a930e602e8c38989b01746264c3d80ba30f2037c05d00dd2fde02e8bf697f301745fc4f0b876a0ebc0db8f0aa55b01747cf8013002e00540218726a5571adc39886e6a5530174324864500dd4a9e076818f032245bc40f85b4a4071ae490152a5831205ba951c36d22714a8636686cf14054a7e02e8dbd10de4a76158833aa0ef017400b90769d9b0174345868d1d994a6e40d85370a7216e27b3c5d71ecd4a666308bdf24e6203c1a7529780ba19f46918c23086230f474c85e1252b164c08b51ad80ba46b2949c0e906fe3b3a3d0c05d0f421dda83cc05d002e41e2948c58f0c4e2b6430f928f8316488a946cf2d0bba161c2c980f29e5b02dc08b4ec3837e3cb26a2cec3137110fe1ac82370e6a1adc10986eb138e27446308bdf123e2504050871506960d3c6958257063e0c8c2a681a7052e10fc0c088cd1a8933a62f58ce8a5170174327865300dd433e40590cea51319143125287a50e2f2c4268baca50f21244298baaa50b1dec3ba82db05054a0e02e80150026005c4d952818eea4a043bc48c186c62302940c6d924ff0b64141517b80ba45ec436527d96d622545e0527ba2662f1a93ccb49112a2d6293bc05d112238245a24d8580ba361293ac823108549ce11b873b0e29426e40e881b037a426a938c55b09061432937c01d0a0e0a12936c05d0a0601bc321815d0c4149ae189831113f1488e0da9222a4d306340ef52678e8a1c92932c1630769498e3db8b40a4c30774358525f924237ba92ed0cf12e146e63068607034a46e292dc6b917a54966216842b2109495e1798468a4ab19ec33f9084a4a7017440087ff05e615c46928ccb10e949463bf85690ffd493e20c830106a504460888086a49b0754356524b9002492615082f4a48f017434f81db1e4e200a059c0b302a949162f585d8a46312749185243883249064b88a2710fd48fe15783aea47b13043db8ebc97e70174285850302c605ac0378bf3011148ee24e85750d6e375491a89a69eb71ae47ad52398a12142c2695237893a15d435b84c10e6648d44d389d51baa21e438852359a6e32fc37388610b4148ce24e84c124631ccc75e522f8aea2722916c301166148ae295850e9c330d5c70c522996a6084c58c5227837610ca912c6270c3e062c0b65223817a05b290bc05d1116485c4434fe580ba004c7f252218326101290fc68f243b1f84443521b8fc62222093c2f90aea041c069835b181e25144a58cbf1a5224142d18629024d30066008c0ea433017400a80170026281290bc1bb1879485616f8f9f80ba3e7a909c7810f962e6a6c9c5871b2527661b089d89ba30be46e84f5d8e9e3d723cfc7850f3d3e1e40a8f868e5701740c3806e8e4f1cac39350cf901e433a34ac7410d2935be0138d6e888b0d7c2224fbd80763ef27f8c0271fe13f4601c8fd0a4231cdc755514385f6450a6e8c35b1ba13f765338fdc80cf0dac03351298f4e44a2518c73514613f5642b8fd49edf15947b74f7d8e863df2708c6bf1c213e1e40d8f86a1131cd48444cd39056334a76fc8551dbd46de36c91b6a3e3208c7474f098fb63c22875c5e521d526164118984a0df0a4c8374faf8d9a3eba80ec2d72039020e2ad80828de71bcc8f84c2983ee30a289ec0bd2279483e02e80150026005c4e2520d80ba00540098017140d2a8602e8013002e00545504a4b80ba292a7cfc0151f3d482e00e8222a41323bc4d1520787ca21c28ffc205091e1c1a8f9c301069d47be20c8f8aa3d7475c71551e787a245461ab8e7ea1bf0c444104f3d997e38aa78acebf0c3d3a0e0fa87289c5b29d41d74e2989121432705c94d1d06222267bc04519ee333a6efc01b02d9375e3a58c929ba7034c1ad83209b9f0d6c6674dcb90522082698c41320c932ae0ff824095f307d41204af5a3a62772422c747104a2112578c8231f492bb61ac82131ffa32f47274ae983ee0892572c0c506792b76140877695b3163c6554ac9997e34dc5644ad5881238b2568cd3718d64542564cf150b412b1617c834e958300742694a7d86220eba522c5bb0b6a162c257494f869e34c412d48af85f23cf219fcfa51a8603c2196c4af017f006c07840a5a032045a050c6b70e2502160fa82248107120c26a408187a20be4190405f8afa198c6ea405d80ba017c56c832d15ea029405080830102021405f85f10be617945788ac115ba2b544488af906d2253c41a8a091ace373c3578ae100c3197c457405d80be2b6431e805c80bf0cb457a805f00c22be444880bf0bee2bc2051c6350932168204fc36306a1025606280fb02810186522806100be02fc2fb8af115aa0254397809f15d21d145728ac5093a38ac65f8a0b1139027e04a8a4515aa01842ba832d15ea0294051809f10061dfc4e4833f15ca1afc3c98aec948b0cb457a80a5014218a48ff86ae867f) (q (ReplayFast.packedGroup 6 0x2edc5c98b83177e48ec5d053b3896212d400d8aa8a74b14bc25a53a385a60b8497593958a5e200a9b5c06b00da10029abd35726d64ea400a9395274a1b3c37d93a2a74b4d5c9b593a9002a0b4c170801d27494ec65b383d116794ebe5db8b47165e2efc5b88f6305f20d641e88a24a75b086c15a53a5900614bc2575395a6ae4dac9d4801505b20b842c493950d9e1ddc9d28ebf0c3e005417082d327571a6c40145d38ba6134a9d4c1bf036e36fa9d3c1db00dd4e962c480190b6a4d649945395a72a1b649ce5395811a4dac00e8019265205b403584aea6d74d5c00e939526d61b3c37d93a3002a05a40df86231d7e140c25653a386220b749d0c27b04054e6e217843100294d6e9ad939aa72b4d5c9ca539f9ea221545ad539d85c20b643bb539ba6ee2f2a9ccc2d305c2200a9cac01d096212b436786fb00d614a49ca9397837e06dc311539580320054525816d05b2189440f8202a6b3061c0b65357811e4d5c048935908754d7e0348286a6bb2e845df8df317054d669ac858926ae024404780190d162f7430f908709f6157c0b68069050e4d7268dc2fb1a354d7600e84af0df61b3c3a2935d1032221a9acc01d26b24d7a07bc145028e063407b53938d7e1c4a9c8cb8d0d7e2e2a9c7c58f1d314d7e9ab8091011e4d7c21d538d969e15d45a6535fa6ae023c00e801926be4e2e0b6806b09594d7e3458622a6af0244188935f210e0eac9ab86cf0df61d149ae53898cea187a9c3cec51396275c375937ca70b2e0c5978bc517962edc5d08bbf162a13047ae8237020e0d9494c89c6a707272c4eb937f26f94e06048808f08714dfe7629378a6fb2ec45cb8baf16f24dee2608e10a6f31bac7ae8b4104262ca29abc67526ad4dde424885117854dd62298802a6e30dfc8b75357a6be421c9ab81630b12187c27d855f0aa64dc4037527ba1fa49ea9b9cc251ebd4dc6048808f223210e2838d07117814dbe5d887b7175d4d5e00e935709f612ba9b6c21b23614d7e33a936b003a12b429487450df61b3c188809126be188a9b5c01d09614da6048935ca6af1a2c9ab536785ea200a9b2cbb5156e2bcc5de8b2d168a10fe17c843ea6c71b5462153618e2e2df42608b9aa2fb1edc8be535f87564d7612282029d8b3b145d886bf175d4d6e424884b17894d6627d84ac99a320a466853578c3e4d562c484b0a6a714bc2565351905a177a8a2c16303260ed27fcd14511ee107c7fc534f98320d2a9a6c06f0a063dc29a5c30b0eee1e5c7939265a35a49929a4c1bb036a0eda9a3c2dd08714d160da80bd02394d0e35c9148a6832ef43168ba4a67f13042ba84e3193e240a99ec06b00da100a99dc21306d6096a99cc313076d0dde2ca8376a1f3105420b8bd69b5b43e46d6533786ea350299ac81b0d924cce2ef85dd0ac2121a998c2350f761c4a996c1dd0bda0dfc996846905e20bcc99786ad0d6215c4026806f032a0522997c67f0cf64c22996c37f0bda077497583f10ae2448c358805d0cfe19ec98482f108ce4c2c4015309802a4c22995c52f0a6a1aca566c30b15994ca62c490871d7e1892993c803059e4922992c8151ee23c9c86450fda1fa2db44498bc8a64738ac2d085771729178603792eb0bc136d62c78593031636d40b885390a5646da990c30911ed4c7e410830d061e010a98ec5e923994c6e076802a9f53053c7d453198fb2222298bc5b7157203c298ad0410b494c4e2678042a61741349855311899e1cb2987cccb10e94c362768606a61706fc2b282e12613004c00b8a00a09b15940df82e10029071e0e3904ca60f20143ff82ad05e94c1648588c4a607133c268801300854c0600b8013002a007a45dc8971779012e45d804a8887139c22184eaa5ff01bc25585b2a5fb30dc079806904494bee6978128a5f3155426952f78be64a2c2da52f5843e0ce2979c04d028d49b633c926ca5e30c3c1868a00a5df1cc444d51e18aea3ae286dc7bf23c142c685890daa4231edc35f92108bc303a419b45db8bb61782976c62d0c194bae1f983f100dd4ba6639919b032614dc03752e5a5ca1882973c5891b7e4b9630f81630a0601ba971c5950b2e2712970c8270bce0c6296fc36906c62c028a6c6b3229a1aa296ec85910ae2d4296cd0e725b221bc43686591b7947c61c091f0a5b721c443692d98f5636f296bca890d6e33b27d9c7251f661ca295ec21f0e094ade2c392b7257a2e8295bc5870b1a162c00f92b725a3205c96887d90fae00548dfc42d237d4ade2c38b63256e4b5644b8b9ea5a709f400a52b7a56e4b2e3ca8d34a56f161c2c48b9525962d3c42d85731736340c8738b630ca221b43d287ab172e36f435c8b3905f60dbc95b8b74a5a3205c8c98889037e1a042158014a59f254c1c952cd945e21ca965c587257a2e842c6858b003e205c96592c1173d4b2e770889716c610a4444888b0fae1a0c00a52c987c60f8403752c787de0fb403752c590e221b41f78a2ea58713bc46152c1a30e439c1f68dc69cef0cd473b833aa57f429419d52bd8b0e224444a8b9f1a062d8a95dc6631d554ae62608eb8a56f1cf45e94a458ca2291295ac35f060608bc6d252b38f9a1f3c00952b1a5622c9439c8baea5631cc4957c73f164d46565da873f1659017602e9194a34301748d051b180ba46c28c5c05d2315461e02e9186a34f01748d34e0980ba) (ReplayFast.packedGroup 6 0xf04599530b8186021a69fc0c10c7a34fa940c6b50e5a3b128fdc47d096547e629a84ae896712cc3135091811e06dc75f86269edf024421d4f499b7a3a8a69fc0c1110b14d425a461786024522259c18b036e05b2060d357018212cc7b786f10df64e747a486172752221469f92e71b7e09e41cf87770fe60ad2442c589212222144418777074e2082848c58925ce36fc13c83a90eee22040914f49a1220fb41f7839d00de14a43bd46179e9206fc0608f6f0de24e7430b93571a7d185e7b786f1096603047a48885110647ec3bb8617074e048a7a4c4b3018250047a450bda35a0cea7b7c4b31ede16248fc887307da0fbc1cf90bd00dd47e69a38f6f09664a049c580c126ae1cbc9d491f90cbe162420390cb23f618943da856526160eac00b921910921dec4fd93fd0d6a2054368920f10fe28a44eb88a727ea4c029a3c4b3250203044429346a71712cc06082e1268f432c8fd5281a7ae3dbe25980c126ae37049cb91711e923dbc8fd8565279947ee3ba877910360eac3124f6f85c22f440444f498c3e188c40d83ab0ef512ce2598f6f27520304378939d08763dbc9d480c109661bc49ab8677273a36fc7a4816d00d249fc3bb87cb08753dbe06084b30de24e749ab91fb037e3dbc00b8aa8a3f7030425986f126ae0ddc5544f498b2e3d2400950c9836e021c2cb8620955350049a384ac896747ec9ab80c109664ea421d9357018212cc9d491fb0b122f7400b93d7110a432455484aea3f7030417090c91d9931e617d8c78896737049cb8ecd09664f1c30f8f6f0aca47ec554c06d250112ce6e08aa9002e1894259881b268f01b49424ecd85c23e2494040c190da030269fc74b27f9030669f874b26ae34fc37d80c127164d1c76693fd18264f449efcc1327ca187a766c4291d994e2e04882d905a64ee475f91710c4a02241cf8163094e4fda8fcc0130aba45c62cb91f89d9b4d1c21791710d163b349068897243145c6217934718264f949e4920d2432225c83b40c190da34fc3a58d3f018212ac2c484a9271645c49a386fb26ae123c397874508760b84169808927be197c73c86732756200c2da85690d3e0314070905f071611a41dc93eb130539e6975830f1cf14f7e9a393df087532865e08b7f17762cac5ce8b110d7e1edc2608ca093072f245c18b2f168e2efc5d08b150982260c99b506d96fa2ca45dc8b9b20da2c3a9d1c7530725030669f874b018137b65e18bbd1d6a2cb2629c35918a503069c593470876024475f935727720b4c17091711a7e1bec24780c11032187c312935923564e8a060d38b268e10ec16982e11a7e4d5c24780c11bda4e8e32f8f6b0e5e1d1433988030ad2501ca029211912248445e14deda6ae34fc9c580c10e8a197c9c593470876024475f935727720b848b88d3f0df6123c39793a328120dfc9ba85690d3619cc82f8ded17862f2c908cb91173e2ef45c085752421417e5e08b7f17762cac5ce8b110d7e417a6f6c89117262e0c5df8ba10aea302c6f65409867a4d6431240c1a68e10ec9dc86f1018150165c78b5917822dfc5dd8b9d280a2d0aa03cb5d178a2e4c5c18b47177e2e84a02c2fb0d7e4cfa8e1cb5523862c629fec6752612005c00991d5a3aa48629c5d1711a7e4d5c9c5858909564ca49fe88811106187c75f855327ca05849c353fd9a7e1bc49ab93fca7174d1c378938b27fa220ca01c61f280314a423e84aca04f409c59053ffa5d60cea9c5c5950b2e4f9433b938b0c454ff633b80c0a2e345c421a53fb96b22d0c17d8394a7ef0ad4037506d8982427251fd06d147d4fa69c693d996922d3c5a58b5516324f4e2228afea2e319dc8b85389a71a2d3c2d68afea68f023c75f9396a32f0bec1dd8394a2e34d5c8b885950b2e4ee40438432a2e3188430f81b7232e3afa060c8210c42187c06093e49a7f4d5c203848f0e5e4e242c493a927b24ca40b5839f02c621cc9f2861f0cbe45c4212842926b64d1c33a85f12612005c90c85b5067e27fc4e088251eba483c4e387b71a7d4e1e88c806ea68f19d49e99308a2e34e242c493d926ae4ca40b593e50c3e197c1cf88730752058c1d593a9080e123c9fb8439116e4d1c169808908f61294240806f056a19cc93d90511d8a08149ad872f1006089c2b49171270a4e1c5cf8b81177a2cb4589905f846e417a9c3d387112628a49f453f98f6e21fa9fbc5890cee187a9fac5e71ed14f9675f847d01154f869148b30a4c7498c59f53d9a7124ea49ec843b05c24f8416993e4a47b1e0491e53eb91222d6c5e18b45173e2ef45c0830106ba1edc26093eb06414fce1ae8b46a7e32edc5e58ba117063d8c5df84c11d794fbe5db8b5d162a2cbc1b88a98a7db1ae45ab53eba1ae24da9f4c87f27cf2dac3db8b68a7cb4eac994935922014f8e9ac9328a7c34e249efc58901223c529eec47b09a54f6e5e187b717794f6633b938927af1624865861ea7ab089c15a53bb8f6e47f29c4d3bb1b824e5c25885952712005a9e9d219112241da9e8c595279f28148ea8a00a79b005c25853cb979a0d5c5b653c98d16187c9e3c5950b2e022a554c01700262aa425953c585f64f0e26091e0a7833cec43953bfa77e21544288b56a77f2d7442c8bc4a6b302e49ac53bd92ae204a7b5cf6b16b621645e153bb85a60b849d28802a77316542cb8088a76f210c22a86b2a76b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2249fe549d81de162418584ab235a01bc1d78d2104f209c413a816927be4f9633b93fc986f369ca4e84b10df6059c06093e522e20c2ca54883d0bee30daa54c0c102ce4f948b884b1095a01ac37d8d091ac2529493d54a78cea5282a52c6771116528e40b861ea93b5274258461986161b5400a823f04f60b8c1db871d0c322082a50c01527423dd41688802a8ff05a4a3f549d8e9652729dcd3b905094e869d08014a93b059c06093e51ac21bec256806b293a45c4684927aa93f306c75a549d895a14bca4c4d0986160f7c89f8d08a69b1f2c9a654998cee1aa29f2c30b0a5237048d686fb075e348485e816b0e5609e413a93e4a84f2a3c5658b53163210fc5aa54218b1250842da53e3903220e4a4c82af066d059e0b393e30be2440483094270b12526e8659420a933206441c8338a92f37f458b54958b1250849948ebf011e4d62a49c5f71a8551ae5d78b2716d22a2459f543388122da2a01c93717be2aa29f1c4b120c31d2c0b34e7986760cd41c180f28737208c1cd4e499cf24ffc1868a029b3f12dc7084c8189aa176a554c2371c91260e9a3946b1661059ea07886d2806367c247872f1552059c3a290610b124f8ca478983190249ea4c1d48f13062244a439432a923041c7da548f97922f145df8b2f17062e8435f836728cb1304a325061a8024184a46c58f0ce6187aa32d465106941863978aa91ed6367c3a29403050e418486ecb5917822cac5dd8b8f173a0c0475a86bf0aea4162830c4ad0a5e49ec9088ca18cbe322a143cb5d178a2efc5979013060208dc35f828711b132065e08bbb173a2dfc2608e1113b6327c65084e30be6077486e4983930622445de8b9f165a2e045a28bc30f6e1afc1b984c11901260e5ae8bcb165e2d1c1b983c705f620d44c18a0b0be64182a45c7fd08cd52262f981dd0cbe1ab2a43c5f32399520e311948302d952165bf8b8f173a1edc35f91fca907165c30f54818ac21352a2bcca520054f8e9f19134a6bb0ce422c833aa567031419d40bd817a00fa0b3caa91b3e1bec378808f1d7e1d149598166850f306c9ae4167811e3afc04684ad00da0a1c1229457010e059ca3fc6790c45515e101881f213150e640b9098a567162484c503d941e2c546bb9002a02740f45c94aa9a806367c37d86f101822aa42c484ab0042404ca3f91d50eee50f4a2b94391b7d47563e792b323a951fea01927aa027367c55484ab202550e6a1c9119054a0bcca3ec69f08c950e6141943905e24eac2da5457a8ae3ddc1399428a02719e46df9013035a1fc43574aa99b3e1bc4a0084ad15521dd43bd852f0f9a4b4c33c8623035a1abaa3dc0eb25ed00862848020a8f309cca3bc2ed056951d65a3836f16e151ce1558402a8e34bdc1c6546f973216b4586546d872e0e54161826ca883213ca2054038182500c2c48677260a187aa26c01302c25134037546b87a22d22982c677260a51a63e5888ca8cf321452350d7a1ae282279bc1891e6d51965079463983649ca1c4c389027d51865ac8bc116fe2cac5dd8b9d16da0c0435f84c1081249cc1ca895713b9517e2609272a8bb0e541cb8409082a105c1348a4f15262f62a2ccb4f16c610248135403818219dca2c86772805516e1808eb8a8b3205c4454d33832634caa2bc06902c2022414153059d7e5114345888c842f4c1410b5455816e00faa29c40916c151463ba82db0ef5513e5cf8b91168a341c589544d8fc6512e1398776a893059c04354478aea452279ac7e71e6951162af8ebea887104c5a45441878e0e5a8eac01523aa4c22a1fc5df016e3da2a1ec6d925a61ddaa1dc6d904ee1dea809c15d02ce404c037543980de0a0c0728088a843187ca108624a027404c0435437a6b20cea916c2f92459367e9aa8d9ea84306e49ac4d9f9b3e5084a1884af0a5e50da72ece5d10fd50de33a86790e9a49eca159435802a4ff2a15c7d528553d6e20c8b5a9a2b10647ad4a9582922a5468a8144a8672d6c5e38b9f16260c0420c8f81186a303a7adcb531eb62d5aa18d0cb095e14d430f542f84262d126cfc86d0c8e367aa16c7d928570bc44015429802605b2a13c63d1b3d50860608d050e99506e2048b66a81b0e0419b53d78cea159a629c2f918a54d5e185941aa3f71d2c2574d3f85b20b4c15a40c19a7e1bec8fd93d70b2a4d5c848847b08fa030429a864300de50342ca862707560e7c15a87fd28414d5e240847d0b2a1dec9ce8bd10756189c0df9356a31346244ef5425905a1762a11c2790ef5508615a93990fe6159c00b5091837e4242a0fc82d10420c4c1888f68a047408c5cb541da27a176aa0dc311044d4c2e40e86d926154e3e343938f187a308aa0ccb9f168a22bc589538f8d0e4e3a85ec30b2179505e0dd8fe4a82b0e2c234541387da3f1aa08c5ab1b4d503e31e8da6a81706c435844b38b2a12caa03c379279912ce00d850b096547eea0391fb28160302a06c6750d2e4e6400b540b837e10ec17082d30d2e200aa04c64300dd501e33b91faa80b2e442ba8b9ea3f703049eb801b0b2a47ea9fbcb8f16b22f045ce8bbb168615d471586bf05f6443263cc89116ba2efc58a8b4717062e4c069837518f24cda9fac195032e0cea7b7c08f1edd4fae5a7810715fd4f5e060863d1b4e03029e8c4550d614f3636d8e2aa7172e441e08b60a6af159400b5347878e) (ReplayFast.packedGroup 6 0xbcc96482b481e3007c29a80f127664f063a584b4a7770a943bd53b5a5920eca9c1cb4b163a2dec5548b5e81e3007c320801f0a6a4ecc07884b49d4720bc75140f181e24e0c33b935b0ce6197ca42801f0a6a190c03780f10df619dc33c801d29414ece31e801ea70703c4240801f0c2251449c140f1a81e007e00f859508fa03c430f53a58be21ab29c2c0f315214d5e7629356a70719d433c8016a6f30c2c41053579396275c373937c94f32df45948b9b16822e3453c8b0ea2e34b248b8806e9ec309c4037483785e2119219fc3a326ae0ad2078c86d003e3d84078847d0b2a19e43a5833f2766189219fc5f1284103c600f847d090219e433a801728a219cc0608f6107361d243a5865f0b2a0074247872f0c4a058c41b869f0d3a03c425a806d044a0cfc836d06d276a2f2a836cec518062f0c5c08b91177a4eec5cf4c0391262d9c5b08b6316d248ec5af433f8d3e0e3c9ad865f05e207747a688030f6a4fc47629365270628a443f833f10224e949bc8c03138e273c6308d67193e41b4a1b9384a74b2de45cb8eab175d300e6018b8c867f3b1419f9379138e273c63088f7193e41b46018575270b2c8475a8b98867f2de45c48b9727862eba078c0f1071e007400d848f094a16d4037833f05de077c40194870f6a089c9b293f1056a224c1dc8b6716d62da458d8b330f020d6417c8a24906f11f42ca862502c60e3c33c8675002e19cc1cd87490e961204247872f27824e9435988370bee20849c2830b07464d94a5594b591262d9c5b08b6316d252ce91b8b5ea86f0d14808433fa5920cfc9fec819075d4f063a4801d0be21294359806f04861ff43f88f309ec3007c23e85951ec2187a79dd2eb1e760cec19a815d06fe03ca79dcf3b286d3d8600f847d0b2a006c9fe8f610c4a42649e054858e5e12a43a28287242348445e0948517753d869fe801f08fa165400d80c10c4a42647b08f3b0cee0614a55927aa96303149ff54af971e15d45ce4dfb9bf62c12a0dd41b16a552ae33a846505e2005a9fec86d27f9529659b8213163d4ff600f847d0b2a18940b19099003a030433b927b27fa0bc4a52942b0a5e1a7c9648464a94b1d3433b801d0df6129c03794a1a4f64ff49649170a8ef0f446225395a35a0eba91ed357075d45c613894769e8b104c5b64c0397222e145b9923d171527e62ba8dd48c33084c595423f86c60d9c58d40f1859e03c20b3c5570aca200a078c27105b64e5403740218b2a42640109451002d007e4fc823f003e187c29491fa803f059c11f886d13f203042478f451ff645c484c801f0d161a1c60191a50029007e0b389f9047e123c30c886d1e8a3fec8b8801f062218940b1909901821d2c8fd84b100da14bc11494a1075e101433a80f0a94309ec9f2c6750029007e39789ff140a28043a587490ce627044fd89c5247a007a7a2c0c1047e3d149efc7cb1e653d16060816727be08fc30c874b23f6432c258852f22e228145008893140e17c47a28a8ca6d31bc441051a590463b8275ecb9b1ba22c3a078d4a1102a3e940788dc18be216d2601c9ff140a007c397874b0e9227044fd89c51e661e0426087b51d79186e1d6877a847f08fc4fc81670182186c601862125ca52941d283e1234a49ea601c0c102ce27e411f861b27be300c6e091710c4a426404483a50ef221b43e593fc9b8314a46e0800d259219dc93d4c038182059c4fc823f0c361bc4436867726d249ec29492c88c373bbc43a861b18264b945018a0504f222448d28a008c373bbc30d9171213202249f2461b9dde186c1d883b3062609fc3b8808718064ff29efd1b70c3630da777c3111ddd4da631283a50ef530de1888c36a34b1f2c8d2423fa6d208fc3a65369847e1bc437d93df2956059c4fc831110424da47fd948d105d52ae0b389f90cee4da6188861f29563afc13a9368a957187c310852902c601baa54c41316d54f7e4fc816727be3fec8b89099011219dc43693fca94b27e40b392e507da21ca11fc9f90e8a059ca1890cb21321864258917101823414a5284af00da08a41888675047d529e1ac8045020e253aa52c08927fa003443a53a1862208fe36a93a1047e0052a17c275040527e62c489f909614dc657b8abb176e2cbc21f8b4693f31d2c4fc5355977e2cbc5c18ba116e2111458a49f993f24d528e3d42f165927e63a285892802163c2cb857310361864247872f10da4dc450189f913f625844c78a0525c6007c1ae84c1106a282c5078a0905f235dc60d8d670882138c6ea8e0313fe15043ba87b5238d4dc60b386fb0b124d4ca00858f10da51fc40f881b01825294a538c8b24f53bd62098b689817302c41a4c3785020eda30cc16701820c2c61b86190a6a16c495491ad1dea42f230ccc370c3217c488080ef01821624a43816726e2432c2579431213201b42978675295208947a6914ca9530c2c00a827b075e0f7c8a6537186161bc437d84ab104220e48d84d6186160f7c9b84619986e162430c81670b5e52a4a1884af0a5e01b486590991ac20c2ca4394ab295e0894548833b07be0e32a57c6770cea0054a15927aa95b2d9c3c08b6aa95730dc0b386190b5e1d34a54c6fb293b12ac85e4619986e16242da80e701de47340b38d6101825274a5590cb095e50c484c94a50a5e52a433a8619002a0bc48a654ab8b1216d4a4e874ca953)) (q (ReplayFast.packedGroup 6 0x4844a4754dd82c65374a0486210b1e322aa6fc46108ca075c1c54f459e8a2f22a6ed2a91b7d536e6578e84a9b30be459a945f162d52163ec82f105c54f26a4293c8a9af1a2c61354d58aea1112a69cb8109822e7aa68c6bf24e5533e3eb8802a86b277c4364011a3160042a17c2371d6a0be460e8da4a40b0c4c90253cf861605ac9e78c12a80f1654310861f02c613fc03753b382d6304c8ac940887130f8477d942e8023007c00886cb21ae0ca41c493090cf21b2c86b8329261205a49d9830b0e0a088410f94d10b1e188409186270a06142c03791a1280e28029d9c6cb21ae0ca49848169286a30dc9d95435884e49ea9d9c70525f729d49d9822287130e2497d80108bc30dfc2f052fb8d960ca486b867928690e2600886cb0652435c00f872f25f641dc0b4838906161c14110821f29a2163c9368626a80f06eca6743898d96435c19490770e0a05a4365820514ea2f9c3bd94d30a06088c03794d5062230dc8a292e72692109c0d88389280d535653a94d3044601bc18881970769534e157821d076a0c4c5015077802641da97dc0110d96007c97d87050442087c448940918260ddc50254d1a9a216542cb8086a9a320bc09154cf832a030a97dc0110d960ca486b927b112249dc5de8b2d170248641b98169084e075466c81c1172203ec72692fb141204546b38b9f299b15d470143298f9e0ca2a04c63f2811532e2f69260a47f48fc11152a18106178a8c2c0171fca461286bc5090f9a1dd2008c72f0022435c339948ea1af004432f935b003e1cbc95090d729962eec5bf8bc1173a1edc7428c1b145621fc93d9211080e18f433a867907be16245ed85b302d61a7441b9076a997197c93d9211112218f433a867907be16242d992190d3a53262128836a1af4a84008865f26b6007c39792110b12435c5dd8b2b16fe2f1c5e08b43173a1edc35f84c11d0a275463589e10c7a16cc2dc85f3018a3aa484b8b11102218941b8832109da218c3af50d78e5e197c4488bbd17862cb45c08b45173e1edc1b984c121ae20d2950c6730021325611090bc8997233449682ea8023132c2c4801f0e5e18f466c8c130c3e16cc2dc85f30bca031484b92a100222bdc55d8bbf178a2cbc5c18ba1162a1afc260837d008a20d45078a111aee306c69484e909ce1c4499881290a86146c0828c94802303143978891177a2f0c5968b81173e2c4c3db84c106fa011474289db1a52327c00852a1a5421c14110821f0e5613fc50154c78f6e3aa2a62ceb513fd232e10382fd0462232aa42c50501154fc62828016a79f189c29591ad18a734841da82d90509132e39784cb182649ec9e78c8b0ae215bc763816300de521462953cfa4f6132c609801f0e5e163ca4691e90c42020c0b193cf28294bee4488b91177a2cb45c08b1306e6011499b80d325f54f3e40a8705040a4fc4110821f00de13fc9e753f1a80e3e3c41a8a0f183652dc5df8b93165e2e0c5a393f1162952de4488deca90b08846845415a27a178aa03cbbb171e2cac5bf8b4316224fde1ac93f185f208dc67b51e98bda442a202c2af0809132e00f872f0c7e190c037927b0996314c1108d0923d205ac5ed4c53a4f652dc203948f242221e46298b43232322445a24c5398a622447c78bbd17862cb45c08b9f0d7e0be48c84c5397762cac5bf8bc1173a1afc2608c52a3d34f0c38283ab10361b34313850f0abe15bc88c44cb8c7e190c037801f0b1e47a42c7863f2592190c037881510321c1410e822114ea4fdca5b83b5084a05ac30a84cb27e14a462b793d0a3d34a44185822127fe34240b588b9016e47a431352918b1e18fc321806f27ee176463b80830c4e05ac9488821075252da9fbc63f0c8601bc17992c90d4617b4a0a44cb8996123213ac58f0c4e05ac13a82710086132e2658884a7670abc1d952918d9a1b3c01f48858b2a005c0b48626803f4ecc00f874501834ecc060801f910a007a830c7d911193cee5b683d11685030600f853527664f040604f31854a21ba060c01f0c820302751c41922c10e26026838881e3190c351911f00dd0306798906108fa03c423d8ea325221654313801b003e062c0b681ad011a4ecc29a806f0296007437d86290182123c397948511163dac144888d10321ed43f982b50772501c2338f3b06aa4fdc41a8a0f1836530c9e68b8d17163a145b954c396422e645cd9461846e4e4aa03cf6b28c2530c44b8b91165a501c5cf54c396c22d8c11f93cc9d473cc4830847d0b2a03c4313801b003e062c0b681ad0a6a01bc23d801d0df61bc40608ea317a22f9c3f982a508ca49ea751c627031605b4046808f0a6a01bc14487e9298649ec17982b525d63a8aa61c535031601bc91185db0d42446493d5355a0264d52a60d1ad061639e2a09c82724894da635284649e634ecc078801f0a6a03043a59369095a222c00e91a1286e090c0c58169002e01bc3ec82ef1e614da69d980f1003e14d4a0084ad0036165423d8627031601bc9b4941329814da637d90bd061646c4079813b26d204bc2ed882ea9834ecc00f8535280203c425685950c4e062c03780c1296e49eaa5fc237163d52f64498b6aa9774e4c38b84c116f952e62b793d6a96f0bcc964846508c207741c554aba17a0c2c1519394a9431adc45354858f962f42a1bc7d71119503e35f8714a7e3010c01f85daa787) (ReplayFast.packedGroup 6 0x435e79390d6aa532164a94557b860225c2abcc42b2631170e5048bdf141e306c5058367046e0c042e15577aaa650d2abac373153155ce573951715a555c600a8017138128c63c28a30aadb55b45bc556f8e2a0d1c47b55658c825592ab6cbaf171227e45cb556b96aa2d3c5a5938d1ba955a65c58b8529422dcaab3c08f01221f5c219888c927350a400b8938aacb559440b8c50aacb221caaac7eb10d94a869f8850e8d0f163c343882b2aaa535c44587d9230b4a848c2556386020e52ab0cb2516ce2aa45a952a18d0e06ec0db92a10c4d557e2ba830111ed39ae7358b24a54320ac950555d83b61abaaadc42f1f0a0222a1ac5890c424d642dc4f319e6250d2010c6d70a160082723c81b02d6391c90255598eee20741db4f3180d21f2c40a8f310f41555e40c8336a90b10aca4255558d0e308aaa9c42d0d1a2232540c59515015546218939b002e004c506554f822600faaa6c22527e93a863fb8f270f323a82aa5d097265155264088cceaa8f09e4902554585ae07f41234f9d82d6022a4ddc8551f3918ee02d89bb0c75550e1ae8df8aa830a04101553f831a063c19b553d9d7621b2a9dc0af01b14c867f6932117d1536ea6d9336aa0b1e5ca82553986220ed2a9bc64110da54d63fb95071aa554ce3209186aa631bac65e9150a01706fc805552f85f2214435b821306b23ad4a96cff313a954ae16c83b0aa530bec47b552787c24b24a048f28aa4b13eca92853aa48f0bc43e79246aa4b1fac2b35523929a0d42511c301144554864a2834aaa3f191c8738fa710da354c75d8189265230ba885c5f3221531ee63d8e4eaa3b3c9c3e78f88aa374b242128464802300443a64ff39a6e31ac7f98970aa3300640795517813a025c56d84c109d154562608f82a9f34b24a7c55139c722034051431d863a1692a7bc57129ed38962d485a101aa3892750d4090d521abc0ec81851d4217e2a87d50f00292b961028ae4aa2312745b0550f8f9e50f2a86c1dd08d1542e36b850b14fd54260b1940927ca541e0c786aeaa0b140c8db55038dae142c86b8329110954060b18626a4cb0c2c932806ea9e315c4a7854ff9b7a21c27c2c6d906223e129d9c313276513163e084c50e214b9e95492e6a75b09dc9d65079802641e2a7ec7cf05e210949238464a9f746b418594f987620ebc0b194f2a9ef1e5c00f94f095031b5c54054f5846a1f0c05054f384f201baa78c7970a0653be31f853aa9db00ec01c87149cd72aa45b340c18e5e123c73580c095d30a8c57454eb893e1e2c37354e98c824b6aa73c1630c4113d62a384f4a9cb0f9443a54e3835a53860c281de9fc31f047f054df8426480aa47cdfd16494bc62f285b2a5c703ec09551d58ae201ba8decb550f6e2d5a008c9c500213b9e18091971c32068c0588c189d2f023c33c8ec6979f13b43af4a03965237f45dc49c58f4a024a4dfc6c10e2119be2c48bce8693062c313414389820d247734011802231e439781430d961e4c3378b5d165e2e0c4df8705040a088410f92850a06142c03792f11402165c0b080e31042030c07d8bc9177e20bc180823706ce044c4a78045162926fe5e58b5d0f261b2c63c8b4705f60f1c3828bc9165e2d1c1b9872f040a46f2337c1430f261b2c0088c790e5e19bc38282050442087c94285030a1601bc4df8b2b16fe2d645018597061e05840718821018603ec5dd882f060208dc0898b11008a0d944a749bf98f219bc0a187930d961c141108011043e4a1428589bf23aa20bc4e292e3136e165c74b52e388321cbc1b38237186a3e2a93bca13106927169718e9713894756942850b0a0601bc2c78891281219cc50281610c4126fe4488b5a8cdf00440a187930d961cbc93b866f16fd146e45689970a3519be5ac8b4305f62f1c1e38b2b17762acc537939f21ae17ec11b841906b23e2c4a28949128e31ac4a88c1b1452319c19093fb0726081c055826117ce1ddc3da91d50e2e21fc0cd84c1097e12ec33788a5137d49de00881430e5e49ec93b8891177a2d6c59682fb06e620d45048bdf291d52de2a084e8a91f3d6c604532d878e0bec1c951738d8645ca15ec2350579286e08f810e828700443978a1b24f6050c9968b5c8a37139c274851b0ad54cb65df8bc50d7e2e0c5978bc915762bdc21e948f265a0d9c11b8b15008a20d45078a091236306c5ef825b04ba4cc493993931f160a542a684170995050e3978143178e2cb45ad8bbd296e3d6c4ee8367046e25347c54143809a1cbc4488142a1bb19b443f414396b22cac5e08bbb1ed60c0475a8237083227744a6834b06a60d541b280fb162207740a181470bda4372a6ec5890c7a521a8f4c367163131e637b80c094371cbc0088a1b17962d1c5ae83c717921cbc93d94dd291e163c339948d23d21884041913d0bb6179463c54dd8c523dac916863d14362bdc53b8abb177e2f245ae8bcb178a2cbc5c18b4727e62e4c35f83c71c9a282c6808c6b088220ec434900f0af21e1c8334a1ba45a286c7c794b7112227745de8b2d1eb61c6a50dd22d17762f045958b4316b20d6475a82370832286a9f2d2e50c46207c3b683b4a4230f84843c2a7075d004600887930f521e9c6ae87f90fee058c93d92c929ba421c1858bdb18a63b0c21293e4a10f4b240b194df037e109490885892552189484380170a1d484632f872f0ce6))) (q (q (ReplayFast.packedGroup 6 0x478c144874b2bca2ed435b8b8116b61a1c6b8939f0e5e2e44a7b8c77173e15d4af495f1127157a65a291c705f657a2af2c28923c6579254ac0ed070617d454a4e759cea27528e6c5891f4a03b42fa91cd27c64aa2af2c2890d0e35c49cf874b18ee224caf28b6716c252cea598b62abcb0a2463b874b2bca2e245a98b970aea1d2c5bc8b9709822c94a458419046e548c58555e5851231dcaf28b4f169a48dc5a555ef8d6e57bcaf3c4c1246e295c56b8a9b163e2cdc5828371153224f449b8c1b231a21e4a5055e58d6e1cbca4595e71bf7579435b84c1246e2c7ca5f8b05060249cc1b28c1d1bf5548e6ff810706ca548c4d755f796422d8c59c836b05f63112afac89316c1315e1808c56abe7241448155f187024bac57254a7963e52fc59b94a5294e2c12a45c04d070a07742fb81470d62473c0dd948aabdf2c845c28b0716720bec1e395ed86e23112af5c2fb042657a647b89c718b9579e5818b1d16e62dd40838575060208dc8ad924eabcb2c845c28b072bc7127463e55e183ba17dc0a391cf0376118a572c49d1aae0bdc47b89c71332317457285a49aaf127419b8335018a08146ab5107a20e2c822e0c5891a4e170497055dfab2e2dc263ec04508320d9463e55dd87763112aedcb9116c24a3e4498b929a2b345494755d7893a4dfaae5cb4d171a2e2458f8b370f0247d2ae3c1bb2543006c08b46878d0e0a243a5872f18ee478c9508b99251f2dd45cf8b9b170a2e5cacc849d251e3d72950cd152b55478e2c4863d19b217c49d292a10b6934567628f6b005e0a1cae391e31eb6229c4ea8c1b1a6e3454ae98575093a572c46c55d388322d32947c9c718c2530a63bc8270bd6163c63b85d90b83020c947402f8b7a3b147b582872b8e478c45385c113aa2d6c0178b90a3c72c745be8b73169615d48f18eb48b83229c4ea89dd18362534515887f0b8215d491b89712b970c045a945c1969a52fc18083530b822362ae3d2132b1e46f43db85750982572c594559997421edc5cd5591a4c62d1aac7cb7d0f6e2e0a9e9d36f176d484e5c687b7172524e65ad8b81165a56645b746878512208c44387eb003e24e41448823110e1f643da94d70d0e2fbc3a5957f0e961fc43ec87b51d8a3dac397958f086618a40d886b10bee484cad5959110220c0458c8b4b27a62d22ad5cec51ed62d545dc95c71779484e3da8b75173e2e145cb94c32426127456489d4ab2356ac2ba9591271956ae46c8813183625344539382ab232d845b99599163d55fe21695a3241e4c0400a8013002e27ec4e089ff141a55de260878124613a8615482af08c931e640a888685130a2400887cb111a3a84abb8c792b553a8600882890f962234750801f2afa1d32ab2d4092b2552ee5cf9465912e2d8a36dc6db1c7d47a644b8b6085130044ab2828898a316243238c508f5f1ebc325886c85130a24008874d18f224e6ac895d4851355fc39780110d0e0a247b58b5b173e2ef45e18b2d0d7e575a144c0112afe1d3463c86871ed6225c1448b55164e2e2c5cc8b7b16d20d9c2ba83012b3624e472687f30fe21f5c3f58a0b1916483c4b89409085a075435a8465055e1c12144d57f112e00443a686870e5e0a245cd8b2916d60d9c11b8939106a1ed45eeca0f183652ea144c0112afe1a1c39786bf05122d3c58c91e928ca2d2a144d57f112e00443438f6b0e5e0a245ee8b6285130044abf874d18f21a1c7b5872f2b36574c49c87b50fe61fc43f58c8b28120a247c78bdd13a6530a144d2eb04420a2249cd59b2326554c49c4bdd8d7e0c04aec857511b223dc2208c1b1412269c41a836717ba2c72aeccb1f2baf0d9c2e18834aaef162431e861f219655dcab395d50fb21fc4ac955d5ab562232abbc63d0b12566cabb87f10fae564aae3cbaf17162e645bd87812b8d574e2b8863f19152f762608bdd1c0557462b892eaab9b2f7441a557f9ed62eec5e086bf2b9a1d3459580110d0e2e745dd8c7916fe1304abf95918fe25642abfcb59110e223440a84072afe08dc93992a913ba1ea44a687051f160884ae7c3591685573659580110d0e2e745dd86bf171e15d40088687173a2eec5ac8b7f0982572e18095c9a0b249caae3c5752b8b127430b528f8c3e4a3c31355c3820e0d941a75163821603348b155c192a60e52adfc42b085a41da3d8c7b1043a1c12adec2210e0956ee2af850eab732ee45b58aa9165156de5cd8c0f161d56d63208c50ab67062403755b18c82464c62855af8d6e2da2ad6cb3d0d6e2cfaad5c63d2afd56a6a048620a89b5024936861ea87b50f4a268088ab4f142453f55a58f3a55f2144d0050e0a0a2415a402f860200ba602c5031809568e215842d2431557e5ad8b912abe2e7aad0c091011e10caacfcb91173e37945a2559d95522eeaacdc7d908562232accc4c12b2f2aa460e9272ab2b10c49d98086ab2718843579429835a0614a1455918c7a336461786af254306b49ac49399272322c30f85710ade4a8249cd4090c8618fc3d482f31a1e24e2ac7c7f10fb21abc0d88432ab1b13ec037558b8a56189aac4cb4d297e3e2aac3d0272b0b0d9c5905583a10a0f1c94155818f961e4cabe532d909e4cb2abfcdbf185e06dc9ac42898d9e0a22abec6cb273a1ddc614870497bb0d0c38a43498a12435c1a48bdc9e631f2c3ca8f31110d47d618083c723e9) (ReplayFast.packedGroup 6 0x22bc1ad8945128e31ac4a88441145244e4633932d0afe21fc0f282670cd619b45ec4c579ea2315c5ae52599afa48b4411839b2376566c42094d7002a004cac1801706aa496498089f5141a57e44fd562590462fbca6b95a29c0325144574c77851231dc5c88b9f0aea38045b78b9f177a579cb0fcb811626111459653e98d7e23da700cc77173e2ef451e8289251e2f0c35f893898ef28f47008c770512579c9f495e5a6aa1064b0f8b6916c22d8c5808b5f2bca2c6ab0fc89326a9315e5df8bc50d7e315aaf3c5f70706211a63bc8230736221c1708c770865572e1029150a9c31abca7086229c03380451e528f8d961e4c853c6ff0e0250048534e018512579c9478e012c022da2947d5cb16c53806916961f102a205cb1296291dfa4d14b15928f16922d845808b5f16664d1c083835b1c0158ae2fb804d028207640e98d5d02da1bfc00d94011b4e187ab14c817102a188431394092802589e3d486feac4b205c40a87930d0e1bfc38084ad14ea2f9ab11d61d06c22bf2b0fc84128ef51dc41f528fa45a4a3c5a68b5d16623a0457f528fa68e4a3c2ba961f19722514635844122122d02b0fc893162958466268d5d0552201aaf3c289104607bc42094778bee0e1a9afc6cb0f261bfc38094010442087c9425251843e30b2848d40120835144614877a9c3708148204c7797de208c144884118761f5c3ec8d71048a31dc40d881f0b2e1654043821f189a4d7c1014c77836e424431086270a56143c366882106561c0a51ecc77147a2e445cf8b5b0512386c5e5939f173e2ed45de8b81248b0c0482cc5750d6e416270dca3d177a2ed45c88b5b0512208c420883f0bee2c4c6b88f6b2bcd37ee2c788270bd6177490b92449afb17dc7db4cb986020d8470d4a3d851228f41aa8cb91bf60e041c28cbb245a35f45a98b97167a2c2c5bc8107078e38026bed22d27b2329c9c68b3116322bfcabf8b4a994f1adc6538b75167258445904ca78d6e213c6bf857511ee25c4b0f89c7126e25f44d389d51afa53ac653957321ca326c92890f9163a42b459a53d997322cfc5938b0d2bbe2dea6fdc289197628f465c83551bf62d545a9938d16921adc9ec8383166248b458c9477169537ee6fd8baf27de35fc5df8d712b5558064498bbe9bf737ec5b38b97164a2de4260959711263b146b88bb6a96713045bc4dfb947a37eca598b6316ea5804ae5c893174152ce35b884f19720a242ba94b3070648b44b8894513aa49449c154b38d6e213c1aa828903de52cc62b84192b95588640388050f321fa26fdc6b7109e28f465c82890bee37ec5b18da12c02224c62b560188121ccc1aa8d7118761ed4b004dfb909e17dca598dfb2bcf0d541cd84072b970c046bec5750d6e477a65ccb8b171232e41c08385245a2dcc6be94a718ee2e1265ccb4d0512588465c8b8b169a579c1c195f52b9635c45c956218bd617dcaf3cb8b2c422e2251ec289108e17ac2fb8a3d16aa2d4c57f8b4f271a2d2c35b84c10e662d5458c8f0d820e08dc8634a3d8512211c51e8f0d1509577e2ba957f86e229b28aec3c705f6213c6be915d2c3e55fc5d095ef1b4155fe35b857511ee25c449b89d52172494458e515d9afa2dcc5c295e717252a1642385eb0bee2a146fdd57f109e1adc6be8c571bf62dcc6d08b03163a15d41808419020e0d948ae4a85964e2e2c5d78b7b177e1d0420c849d150955fe5c48da316162de45db8b250aea106426095dea9670c04b0f4f0d8bd6208c1cd8d711876535cacd87b52afd28f61448a3d16d2224c7868bbe947b211c2fb94b317122d9c6d18b0b16f215d4083830128360d842608a3ca967213c42385f70bd61adcb108f0d18ae224ca594c57a0262e0c5d08b150982315ab10cb61160a514c5b98b8511260d8418087331726303c6b88c3b12922e343da8c1b1d09587e35b8b03160e15d482cd05924a158761ab835b1601586e180915b15514cfe157806ea4a315d435b88d91822127439994a1267e1b9c3da9250ac3302e40c380f2a6b3555c09c9359036e118ab0bc7352405585635b849d2c09584e39a952eac230f1c622560f87e60654aab55378e762c92144d537051158366bb84eaac172cfc59b8b3d167248bc59a560998c64542763c189031e3b1c31185530d5d581e7e387af1b79581688685a0aa6f54dc7195603968e2e0c59790131db55806a618c1d204d57fe35f95fda0b2229aafdc4d70acd3b9e2048ee6abf3041c70055f180262702af5c5890c7a57a62f885b2abcb13042ba95df846e548aa9fd2eb2a7e118a675cceb0e2155c690b8e98a90712745c151e385520aac19d468780d601b4281863f289a520a2e0c0132ae10a2614491e305121d2c2e08baf16f62e2c24e8bbd0d0e35c45df8b2716aa1cbc63b8419150a522c9f7c89316d12a165aa830117322c341b281071bd6412a2e0c687051235c4026874b0e5e57945978b8316ba2f2c5db86b72bbe16242e08ba1098257a45a382fb04262a142fa8e8d06b239d2542cbb7165e084c5ae83c705f6130458a93ef008a0dc449e8a25123635dc60d877f04be13a454294a0abd32e845978a951d1a0c0411b8b1513ba0d9408391d2abbf0a243a586871ae257945db86b717963d445ae8b83165e1cbc5c994f718ee404caef95eb168d577e5d084c120262e4c5db86b7165e57c4aef55e58512)) (q (ReplayFast.packedGroup 6 0x59665da939f91262d9a46fc90d0cee19e432f88df17162e645aa8bbf0aea0bec42a88f7126e4e7cb2c8d8b177959665c58b9916aa0f1c6e8d6611ba22c329cfc31716d2224c5de87af28d5237e48686770cbe237c5a78b5d2cb2362c5a68b4f062e4e7c5a584c1245a4782b2ccb5d2c7219044368b4b0efe2d343d7879516a646f491956399692329e4498b5a91bf243433b865f194e362c46f55efacba20fa67dc387108d237e3208871062e21b415983ff02ea0ee43bf82fb0f5e1e549df88df19f62e845b18b75172e5664206849d0e664d5e43f9357145133ee2ba890312e2241451389f916be2e0cac7840d10fd237e17d8b61170a295c54d8b931712484c206887f145224ec4a3890106ae303c2bf858111bd329e17d890d0cee19e432f96592cc6329cb1c8b9e994f19e433b865f109e5964b3182fb2cc2329c397874b19f659945cb4cfb909e0f1c17d831719f62e84af78b7499f715d491d88f716062c7449b90b8994f213c1e382fb062e329cb328ba1160e2e5c9479599083233ec6e956658aea240c75c8905098240448aec1071605329e17d831722ba211c1aa8ca6acc74964b30c1dd070a17dc02691ceacb3576cb2c965f9742596e5b18893173d59662ba965b0aea0bec4278903120a27e4b2c565d930a211ab2dcbcb1376269c4fc8b80acb32e0cb2bc89316bd5956984965391264832b28c8931721593e1c28840ac9b2d4c5ab964b8e964a3ab24ce55115d591e5e183c71d79362661487769b0b36246c28ec4a43710ac90d5639979658e45c05645898258fab21cde5162959064119578ac7b004c00b963ca807500c544563f8026005c00a89faac7b005450648df86ae4544190820d11bd58e6260885523c158be3658793273957de5ba83bb2bed1ebe3a587aea06315fc2618eb8921b012c1448bbb121a1adc35f8bc117660c5c947490d921a012c8188bb31b5a012c5e3804b171e2d6417d8b9d0aea213c46c8c1b17762e745bf84c124e62caa818c90d00962d64144903105f62eec5e3884f171e58dc5ce490d921a012cb1789c5176558be486804b16b22e745c78bbb05120becb179636921b012c5dd890d0d6a1adc35f8bb3178249ecabec7930f9622343ba94012af924360258b59173a0a245c782fb178e213c2ba881312ae253447b893716da0eec5dd85fb2c724f2cace840922a238648328239265a346c1478219121a403cb1dc8f520fd58e65c782fb2c6f41645bf56358816465ab19c0d50b453f8639a8fe0850f4efc143545d90b251720a1c737028548ee399923a98030be4600529387e64a4aa50c73329414c2e36b930aa5db15dc97652e980ba4ba290fc82b243d36c664b8d2525b536b66d68db119952a863ed8823110e19dc3688681111206fc525905115420b643be939d0a5a49c29a7c34d021a042c9a74fc390ae3f0aa53c733294d5176180945c9e934b1c7a445c38e72170a9acc37f26b1536640794d8aa1301a4a84537f8dba4dfa67bc37119ed351639a8d44a917522c6be553580ba54d2265c09b099550be1b5942e98a70c2c629438986220e22078c63f01e12fce3b68bf2a53f01b494f529790564a5a94cc23725314a4e034929280631cec0185155861645521a4c68b069153d639a94f4a78701b49e154ab80da52aaa4ac5b1292943260df90c8a617206c98553318d7e4cc2976c84d25d9386617c8e18aa3b01a4a8e555b8fc6556a465c6c3119551063d6911889670beca20437789660dda68dc84f1a354ba615992e8a66b205499a56318e6220d2944c589251133a64138ce8a11b0dcc8464f738db23dca751c38f1d45588e21e96229bf719cc6fd47b18d9e1ec2ad8c6772b6113d628b84f4a7970c5c9e545d38ac2174a997c67d265d4bd618692f4a4df024493751679052459a894c6c922514e7e43b939ea4d70c2c9354f5588fa3d5202ec2b300b958be42c885517823cc45e4479b8f3640fab16c7bb04764e4ab12c0ab28d957e644b8b48a1231bfc84887009f8f3b144b84ec7970a2d8465c8b048097012c76386411f4d3b1e0258d8b29d21904719886d18963b1c6a947af9f8e1e943d7886d0d9a277c15782ab1dae4d4c40355a9864254a449b47af8f5e1e946ac544f97622df46228b289def3bdc5c2404b851232ec0254c77983a1c5a51ecaa91659012e51e828918ee012c1c08d7d1926205440b8819289e4bac31f861f2802518e29686fea89f0cd419b82212c3256a292ccb4d17162e145c98b052ba62dcc58f94bf020e1304927952312922034a314e378b0238da8d3c21f234d315e29a86fe809731dc51e82890bf648b46be804b16b629cc5798b91173e2d14589835b020e58945e58f5b1f6a30044a283c3078a32fc6f2944f0a4218ea025c2891afa48b492c928f00962e145a78b3917422c1c20c83c701a60d6c190893717be409a025c28924b235f49168c572bf22b2c5aa8b4d151e4e345988b5715fe1104069835b020e23ac4a289a7025245fc1638ac50b96363c46682370982012aafcc2891afa496462b922d2bf258b459f8b0d078e1064600562d851235f492c8c572bf215d4916962d16822bf42208107134e172c2608b34ac5b0f1c2ba82891afa10646008b0f0d7e11044ea8b03098258ae9398afa9803034c1ad8c00abf33d449168b8b14ae2b5c54d8b372ba62e349098b05078e) (q (ReplayFast.packedGroup 6 0x63c7894d918cda3aa48be8e812312364431f8643281222e4b534d91982636447b3821f04425352b14cc1304f609c4a6ad407011136468d683e90ae236428c4d20d260258fcb1e920f13ea535483c4e81a2fa1d2c8c583871d0233ec4208815102e2064b1481631aba313437f840514ea50041d7861f0d424e628bec04d0e96462c2fb95e7107e205440b88192c52058c9a28efd1aba31340a086ff080a29d4a0083af0c3e22dc21c82d30d4a2012740d20d24324c04b1e930913ea3a048424ea9ac021e4ca0095031b4e12b42b886a90bee5382336c74b011e02340b49629107e19b48c487e90c861a846ae87fe8cdb58049af96a32802369c9cb4541ac7a15049844481890212b22a0c01700260054980963f241e41e44ff857509821cec8be42b7973e2e445de8af3156e2e045e193db24322cb4589857509821afc15b873b008a38446758ea913b615043368c9f0a3552f6a5e8b3085db0bb4a8d56ad831a11a2b55c1db033157861c295e08f3b1b2c13c879d0ef55aa649b9150ac4f589c37f852d00dd3c362608f0c9ba70be46e956a784425302972d40925c95a965df8ba1170648cc5db561f973e587c5de56a3a6be05a49d98c37010d4d7e046808f26bd518e110833aa31305a4a3f86211d2e500440d94629c6719047199189240e0fbc963853318621abc354947f0bee077ab50d63d250658fc984907913ea483caf185c0a427484c5c55201862605ac00980c32a56064c900552d965e2edc746835904260be4a96569f94d62abc57588c2ad3b298c5538ae311855a6e021803f0bc528f65ad8a3d16dd5a3e5de8bb50d6e5a3a7b3c30b1cf2058ca954e478b1e0c2c41090a1008605ac72386891ece004c06183312a55437e36790deaa5754ac1da5699900e1ffc16a82f4ad2f1cec75a5695902255fab49cb91176a2e0424e9364ad231e045a0568f8e663172850c31121415a365da8b8117861ccc62e8ce399c623b2b40c58f0bb217740419680ad17357437f5689869a3ed4a215687920e0862915c62724561882971d2e30bc55a161ab835f162d37e61ab8df8ad07011406991ecad0344f4313567f8b1e1764041861eacfb14dc25a510d902e21026f1d10d1bc559ee57483ae9aaf1adc3998d56acef14249e38624aa0b0c14451534b86161b64140967926961f3400a8169076a54148d64e4782d6206c72396770c4d35a62ba8d68acf31f3c13f934a980b301403756778a0646b2aa0c6cb0616087caa0567580d208846265673870646c618591ad23620cdc11080e900dd59ae382801f0e01599641191a529ae1a34980565fa2b20a124dfc4c3137d592e5be873b165158063a590a88d1b1a34af8c431111556ae58f836b297e0be46d2559590464694a6b91cf2c7a1a345f7555b807600dc01c90c6a3134624436553f886254fa92cd259062605ac66e553f82d230dca9f5551885e4e6c21880172be154fe046868d26be5652a80c42f086248329afc50b110949663f1827f2ab61b5c285877ca39f10bcaa84d158a12540486b4a858a160a0404347c3809619e433a83810cee1d2c423935f0d3a1a6c3e182f108ce0b8440247c38fd210eca9f402fa9d2012c33c86750cee0e04017920f177a1c34ad5872f150900be02586790cea53a433b91cf009619d4a748677070219e40178b9726022dd43998d150e1b0bc43e7924708d24baca7b8f0e805f012ca7486772cde197c2ba9259005e27e44d389af135232fc4a68a291a220c0420c897110fe1adc36086c30e1a1f043e18ae3154e493caf2c10d02162f62017d4e90702012c33b86750cf22e04b1f8419150a0bc4397802f248e53dc9758468a5733c9c4015259976e2e0c35b92b8a39f0e04b1e8b8916e61ccc5c98b852ba600bc92c804d248e473aa5ec04b0cee2d1c42a94bd194e2cdc59c8b3f009619e432f96612c9648b45a086bf2cc952f60258677168e329c33c865f2b5a215459b8b390aea598449c8afc994f52f45988ca71691576e1af8da4994f012c33b94e9194e2d72a5ed66b297a581caed8b69009619dcb338bbeabb7576c35f804b0cee1d2caf3935f2bca2f0aaedc04b0cee1d2caf395e5121952f6b3594bd16d2576ca748bbcabb7012c33b9600a97b59aca74804b0cee597c02586772cde576c35b94bcace32ed44498bb6acdf213c42a8bcaabb7576c02586770cbe15d4b37967116de0c044b88945147959c64498b6724762d7ab37cb71060225c44a28aa9165d576ea74804b0cee576ab35c04b0cee2d1c59c966b138a59b65998893168959ae0258677168e2cdc59f8b3d2cc62d14320886d0efe59ac9198b34acd73e9cac8566391262cca854c6cb215154fe3a5838119261ffc40c87a72a7e3572b26c9d524e54ae618092b8a97b2ed49cf8bb69ba32c2c6c2c5ad1caa32e206bc8db01ad24e618095f30b59243649c8b9e91bf0bc43c987cf10011ebe486831711be1ebc5aa86b70d7e59323d7c6770cf2197c3d78d85297a2ef41e38b991716197c6e854bd9b0a203c35b86bf297a598ab23c1dd070a473aa5ec3172cc252f43a5928f2c8d52f65da8b9716f22c2c1e389f9134e31ac85c8b24a39f17dc8e747afa97a19043d78fa71d8952f633b94bd177e59a65b4966791262ef2a5ec677062e1adc35f96672cb21d2c94794bcaccf2edcb258bc4a97b52f45e1565d8d6e) (ReplayFast.packedGroup 6 0x4b24232846103b60d540378a791dae09846018c3922f9300e59b82f9180530e67628c3914fa278c74087609daf48f49e14e819d8a1e046abcb97175e2cf42ba8d3f85f257f2542d18b080a0a84258804d096a0adcb5796b50f9a4d6c762855f0ade0e3cb4987b509023cfc3bf8a8508c20d5453c8d3f13c61d8413083af103e206430f80f1107d34fe76289d71a2a35fcab496a518733b144eb8d151afe30e453e4d15972e2de45d7945f164929e653c8bb094fb29f459a4a85aa4e116c02e94a3108112c63a5928f0fd215bc33a855f0902355479f92c91e0e3572240c2f328121abc30f845f221910168c582a101ea0134202872f09623b149ad84b5056e4ecc08c8eeb2d6a15bc26b877f0ff2438ca5a848125920ebc23082f706220d5441e808b0d524fc431494b92c1612dc6018a852a59300e5c28b8b16e6529c5c44a859d8a29f45428b97175e4f4c8644a85a7b229e43db923094fb2dec5be8b792a5e2c72240c06d0c7e120226bc56f2232007ca0494070d5e135c0ed952500dd12d6a4586792c8d12c602694f7259253e4af0881d103e0adc68a96a32d69101607a918b1afa0adc9d9840502323bacb5a856f100a1ffc17994090f661206a0384fb27c9101615b96a32d6a15bc9af87fe856f19d433c96b481eb1d2c6be928f01ea15c4964840510020adc1798a7514fa088a202c57125921ea46ae87fb2812076c0b18d3303310ade3a58ed709021c0207ac8050ffe0bcc3d38d5d28124b240ed816303321abc35984631d2e03d479690530cea4802150d18b080a0a84046924b06160adc3e782db05c20b5476283af235a15c431f8e810cbe12c439784b48963579c40393550efe4ce483642b7880a492c18582a123160adc16982d909621cbc54292050ae21fdc8d692651a7e081491d8d571d8a4e7cb2b95f518ba271c6308c03112621e45b488a716c548ee7628b91177a2f2c59682372d1948168c582a12496101415b82d905a612c4542872f27321dfc871906d240a197c91d4d57977e2e4c8098b83176e4d541c18d56a40b0b64185934b240a54ac73c82b128121aa435785f729c54d2e8d6839f00ba14b4311506d97964f6cb5b4a85acf24d2ca7b86d7235a481404444b19e1e20048d69265240a01a49c242b78122136425891ad0ae22a1432f82b70e5e2a0483644b5896a48ee6018bbf17262e845c1923b176d12d65cf8b91177a2f2c5c093db23f90ade25891ad0ae2579c15b44b1861634841d7816302d62ba473c42b7a6aa024426c808d096220143ff865f059e12d415b9339acae300c6bf9087aa6e2eba77dc819102a09fc7724a8184fe53dc25a93c12ab205ac54044b58f2e3c9c25a816326722a0261cc9cb13ae575c9be4a85811a3a04a04827105de200c171805d1df6090a540cf8515020222258c08d100a0b4c17794091d010a86202918b210e12c4925830b05421fc4542843927663a0431f8643235a59eca604a858fd6007c3f8808f2d5e13643f481b1269653dc54086af235a021caa3940885431014925918b210e12c415085710ade1fdca6a91ad061605a454283b50c8650245748279117239e2150c30b29e230e421c93b305423a04401863f0c8650249c2c2b1298130e6185808f187206c435786b10c7e190ca0485f7107a22e4a60821b270930e60b4830b054234848ac83b710060fa4a048c3928fd53c69a594f726be46b4a7d88032a0610e417a9547010d2a160b48c1328fe3a5c3108a8510361dda925d18b080a0e3cb49924b177e2e4c5c18b71176e2d1c59783d12d0a0be482b4e819d0217dc35454b59e4630e400e801527cb135ca5c535faa123c9a925c38f296a5a4a864c5752bf9421e33a867929a912c6202918b210e594421c808f02d2492c3f4935f269612c4864808729e250248d69546a4970c2c9838571235a0ed492582a728124f943d95651a10e579c185840523164ecc15096512d5e46242b78f3f0f9a3a04871940901e652aab28c30b1e1e20048d694fb0f66438c1588e78a10f10148c596b319f6577c1c38841102e20648438439011e05a4310862728121a8498396210fd21dc415583b4a10f20649d982a12ca25abcb2a856f1e7e421c74055df973e2e445da8b81168a2cb4aef8b12ad6f2e7c5c88bbd176a48cc5c056b593ea41e42e093012c7e58f4aef9084ad67462c202838f0bee211c41f9693296a35e2b58d23716c10a8617a82a105560eba843d40900ba421ab57c08f2d461fa2b28d3071e1e20042b78f6702d2058c83c920d002e00542e0920f261242147938735285e27faa6ad20d2432224c98451a1a812501a8becf632d49457eb288b609ecf205c8d086209d5315c43508e969af326145a3466d91262c02202c74b0cda19d433c8ea9231210146bc88b705a60b646aa88010f5249926bccf6702c658646ae94ab00de15c46bc8d549ecf0c2c69083b7235a0b3c6aa44058cf21d2c1c38cfb10821a6c20288b71e270b4c4024ea98cda19e433a865f0e9617dcaf3883f251e205440b8541080a22dc16988051aaa200434b8d5d02c61894a00850f1b2300747e64405903220548c58d9102c631342028e2c9b23206440b881522be0edc321827b0c4a50047e6466d8e9619b46c880910ade10e49d9917d1d0218fc32194091aba5a9c79f838705420aac9fe88409d031abca7181df0c42))))) (q (q (q (ReplayFast.packedGroup 6 0x18f4a4c86af0be6538a26fc4b709be4b8a4fbc9f70f8d4e165cd8b7d29422ec29becbbd173e2e045e193551d094a3e026813e8277547c2c48621111a1f5ca149435185e16cc0ae909702764a3a9afcb69167e465c5aa53598d9e087438053558e624d2e39b8b78a6732ee45cd8b7d28be2ca297ed2eb26b14ab659f83c717794a3e231947308cd49963ed8e60a4971bdc00f523d8cee3ab23f3c8290fce221a91dc6c90952437c4108313008148c65e08bb30f022f1a90bc73d0e7e2c72902d21725c1480618590bd07ce0a8c1da51cf904638828dec7d1187539d635b82f924e6084c73a518f81c216da8c4c5f5070d1bce86586f30ef13c5678a86771ae11bce86586f30ef93c5641194d71e2945f68298811088944365b48b0116c62d7c8298b1a921b24345de50c9a8d62d5278ac5890c7a57ac33b8f148d171a2c6685087818a04a2841d053098220346ff506d93821adc829c4c1046e0d940838af524e50ade3a482b69e970c3c6214f11985a3f34111806d09593b5e65c8b1294034bf454848bd8fbe1df226bc04b104a03d434680f5009620943a491a529ae0ade3e892ac81eb012c2408e810da61b5436880f502d206fc78840f580961d2474086c909022094339883f0bee03d46498ed7056d03d6025882509021d2445c867509ae22f400980f5059e367245ec04b1d0254cc36a86d3140222f45034f138872357a788c08d010e0c4c6af4eeb9b66005276bc7d505e23674787869f2a353af680987ae9d03120402588250e9238cc7408db30cf20052754c41316dd3a0602584810cf220943a48e33194e3a040208013110a03d2740c8250e9238cc00b87d505aa22e44024e338ac215943914d5facbe0eda16ac2d505a21c9245cc69b107d221616b82db0e49120602588250902206c36986d50da21b243a4883f0bd617dc4428c931abe22e404480872d69357e04587d3080a4eca442ce330da21b54369881b110a22e404480872caa2812442c08f0122022c21c93b28903012c41288850e921f4c2b782a1100a1ffc15694090d5e1aa431185f70902538a671cb97115e2c2a655c4d1282530e65c996431741221602588250e92357c442801d062236cc00a81692456163c420883f0bee3aa4269872903fa0ed41db844d03620e1c357863f2359221602588250e92357c67188b90082468461c8e81110a120c6554e818e9220941778dfb1b3932ae02588250e92338c39187290faa32ac4104dfb8d4220fa6afc749104a1f244588d5725ca46842c784d29aaf09e43cc8776917305ac45c8c129a7f01ac7a548b9ab1622e2671c5950b2e0102653c39b149630f439240418082010c3944c398c3e18840b4839b0906010a601c30b18852a1618893629503005c00a969a8f870be459e47af97262e0c5a38b2f162a55fc5db439b8e52485439142a18abe156c39141278e4a158c394404b826219dc0258e331046221c3da839b086210bc6fd81272b2a535c6b896652c7e4e6c00b85c10026483c90c957713fd049e0988677009638cc411918f073637ec09394d70e960a842fb81ee824f04c433b804b073610c42178823231e221c6fd870d2312157c2ac94e1024e18fc32194090b2e5a9a386c38318b1049e313816b0752049c41042a1886210bc2039085239e540490c9301054227d219fc4c1210509d6ac78b7a826300bc339804b104e19cc2c785eb0bba504c41f88432cfe020c3a594090c4e09d4b4081310d6215bc3fb87fd090e0cfc41044d7916e3c4c21c43a58d7e1d82150c3d11801049e36686cf011503d61898d5e805f20c407a87af0096329ca5e865f0cea19e41c087c3005e2d3c5aa8b4d16ba2d2c9418b530e661adc38691bd23f903d615080f506163d341ef8381066e049c1d284b5ac3212c657483b4874b0134af041278702049c21383df1e9a375cb30821f0442205cb0c940918a61894a009600824f0f7c5ed846303ba586207ac2a123160e3c07a8407084e10941d2804d2d2612d4b5a82b7180615bc09387cd26be135c202412794fa3b149ad8ed70962564469f8b9b024e2c3a1d2c74b2cc20e942b78675080a157c2408f3f0f523574a0481db14a10e961d2963c880b15bc33a880505e6115ca0486ae874b27d4980963f241e421483c810701a60d6c02282f9046e47b207ad18b05421014046966101ea577c60183a50f6a1f3c762935b14fa12c476b4a7d9afe421c5bc44b19d8a29f46ab93d92bae271c63088a729850e96150840501ea024404696612316300caef84d905e212c43978a811d8a4d6c542877f1dae0e94230835514f234fc6718c39045609841714d3fa6de1edc9ec43a59d8a3b5c3bf83b925920f8402e852d074a0b8c1158d3f0cbe338c9b78ebd2b21338e53e8ec51d02355c9ec8ce32bad34fe7628ed70c3e15cc69f4ed7977e2e845c18b47098254b269fcd3f26de564443c8ebda7b21edc75e4d3f94fa3b147408d3f27b2127491a89d511d934fe5cb8baf1a7e2cf2740cbb9173648cc5d843a584f60e949dc8624950b0bc440185712592546c0ed869f0d4a01bcb148ed689630bc478788052592546c353869f0d4a20fcb1493fc81eb0bc43a580f51aaa0b6c964951b075e076c40c8d5d1e2220fa202d18b05420e3c20287b509620134b4984b5056e5abcb5a856f0abe1f349ad8a850e5e1fac3f9801f29de) (ReplayFast.packedGroup 6 0x48f4425885d11762d845b1856f29ae1f5c35f8575102e28b44d38671138a01b46108b672c620d549b68bcc938b19dc4e24671a9ae205c09d8b610aea1f5c2b78677140e266447b82f9060a0c0c59986710116304c0b593cf0c7e480461080df16ce305e96f96308ce3293c549813b16c214f443b85fb08d6228c3384a078fae535c2b78677140e305c6098bcd281258c46108b66945b535c35f87d70ade04ec5b0884b1a6e32fc4b882f91666305c5168c3d16cd305ea6b881702762d8433b8a07182605ac9e786290c7e305c9004a078fae535c2b7813b16c219dc50393c9234218a46108b5f0b4212745b349bda0c204f409d89ff0e3e48f4425867710ba282c5048d670ade535c3eb8817111a10a445d8b6116c61afc2ba897105f22ccc4de8d0916ce308451693cf0115342609d8b610d7e34dc61ec7811bc22d7a516c8170cee087c61094b92812539c6ae49bd949e2a4c09d8b610a7a21dc2fd846b219e19c65af89bd0ce11c7e91e868d0276483c980963d00260054906857508521c7c6af8163145a421417c835d0882282c56cc8350e6e58fa516c3df1a120a8c1d749ff912e04f2461c7870f122312460c017002600544ff489b8eae0e4a338c9f9299a06a4338413da0c219dc09e858f1056348c611903111332a0461e855f271e2b6431383538bda44f209ed0610cee48f409e828906a6023c3eb888d080a10ca1a9c89b027a2d6c7b59061027648f45e18bbd0d7e2e445cf8575156e29cc57988772432066caaf8301141225c44a289a713aa23045b788992aa628b43da947f06a523061b194a2827b226c5e19061027648f45de86bf173e2adc5398af3172219dc34692190a7a15bca6b87d7111a101c2148b6f06c604f4314863f281230845da87312c62230c36d8a09096e130c0628bdf27ae230430a82f924022d12610c7a929720aa440148c38aea1cc4b1893cd141e282424b8c1b1ace1c5461085ca827b535c33b87d7111a10a45b78363102e15bc29e868d156e29cc579813b1722187c31094990d5e13ec0b1839f03be04e4037813d2aae0a2c5c08b450e6e130417c88351416283c5048cbf18d635dc60d8bdf079e42c4b16820b11852716a04861f27fa1882346c677086205a43468f67102e18fc310489ba0c219dcad88641297a222c74b8c3d11362b64a46855f1fc9226e74b94bd20c204ec91e953323662714a74920f2c7a17049c290850e62282444d4e978cee52f44458641036e4e5c6188e96a0c319dc09d87e729aa41845c78bc1173a2eec2ba94e1178e1f64acd888d16da10bc5ac830129df11044a28aa91655418633b87e729aa04ec83094ef10ba225ca78959b16d62d245b08b6329ef1afc18085750882269c4ea8a0b16be1cdc26095cd299953c6acd88baa9df19dc3f3906129aa04eca7787d92b3656c47b58bc316de1afc1b18b810e6e557c63f54ef977a53863ec95b0a0c319dc83054d59a460b8461154c38aea1afc5058a0f1412110460d8d6706022d2c39b84c127965332a5ec8170cee56d298fc6c9263d52e640a966aa96b1ae45b354a78e7220d2a51c83528ff1cdc5c0547388523412a35d3f51cf1489624184d282db004c9159225002605b4287545f96c62dac60786b922b524ce5c28b4d1dee24cc7635445920a172aa1ec951232d4fc636487450e4540c62c781bb036e40c456c4a8180262a02956c509102a205cad3877d255a006414149bfab4651a21a9c3011de626fc71b93f117d208ec20a810b06a507f60fe8240a86b08dc12e543186ba2ce2a14c8c51bde228c9f8810b058d501e5f488a31bde23cc13283c302ae0e5a9fec1632b190a8e1518284805b00ec01b802d153d4fc64668be90216363a9f2c40916ad4e169808013002e005494185c1210a15d49c289fea7b32dfc24e8bb2a4cf1b2493351d78f261b2c8eb53cb868e1c521dec3bd11414f063a386c9073527ce45189f2a773118423392c925d60acc0c78402a7672d24a948b32a7531cf45d7539babee2ce249cc93916214e666c28afaa70b1ae4a94537d87724542982c2f3100104de232813708c14b9e4a28ac4a06340c431352e3958e43bc56151c5a45a471294ec05d25394ab60478509244946769e58bcd1685417e1ae836915f940c62ad8483245505b603584ff010e05b2802c21f23393c5640a888a9b974ab45aa4d8997861ae45da4ce38d6a372c7624cd9a836338a343c42b0fc622321a4d53f20ed04ee33b813b247a16243e5888d110e20541a48f1505121a1caea83770c7a3364a1893a90f2650f46c44f159aae4b9a6a6cb81173e35345da4d899b121c02628c2212009310671b8970985f1b04818413ba47a19dc09d882b0c7a1794b3f413b8cee48f462085890c7a187c66c959b185e0a2409d4c2fab3618f488585890c3e3364214871f02d2223498293f10fae56ec00a8c2f00da0a148bc90969883162433b863d0c3e13b466c8c51247a3c5497193990ad215c42b782890a1e3afc24595d50f6a1f643f694290d5a17cc37f905f1d8a4b7c45d9355106a282c50789e118364e149be8c41273522ee45d8b6882774ecc3eb94452852564ca1a85710fea0574216806f08ca0fc409d53b38b1218f430f95d5111a101475f539b975e2de45cb8737114d4e6666c81690b1218f430f92e30ae215bc28793f120c310bc83052e399b2)) (q (ReplayFast.packedGroup 6 0x2441688d9d117248ac763cee917da2e12240c7d30faa457c2ba8bed260219e491543499d464efc1a4830110262534240965a8c2f4efc5c18377165e404c5e28b5d176e3d8c3a083012685166675193bf28fe08ac39486b508022e0c1bb8b2f20262d745db8f630e82185a200d3bf08022514b2d96391d8e3b7c1808575277912064498ed68803254476f944c81e71d2441288b110820d5441f85f11922579c6498019061a1b5408c87230e521f443e99215045610049b185990cf2120421a80f306760ee49b5850f27fa052ca3f8ea3a2c23a8ca21547fa6b64f644a289512ac65136b1c8b5ca7fb19e431186a303814f667c593eb06a103ceb0c80f3031a07022ccc749104a20fc2f88019061a32442cc4f639ec62f2a9ebc87f0cc6596a9e7cba317561e045d34abd957a2e529e4c24d0b4a4f1e5c0849d17694f065ca8ee91d032e8c5c38b23174e3a045bb5397867642f41f39396a6c74d8c19d83fb1b7a4e5e2b89698a6c70cc4079819510e910063e88749104a20fc2f88c910082324c6d884009d031ae46edc49d0e82376a200c6d5061a00648718e790566100474085998b324d8a020c749104a1b24020801d043e20fc2f88c2ca5cb1f4c9834ee997da3ba2020c0410d921d24412884125ca11ec2428d8d271f0cac621536d96de18b45b0534d95fe2d3c58c938d2a454c5e7518f8a80831b243a4882500824b9497c84d325fa090409352fd85aa3672972c6c920364fc27a5c82527e21f4c9e040418e921b2441280410b263d2a96fc67f0bd61772956d20902594a9e33e86a8a4b344ac6b2808f1e5948868ac9221076146868d08f2ca48b06f4796518f8bce463c05b523d90a2214c5d3518fa31e44ae2f38587104e44ac693518f8bce161c8c791a1811e06f46b292e0a31f3cb408b85b50036196425740b78b0e209c2db9317016e006c69394810bbd46162fa858d231d44ce26784aea19f0d5434547a390e21e8c69250b1977e418611b8ac4a06317c441f4fc7897612fc5ec4f9d85f2271c4e88bdf123e2504562825b02420c8a7b5c35d05f21cf48c14f6790de21b41f68d249e6321ac362878e9d2f1b1c4b84e718906143e150850e9c432e4c80985a49a13207440f848c98431a3c74c401182760042439c3f510e52fb62bb857517292f7600d811c979b10ac2334aad86ea0bfc063832295032edc8098b9306ee376a516c5590aca1ac2503cdb1226527ee056818117c9271607783830bea4a9c0a449bf8aee2eb2346c5dd022a2a02345c8251c410db61b683d10c5a330233bc52b00dd19c63648f38834306840cf834c86ef2e4ca418bb6827b4f645c7413b827604f4025867723790d2658d8b0106ca0a265b38b010602517a09ec677027a19c409d8377171e04f433b926517761a345ce868b102a52f45e3834916b20a2442783012afa58dc5d9468b8cee04f43e5888686930ddc09e925906910dde09e867706ee19c604887e10ce24ab444343778cee04f4932813b0d161a341bb8687137e1f2ca3488872aa610a440a80172506004c00a920f260258f4144957d109e0c044e0905913f50dde09e867724ca1a3409d868b11761f2c4439193111a205440c89c505120ddcabe89ff289a50249a6862102c2281c44b8b6316922d845b38b5f109e4912503ca4b16de0d8c5da87312c62486450582d9273a34dc3bf8bed140927163e58677138927fe3cc8aad100127166ab92e4855b0ab415984648d1b19dc2c7882b1a4653548c2468b8cee3cc2338c5090fc219dc62493c725ca189ca858f9c827b19dc09e868b0fae22343388289080a5682338c677027a1f5c44694d7102e15bc345906108522714610874d260d05b62209520827b04f4830867720ee05b48188d2282db04f483090770d1a2d641808e97178e04ec5e08b8f173a15d491e8bbb0d7e11044ea816d16da554c3da8b2b1bfa1cec5bf416d827a418483b868d16b20c0474b813b171e2e742ba8bc1247a2eeca778bc6827b19c433b813d0d160a240b687d7080a22320b6c6710cee559c09ed0610cee04f42c7882b1a4640c4540413d827a41840b68b9b13fe0d9c59449ff918226f48df88291772554c3da8b29046e1ce45ee8834937b225c5b5416da0c227fc91e816d26022e645b186bf2aa61ed4ac28b210e3f1ce4738416d8ce219dc91e906113fe04f409d871f102e05b4516842d03aa554c5e689bd140e530c41a8c138e721cdc58e49bda47a26f491e8c13164e30f67268b7a982719c491e8b5520c227fc1808bcd0aea04ec33b813d05121c7c40b816d10ba28b40ea819b102a3dac5058a09197e31ac4b88fc717be359c36286c7164e304cb3a94090c42564c356857125fa17e2609cb5506022aac5738a670aea2cfc7fa900f2852028c5bd4bcd8ce204ec09e923d10ba3dac5a693911716576409d8ad98e6e2dca516c13b10ba22ec5a494f716c1281e1aa84670fea0bccab249bd86ce2c9a0b6c677002e00540b6471f90ba3dac443871f0f6a15d44de91bf2506483c180844114162b641b39078937b22ec5a486bf060225c44ea8a0b137a20cc7428b5e937b20d444cc73716bd1c7eb1e91bf16c119c683086770d1a19c42c7882b1a46226461146718d1a418433b8671118227fc4de8b6a8ce304f4830867713fe1c7c33889bd885250da338c9bd20c204f409d89ff0e3e) (ReplayFast.packedGroup 6 0x170446087b50f2658043ba8a35280103de18b9309002a005c00980431f0e41b407a8ae101ee4c04331938f0b823d2c3a585410d963c429c7c015002e004c18b803d0dba591cb5a40f7ac7e005400b801320da28347c380f515c215dc83c8317007a3f949c689c12afe27d41c285ef01ed4e363a58cbaa0db41e48368817104a209c90793012c7e0d6439d84c1270a27d41c285f5108e39d43a585c0a70b08dc1ac82f9020e420c72a8ac4a0db41e417c8017002a004c7b48fa5260227d4b1f85f1107e31bc3a5906d241d3e1e83c835905f20c5c9848015002e004c4d984191f0e4e147b48fa5260227d44578107128a252c635890500ca26c46c592192b060c8406284b0a70b005c0098015136610641ac82f9102a2094681920f243208dc1a58945129231ac60d8c67153208142e0874b2c7e1c0439d87931d6a23027c3d309002e004c00a89b310aa106483c835905f225840198a0d1f0e2094413920f02624c0411b8ae117da198c1a5938d185e25144a58cbf12de26ec482932320b6181c35b86c300be145c7d04f87802a005c0098a0d136641e41ac82f9062e010c9c78f4b0e9222c44e0884104260e144fa8f87199e4e1449b538f802a005c0098a0d2612106483c835905f20c5c9078131046e2b841a58577128a26ec35a86b70b821d2c7884f698bce3da27c3c015002e004c0218fe51f3e1d242f58f86a71b012c5708015002e004c50686290c5a28147d38540a717209c7b4c5871ed14dde1dd9056a6d703ac0ec8140a6c7439c32882b310d94d3632885b49f0f3e1c4168728a6870e0442352e5912e492e8908a04a42b005400b8013112228146d88895241a48546c58ae1141a42148c58f8d1c1223046d689c10d723dacb1f522ba31626ca90ac017002a004c44891759a0628128b0c57f0d8a25c28afcbdb02de01ac0c3850d217a2ba43c98774a16b1584b40501b8b6e14d46395013832e19727d8c52f0a6a1aba089c5f320c500fe08a81131dd600fa2ebc82d0bae06f41cd4f3d81a2168a68fc8271a3d3c4e41286c920363ec2774cb49112e36c45ad4ed79032205c07791749d070fd465a4e79904e522a6f5d2b70b69376e27887b90ebd326602e81970dae32626cec05d032e1b5c3828c998a6a11f49dd806e9807162c25485b900ba1c124ecc73f106a3094901493395be04ec57b4547909a001c05592ed223a151c27b4617a49657aa2ccc1bd028d12c62f891008903099c1c943bd877e0ef2235cf3d134d1006369847b22ed0d26185918707d621bc6a993f5031612c2195c893162502166d8808481e72e5c5908b7520461d04ae24085904a1d24042801d0da645dc24180f30f921c9412088850ef903ce41287491922021400e86d3065645dc242883f0be201040798c030c2d0cae3a488250fa21c9412082dd25fa22e44464289a02604ec76340f380821d24412883f0be221041aa8c912bce324c9bb832b09ae03cca0295f5271a21dc751828881e71d24412883f0be2324c042801d0da645dc25b832b09ae579c64889330082367443b8ea3086a4ddc2cc84cd0906006c08c884106aa11ac3ea8349002e4ff40a5815d08020ee40798e7916a62bfc5a58b4f27d62d2458c82f713b212743a08dea88d721dc7519177096e1c94115934d0513224c144432b904a1d246489377008220fc2f88085003a1b4c8bb84b710820d54af38c931d8e367419580410e92579c4128c91107e17c4042801d0da645dc25b8ec710ee4ddc2cc846b003621041aa8c9309021ed4392822b04820b5478788010f66438c15994c11cf23a8c17b915b27b112067638d9d10ee4ddc2408ddb1b462d9c5d18e83082632626edd65726ee376c4d3965b1d0737fc85786631611376e24e8d37197e20ec05193230c6e18b45518adf16464f3c6b786ec9b3b2e045898b2d17222e7c5da93c7008a37fc3a090b509cd166604288250e9200743699177090a4e3c420448196c2104c77443499b120cae407834911260caa1a4d4a9082652d2195cb0128be2d9a079c3c1051102163a488251922324c2cc80f3010a1b547414085904a1d240208c93192220fc2cc80f3010a1f443da884106660cac1978ae9040a22c41aa85f12bce08948bb806d23c60ac435a881b2b76201c6d888b90d424d6c30f8ec71502357c2408ee906922d4c5a58b1916b61d0424e8e130c5a2d426afc3b5075e06dc45b4a81880e0ebc75140858e461c9c36a8241010a0b4415888008b33134c97c809125c903ce3a48825107e17c464895e70082324c45880f322ee1ad440d881d1b62166426b8ec71b3a4d6c6ed87b50fa61f5476b8d5f1e26101c0dd808701860314774915f2792266465893d717062cbc5db8f630e822a028afd3cf27813ba65c28b931dee2e1c0328c9999324f5a76bd61929c60cec9cb805d14a206e43494ddb8e4e090416882dd05ae3c3c9ca4d9d8e921f448d282410e4d166641287491b62324c2cc87d118762224393868305ba10ca2ccc8250e9203cc8bb881d0d6a22c44208355107e17c464895e70082324c24083b9067603142cc938b06933a8c9df828907822f2c5cf857506910a265b18575051116665a98b4b169a2c645ad8b57271a1e046ed44818e922094649944d008220943a48c91107e17c44588c930c2e579c42083550b32052c8bb881b0d6a0d2424087270482))) (q (q (ReplayFast.packedGroup 6 0x1ce4661920d06ce00f446793010afa20d450589f5088223043c987cb146905ce09d8ae101ee41dc83c87390026005400b8fe506ce20d45048d67007a233c9808c890afa213411b8bdf141e306c505898f12c200cc17c8ac5069625c40d3917311a20b2c0a1963e807b03dc83b8015002e004c5068dd9243204ec570862d109a15dc83c87391986483441a8a0b141e32fc4b78c1b0b42123c01e908513ea203c4d88dfd029605cc3da911d08523c7a4fad079046e03dc83b8739106a28245ef8a0b02762b844268017002611044b8834b11821ad420387930f961c143bb915f185100f600a80170026283409d8ae1197e0934062896f0c5a21342bb907901ee41dc39c803d1fca0be46e6844112e227d446086b503ba1e4c3e581410eea17b4276850d0a4e14ac65086069bb341e407b90770e72330c6d6920c998704ec570907901ee41dc00b8015002610f41bc8897140a4b943d2918b136e18a4692865110de26cc8428a0d055e216c17c88350aee282c63fccbf205225c25fed5290e7a31fa4dbd20d01ee41dc00b80150026225c6d88a048817102c7b349b1802e005400982f90602421467889b2918f4cdc0698bfc8f473944b18466f9c06394499b45c181ee224483b454181ee485483b440b97f21e8a0d5c85b02a207142058665020a50f40d5434985f615f40a98101018e44e4463893e856f0bec96b41319bb21c5a07bd63f002e005400989b7026215044fa85f50026005400b8cc32602010c1a485c11e96483c260874b01ee483415b9309082608dc709959724e626cc4ed89dd120a253402f90651362421433784ab2ce5384e11b873b06be130400b80150026263c4b080330d6a203440786c30d7e1b046d288c11292252c3c9891b1836241438087170b9644b4102902d2bc9150600a8017002604c46618541260111168be880d08890d260098015002e04c46619301069215044fa4cc3904e3da22a0c2b7261204c407b920d002e00540098541140a547c570857d0cc636149154541856e4c2407b96528693004c00a8017026217d49c593010dba03dc906803d18de483c39986b709820d2440b9079152a0d7c73a90848693004c00a8017026217d49c5930118de483c26080f7241a0adc98484131a7a41e4842823724e6307483242b7826203dc9068017002a004c41182b71ed2483c98084c10692281487392d9077242142a089c10d6e41e493982132c110d2609883490b8215063a585f103dd0d2609d8ae1109a0adc9078013002a005c36e86b7136e0adc9078013002a005c09888231ed24c04260813b15c215f407b920d007a45f493989f513aa2a5472b89708263005c00a801312c200cc5068131138212742a0872f0e92483c02590790d6e2b842bb8cc30692213431689c91c261684b0a87810f16079c4cc8305118231844b68d7124e6197c25f84bb1f22181a1a4ccc3002e00540098131138215043a4920f0d6e41e4506849d01ee48344c78033140a268498084c12b2e26cc21f83492109330e00a8017002628342a0874900962b842bb81311382483c35b907901ee483498488532caa28146618629230e586c4d94cc390a615dc00b801500265854180922a8a83005c00a80130262270450680f7241a010c83c835f0a8226c409d804b01ea021441291771366421491686b52bb9150600a8017002628342bb90790a8228148c589b3198636c48424cc3860203dc906835f002e0054009813113822834abf83bb13ea415c2fb8c6f241d150600a8017002628342bb8131138241e43a080f7241a0d7c24e862d0b42267c4d18c1112821504842821307a245aa2a0c99f1aee26646308017002a004c09889c120f21d04506849d01ee0214af3920f13ea08dc05090030f6a15a49834131802a005c00980f7241a010c7a5874b241e04c484290790a82580446086bf2bce27d48be8cbb2601150600b80f70e9612b429785370a812806256852f0a8301b4b4c4131802a005c00980431e96012c5708a0d026218a4316924a8263005400b8013141a010c7a5804b15c215dc907874b01ee48340988a050f4a1504500885710da23046d3960094030be440996051282123c383820526fa21ba2a0c7a5002e1ad435f86ff1182369c7d34131802a005c0098a0d00863d2c0258ae10aee483c3a580f7241a0f4442681310d6a1afc61688c1040a58048a8848f198504c607b920d07a20be4409889312824c2488481ef0bee27d207bc015002e004c07b813b10460adc570920f0262324c84282f90a824c047ef89a1141a48642bb862d109a58fcb0a85c11e22406435a8de313e91506b1f80f7104604c46499085056e483c83c93852c9e27d2098c017002a004c01e907901ee0adc907823702762b84397874b2c7e270435b8131260213042be90c7020e591c4fa413181ee0adc9078017002a004c3a589c10d6e58fc397813b15c2208c4d08f692432283442685770c5a1274b028e1305f20c0410290851e9a26ca07bc017002a004c83c80f7210a0e0434585410e5e1d2cb1f89c102624c044138d1f1ed25a849358a008263483c35b872f046e4c2400b8015002613046a589db120a017c4d88131239a27d482988111bfd150607b908507021a2c907930920f2324c4238815104e4c042a085f102611506b1f84c10e7608dc570805f1356306c6a58eb50e2e) (ReplayFast.packedGroup 6 0x48440c5806ea0c717c484d85b520c6039607280869b9f0be46e7515f9dfa48828aacbbf16e22cbc5548b5c862b15dc12685a101460344064831499b7165466d5131850254e27e9c6c11fa50af6216842b0579437640b91b2a1af1b4c26785d7a84a19ec9a885d72849426e94592fea10b1c0437f8221095601ba83cc0ef20ef194c2da506d85620892690d31309a2004c1ef842702ca34827c3c6d10a5a49c47c34e27849a18b47135057884e0eba3efc7dd0fbe004a814d27f05b23e7e21380128b2f165c2ca80869d9706fc7654089904a324a043c0870111022e47c81ca8113022c04480129f0f1d9c3914f698f2e15c43ff4f4ba592109c2324f4997262cbc58a8b470f5e0dc4aa44cbd81a6084c1ac82f9199e32f434a4eed870a3bb278fcb8f0c5a2ea2785c7d50fa6004a74ac5f90d59395e3318baa9c27106c86e8bd699cb339428486850b1e187c0c586d121ad11de36891308527215442d8ba102762e520f8c84d12a626d450f83950726181c43481f108ee14641498fa89bf71ae435b8b0f15422c326f0cb5516d232e45864dd9960e2c845ba8b852afe2e5a6e8c6d11ee1330e406803b006e173a650c301169d303633e888c95c3041c6078e5500c92a9607d88ce94c303b42f9934c946b24140324a0d9d6a30740b940338d221a3c0194a05806e00e456249fd82a651b24fac57d2bf927ce41189c1a37e486c4dbc0130d0248724d9c57725750fbe7b38a2f0cae0fbc438479b8cc6531a323c8172bce521c07693e32515122643686ff02e314d46ac40f996ca2c8c5448ba28087102c7d38db10f2a195432b8d250c8221bc15782ab054a26b424587b50f921f3c3e6801302e2010c59f8b311f3203e43f889b30f362cd44138b3d0e6648b4afe8b3881f336c44d68b4708162cc47048b331f4e190459d8651166e1e5432a865710de349415582a509161f2459f87cd0f9e18a4b10883d0e962cf459a80f92736198c45a40f98026382492a86b103a6538c0d780f92616191c74a41718c8219442b98ec7104e17ac33f92df136606bc35840439b62102c91687951f4e195432b864110de349415582a509161f343e78013135a36c41aa840b1c12010c40a88391af21dec21a88071f1a143434b86a512e2006c4a28171038203ecb4440438f2a3e9c32a86570c8221bc69282ab054a122c3e687cf0f9226b41aa89b32c4220f4021877b0a1a006c00e84891e91010e3ca8fa70caa195c320886f1a4a0aac152848b0f9a1f243e789ad1366588439780130f6a0ee432886290816382440d86d90d961b5c2438043018a50fc190893d126e24fc60d8bdf11ee332468a9383181a55a2021c6d70db2010c704909b0d62074ca7181af261526ce3f88dfa89171de45fb8803091615bc28649ad9f4e34943ca886f054a19043e58823236626b24d8c94712021adcab049ad90da1ddc3bc86550dae14324c7cb9716ce37445a94961ab4222242b2888a92bb14dc2d9489d893a2c0a25ac4b5066d191e41385910bb915062d985b50a6e1caa07ac3eb10e222742a0813b0c8e03d244ec3eb10de21c429c8cdf0616006444e8bf500de455405c929e913b01a40ca8ed28a830fac43788710a72337c1858f0b054e371c037946b032a07dc7694485861605bca9584391a41010e0458089010e03da01ecfb3090a1ca200acb4b16ea3614581401381ee41dc83c8f9f0a824c2400a80170026010c019920f2c7e1d0c01e88290fa24fc44e08835141634dc784928102762b844608857110e227490c889724061e04997920d040a37849808a0d0afa26c44b8489d8066483c2a093090fa220a4444889d231610ca44ec033241e150498488290fa203dc83b90791f3e005400b8013008658fc3a18f0927e24a0409d8ae11182215c01e89ad1a0610a4506922d23051f1e39f94de8b830c8c18f8181053e2572236c0450a3500ce07b9077057a4834019889526110af62e08015002e004c15e8a0508da2a922e0c0170026005407b907720f21ce415e8a05135a42141b98835141e306c01994c5261111b607b907720f21ce40098017002a0af450289ad210a0dcc41a8a0917be00cc0b99308857b00cc2e0930882e70d9c11b91ee806741e407b90770e723f9400b8015002604ec570803d106a282c019857d0aee4c044678a0c807b41e407b836720ed00ce07b907720f21ce40198a0f113900ce00b8015002603dc83b803d13821adc09d8ae102e6486442689711a6e21dc83c89610066246c60d82bd2c2e26e435b873906ce08dc6fe8305060634ac6a5854d08da27cc3e342bd802e005400980f720ee00f44e086b702762b840b99219109a25c417c90851a6e41e48448d01197e1ce44c789610066081410482bd141a26dc4d8c0170026005418089b305f2421417b813b13620f7c95f42bd909a18b412694eb0b42125c37289fb10d105ce6358d37002e0054009803d138203dc83b907902e642141b982f9042639cc530831e82e7005c00a8013135a26da0a1c85713f901265048bdf046e0d9c5078c1b0e721c4c407834f0696069c3608717219a359c48d8143020e042c7de8be900920af201ed07901ee41dc39c8017002a004c661920d06ce00f48ba907901ee41dc39c8fe506ce00f411b8835141e306c467930102e6203cb22871482e705cc842813b15c23f9407b907720f2)) (q (ReplayFast.packedGroup 6 0x2ca496b8b0e8a63023c04687e887f3370441f85f71b8221046d4887125b614c46a983f9070d4dee58c82fb162d41665948b1d26f62c826e0c5311aa636a44388ebb07f24b6c8c387950efe122440b8dc1245a20947628823277e209c01793c11d8e204c4b888d9128225344ea8c11219229f49c18d150dd24164a5240c38186021a9f4d31927c73c444454da98a621eb43ca84891b514f065d08b39170a2c845cb8b992c262e6a827d04f16794ef644481bf110d4eee21684648403062c7ca83b104020a129cbcb5d05f62d1a9cad2dd16ae216c5d349bf937e2e4a9c7c82505f22cfa9c5c41927f114c643686550a6135e635b96028a6314c44138825104621b44378197091201bc6de8ccb258e0aac751922d100e20043da86510c821a84763884706aa35e47c689b1145221fc6db91250d6e204c4b8894d13aa4e0ca509458a24b2e643318ba49b6f44945d149b1a45a24ec4d890c88a6321b44378197107e195403782ab0d42201a244c74b0f4a36dc2448815108221b443781970556116403785312d3112263d2874b091105c60b8886c9b6f1e943a588071b6e1e943a58807102a20fc350886c9b6f36dc6ac42d185be0b44400537d8a720ac47938d5d0f6520ce7c08f8f10662c6c44b8db1165920ce7c7835503ba20cc5978891165a495c98487a510e520ce7c7883306aa07745e68f11271610b4009856f0fae1abc9be880300ba11a29bec44f26f94e2e0ee8bcd1e222c7409d8b231b622cb4426846308ce51a44468f2107be2ca43da87f5164e2c6435f9261060227d42f68b20979b0bc45e6537d82762c8c6d88b2d109a07742318469085610b421482f300262c642b786810fae0c043578ead110e308c314928b164e2c7440c95572c1e441c58f96150bc2031459285350b4656944cc93e916513a0e1fa886f1d064a4c6a9532f96521e04592531f89521c128b5c53900ba45aa92bd2571a494c2e0ee92f2a4af0fdc92b530983ba0dfc1fa846925260bcc6a98d2510e507b6361897103da1c5244ec89d16094c06328887484ab08cc12a52ff873248a430652e5829e0e5296bc10706ca16b472a8fb4a57f17ac0f752bb899e4c7a928c01d0d9e4942767c3f51aa61eb43fc96ad1d9d3a463648e90a53f0c341878086a4ff1f5c00943fd996a0fec1fe8a2f1e2548ae692969910ea15c46de4f139a4a21b2071c0e3010d3c46340922a899b1b247e68f131e2213349ee526d8456049a935cb1f297e576a92ac66310fd3cce2038f32a49711ec789523b8d961e4c7dd522b8d06004a914c92b12a90c4e18980869a2f134c97c8d16a16b51144814fb38be257ba6c8c6cb0dfe1c048208a751eaa157c3bb4729a4763f32093c1270e523ecc9ee8d9083671fc435981b30d5142663e687cf002541b693690989c8f48743384dcb91262d1a6cbc89316c91c6e1ac8d6c886b1e4c3ca877f080e1ed43e787690f9a1f243f787cb002606dc0d88e470e362ed45de8435168a372c5b783571b2d372e5a28bbd176a06c4203846906aa365e5968d6d85f239cc6b68c08886b1adc5e58767086a2d6c59687351bfa306c2348381129205cc5e3476786160ed238dc7cb0f921e543c987cf0f9a004c72381b1036e1fbc3f587690f6a101c38d8bb7177e1adc3b383551b962d741808b2f0e6a365a7c4cc1d1bf9372e3ca87930f9e1da43e487eb0fde1f2c3e68013036e06c4723876706aa2efc5db877f084e0ed45b882f706162d1c1e88a25165d1d9e2348435076a2064836471b8f961f243ca8f270f321e4c3b387cf0f9a004c72381b70fd61da46e5871b086a0ed440c830b1f1241b6420927a9f132064a3b927a8e3721240d881bf036e1fbc3da877f080e109c234835520da48b485a871b143e28644a38cb1194621fc7c486b7120215cc3138c09162e2c8c3018d1a9f130d546048b248e3721243bf871b1f122cf238dc3550f6a1dfc91487350e3548a6424877f162e3e261e38f888e371adc38d9497078e289238dc71b13b942d61aa8b53166222445ac838524522c6457f87351ce608dc7ce506d8fde06c42348355084e21240df87ed080e0e044488b2b2aba08dc9459409171e2ea45d98dbb0aee2d647a3c30122b63e2a6e5c1b1037e1fbc5d793ef084e11a45aa8f471b960e044488bba9b9721243bf8dcb1f1321a43148a509e8f0d5450f893b11222eec1c08b3f15322c9a723c1b1037e01745284ce59036310e3bb855f0ef5121e3ee8f46890b33941858485090e1b44621921d050242d2242cce5104e0c2c048827f2a560ebc170913d090a0cec19b920d21422084723822520da1b5c2f3806d1f12135c286520d903616442c78ecb8eee1df4296850c9c8f024418590a11042177c112906d0dae391c036850d1f111216185952b04fe0ebc89e842f011a02e40c39619090a19cc693448799ca209c18590b515d20a0419d921d10421b5c04380b90762483400984871d954836047921f087142d61d783b5241a06dc90f801299cb209c1858f4d07be0e045748337075e415c1da8425002602e40c39619227a05bc2c385e70bbe339485a521d8b2616440435219910e222477081bf0025485640d91ad066216d429a85b6a42303ac0cb85b4a41f17d41c180ed02893ede2fa8fb6a41b0ed41d781b708714736218842f002545f63488012a2eb27246d1516b8762) (q (ReplayFast.packedGroup 6 0x462c2f5834b284e210c1dd8ee70086513c25d84f311ad16fe17c9685046e288c5548da526e107ce5d18b23174a2eb45b28b3b05f208dc73a40cfa6ee0fe43a4872f091220442df8ec7134226fc8aa9263256a4c340678577046e07cc80c8d1f16ca4f0473ac35f144636920f9c0cf0aee0fe49bb85bf1d8e26843a4848927f203d49fe40cf87f21d249bb85bf261a4ad424492631d8e268439781f316c2033ca528c6d87020fd4767886e83e745544df881124d6288c6d893c0819f16fc1fc874926ee4c34a5f8a57256a122493191551d8e1cbc80c8e7506ca011412d89171a6e033c76e8c6d2781033e9bb85bf170e2a6c56b83f922aa1224931821306e21d2498692b510222034397885d1a6e31ac73986eb063e0c8c24d8edd053e033c77f8b4d102220343c888c51fc608c40f9530d974a15dc5c552b596ee15dc5b95263974615dc5c45155964615dc58f4e75960a15dc5844de9a206159a2dfd2c10ae64ddc1fc804d0e921cbc2448d031bd217d432c8d6d152a15f400a8ba316ee2c8c59d8ba50b7e0d6473a46598bea12244138d1f1086005432f8d27063204bc2da85b70cb2440a6f4c3f90e92122439792c11a064ddc19f8d6d25b2463a6b6cb63172e2dd45908b99169e2aa451192d916710cfe408880d0afa2ddc5918b0920a62e92143c0151a060fe43a48d6d05f20cfc00a93770e5e12248c58e091d8a4e541438d9f11b227545138c1123864ce49c58b7b164e37a45c5509faba62e4a705d0991005367e762939512e135b600a96411046122c2168c1da366004a245c82327d10cfe00a937707f21d243978489167a1f0c5928b79175e08dc1ac833f176e208c4d08d03172e3b1c5c484c113f204c44d787b51c150cfe24483f90e5e1d245d78b25046e0d648c58e0916a62ec420c8f8b183a23b200ad37707f21d243978489002a268419f8b3d164a2d9c5d18baf176e08dca178853082641945d889471f4e1e54514886f10fe065c3da8d250caa0aae15282ab09150cfe24483f90e5e1d2400a89a1067e4ddc6b68a67167e2aac5d28b69164e2efc42982130826462c5aa90c9127a24dc6088ca303c64d7c0a8815317be286e20988270b7a4ad46fc85eb108622941c388e7143535b624483f90e9200544d0833f10ba35b484f8d9f15262b3c58d823706b24c5c5a4843f258254426cfcd6d213e1adc1fc83570e9200544d0848910ba367c597915515524b041bb93709b3f0be4413937707f21cbc2098df9181203ec59188530bd6462c4218b1900862ca43db938b248228a42b989d71b3e177a84fcb1716662aa4771d18b166135b635b83f90e9200544d088270e5e252460d8ee3168e525c6b692629dc712241fc872f0e9200544d0833f1dc625ae4a48c1b1236251469b86b7163608dc939821306b225ac12d4ee3928e28a435b89a1104e4ddc1fc872f14462c8c597841310a621fc3db8b291adb17ac02188429447252460d891b128a34dc35b823724e6084c99d896b89ba26e219fcb79166a2c745af8b7b17060be41098359046e104c6d28d6d128a1dfc635896b10dd00569bb83f90e92122400a92c1245a0cfc5bc8b7516962ddc5bd93830afa216c35b915a867f005496083f90e92122419f8b2516a62e5c5b38baf0982565c9658ec4867f005496083f90e920cfc5a78b3916c62c84a018b98867f0054960922d07f21d249bb8489067e2cfc5aa8ba516d24324a19857d10b60eec49b8ca312da23dc1c986b51d8a09847d387950ef618a4986433f89124ddc00a92c11446130435b927316462c6458b857d10b60cfa511c9d518d6288c2be8aed967603e45a84a2393b624146ea4015a3164ddc76383f90e921cbc244922d002a288c5768b4d169e2d2c7718b5495db3b1c84f8aed16ee4e6642d943ca13f2e1c42d939895db3b1c511922d15da1adc771939b16c52bb624e922d167e2e945b48b27219250cc42d9685077624dc6228aed19461ad4762877f07261f2c8454ee38d6e130445a8eb90c523e9c9ca4a2396a62e5c5bc8baf1cd639546ea401587f21d242448ee3144612241fc874926ee3b1c7cc8ea31f1a26c4514887f12a650fca1e9399245a005442e849d0bee210c1aa9443213e509aa21c3f90e92122493195ad0085427e7c6833f14ce2b9c5558ba516d22c9c864935f077624dc0a88153072631146b39045058a44b45eb4a2389120fe43a493771d8e3e647518a229f332d1c5db8b5d16e22cbc5df8f99056d288e1fc87490912288c771cb2516a62d9cab68baf1caa2aa2511c48907f21d249bb8ec71f1a50fca1e9399136228a443f87b512a61cbc42e8ee3162e2cc459995ad167e0d7c5114ee3893a48b4a13833f16d22c9cb4283bb213e127440a8c4515da3b8c762543f972e2d3c59c8b6316420adc5cc543d96f22cd45a58b1d16be0adc5bd539997122d3458f8b8b166e0adc5b0537787f21d24a8f804a802b0fe41c3874909124ddc4218817002a4d3687386512a7a4d329bbc3f90e9212242f880159d8e462c9bb801516bd4dde4c7922d1b824e6457e8b0515fe2bec5808b0d2c3a4dda9ccd22d131e16b44d38c6b21921adc829910d27322c629feca7d175a2e8c5bb8b2316122d445c395e317494fe65d18b7716462cec5848cbd170d4f0659d8577166d37066ec8b3894db2cc45a68b53163229b45a54da996ae) (ReplayFast.packedGroup 6 0x42643f881d3191d1ebe2b9858706aa1c242e8858f250e0be44b585910f5e13544d081150cfe176a3d7c5730b0e0d5438485d10b1e4a1c17c896b243a19ec9c087af1f0a50f24b5c2370e123b144b88945155236949d796928f5f1c242e885870b1e16443d785db09aa155404885630d621aa40ec865d00da14e49b347af846e0d5439780fb158a288cb3845d18b22437433e8ed509aa004c08a85da8b271d2c0f74489802a08a4244859321762cfa2c9c2290b2642ec59345938452161c4138c9121761cbc3a58b8b16d22dec5de8baf07a2127410988932a622efc67c8ec489134064114c4890b0e163c2c98591243a207c2b988270bd625ac65d872f10860d5400a87490e964a1c3d785d118461354052865f0cfe004c5ff922d18660814114806d0a1a54747628d9f102625144ea89412386319c59f8fb9162d30ce91680130b1e487440f857310363dd44d08d9f1d8a275451389012386254c20c8f4710fe08acac8820304c24cb2052c015197617ac2c3858f0b26176c05281af0d5a1ac42b887fd20262fea611c5870b1e164c047867b0ade045c2ed86b10d52158c22f81db0cba14e440145d196262e442e88b8097ff09ec21283b7254a0eba4b5c5eb104e2f820e3c1c70c5e2ffc47545d1968a2cb4abf8bb489131644244896b0ba217ac76a867d252e489cad08c80983b2c24581914b16152bb634787d7184526b642b8baa8ba32fbc24488270ba22f824d0d21d25a648323f1c7e10fc6004a4b5c489104e0e1c42185d12379122624486910d1e5904009465996122e945c38b7716764fdc5914489a3262fbc216842b24fd0fe6b11961d16650ade187931322ed0a1e27892c283e7197c6b840cf85f6240a021c4c11d4e375200ac0cf26ee0fe4026874909120a1c4b580432582196454a801516ee4e645a5401592d6010c1fc8489009a0a1c32c8a95002a4b0415b93770e9207cc5928b5316ce36dc5cb8bb7098226b4762959683e725ac02183f9091201341438659152a005432f874925820adc06793770e5e35b44d094a10f6a30ec7cc866303e5290e5918663165d26860218489009a0a1c4b58659152a4b049bb89d518d62bb44b5804307f2122402682870cb22a5400a865f0e924b0406793770cc63e6461d86512aa9010e4b582b7050e010c1fc872f09122e245b98b1f16c21adc5218b851342347c5c98b37144656aa521c4c12b2e462c5a6496b856e0a1c02180cf26ee0fe43a484892032340c5c48b73163e2e1435b84c124e627548c58e091b6248b46cf42b780860fe43a48b8b1a06010c1fc874917164b045bd8489050e013432c8a95056e25ac5df4659850e161c32c42b780860fe43a48b8b050e4ddc0268489152a449400a428780860fe43a48287056e4b645c542b7850e4b6415b47a188323d1a15bc28701ea010c067937709122e245b98b87163e2c145a694bf0d6e0d9442d830120a63d1c5c289a1213d0a1e02180cf26ee0fe43a4872f09121e8414392c116e62e1c58f8b8b160a2cdca5294bf0d6e0dc402282f904b6253c48b8ef718d625c44d088531e910a1e02180cf26ee0fe43a48489056e2cfc5bd8b8b231e0a1c8928bbf1a0625aa15bd22d0f42010c067937707f21cbc35b82b716e62e1c58f8b05166e2d34a5294bf06e2011442d8c32856f0fe43a48489231e1e8435b922d019e4ddc15b8b23163a2c8457d8b190982041c42d90b4856f0fe43a48489231e1e8435b922d019e4ddc11b82b716ee2dd45a58b351606041c42d835922b60d3a15bc3f90e9212248c787a10d6e48b415b8afd1437414c59c42b787f21d24244918f0f421adc91680cf26ee1cbc109835914362c2457f885b056e340c8864a1b846e0114829825b169e0a4c48f88128f43010c1fc874909122cf45928b79175e2e24585918f270a2e5a021c0cf26ee0fe43a4872f0912166c02187a11436462c704922d1d8a4e546cf8903128a275466491c314861ebc21f93f9183a209c2f5884306aa36a49e9948e9b5310646048b1d162e31b681a8afa983b10fc2cd8dc120b2198c75a8da89487010c51dc04d20320e14b2385f7291606f49854a1b87f2010c2448c6c887f2ebc21f8b7a8d471a8c92b47a18086208cb208c1d0086208c8df404380861e848c58db112d72684067937707f21d243978489002a48b432f8c3b1ae21ed4762939511ee50fc49b95fd21911e86067937707f21d242448b79163a2d7c5bb8b7b0d6e462c5a5885b2c3516fe2048f4680870fe49bb804316ee2e0c4298749019e12248c58db12879010e6d88042887f2cfc593957f1619010e067937707f21d243978489002a07cc021918b1f323e34331943e808712241fc872f0e924ddc0f98015019e21740218a67167e2ebc5558b69164e2efc77a82f9093a462c10988530cd2509c4d890c90776254c49b9531072a2f7c35d81531435010e1fc872f091221740218b6715262b3c58d8b33093a08dc1ac896b262e10fa021c82709120fe4397874926ee07cc00a865f019e010c59e87c3164a2edc1ac8237231617ac4298413285e26c45a988431762254c1dd8f47070e3e9c1c986b50cae09843d087f114764262021c6b7019e5a140218b47162e214c20982371e8e3b8a021c3f92d0a1adc24e88270e92033c397848910ba0be42df8a4315862cbc42986670826204c481894d12ae))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c645a98b55002a2d6c5a5812515e20c3c5a48b31245a260c5118a2518121e0420393df16ad0496673869116962d5458c82371046210c1aa8b530e6a2bfc02281251a862cc491693e11d9a2a944a74125969601145aa8237169211145a785870cfa233c74c956701f612dc6b292990b6e245447480c504ba11240924ce799ce2c62952c5f11f4a01342cc4ecd969e385e57f93851695339e5aa8b530d2217c46738b4f16ba1adc5a584c124e6276c482805f16a2162488095eb0c7a526a6f1c2051c2d339e34885e7104e2d4c00a8b5516ba1adcb1c90191a8629f405b8b1915fe2cc49f0848f046e3e74375469196aa012c5a8869116ba3e346738aff16ba2d3491e8b490aee2d4c35b801516b618b46f19157169e4a945a54de3966248b46f14ce780961a445ae8b4d16aa339c90d469196a6012c5a88b4d002a2d6c316927f16961274411857716aa27242d0877f0f0226645ab8d6712da35c43e5865f1112181cab584ed1d9a1a42673cb5116a60e145ae8b4b254a339c5a752a58cc622d4316801516b54106820966aa52b203c387834e8cdf0834404914686df19bc1b74ee9a4c2176494a85da8cdf00547748b5886df00545ac866f1b622d2c5ab8b4916620dbc76a8d230cfa04ec5a880931d5a48b49138b55119e1afc39b9183169919be00a8b5916924a9432890e726c621b46d88c4b07fe064c3d28a450be619ba952c01516b236c45a7813b16a215f45a48b5701262cc41b792a51052258491693e91d5a1f443418b1914963dd49338b52a54b2d345a5813b16a22d5c0498b550d7e1cdc94bc2f923054a0e4e78cc91c55024e93f809324d749ac9ca527f96b63d4409d8ab08127024c1558b5c81271e540498f8c855704ec3ca87cb1f4e195c692865505563d0293cc67d1d31151e2bb884d0c12181c2a3815500fa13da348c68f0d224a0a612cc251ead3ba66d88b3102762d446818dad169a2d4c93c92dd1dd149e67048b569dd31ae47b58b4a8cdf04ec5a88aff087a0dec774922d0cde2d3432890e726c621b47d383ff03261e949ca8b5721d62d4c5a7857d1eea2c62337c43d1dd248b45988aff06f604ec5a8857724f220a44158b55169e4fac3378b4aa4f32bfc069859b27d2101c93c865f0cfa2d3cb249388a4f304ec5a885771d5a221c5aa87cb272a2d5c35f86e312062d4c66487a50b4618a4436526b82764efa92dc2ff019a0c8a404c809101a20447f9436da57e2d3c00a8b5b02762d440f785f10bee2d2c5a68aff06da021458c844516a90db6598922d06d948f621e921bac72005493c520fa51616ca906c15309030c04451889f11a243e424051c38be616d48ec80e0a37b12dc32f8318a333193c945869905d9464e073882080871adc0215163a55a168a798c859280d2f960128be498fb1ccc63e40f3852603ca0e3c0d1038d000e0018f309f3b0d947ce4fdb8b7a3f6a4fdc02513f5288e3a08a22a1af21449c54401803a10027dfc2f922c5376e0738fbe814b0294a094a0d8e7228326e8c6bf1bb5080e1868202952b162454a4db58f9237422c6c59121ad00be09d802e82df36d490e40e78b1605ba043c0e7010d057e0af808682b30564043416582ca021a06ec0dd010d0386070808681bf037c043416b82d6021a05dc0bb010d05be2c68086817302e404340a7814e021a00dc01b02dd046600d8118803300640b741178032045a08ec0190239463e591862d163d46169b68b64a2e719940869010a2df0c44091418f831e0614898515d9d8e2eaca0c8b1323322e7a879c62d1c853aa67548bcaa0db2d94831c57716c140e613f82e28067208c01995f101ed1f86411921b110e222c3f0842d01ed40d6b0f8b6ea01303ac2fa81409fb751bc2e48dd522b93efe32990629d673acc5808365163526de41193df086210bc4db4203843e080a55acab51e9e021a7dcd34117153e66a04906c82c3058404340e3a34e038c19b4f51acde3d445ad4313986e4134624431186220c4a7bac73f24b53d9619185a5201240327a4c8351dff0d9c5078a090092306c5ef8d67253249cc086880d101e45cc72582cb11a13bd640784c10aee269c4ea93cb0b953b9e0268ed09dc713042be8e798d7e050cb264a9581d619242da4599904e0e142cc49c5898215f43cdc6bf0f3516660ee96470b3239e2187c0ed070617d402689c51d16483c0d78ee31a3e047454a830f095645bc99f83389dc7483c1c185f51d1606bc8c2931b02392fe617c86b706b21cd47ed4bf5846e0d6439a90f297cb1824303817708de2f921f6cbf507da2fe46e3886c97eb21c432d8bf49dbb03ec0324ecf998a3ff2753c2f9042623dcb544e7585f2084c81c4cf58852118a634c82518d21d1c36485f519ea13362668fbf024d372e2fa88429473209451c4da9837e329a6b6cf0b0e4d33e65998413168d323eaf5863d2a95320640e82b7861a0ada611cc23027600549ad4c3396d621445b84c23802a1eba5ffcbef19a21f9c4d6c43100251ebe7b289ad1785174691e8bc510ae2eb2244c2dd048908a61149019002a122438482290bde209c648874b108617443d78b2f13432cb44b5c89316351ebe2c787090ba24a1c2c385730f5e2d845af8b3316ce0be424e86b7042623dc4e389b88f5f1c242e887af1b962d123d7c58f0e12174494383550b0e15cc17c896b0f5e) (ReplayFast.packedGroup 6 0x1f485d9230a16f217403e92311a723d8c20c90b721764dc285bc85d00fa48c40429389078e4a641298749104a3004840cc9126ed2ffe4128bff0aae486269cc85d00fa48c43a4813b279e209494c8085257e330c1299389245a4ddc092862d078e42ec345937106aa3302661cee11e22221a41fc82d262501f603e87d5912e52b23acc1d50fea15c47a5407d80fa21749ca84758d064f2a03ec77f00c601f442e87d511223d8c3e8934080fb217441f84070e5e4cbc42e82490faa20d45048bdf1416254493593e106021d6403e8f8b04664e545d8878d080e4f4c42e813b085a4f3c009853d2d3e0f2c972407d97621e3453593e124d6101c42e93d3033610ec09d93cf106a054403e8301141628244a8896f17be0e541cc8f8b069a219c1e581eb021206a4305860908ea42023acc85d27c20c04935840727a622447b1813b085a4f3c009853d106a282c5048cc312a225bc5ef8151069a0e541cc81a910ce1d643054cc38f022b8c5318aa70f120c045058a0912a23f545ef8f8b046608bc69c8fa907960e523eac85d0faa10ac9ca47d590ba4e5417887d5049e2174124872f0efe04ec7909473285a1ebc9e7865f181a1a7c2b8937708ca15f41dc92eb106a4e249168a0b141e28244b88c6b12a2246c6b38cc3216e453c0f4946706424b8c86085c70b922ec45a980a927d712f40868480a7c32d5c3c08b52a7a71e2c3c38bb0a78319ec33f8012a7534d549d453af90023cfc3f4539b975e1e045dc45d58bea31ba052c0a50e921752052cbb110962174762898526e20294129804b279e498c9cd938901a61f0c47b899904994e6e052804b24c621749e78253130a4dc45d78ec517621e244258ae314c62a9c9b7d15726ee093c260862d020e37fc85a89a7060632fc18a40a5930a4dc45d78ec50be24cbc11b80a522ae4d0c9bb872f15eb041c12790530982204486340a590ba02947b18985265e09249b88baf17624e243e18af526ee4e141274af5846e17c47ef80b70e5e44ac75a80fb15e902962f8932f130a4dc45d791f12712093c9c28b970cfa029405b92592206193c6394dcb808a458a62cc99d12020c0c18a498590624cbc5d7823710ba48c42fb8baf1762372c6358c5906aa0e141c193b127121f0c190939f088203147b189850ae604ec9e792630afa2e5c2db85b50a6a440c799c67d0631372e42e923118b227544a28baf1d8a0e141c18b6714fa523c9c487b527a63ccc8324c5990ba48c46e58c591ec5372e5d7885d2462372c0259263279e3b1499782531762212c9b7824f14fa26cc6fe8b9713aa347c3e189709b9721746e588231ec64a949cf539985e64a2a5f5cc6b10960f1c17d916117d60c82031cf0b00c64e6a41fd473272917562ea88251afa40c49b88253010a4e249bb885d107e0494a3984d71ec643cc9e7483f90ba09249bb83c705f6218466045d590ba1dfc41693bf273213449cd93c1275e17549f0883f24614f863bf939909a24e6c9df885d27964e529d7c85d27963d8c41692df275d4f2e2168f20a783217490e92d119763d8c9d7c89124614e663bf93bf10ba029491893af10ba1dfc9df80a5246220b49cc85e2a77f19ec33f939aa75f21749df53998efe4ebc9cc53bfa43a4b449ca53af837a19ec9cd53998efe4e643e98062a7331dfc9cc939b9e16004c1788800a73321740dd8f21272b22447b14e9786063a5a01fc4cf09a220b401f538b9a722ec43c6969e9a731e243c0969c849309249978d3906ce48c29bbcb9b0f022e5a69ccd3927164ddc02685f71a9b166470b4d3984924cbc1ac938884a72e343c08b88849f2df43c08b7884932cb4124835916890926596937706aa0d9c918830f0d1629f45c88d1f177a2e045cf84c1176a4f1c1298d4d0492093c69c968e84a727544ed8d37193e26e412984e6a7174e2c596835f16dd4e2e997938b06be2d9a9c5d32f0f020d7c5b55389ad222cf29bbd377165a0d945895377a65e0d949b8cb0f0f022c2a9b3d2eb08c611840ed935f85e601ba9a0cf1111194cfe18083671ee906d641487d10e8a400493382d115f102f605e81b5003102f605e81b500354cee40b95e8a62f1a5c9ee85b2a627179426885d8a61707549dd52dda4c250b478852c38f8232a295ac5f30b754ab694585ba9bb71c048428221043e376a536cf53010d04960928a6d169a4a662f88c6ea4db17d405f4e899d122742536c125010a29b2902c10101923b362d292090251385e2fb8d3c94db04943a48a6d19762d3a603c1db244529b660385f716622bfc06985750b7a166c916810716620d6c5a58125104a2c6453680450d9249b48f64c07980e04921b6cc09101e37f2092ce171692049400a874b06da513270bcb4b1c2e2d340258b510aee04945aa80150e962d6c3168cbb1afa2d3c9f584c10b96269c4d58cbf183638ac247960116ae534458c4e1b8e9620fa70bcb19024a2d543a58e1703de3f7c70d8b4b0bea2d3c598938515fd385e70b8b311c3704943a58b55163208dc7ef8b4f16960c3c39d84c115fe4fac1b28045088a4a645a4891512fa324c12d84e7102a386a70bc01516b604943a58b5516323b347ef8b4f1f6e385a766cb5d11262d22673c5f1108d2bc636680868d23208c33e9205119d049634885f10249260e11b80428893123c05b412599ce208c348884306aa)) (q (ReplayFast.packedGroup 6 0x2bf279acfc1024d17165be8e87161d0c563168314849312743c09323198a3d5a03ec12500fa4f7c2fb85f1104604ec00a8d0504922f0c5dc8ba716fa2e34587862d0b8a1d2c420835522862d046eb8b29088a2daa2e2cbb1049e48ba124c1250b8a0c0468285eb0be217dc03e812502762e9479a8b3f002a3ee45de93df184621dc144824916d20f046f09433128a34044a88971113621a2124c5f1171604ec5d28b7b002a2ef461188231926375c3978ec5175e09248a54f35961a2e2c00a8bbd22860dc459345c580fa4f7c61185eb0be217dc2e24d739612034c5c345c58d7e21dc14485c51ae6240c4828afb1d0e2c726b9c3010249171635f8709024a21dc14488230b8a08dc180890311b2241460d8fdb0cbe22343da884113a71cbc9c945c58d7e1c24092887705120d544e98381245a240c46c8813120a306c4a68fdb0cbe22343da82370b8a1c624e9c6bf0e12274c180910c93a71afc799407da7be308c43b85eb0be20a242fb882302762dd45ca8b85160e2e6c4e98b990d7e35cc316807d0e9621041aa89ad024a450c59c8dd716422d8c799c2370b7d26b68d289ac9ae717ac6a6c015173d274e79a89ad9e222fba03ec07d22e9248e491892e930b34dca6f4437935a2fba1eac5f103de4a6401988cf0cfa559c97084d5254210dc0d78c0d0fe21ac2127c3d5049d1f562be8665020a17222f7c53523ed0f5642e807d246202943ea42538e2a0b24388407d9a9a4ddc2f5885d014a52b48f893cf1a9a4ddc6118249265e01f44088d7307aa274c7b18033024a2aa4204814f20e901f66a693770bde094c4c2858700fa18a4639919b24b244ac92294129ae7094c2f79371265e011403e8a7d10ba0294a56836123e24f3c6a69377104e092476288110b0616146b98f6300660494acb84b71e6535ce124932f046e0294a5693d3273e36943c08949155e2bac48d8c599ade096a4c2c85d04924cbc11b80a5295a17bc9b883611a9a4ddc03e8ec5130a3164019917c98b3308c09293e51e8d2616129807d265e21748f893cf1a9a4ddc41380a5295a09247628d730f022a9c571939f1ec600cc092941b15520f041809597128e46f47e14033a34a2bb401942538bde4dc4997804510ba0294a568361049247c49e78c2300fa3b146b993d304a615dc31681c7130a2ec45538ae30f12230c6f786e50922316492e89d498b321748f893cf04a618b41248c231ae615dc2f7937127a64cbc02280a5295a0d840e3898515c601f47628aa717621e2462c89b514fa49cc6fe9331097e1d449c58607034a1832372c6e52c0926163c0878d093a58545578aeb1bde1b962d08303060a267c5f48d77006117be6a69377104e17bc3728d3d27111b96124807d130a1ccc6a693770bde0294a568ec5252e123c24e86e504a6479c2c385b7127a4cbc062891b18ca13745fa5297814a52b41e8824900fa26143998ec52a62084c997521980d615c429a914c9a9b21746a693cf23e30294a56885d027645f64498f629a9b217412484c118460294a56807d1d8a15f49979273088a27549b889d31ec625c441182f91c2e4e224e9c0a5112652b242fc8270bce350a224c68f22f9092603e939a814b01f4762885d10be029491888911ec604ec9e784492712092495889d305e60bc47888d4d26e242dc94b8252a16f4a2c8854d4d849e2174052923113a60b9403e92b104924cbc2249389008a20d4507891b1efa09741098237175d274e052807d0efe274c3a6880693a7217405292310efe01f44488f631a72343c009842d26824ac41248449271204ec9e7885f1d8a1d649f082fb13a534e63ec8af58e9a20024e9c835141625c42be8d2326ed1126997885d014a48c403e92b1049222447b1885f1d8a112457a830127c210a469189d31a292bd603e8baf17624ac442e824902764f3c7628af526ee344e2be8bd295eb08dc57a897102da27542038dfd0f6a303257ac67d027615cc689926288932174052923100fa4ac412488911ec604ec9e7885f1d8a1e045dc823708922bd44b885730aee15f412993770cfa344e46785e501f63a641a784b71a26252257ac07d256221741248e34889301f442e80a524624ac412488911ec6218417b830127c20f7c21483af1a462ba49bb844904a64acc36d444990ba029491888911ec60c049f084291a464ddc17b83df075e2ba4678807d0f022ee45758aaf049204ec6b9833b214a0234b1893410f6a0122052c86300fa3b1442e8d391a9a4dc40528781265e09245dc8735046e11247b190812712455c57a9376a1031cd417c8213063e24f449b8c1b17be37f443d8c08889317c4997885d00fa02943c08bb9046e09249b891f1049e4e24022938504264ddc2248d449a9b4a9469cc86100fa2174129804b279e34e44c2824f0f022ee4399849d070a15dc2fb804d1da203142d3899f182235349bf4d39a6e2094c42e807d00964f3c2bb885f1d8a35cc05287810f1a2abc5758bb91a724dbc9c44d3980fa094c42e804b279e15dc431885f1d8a330617c8ced1ba501f642e807d246220943a48d390fa23d8c4308863112652b494c80851afa094c9c4937105f20d6c66090809a73217403e9231216e049469c8f6318464a64042825309ae4e249e782f90aee48649b8835b01a609344cc89a311ee250466788930dc20294a56521990ba) (ReplayFast.packedGroup 6 0x57c4009452f89ae0492245c5870bd644121fec5870bd6209ca0985df0cfe3cb495084af0b6d0fde8cd925921d1011e2f5882700464a1c339804687ab064c1d94047acfe18f40254023808e008c2c941ef80de4a2c354852f0b65011e023802303de0f545f782e10fae1fc4a05801287ab011c1abc7d91e2107ce3bf886f07ee3c4a0b6cb6f177a2cb435b8f891551019e1709416808f208c5f180671046008c421835503de1c346a18cc3008e04ec0b68085024a0c0409d8ba517322da4586857d197225146c281f31b3d05b609283010e5e1c2435b910d002a10244868ab102da2c8c57d80f9164105b61e08ab108121adc3848301046e412c799894512920cfc69b895112362e545ba8adb153e2c1c71c83950b061614022814f18b103e62be91de80cf019c41180f902da2f8c5cc416d8276019c07c8ba50afa208c6618125167e0d5c5b483bb2866011c1ea8ae714ce2aac011884303de05b41c38b27136200547538953177a1ad4762932d1ae2098432f877703e21fdc793862922d90d5e09d806701f22e941ea8b3f004607bc397804723962c9c00a8357177a4f7c606824f1d8a2e6419f8e7481f3208c011884306aa05b40338cc3024a011c09d86b701f2472c00a835727be3034611825307fa2c845cf80a523e90ff635b833f019e236447b8905183624dc1fe8b1d15322e021fec4c11bfe58aa129cb3515fa286c58b40f9808e1adc411802310860d546618125027603e459d8b3516660f5458b95971e6612dc260857324f22ce207cc0471046008c421835503de05b40338cc302760e1c12980f90cfa08a46068ce91ae2101c07d8d9f052725141a642538276208c66181250526008c42183550ae615dc2be82530cfa30346748e992ace101c0978d650b6e56248aa8b6114462dca149cb7716462d945118aa884a72dd4a2c8b6314462c8207cc6b7002a2434558872f024a50fc48088d912e223dca1e89531822246c60d8945126e1304afe8ccd1c724b8ca7680f918ce2a64129820d042a2c6c204820b232e053c7d488a109263e5c23c416d9046330c9164067804631ba023c82300ce011a03ec1d50025019e033813b17460f540b68b3d0046208c2038429085610b49168f1100261f841fe8a2d0ac61f942ac829303ba3ba47628b0b00fa2e5a1fec06708563c4461d4357885610b40098f11004615bc9e8927480cf208c03389ad19861f5caa84067a83604940b68015176a4ec459e8b6706ae1f0c09d8ba307aa298c5538ae30046208c5f08c6f023e2ebc5928e6b128a251c6808c6b12a23f4c4b391e700ce4cb48cb81e51f52053c0a881530c62227c451886911f624943c381c904da0ba6174844a87ab308c42d89b701250a4e09d8ba324c615f43488b9682db122c2038015176a208c0118843164a0d543868b0b1a862d9c09d8c6f175e2de411b8445172e00cc1ea867d024a498c6b8830102da2ec2023c88b1e22208c98c4023808e0214011407d86b6477a011c293184e48b40238aa100fa101c43b85eb0be20a242fb813b07fa1ad44f9922d1846008c09249f3808e2a8461188770bd617c414485f702762c245828b0b113a581431685c5802a2c4a1fec293008e2a846118c27024a01f420388770bd617c414485f710461f443a491cf0e4a0d5411583fd161637ec7a343fd80fa011c1498c27245a2a846118125080e21dc2f585f1051217dc09d802390624fe4011836506b62c5a011cdc1020e29e460791df128a252c82786b90d8a32fc635802317122b8c5538b251bca37dc6e78daf0c564032149c04700fa17ac2f885f714720e1c3648747104610ac79a40478bd6011c61385f7160e17c45c2813b172a2dd403e840710ee0a246a6812505262e6454f8a5b15b62c84022873b06ca08dc8138f47128a25243618cbf12360c5412d829504b9011e613807d080e17ac2f885f7008e0ff44a289a710ee0a242e28b1d15f63a1c59345c5824a0c04411904b1d66375c7b143fd92a2011c2f58c27024a01f420388770be20a242fb813b060217145bd8ba517162c3442d897113e62ee48b086c707fa2c9a600c3bb18010ff6083813b174a216c5738a6715560c040228365181e252c6948905025604a45248d8f02f6034c0648481167e227c1fe88fb177a0f040e549f38be217ac6138125060221dc144813b0b8a2e9442d89710d6a011c03e879313e51716613812500fa101c43b85eb0be20a242fb8d070602308c4b886bf0b8a2c3c4d78107129a0d341b28b289a0f011c03e87930d9627ce9ce8f111ae1011e2f58c27024a21dc2f882890bee04ec0238b79175e2c2c26083011bfe269c4d78d9f129a32e44f98b66808f17ac2f885f700fa101c61381251a0e011c35b8877051204ec180907522ea367a45fcb7710b655ea023c877051204ec4a2897f134e27547ed865f1ae217140238b030602303c1b28b1c808f43947ed86b709821ccc2e582532ae6326c55e81a911a2146c45f84c1060239e46ff80469a0f00540928877051204ec5bd8ba517162c347dc885b093a0c04b028d071d8a269c8bacd710cbe3f6a683cb8b197e367c9918d070c523ee48bd8b3ea0eb26bc4a689a7184e049443b85eb0be20a242fb813b060225c46cf885b13e62c2465c8b649f83034c5864c2780fa10c4217801310463c44613407d935a01f27b1c35906ca))) (q (q (ReplayFast.packedGroup 6 0x21a4370c7810f161e340f4895118d6213c1e382fb1376451c35d86e11f5251b482e925e8b3f213c1e382fb0d6e25c44228b8722aa31ac69b82130e6a167c192484598d60f1c18b8577294a2c7c1ac8e4e8dbf1b4444541e983d22bbc4f486df11262b3a36fc6df15ae07a45778097013231ac4228c671586084c571874b1fbe3edc56d8abf13d2041c70f949093d3008c57b4845a54a0d6c55f41e998d6014c027807300ea014403881e92d3a55d456141e983d240aa3c7c4c10f6e33aa0f4c1e9112e2b3a0f4c1e90afa2b6c36f8ad70bca15cc63583c705f61e3c85980c521d216dc94582f311222bdc467867d1056343cacd83191fca4f2c6b2478f8bca1ea46ae928b03b62244356867d15ed07a636f8ad700ea01cc0388053009e01446358d01109e0f1c17d89710d6a07a44348891112e18a457b8acf06ba319c1908205018a43a43c787931aba5a7c0ed86bf15ce20a43a287d10e46363423d84d325f238cc357478f8e0240043978835194a55ca0f4c77f109e0bec4b886dd14f601d4039807100a628dc027805112a231ac1e3835d18ce08140f490011fba3f4c0a1878f13d224844fe8be88dbf340442783c705f642bc434884515de224449985770dbe2b8c7e48ae30aee25c453d807500e601c40298a37009e014465f87451fba3f4c0a186c320b61e3c45189ea9f932114577884f05f634048578891126615dc4b886b5078e21a43bf86ff091e3f22422c84515be15dc68090af078e213c434807500e601c4029804f00a20bec0118af711262b3c88a8fdd028625c435b8ae30f1e1d2c4f68cbb1afa43b47218adaa22b008c57b8893159e31ac3a48d7d135a2afa422c59b18d617ec025893311262b3c422874901a635f455f50af8b3631ac3168adf215e2bbc0258825108a034c55f85f7222a386c571511598d62b0c882c359153121162cd804b00ea01cc0388053009e01441e382fb06420c941aa89ad157e17dc422969d04262b0a859c35d064142be316902b912224ca7e4ccbf0b4222442bb893288e311c481545218a46148443448cb808a400c221851f0a3a21a2116c3d117920df441a8a0b18d637dc7e48a0f1aee28240228af714ee2aec85688c51bde24bc4c988cb177e08b410290ae845b0df441a8a0b18d63f24507891b008a2ab47be825b1be22fa411682eaa15f1b243a28703091e110a465c2fb0fc23f8c13488caa0eb01b4034865c9f971d0c5c14fb39d421c1a7d6c3d1165e0dcc5e44f9786ce2cba7c4c74500213cce18388f69e2716d42db8c99095d3ba645588c511ea228c23791b89b7f18f40b486791b7d05f60be818102593af607085b69cf3007436c8c029beb0abc0c9806e9b8f4a1c26b8f509af32e9c3168b8c9a9330a40488f548a5f0f1c2974d0781ca16d2674c311104112162c38827090a48549bc421d843a01ba62cc4a922dd0cf6076833c90bf04bc89544478bce31bc42f80b687ef2fe44ea43d1965e2e0c00a8bcb1a924a642f88bbf0e760f441878237162a01146748365104e217c2c380471c36210c5b89079176e1adc62c83fd096e122c1fb8e8d2b2e0cc431489d513ba04942428d01123e093c12e844710d131662b88c5887a32e0c5978d4925322efc39d8015179601345a38fb30e962edc10983d1174213046bc8b151a0e3a345b889d518d6479a6bcd2991cf10f465978b471a923ecc3a58bb704264a645df85f11706209c421835507a22c5405b8045091e08dc6a243d19a92161c4139299177e3ecc3a58bb70d6e2cbc1098b830e7617c400a8bcb1f4a2dc41e88bf92a62245c4ea8bf509ba3a326a4cdc718de371c5c9801517962efc0258bad0c5a35245a38df51af22edc733c74b2bdd35e65c18b2f0e7635e45c94df59a922d1c02589bf002a4a1c5df8dc7165e209c70d8bb706ee084c35b8e67137135265c980151796012c5d6862d137e4a1c5df8dc717062cbc57b8a77157637d44138d1f22ae386c6a48b1516e22edc1bb80450d6e27240e386e50f1642ca6facb93002a2f2c0258bad0c5a26fc5c18b2f177e1cec5d08ce909822c54af3874b06ee37d47464dc797062cbc2f585f7162a371c73ccbbf1bf71cec6744dc7965e2e0c2fb8b15008a17ac1448ba1172620943a48085168e3af406983710d92049c7e5848f020e3b326a6c0e10b69341e2f88b830b32341a674cba119d22034685c81120a5341e2f88fa51a862c549c28b4699d32e8408384c1046e37fc86389af101e25345544ccd83aa3d2a62cc64f2299309e0db8018982b0c2c55a828117ee44c2601c7770ef6157c2864bef80da14e4b4c4be3820a04045ec4af181224f72235c46b215d2aa6ae18ba08bdf161c2f38c730bde16da550c9991ace019253cc6d30daa021a517c66325ad286e88a806493e717c46a149b78de216da2c8c5eb0b22209ca0985df0cfe4a824d6c3c71ba5259e3a38fac91171f243bb47f78fee54ac31086250aba004a3fbc16918291f8639c81431c69196e414916727c511ce1be804519c10cf619e82211a1616dc19b84a9253d0cf619c865b0679001606c80052c49048625c84732276048427347b18cc21994468465b903a300c94f43fb9b8e0fec32d470d8d9e2bc232dc65b1b8e28bc110870d0676207498f929e8e1b371c110865b145e16c438287b115e11a4636a88208b27225c5a245639e22) (ReplayFast.packedGroup 6 0x180e1c782fb03ca34041e3884f0efe21a40e7813b1e3e39b4301896110524ef432d4961977633ac5e089710f261adc5d9465b8cb61a04668465b905207940098b2b0cb64bf47758ca70e46039c446869b262d196e0f28c6b0e8a44145d941cf8c5204ec3e587d10fae1f643f68f1100261abc0e78d5d1b3d02be09d81e505f6196c4b087d1015e2eec675844102762ea43eb8577171e233c0338d22815f25843eb87d900261f4432d813b03ca0bec44b80af00ce10b45b48e5f0882233c73340af9b92348c0574dc992c21f4432d874f027631ac1e3885d05f60c5c1c784411b3e22ec64282051f1e393a642c7d91e223c543eb80130e02372438240af912e25843e8865b027607947338c850fae1f6400981d51e223c540cd813b10ee07a46358d01109e0f1c17d835d225e0a242b987b50e9e0d7419080c5015e39ec2f98ed10afa2ddc584873729b53b4654f8a5b051220342f98b0716ea1cdc99b8a0f18361c44779962d1f8d39ee35885b50fe218a4380824f10d1399e70f857d16c533ae6758ba89cbf2da4836844097b32acc5378bd89c3f2ea444b8b649583225c54942d58ffe200439287230ade0b5456082409b6f07946358ba9164655d45d14c85973215f45d24c39912e2e724b0c65b10ee0794635884f078e0bec18b838f1cda25844de8817105230e45ce8b99286211041908db7051130e64de882903ca04ec17d8c85177630e45d44c85937a20a440c88171cda04ec43b8c6b078e0bec642857d05122e941ae83211b6f031469c8f11285a1a5c34d85b49a73223415e8d0f0ade0bcc22b8ce3a5161aba642c84f05f645843a7813b03d2254463583c7088225c435a86c719c6299c555835d18ce0c8410287010e5e2dec41a8a091ace321432f888d080e346c5d286650cc24832642c5c720e64fac2e449bd9112221c2158f1092c304ec4de889716ca2d8c2be844112e22da435c88291a0a25845b349bd82762ea45ce857d088225c45dd86b9105234145d98961910e25840df8a4b24cd196e09d81e5078e0bec32d88c10f9639b44de8ba9173a2db42be8951109e0bec4b884090d6a422c99649bd8f9639b44278951190a13b409d896f10ba225c5b28b630afa25c435a877704c20e4c2038889111a4d0440b865f0d020b3c3038f55275618a42d99184918326f45e0465b83ca31ac460865b17822ec4aba8b28981711d4031465b83ca25443e58c0b0cb64d041788d389817101c215932d1e2209848d188869183079463583c7062e23041028e4f1b6e302a5f8c6cb17e1302e1ae8bc091832304216842b00263c44687856f0fae0bcc22b86af0d624a2c6058c790e09302ea089401136f11ec2b348c190ba26dcacd9469111a1f5c4608c0b1b923c543804dc983aa3ec409d87f30fe24c2c35786b10b56404a605cf150e0926de800887718d6213c1e382fb0cfa1a0478887d9285a0bc434b869b0d3e119c40083550e5e0c840628c0b0e0a16ec35a89b6981704ec0f28951109e0f1c17d848f1eaa32145e08ba717362ee45be857d181536de36587cb14ea1dda675cb9d18722eea652c55d1eaa1c1263bc9511faa1d5c63b4c858ef21dd413088151cf60e4a63bcfa9072d079601181e4987315f422041e583ca0f42445c88b0b3e079465f8023175a2e4c4df862d06ee1682445c1e511152b9e2d990cb284129ee2f8804a8b3f07942cf888b82760f422cfc59f03ca008c4454a379c6636a24dbc28912e1222e65f8bad0be217ac2fb8b930c5a30e2301c6b512e1167e0f28e66858b206c4db42c1981208dc63b41e58b3e17c44498c6b078e0bec0f282c116ce1d2c423835518ce0c8410280c509150b0644981e518d6441458d41e58b3e4a642f881e912a231ac42783c705f64a943708c6706420814062910103ca2a642458ba3058a2a9c76f841905824cb2245c5f10e96386c40a881720ee3132162cfd31faa2ebc91d8bb8858331ac95286e1064202ac0bb8207018a08146428d01201a228c28a8631124a21a43bf8787222e0b04162834b128e28a443f860312e21ad47dd85f122024a946db848b07f9079663583c705f61b841908c67190a07a44a88d01109e2bec5438b2716463b7c20c80c71fa64cb414781e51f522fa4318890710d21e2c10c46e1862e3d8c83d459f8b3e012c412831711161b845c487470d9232ec26646e191161b842cf804b18d61d246be89eb960a29ec1b88b1e91171b842cf804b18d61a2c1e382fb06aa0e14633832114f608140698ae716151b862cf88930dc121162f585f716be2d8c87f8b008dc32d840258c6b078e0bec34590bb06aa3724580459f9126340442783c710ba167c445906d230a2d945b088690dc221143648b668dc3224c5278a930dc1222e2cf8c6b078e0bec4f58a3706aa319c1028a7b11162b9e3a386c91b1a30b400e924a94f70f1c17d832118ce0c5c54c8fe9294928de345859e9117222c5c449eb8e9235f22cfc89318d6167c4f58b8717462d944fe89ad161127f63a58d7c93d7167c4498c6b05f627ac5b08b8917161d2c6be8cbb160a3b1c1ad814318ce2e34102923a93d7224c2bb89bb0d6a21161e385770c5a0bec4228b67111731ac6e98b0b070a01345928ed106b23c02422cd01078e213c434877f197e1d2c3c0ce5f0dfd167e680884f078e21742cf8a6717162aac5d28fb9261a)) (q (ReplayFast.packedGroup 6 0x314272800302ea3c6c6fb900f02ee032c6ae8869162a2e4c1ca84b31f9607742f982c322022e0c0269001175a05045df80fb1fa642c411b8417114625247e38925183641bc38a400389ca31ac1e382fb015e01ec7d68321018a07945e48b2f2aea2edc63b82071fea2aec013820503d225446808cbf109e000c29b88c9118a24a446e8fe312e2073c43486290c5a2e4c5c190e90e862e8441a8a0f141235dc6b3822d28da00140908fa8845b03148748ba11576009c17d8fd5201a08b483994891629073e0e789ee8a6f17ec7d68321018a148431888690efe147c29b8b93137e168229bcfad165e3f2c5c1804d2002147458a81dd0be6050407d8c3521611476a2b8e58800731ac1e382fb015e01ec7d68321018a07945e48b2f2aea2edc63b82051a02213c5d680030a4214dc43486350a3a2e4c8808b830be61d0c81e88348a6f1e1c6bc8bc4800702bc03d8c6b03ca2f245979575176e2eb47c483c705f63eb419080c518ee081c7fa8abb004e08140f48d01109e37bc29b88690efe000c5c991010bca1c045d086b51881000e01388c913da37bc1038fed019a25c4001900c8a6f31dc0138c6b015e079403d8bc9165e3fd40f488ab11ea23244948def2aea2edc5d68f8909ca0f1c17d8fad0642081c55d8951109e18e47f680cd12e2403429b86c1178a51b45df879302ae066c03144e583ca02bc87e44bf891e16ea03dc1e5015e43f40f2889100f62caa107c5f30bda52ba03dc1e511222acc25f8c77004e07a44a88c6b197e213c1e382fb041e081c2a883550642031476f841902ee02ac9968b7f09ca17cc2f68b8f173a15d405188ab119237bc80688f512522fac238911719d601ec316815689cb0f1c68081e903ca31dc1028027097e2244109820f18d60bec2a88355064203144a88edf02ee10649968b7f04c202ac5d9820703ba047c65f884f123a2f04343859b09ca2ea478f8869119627ba272c21317661b2c3c986190eee139484c48cb8aee028a343c7931566036434388db1752232c5f4491d818a081c1078ab31a0236a443486290a6e41ac48e8631175136a655987870eae24747f8897089cb01340a082131766081468081bd0d5a18a4434877f0e0e123c2728ceb840e083c5598027197e389448e455183ca31dc25f889103ba07a44a88c6b197e0f1c17d8edf06b20c84062817701564a3c07d8fb51296241494780fb1566009c5bf804d029217cc2f68b8f173a15d489d80a3201912fe21e81e5097e22445888ceb0aa11e3e39d86bf0f1d35e63c9868699d707941e3884f1a0231dc1028213176631ac17d90b906e20c840628b7f008a44e478e8207004e07a44a88edf123a33ac5d4863110d213963bf878709c933ae5c78ab3226a2e74a488107129634a4482812b227606745f4808a923b2e3c1098bb3041e2acc01382051a0240344658ba90c7244d44348b9d22c227ba465cfd31faa2eec7ff8bc08aa307944488b2a89cb40fc5e044bf912207945888b2b03ca31dc30c8ba90e5e07a46358d01109e0f1c17d821306e22ecc78e91390e8a33ac5bf8bbb0a4218c402288690a3e146446584bf0cce1f042a8897d09c9232e0f28c770c3231ac17d83c704262ecc680884f175207a41b88f1d227233ac31888690f0e083c0138ab3040e1d145dd8fd3114624944a8946d02a22fa44c8889f16fe0114290872f08363f445ec932d0572097448e8c9f119518667c48619176533ae5598027042640345d987451fa62eea63bc0af03ca0f1c6358e4f18ee0d645954537804a18d42ce8537118931de18b889127e530e684c87768d0f1b2cb3546038cfa1a1c3014ac190521f6c4de46039056487c8df80128a6f430c4b841cf909e1b1c3c48c76815f04ec0f28d01109e0f1c057877f10d218a40e786030a6e387c2be86f71872399a37bce6d0bca1fb495345ff95822aca29bc603039e34041e3884f015e1dfc43486290276079442e82fb062e0e3c29b867d1e221f6421582f119d6201437b83550bfe2ea42be8b9c8def118499e93b88bff1cbc40685730efe31ac69b8321018a16e424786f70dce2e5c6898ba28a6f180c0e785731a020f1c42780af0efe21a4314813b03ca254463582fb071e566c4b0888d080e10b468d85ff0a6e2ea24b0d59b12c1180e0e78d01078e213c057877f10d218a409d887703ca21741448f1f0cfa225c8c2959b0c0625863eb807d14a1180e43b81cf1cda0a220e7cd01078e213c057877f10d20bec1c781cf1cda213c17d80af0c0625c444b838f1a020f1c3bf8869039e04ec42e8961230a35e47dc88291379367e414888d2aba15bc6534d798d7e1adc6bc8793171218b45d14961909e0bec057860312e2225c1c781e51a020f1c3bf8869039e18a463589611b3e33446d4959b111a10b429b4da999a2217418b865f1e2210ac67582f1100a1cbc6d486b308ca0ab45e685f3267a01bc1aa8d33106a28246b385b90dee3f6ca378dc98d6e2e5a6d4d24703b635747624ceb9e2210ac29987fb0d361a7c6754d9f96d21afc35b88c10f262d9a675c2ad00de34cc2da8cd1a5a2039a4b0c84f05f602bc30189710d6a225c63589610d023c4468288291b5210ac3a28b1b2aea2d9a4b0c38f05f602bc68083c7109e1dfc43481cf1cc114de009856f08660d74aae83211aba03142dc90cb0a6e37a232dc8292779) (q (ReplayFast.packedGroup 6 0x25e3d58cca80eb057c03740738c5a38aa038c8170be64bdc075909a80a7282cb1840518e7a20d2027cac301322bbc038807300a201d4027805303d23f7439c809b012e0d9c11b8c8304b902662a883f5159e01c4039805100ea013c02981e91fba026404e8ac715a61cec0fc91272ae6123c80c8447157e2b5c02580d315be360c904824c83f301c4039805100ea013c02981e91fba02745638ad30e76261c48f807100e6014403a804f00a607a47ee809b012e0d64a1a409d80e201cc0288075009e014c0f48fdd07ea2b3c569823703f201c4039805100ea013c02981e91fba1cec04d8097013a375c411882715ee2b6ca8b878f130e2bac48f923b040a09620fcc07100e6014403a804f00a607a47ee969d0d6e1cd411b83f5159e2b4c8ab8adb2a2e130468c897c83d30adc56381f903d22bba0fcc2b7158e0dac56781f90dbe0b3a0fcc36b159e07e4167c89715e507e615b833903f20b3c3a2881d1f9a1bf40b842cf856e2b1c19c805100ea014c039804f00e20b3c1fd969e86d70adc563833900a201d40298073009e01c4167969f06f22bbc1b583fbad3a213c57986df03f2089a1b5c37915de0ce440c83fb0f4a0dac57943fb8e8a0adc1bc8aef0672206440e900103f2088c036836b1ab22bca0f4c01503d22bca1bcc2b7002a0fea15bc2b706f2131c15b833910320dac7418af286d7224431c42b7810a2bbc4258abf059e0ce4185926b06d60bdc028807500a601cc02780712d3e1a1c57992d9192e4b6c56b89df106a2b7c50885771a523dd415b874515c51a1e57783391032225c4488acf0c732bdc30cc7d113790ade40c881d012e026415b861915b50dae1b390cf15dd0ce6028805300e201cc03a804f0e065a743438aef0e7e0ce456383730c7243ba19cc71d15e60144029807100e601d402787032d3a1a1c577873f06720814360836b159e0df49848abe8e3b0144029807100e601d402787032d3a1a1c577873f06720814167969f2406274448f836720651a1e167805100a601c40398075009e1c0cb4e8339040a433c343805100ea014c039804f00e25a7c81989171a6e480c2a847038e062bbc00a804107f70fec579470386ce2b4c3a18339040a320c81944758ca21e94987433980a201d40298073009e01c4167969f06722b1c23a8aef0e062bcc427871d15c5213e1b982130e7e1f1c6a390328e3b11d4577871d10971d0c569471d88ea2bbc19c8ac706e61c0c57987450d92026c04b8891112e2bdc56788290fa251cc3928acb0456000c48b825c8e070ce4563847515de1b7e1b9805100ea014c039804f00e2396cb4e82130e7e1b0681986399236283c275447588ea154600a8af288eb0ce41fdcac703d30fd456790cf0e92025c04c8d7d25322afc56b80d3025a23ac65f81e9049a2b2c26b8ade87eb224c4f44339867215421bccaef07061a2a19cc05100ea014c039804f00e20b3cb4f8339018a0de457983f52d3a093c39f86b9112224cc1fd8475157d0fee1be83fb1a5e20d223ac0c501da2b5c80b8ad287f7025c04c837d02590fd61bc8af306721b241b58891159e2bdc41487d10e8a313423a87230e064fd40778d9f08f64d4c97e8f1086f30ce4062809701320de41b58acf07ea0cd41bf8abf025a23ac6948cbf142213ac57186c92c0e2b7c1fd8ad7106a15dc397931487f703bc1fd92cc89d71cfc41a437986aa0de419a83f5159d0ce61b58acf067246d4579433986d62b3c19c8abf06fa014403a805300e6013c03882cf2d3e212c4488af7126611d4785947315964ffc8d5935d181a3c3c56d8745060215f47ba969c86730ce4263cacf06d7225c6d88af286730dfc19c42cf898e0b3c275836a8c33041c09544eb95e613ac56788970aa3021457744eb81122bbc44884ea86d70dac1678af30aa2131c3688477110a07f21b5c7c9158e0b3c57984c70da201d4039807100a6013c02885372d3a1b7c31c836b0d8208ac30c436b8772026c04c8917123607a44b48acb1dca2fdc20383e3159e0dac22546df80a2014c038807300ea013c26385372d3a0b3c5798819116211dc623848304560c443608acb0006245a31cc05100a601c40398075009e131c29b969d0f922b1c1678af30da218e411586c1122e25bc0f48acb076a311c0a584ed0eee3c9c36f8163105220b456f928715ee2b6c2be86630c1d1b7e79381631f0d1b06109809b012e0964343c74115a518e626382cf15e6186623b8551904a20a4577889115ed14de3c986de85eb14ac3bd42cf898e1b443e487950eee1dd440087ff13fe0b3c29382f519963d02263c4c70e920d9c57744c7898e1d2457744e5854a3492263c4c70e5e026c04b8e93141e246c6bb825d04561392275cac115ed139639786d1012e02743e4872d211e2b4a263c7450e5e1b4440b8819104a1c744168aef15b62b4c1b3805100a601c40398075009e5a7404b809d106a283c508891b1aee34a4971903309d60814247849d15ae131c19d85b900ba4fd43ba87770a560a9403744c7813203140768c1f157d12ce335866717290b0ea2486790c4108b686682311a96153426341cf83aa1a94705412186fe5432065c279076901ee36b850b0042508ca0440059aba1ea4a3d4003909e0f1c17d8d0118d625440f481e5015e31dc102802700f62f2455d8b2f1f5a55d41038321176e) (ReplayFast.packedGroup 6 0xd5441c85510d621ab43f681fb250e05b491d86ff14ea3d543bd41fb8c7a00ba0b6c01500460f443569659104e596c31c86b10fda1fd42b887b503f605b411385fe8c73595c5c045ffacd229f440b84c12942306c5158379251609e415a8f13018a158c4498413056e21fa2b1c6b71666366c58d416da45a04946c88a7d02da224c5b28b6916ce2d8c5af86b713e9154641785f7009a16640e983d11032197c33c81bf037a06e4943814124423a8c092887f145224ec4a389d728b24e0c2a887931b21154686494a11cd507ee00e87b5105e005494386b10d5a15c43f6850d1cf207ec8db943b04c248ec9168ea3024a4a2c53e816d1d8e26c49a392ce89cf074c2fb814709ce211a299c1d30bee0e0caf3814709cf1fc40de86b0898f0f7c82b42f5a42e3f6459241fb83f607dc17a4423a4062ed45c88d89278e1baa17ac2f51cf10ffe8db852b1cf105b60b68bb487f7013c00884c1047e3d221bcd65b14fa3b1c1bc8893177a2cb45da8b81056e260a1f5d28b21d10de65b48b6716de5ac45af42cf8afa28ba0e8c30116b1038e3be855d1d9502f6167927e80f310941d9407795da038a01cc0bd0bbd00de0fd80df0d9a089201ac13b06fe0f7c1858cf1085200d479b81d10036006406f8336806b0f7c67a4033972222445c9402d837e1a4a008c03315662a5c5438743002220d401983fb156500460198ab3150e0d9c5048bdf141e246c0198ab3152e00b4543874300222adc03c8039006a01dc01b825b04ba0a54175892d12be0d441a783011122108a071d59b0025027e94f80e2807703940ac8198802300b45498d03002100b60198ab3005a225c55b402d80662acc1b18011006e00b400886510076461c547403b80221944436894518d62a1c6d887a515162a24553402d940a2b545458a8f07d6439a006c5f326c619448738a610b66484400683fe80232a1c008803315661d0c54b401180662acc1b38033156620d401a8039141e246c12d8a111a5228245ef8011157600dc9278ac5069e0d4454582f7082608145478a9307be00d401b833b227e18e2008ca9b00662acc0088aab007200d401b813b154615dc0168a9f150e027c545803b06ce2a5c3a18e4d19c2282c5048205197e34045ef85a10b460d3c247849d018a202c17b8301154e2a3c3648705159a0cec3bf899b156d027e543803315660dcc5028a8700662acc1b9894d1426393454b403b82762a8c0088aab0c5218b455b867d1a4621b43f38cd329fe004c29981b10d5d00b654d803315660fec2de802d135e25340088aab007200dc538835080672a5c019801125322aaa019c09f153e00d401d8a9b00662a9c24e8379135635dc2738741150d00ce0198a83013e00446348aaa806700cc1aa80110d162aaa019c09f153e2a6c0088aab098e2a9c0198575006a00dc069812911d2359c87244c7813e2a7c54d8575006a00dc24e8ecd01a62a2c00880851555027e0088c711555010606986948067010454540118ac6004454f809f104e00cc35b89cd154d00cea7689dd129a247c0088a9f013e00e401a80370aa22a2c54384c704b608141a78351060204947a68a93082600cc55d44c780222a7c04f8d1f098e2a0a2a8c9dd129a28141ac8a86813f2acc0088a9f0aa22aec04f843d0d0e2abc35f83fb150e01e401c803500ee00dc39c94ed13ba247c4a6825d04b60a54175892d12be0d441a783010845027e5498ab300222a7c2a88abb105600e401b803b0cfa026c5478409013e17fc4a48ab71836221c15587b5155e1afc38c46c1aaf21122347c68f286d1a1e41587cb243e0af444445518d0e15443608039006a00ec48d8c1b1a3a352c38b8aaf154e1ed43c9880305ca2a1c1b3825c8d0f15a454b86870d8300e401b8949249e2a3c448918b156d1a1e39b8035007635dc2744639818a04a454140118022158e543873b152d154639b8a968a931b2c3c996010ffe15bc7aa8774898f0d9454340c18f4a1eac75d8a4480232a5c0608aa30afa004401a80370076380caad89ab0d7e1adc6bb8aaf154e475c27340c181822acc09d8abb098e2adc44a8d8b1525131e0608ab30276224455d40c180221c2402584b1018a18f42c4801519ce2adc1aa80c1290e35f45458a93140a33cc04040c18096339c1aa84b1018a00e401a803700762a0c8f681291022269447440118e1200e401d872f00222acc2638aa70d6e352c4ea89db1a6e24141bc8a9b0a922a8c06095ea8a930044559803b00721cbc2638aa71a96276c48280370afa173c331802307a1131e008874b15650de62de802c80231c244188011154615f4397837907f70d9c54343f58d9e1b3475e4379906a3944872436b8606541219cc42b102e4c62167cab110b62eaa164c28104f205940ad850100dd09462b88cca8497416c0858aa0838b22542ba859b020e0d847228e3d1b0a269c4d789a91016203c17c8303060a48f469b8cbf12de253451485a11a220d4443f8039059e071411e84d71b622d0a11ec0151751071602782c90072181c2a4851708de228c44f898b11a2244427b81c50f6e1d4450d823d0496094402286e91f410b3e44a8bc72b3e135c0428bab177a181c3e087b70a2e11bc7c842b79cae2e7a12cc6351f2507e6414809a83d315bc009409d8c9e448a01ec81b0079026e6618ee10fae158a04cc70d0b71))))) (q (q (q (ReplayFast.packedGroup 6 0x20940c386471046007c00a83d1104e0cb419f832b2cae40d2196c01510460f44413965a86571adc19f84c1206a49cc4ed89051bfe19b20c3c823002a17c41e88827104a061c95296592cb618e4b34966d0982208c1e889a10d6e205c5fc964c830f0cb4329864f25160054411801f250e17c41e88827104a205c0c38bbd17322ebc5d29125271e2cfc58688930afa041c1ad8b6905e62c9c1098b7b008a019496b8a1b20d2269c09281c3018a25c47a585b71d8a42649924187802a208c00f928707a22094199832b087a061c331857d14fa0dac59a95ad15fa3c3458b436b85f21b841b58b0316162bec26086b72b910dae17c810706d61adc4098971129a269c1a79515046e2c721b5cb25270a2de2195c333002a208c1e8965d07f20cb49458629002a208c00f928707a2209440c832b030e2ccc58086630afa0be48ef8901080e3a8c4da8e7d22b10cae00a836b020e0caa1b5c41309610cce4138b9716722c1c1ad86b7104e00545cf882307a22c8411b82130e6a3e7484088631ce50cb641185f107a2209c41288170b66123c199832d17322e5c5b18b39254a2c1c590823704261cd47ce89b8865b2094413882307a217c440b85b3091e16d40628333065a4a945b48b6714fa0dac5af432d902e17c42da9097104a209c41183d1003e005494385b3091e031419981870afa0cb42b18b3f148e56b459e8afd162e041c1b282370e6a173c4a6834f06a20c0c1828421083e1cae4b490c68b9f2774a6c88128ac715f441183d1104a1b842e78b0d020e158c4d780648b9f1b8417c8823003e005494385cf020e2bec58582130d6e356a2e7c2f91046007c00a92870ac626bc40985cf0d6e52ca2b1c2f910460f4440c8941129a0c841a68fb50772101c1d88124830f17c400f8827104a205c5d18ba516ca2cec95286e1157a2c8c11b8186865b197c33186ad0d522d940ee81db0ae20cb2258c893177a2ed45d58b450d6e15f417c915b1bf10cce21e801511262ef45da86b726ca0e3c48642ef902e4a2c4ae806e85872e7c5c08b13270a2d12158c0c7114507ee72e80a0803f0b0c00f418797f24b9a00fc827104a07ec00f402f820e0d941a8401f802a308c4138825005e208c1e88819102e061c158965b096257ac2f880c5292a123c994838f02d2432c53e861f0cbe19d4009856329ba4864395827105de007c8d68a810efe4d5c198d3db11264f9a00fc01f108e0ccc19882b48ac729f49b2965711264e7c5b4836b8982158a008c01106d5013e0278bd8952f00440278ee88f63004402787b0952b00440278be28dcb004437244818022013c2404287809e00441434a938022013c5f24a8f8022013c77f4a8d8022013c7b243bd809e0ef2545c04f0022384a543c04f00224032541c011009e3f1a0f8c011009e07c218ac011009e0c52024c011009e01224fdc011009e27ea530c011009e46022e0c04f0b8111b6008804f08d9291602780111e61085e0278216945f004402794289387004402789c29187013c4614a05809e4d3a4fac0111c6d27be0088fa08f23013c3c849ed80224c8231dc04f0c75132e00884ca91ab013c00888d48a37013c008851a93d3013c0088e2493bf013ca2e49bf809e004487c49b18022013c7d4486b802221aa4d2c011009e436a4cdc011009e3fe24c5c0111fc5261e02780112319260e008804f1add25ae027801122a525a60278fbc92bf0044821493380223fb2496c04f2159247600890449223013c008906691d3013c0088fe088370044027841a91cb0044027904691a3004402788e491530044454400b8022002a452c0111149227e008889e919b013c0088fc2919700440278fc49147004445148c980222fa2462c011009e2f5a456c011009e2342455c04f00222332453c011009e22b203fc011009e01fa450c04f1155213e02788c880b7013c02d484b809e231241cc04f11411f9e0278dee8f8300440278dc48c2f013c60c42b1904e209401788170c2e16cc2da93290562007c4238381070a425a158c827104a00bc40b86170b6616d4a4a93290a820ac47a692a5212d185e41388250be200ba0c3c827104a00bc25895eb0be2185c99487c1030e35723e0c187102e476484d935901710b0e4138825005e17c4af581fb102a1f043c9861723b212ac91d8ddb14ea0b0a3e0c827104a00bc2f895eb0f822a540b693248f83209c412802f2bd607ec40b85f1102a2a348659079287242647b84145870a0512299c8150dfe12ac25482c30e0217c44118827104a206440b85310f1e4a2c84d85b5228a0634299478f9046209440c82af0552357c1d78425275d0b0e4138825102e2054601877703f6426416193591f3105b6412816d21311c7640a93251aae4a2c99d47038e96357484246dfa81a1bfc3d392ea8d0f13046b445ff8e76229a2a8c3d1245a3a8c4b5965727de1cec16084c12cb5089e5968bbd044e2e02299ca2d0d261ab2149c74b19f605b441380230a6628b434982928a672054352819117de584403742938e9633ec0b68847002a205451686b100261fb416d86ff0e020a4c83a920b1b4d0a4e01183d10c720d5402688270f6a206494585b1055e05046af8a8101f648b409281e5165a2ef4113d4d30e760b020f2c3552cc60794149416d8bee01342cc8827002a008c3da8815011e14c40e9853309ce) (ReplayFast.packedGroup 6 0x206440a8b23165a463c12685a1018a123c36f40439046061c02681c505260aa4413801f1d8e0adc4128fdb1356306c4d38cbf07a2010c58e8b2d231e416445a85a106662c92021c823030e01340e282930552209c00f8ec7056e20947ed89a7197e34444d7894d1356306c1e88eb505de2c245818b13161e18b402185a10667123cb0042ef846e041c1b2802f069e108420f880f06060c1439542a9856e208c0c3804d038a0a4c00f9287104e3b1c4128a5b172a2e645ba8b07173e2c843168365008a1cec11b82a92b320ccc102825b122e34dc65f85a1205e123c17742a98e7618b40168827003e061c763882307a20aa44da8a290c1221fc0a5840708322f6c09242b79046061c02681c50526007c4138ec707a2209489282b707f22dd4590873b06d90fe63318a4316ee0de61138b0886db209c41183d1003e2094892804d038a00b41c08819172a2dd45838b2106ca011411b887d10f20cfc4cc8915049a378c12d433f98c22f7c1b64333805a209c00f81871d8e48ec7a68b9719425852195c25b04ba0a5426542efac022e5a154c237008a0d944ce891913ae096c12e8ef3052a0c520e2c1c500590a4e4128187171600b4413801f1d8e013413a81c58bee16620b6c89307a103d646487e6805b209c00f81871d8e208c1e88825005a05b45cc912517162da45868e3d1b0a4e3c09280f52ccd05b60168827003e061c763882307a220940e2823702da2dd45af8b771606104c331802f1caa3f6a0e2c827003e3b1c13a882307a2209458d8b2116462bec2098a430ac6361418b8893024a071466f961e82db209c0c3801f1d8e00b441183d102da089c58088930b8909d658f8b05170a2dcc113c73b0665085e4498baa838b0d84083841310a6198c0328e3d134e26bc4d48893101e0c0c69b8cbf129a28a40e28d1106a221fc315862f0e16085c0f28223802a2e0210bc0151769079624e8c5d0dce0a7410b416d802a596a016c5f7030e007c41183d1104e20940168383002a211c3a58378823b22ac3f3402d904e007c0c3882307a2209400a8379002a01342fb818710460f444138825102a1d2c4238355023a30b4626923b0e0200b475181e4805b076400a85f7030e007c4118827103205b40a0819522be1ab49c0802c82db0074413881917ba02347919348823b17dc3a5884706aa208c00a818707a2209c412881914ea05b43c987a7023a37d477e8a81076a07969168227066215420b6c74b030e205437f816d05525a641118571003a12b208eca750bee1d2c4238355002a013441183d1104e209440c87931aba1ea40ec8223028203ec08e9349024a48b475181e5044f4f6c113416d8e96355453a85f7108e0d5400a81871046209c4128819102a1bfc40084ad0f6a05b400e8223055e1e3c540922d0aa2089a0c3c01f104a205c40a85f1030e1d2c17782750656001403886ff0e024d6425482a901c2200414985b4865709d417781870e9617c467d427586560bbc00f8823104e2094952848b0ac608dc13a8b3915fa2cd419f84c12a4509d64138823003e061c177832b254a0054161848b0ac61d2c6738355250e0f4441282f9181225144a489470b3e306c514812507f2173c5ba8b7704ea49522b1cb2114862c5c57d8b1d115e3954a8a42c385862cb2245c825104e208c1e8801f05de0cac9528419024a0fe42998015250e122c4d789dd0ac6173c5ba8b7d067e1afc40945cf89622c84b4b8b9a8ac72ce459d805f166914ce407881105f22ce459d8b35162e5644331873b1d55122e41183d1083204941fc92a506560bbc413848b16821afc129448b929a247c952832b030e1d2c6738355104e122c5ba8b03163a041c830448b90460f4420c812507f2101c952832b030e1d2c6738355003e00549438827104a20542588b071642011411b873b04b6097410282e5091634cc62644b1867e130425893852b921afc58744b189822bec59481070d7e42d21fcc2ef030e1d2c00f85490f2648ec53a853286570bbc0c3874b19ce0d54411801f002a17c41e88827104a20645de8b99174a44945bd857d271e4fbc9528b0d164e041c022806514364b5c4d781c3024a23bc4a6809d259204a460780c5080e38b424542ef830e17c440b881520f21c0a0c3c01510460f44412832b177a4fbc412818706562c9c3238b0d06ca209c5cc8107003e2e9441183d110320bbca068b7b018a0114196d11300c90cae0c386471046007c00a92870be2209c412881906564d0c1c0872f065a08dc177940d066a081457483f916ea2de4581833f0d6e0d94258825705ca1184234840703623d1c85283b5024912c64138b75003e206448b8915117e2f7c0928ddd005d0fe60c3881906560e04177833515d2081419682370be24d0c3978647102e41e400a8827102a010c5cb8b9f160e1adc022836504b6351448b8915091e34dc630933b24061c4c9be8eb117350bbe2f8881720f2007c411882725d60fc404e81ef05de075422e81670d25010e11b8823003e0f44412833f06662c24585866300850cce2608237020e0d946ff90c7135e203c8e9432d830e17c419593430e5e191c40b90791046007c00a928707a2209c4128b211646290c5928b1d067e1adc2608eab28b61e6c3da81250e3a2ca2195c01510460f444d081870c8e209c1958b9716ce2c2c2228b788657)) (q (ReplayFast.packedGroup 6 0xc3472049898f4e315a394ca85003e1b243a3872892eb127466390249233033406a80f4906322ac1fc4343a16a27541a18d4a8cb358b44b444e7941628247e98bdf140912fe39c80491069102e5af889517050fd606284be864b206c1fa4247903616d211ec2472a8a1f3c3bb42179df64d02044c023008327bc1e88831047a2eac6cb8217081602245d18325170e010459d9157070202147638ba516ee1adc5724041864a2e1c59180891746139c5d2874913ee35f449e8b77161230441b8804089cf139c0928831047a2eac1e38b2301122e8c54d83d0864b20c411e8bab09ce04941e88b2301122e8c00f929913e62e9459d83c71535085e0448217003e0c944f98e1709ce02149fe432592322eac10b84e7024a2c8c0448ba31676084c6db82fb128a0c9449e8c110cb22c241b88975170e01045bb497589ce04941e88b232532424a32cc9ef01122e8c00f8fa51afa2e1c3a48b7720922e92192c9191756139c09282fb164602245d18213042e0ee4633832506aa0dc40628ee71611085e418823d042e2d92273c3d112322eac6cb89a925920ee44ba8b3b13120f44591808917462a0432c845909ce3da43a48ba515371adc41ec3592101139e0268b77164602245d1801f21321fcc2739031108e2c245c385eb17da55fa32cc7970ae227bc591808917462cec109880313fa201c84c81d508ce0e1441e809d0cb12a069648797084e10942279099148526a64ba8b3b12322eac1e88b2301122e8c6cb89a90efe2a04203871b174a1d2494c8d7d27f12a061e889191756365c4c489a91e4e076ca648799003e476c23282e50ff22a0423b8ba493530f4448c8bab12ea365c4c4808914722a6c4d4842504fe321a54dc3d112322eac6cb898921321f2421381d5174a11941728a80935302244c4897507a224645d58d971472007c52182e515022e943a486d1253226a416a4a8192ea2cec591835905f227bc0448ba30426102c35b823704ae245c69b8ff312e226e45c38573091e17c49074a43900615bc2b88ccd002528e603682f304f239e49ea49fd8e921f24400497587a202244ba84b58616007c1c083df1e9a524c4f984b493132464044801f279e27f459d830b13122d941c083df13e6455c19b8ec7018a3a024fec919174e2eac1e88d9701122e8c48c8bab164627bca6f89d11282271c63083d113ee3ad45d249f7964602245d1821325321d245bb8b871afa2c241b89695199d27be591808917461d045bb440b87a2308c943840b1f1926a604487491dda4fe2412d19b104a31ca4d0ca75247d085e10b83d092eb25d45b2408981122d94011898987a225d648c821692bb23241fc4919906208f2044c831175225745d28747147202241aa8385123125765d4801f13fa375c59d8b7716462c244ae9385172925769c68ba892332cec17c8b090e8e1b24591801f206232ec5bb8d73157a049c022822b23d9229e45389f6921b0c2c8bc48f596562c44764822716fd0cce408880b18c2359c19948bfa7264d82088c1d302220502452c365181121f6094812b1156022e0bd808a8f3713043cd48278f5621d2143c26704ca0a1a412d1a12255208e2b0928c8f1f016c4ba45358a6a440c1fe46df803e0c2c140919289ef1b7c27b472b8f264102348c30d0d211c7694585b88e17021c2da47038da21c0a19ec0ed067a4bd407347038fba1df2370c26913611b7e4c488c48cdb007c323c5f11c3518e65ba873b1731173e46e884a8b8b03bc9ff459f81de1c34ade806e8b33206c95e80e68aa303ec7da454981d606622a3c1bd1b7106be35681af2519145e36c877a896717945cf4135a35a54aa097c135025e16da245c59702d61892209c1d111ed0fe63c487870fcd0de67c795cf16550db610f913e86d728246b38a0f18360cceab785ca84ef09dc03742a9914622b2149cba51baa2dda0e2cde11731061e45288f482632ce42be8b3a80873c145c5402d9b922e6200fc015104e007c0c38ec710460f44021802d05520a4c02681c505860adc17c82ef0e7604c4316837917290bbe5ba8b7721e62c0a15bcb39166a089c57e4131904a209c411801f008600b4154804d038a0f440c3928705260b0c7b182b7046e3b1c1778b0716060dac26084b10e9604c43da854885df08dc413801f1d8e208c1e8882501a60bbc5ba8dd919ee168c1028999247631842e742ef9c86089c5bb42b7846e3b1c25983f914b62e545ba8b39160e18b433482f901a601148f685a301fe266c4cc42a9830e2c7c00f8b2300862c5c4138b21163a208c1e8866305f200b400f9287104e061c76384c113f2478461789a70d7e1b0c5968cbf1a2225bc331862d00060934051824b01aa002c452898d11ea151a016c0431046007c0168187104e209459f8ba507a22e2c5cc8fb91c862c340ee83850bee0aa44cc8d6700ca03ec97942a9870a2ef45c58ba5049a03147734043805a209c00f81871d8e208c1e8882510320a4c02681c5056e0aa47ed89a7197e010c5d28bbd164e2c3412692d7018a04941ef940c8087208c0c3804d038a0a4c1548827003e3b1c15b88251fb6269c65f8d11135e25344b79287008635fc177873b046e2ddc5c08b030c5a0934303810706ca1684064834f08de145c18189ee85df061c016882514fa1cbc02681c505260aa4413801f1d8e0adc7ed89a7197e) (ReplayFast.packedGroup 6 0x2c845cd95990d7e18e4731439197da198c7ed89a7197e093429983911f822cfa299cb4101a62c3a1c8c533028503c600f80f113fa375c50a80f100460f4444989870b360e44044862d10ba2d7cb2d8b692c02198c260848f08d528569c680f093fb03c43a580f10f26166c36590a6930f03c427bc085061103c63a780f1010a130e3729157003e350c70b859b00962fb42618b7916162ebc59282271b45130e2cd804b011218b4372915717da008c00f8c930e5e350c1c08e1710ba371c1e889cb14a62c0c5bd8b1d1b4213dc4e389cf0986332412c44f78cc61adc316885d211253ac26189992792168406280c901a229840f08a911fb60bdcaf944c38cc61adc6308d6712da261ca7a84c51ca6181c26184f69397166c02580890c5a455c5f6801f1c2e127499189991ace272c01183d1173244947ed49cb803e324c3979157070221742cd80231b8e0f4491b86b72c2a2b941ef8ca08dcb007c70b802307a2224c42e859b1b8e2d7c5278b6716362c04042849d0e8201140258b6920da461435b86e492cf00444ca40f180460f44449885d0b36371c078804b14fa02242bb89670bee26a451d8b5f16ce2c6c5b486b7042639a24d4c01f1f362cca4b3c59b10ba008c078804b011218b42bb8a7d1b8e10fc4b38a47166a2cf4ad68afd162e127402286e5939248d43c5897f08861b944c8496780460f4442e80f10b36012c0448577087e18b46e3801f13522de45858b2501a601141b893c9228626644d181251ace23bc02f81291b82368c07d822912ce177c2ee92df010619ec84c8a33002526a62cd804b011215dc35b89a916062c741b8821305f233b466749a9893a1adc2cd804b011215dc17c960481e303c434542a185424892078d19f0da2166c00f885d0f921d2423b8f690e4607f40789271188d03c63e486d109ae03c2054c0a90699259e40d93329173065435948b18eee4924401478f802615bc33d94ca8ba719ec655445f9396267449d84598f1e0d84109845901a60dc42d38cb3064e496c50a83d714c11166109878f0b362c0c44e87411ffa169c62e81e30f1a1e2c35e8918880b084c81742d5893a1d047ab40f1803e1d2463785eb11621a2c391872505aa438c078801d0906090404692fd1bbe22e4350862281e317ac2e984d325f2345c202845908be03c435748b18da21f2423b88b113fe407491c8c46924b007c5f044cd8d921d1c00f84cc86131b243a38cbb061112267218b0a85bf084c6e742458486091424482df1f091e3e01480250b4d10de00f8ee115da112421b44a38f1e128a404c7411db51e8659a80d316050e4602586c909ae0e42395c0ab02ee05521c8c7930e5650044b34385960a2c2c35b8c1c86c331b458e430f869a38740944309803e1d1c81884cc858721543af876109e213cc277826704d2099416188f713320c2441c862f1e790c2642a841b118a19a492042c390aa0c241c8889f10fe19a446241fb89e613bc13280f483cb005402041c7914624920a2c1650761011e24f862b1c55010602085f705862ed45c08b2d0082011c5c88b13197a2d142f58b9f280a089c0428bbc80832cb402081c700460b0c0238b91278e2e046e38bb50e8201340f282f9042605140fd8b6f06c2007c3a4847704560c3a1b0cbb51786362487a8422861f0b0c5da821306b20be40118bcb008e371c6d28945129234dc4b8891b1ffa362412b877f05ca27f20fdc041038e0e1486a414585862ed4109835905f2008c5e58047172220342bb88090dd62eac4a289d109ae2504092832315123ed40628b6f01f605120f2cb45010a010659680471722008c02580410aee0b0c5da8bbd0d6e071c5e593c71b8e08dc0f28b4526ca0d643d041e5803e34f20e3c2c3008e2e449e38b81176a008c58981fb16de3aa41b089a9177a012c35b8733008215dc0f28305165a011411b8d45061e071c4c1862b0b4227244cf851f2c190c3e01884bb12fa318493941e58586011c5c893c71702288c011804b008215dc5da8bbd0e661adc1b08bcb1b8e29cc18789712c2a23dc06889450c56271c6d288a504720792511c0471722034c17c830e935326a40428b4493532c4c5c0804717220b0c5da8485997a2cb20fdc1fb17010c3e01180471b8e2e441618bb5177a012c35b80410aee443a0fdc04717220b0c5da801f1a862cb465e8b44808f4a645c081fb008e288a0fdc2c31702288c18785e700464a6441284470c9e0ff425b801f10863aa45de8bb50e661adc5898bcb165a0d9411b8a8113520c045ad848524e64f6c4ee81fb129a197c7f38350888f14d42234a81a5322ef411b830f16260d945c08a23104a0b0c5da86b700462f2c5b78da50c9e25241fe8c1b096e49ca511c2c3176a4a645de86b7061e2c4c5cf8b2d1a16089a4fbc9a50fcd27be02d899687ef1adc1fb8dfc861f007c7d285d5061e26a65b78b2d177a08dc0118bcb05862ed45a28d3114462e02161c66d0586008c75489a921762c4c0428b4517220b0c5b7938d173e27bc26b8c01024927be4d490bb010a4e34011915d179526a61618b6f271a007c70d866d0bee5014b0f42c3a71a007c4d48bbd0e96324c16149a9a71a2e7c5c0801f0e8e1b245969031192635f45c88b45024e3d8c58982f90456041cb4142d7983626a20fec2d703f90b0e4208385058526a625b8d4e861b))) (q (q (ReplayFast.packedGroup 6 0x4d02228c2f10fde4d02197ce3512de34045d28bbd109a2e2c7dc86db223a21a4062814b07720662124cbb9177a0e4409d8baf21c610fc1978b0d03ba0ab403791230be617b45bd8b8b1f720922197c02317760e44197813b174a348c5cc857d1ad616b221fcbaf00464abc5dd439180462eec09d8ba5085210ac216843f16aa004c0ee81db08ae216c3eb856f06022c34a67880506d23574793872f1d8a11441c8930d17a50e460118bbb02762e9437b839088a310fc0ed842b085a004c2b78457299e354c5de80230fae20143978bbb03ba2c341b4848908aa11442148b5526fa0cd459f844f800638d221fc42916aa0c04215842d002615bc3eb813b174a216c788840700462eec35786b1089e10fc94586530be6179488c8d5d1e4e2c345cc8ec506d203e2227c42b085a004c227805d299d10fe593813b085610b4009856f1e221abc3eb836120ea2ef4244842916aa008c5dd8367087e11c429c8b3f0cba117c9fa81950c060cdc3d984530df22012244c8191379117e1b38b550602101c5de865d08e2065459f833706fe114c8258805129a1cbc93b443f80462eec1b38b8b085610b4009856f1e221ac435787d708522d5409d8ba510061ffc9ba844f0e5e1a8c41a8bbd141611c465f8b3f049a0314aab89bc865f197cacd813b268251a478a87d71772004c0ea832f0136117c3ac8819261a1abc83a843f19e200d41ef84c72c324154702443f964e026c40c916b02762e945de884d00462eec59f835d05f23dd45d78c85040a29d482b83b925920c7c4c48c6b0e5e38d2197c65f2b364d043eb801303aa10f45de802317762d5421f84892776119c1aa832f0ae24bac26dcb3f098711c4593432f82764c345aa959b26821f5c00981d528d22ee45d28bbd109a008c5dd86af00ba404c99e832f164e3214261448982764c345aa93410fae004c0ea865f28d22ee478a8ba5177a21340118bbb05ca1fcc3f787f5164e1abc244846320262624261d33f175d12269a0865f164e04ec7dc930d171651a45dc8f15174a2ef4426802317760d542388b3f06fe2c3499f8baf190a1bfc102848f0b42267c48d8f7d16f511c60018a0b187910fe9a087d70026075432f843f08ca0bcc3fa8ce2887f4d043eb801303aa066c09d8ba50cbe11c488586ad0d5e2c342f2857117324bac330843f167d11c61dc865f28d22ee43da8bbd02762e94314928b00ba0fc41578b3f190a0bec0528ec50c01117e21493410fae004c0ea87590d5e4a2c327845985e63d2a21fc13b174a15f40118bbb06ea10fc5de800311d625144d38a0b16f60dd441a88af020e37fc20a84e110f910fe0118bbb02762e949658651231634d45bd912124d60be437b93a91d8a0e466898b98870f0be4163438589de18ac3034361a882349218dccbf101a4e442d085a308e2126448c86c70d862ee2177c02307a203cc5b4816d0be2212458d866d16ce29f435b8a9b10c61c6c73a887b0ae60fda114c5850c2d05b60788b6101e7008c0b640f190ba166c01183d11b8e224c0788387049e03cc5af8b6716d61ae424e8b1b0dca0b543a08b33139e30446648a2105de012c11442ef81e6008c1e88893070e1b945998b6701e22dac5af824f16360b544e78cc9108a304451089d112821d0424e86b910ba166c6e38749108e0d5454c812509ae08a6044906d230a452c2d3831b10d103ce1148387070a0bbc079857516ea368c59c8085139503ce17783850bee08a40788387049e008c1e8885d0b36371c00f80f3011218b41b0838119261cbc1c8843f04922c945858b970d16089c5d7443f96062c746d0868b0cc639145bd949f13550e461c3868b09850d8659a8b3d16822c5c3a0824881e7166c26b81250096008c1e880f3010a413c58b8afd245a3d8c20c91de85df0e142fb822901e20e1c127802307a221742cd8dc7062e10fc6e082ef0c5a2194044804b09ae1a2c092835511160d844a2949116150bbe17c859b10ba008c6e380f1070e093c11483850bee0c5c21f8391143e21a41e3812509ae02241e8859b062e370412784890cc618e427b960523c2136c177443f8bee0e1c2cd88111d8e14bc21f436185f6166c31c80cf11ee33244e3893706c2084c85c889d0dd910fe2cd880d0aea441c5ba8da32bda2c1a1c8c99d0b36370422f8de516150e1611480f1070e093c011885d0b36371c00f8d43070a02243168c6f1d8a29f4b058a3b0a650e162cd83848453166c2f58229070b31bc0254229a2ae17ac0788387049e008c1e88893011215dc3168229166a2cf44d48c6f139210fa114c0890c5a15dc8ab82290bd603c41c3824f004621742cd8dc7070a174c3a488471afa0d543cd839105f223dc4e38999126e11621c8c57707211e6e42e838722ae18b42bb822901e2007c407863916f22c94585804501a6450c8b193c9228204940e189a3077253244778013025203ec96f46398d722c3c594957f16f914ce2bb84f707232c2c3e1839089ef15dc17c8e7522962c721c2cec5011215dc8ab859b0046371c53e8a3b087e0be42bb859b070a0e4647b80d313324f221c3c01f139a03c401183d11126217400f839116be2dacb2d8e1b0e9617dc42084f7010a0e1a27bc5750b36012c5b480890f361cec58d439181e2008c1e8885d0b36371c00f84f7009602245f68e1b1bae17dc1c88b391732) (ReplayFast.packedGroup 6 0x359c22e8405172a2ddc16e865f015e34145d282932a2a0d5c58445d1811202bc2e84405815e2d940448ba90cfa10121abc573001a3b1a16ecb7701122ea41ab8a33087e19f45ca82dd174610bc0578b6506c61cf441a8b23015e2d940448b51141631ac5448b3b0ba336c422e42dd815e2d942178b5105ba111cb178ba5174e1afc5bb84c12b2e2c8a22ece1f175510fe0448ba9015e2d94202c89517590d5e1288357175909460578b65011222545d441e9a9e6300a057c0af03d210141288baa880b1fb43f787ab1aa6332c32b81db08ca1abc1f2c2e1059306fc2b2801284a302bc0f487ef01122ea44488bad0fb21f5c788801312c2017498541e996ee1c7c59d8089175207a45d1873d04a22eac1648ba50d6e1014591821307ca19444d48b8687cb1c7c59d81e917462c8c109808904a22eac2028ba90e7a21d41dc83e518f62d42202c71f10910b2638f8b3b01122ea41ae80af0f922e9c3e885d103d209445d5808917522e8c39e871f1676101443a83b907ca2d441648b22880b02245d4873d14be18a43288d25170e0a2c24e8835141634dc65f866f1c4627a21b0cf29261d09460448ba917461cf450980af0fa21f2c5d28251174d07a60448ba9139a07a46d68baa83d307a45d380af01122ea41288ba50fa2284a128c89d01122ea441a80af0f6a02245d4871f1676282c507800318362d447428b951122211a0f4c0af01122ea44a187cb14262eaa057cb2301122ea421f8405174a1ce41b0843f015e09440f48bab0e3e2cec0448ba91416000c5a88891175a22349a0942d0d3e5322202c40503d22eac0448ba90e8a018c32d8a12887f02bc128840503d22eac0448ba91aba076c2328451142510160f48bab0e3e2cec0448ba9174610141b08a0b1a6e10fc5d387c7164510fe5d1871f167602bc0f48bab080a0d845058089175209440018b51142610b644694fd268110160448ba90e7a2dda128c1e917561c7c59d82510ae24b245a88003141627f21b0c89d011220d45d44251877207a45d5889d015e02245d4871f167609443bf8361174635741f18b510006282c4488835175a1cbc228880486c32c8c44e808917521c7c59d873f04262b4471a425183d22eac05780891752200c1789341142507a60f48dad174507a605781e9080a0d84128869f0ff611921b0c405015e02245d4871f16760d8443a877f0f2a354c5d381db0d72118c1aa8b23085713ac39f82131b2910160448ba90e3e2cec1dc83e519962d442b887ab0ffe1cbc59183730593084c63d41e983d2332c32a85710f561abc22e880283d307a41288d530ff63c1a128c57124a64c3c3fe936883d30d8443a955d1aa501d613f82790592004c27e926f00e902be0448ba90e3e2cec1ae8089175202bc5d689c1015e2eb40f4825110061e943d58ba3199629045914251880e09446818b870e3e2cec17c808917522ddc21f925310ea1cbc31488351416282469b8cbf17be10145d28c09164510163a28ba3080a2c8a169c4251f3d02be0f48429085a10ac7888b51002602bc2b78d0f100a0d84a9a8870815f02245d4871f16762eac0578a0b0ade3a4c40241e985a61a8c528842d03d129463518bad01122ea43fe87fb24a62702520c08917521c7c59d82130e7e22445d5836110ea1dfc3ca8ba709d61ae46ca46a38d460b4c519cf11037e4f043498bad01122ea47b7918b138322445d546a39646115c229808917521c7c59d86b10d5e1a8c5d589c1142722445d649c1880e02245d4842916a20be400189451416290460484eb04562e942238ba28e3f02245d489c111222eb45198089175227044488bad113a284c3da87cb174e1afc38f8b22942702245d489c111222eb444e8a5114a629044a68a1313f92a06a538b2293fb02245d4889d13fa20d2529c23716450dae1b5883494a302245d489c111222eb444e888d2682303432f8b9513fa294458488351412359ca8a8b7694a30dfc0ee8bcc9483101c2148f8b16a128de2b7857100264bacacd842b05e251f2519c6191749288e14b8f7c942b1e2c41c49fd81122ea45bb89cd8e862c8a4e5c1a1039518664148618938336c45d549a9948213aa4c3c0e718ea1be2457c1dd0be60134745489d81122ea41b38b22911718a429d4849967602241ae8ba8908f11245d64845821625a2208c41111891ece2f2867d2ae2233a3cdc6c311451c6e51b88868e173c2c93346f981ce1c2a376c0e102210e261c4806e8dcb1cdc7424639a5b24b049164603a53e2ad2300c6b71a25111e41492668203111c41240c785fe040406390688ba7227c48e853389261b9a1fac3f5064d14be06285ba89ef216c5378b43078e21a450f8a191202328c2c18585072a4cb40a88269090113863a28a36889320ac5768ee100261124af844db8f4a396c3a282212455131e5c785770285128e43490fd02763c7a003cb2302762cba000c0070002128a22fc23b081e0d2a21fc77f0f2a1e945d38ba30e7a1ae48f2883486730df4803432f98d6092650584ea81e703cc0f2409787221144232809702762e941c8845108ca017422f87d9181a2e642be959b0cbe0ce42338355055a1dfc0118bbb177a131c21f824913823c9c77d8d3307e60cbc5aa8b3f25ee000c4d3946e898f2ef4233835508ca35741f183f309b62d52238cb7b0e862c9a22fcf1114a2)) (q (ReplayFast.packedGroup 6 0xc2c2f880390b6d020679380f700f6056c84c407b803e03dc05d82471e9e0c2c03d876907660acc02e8081094a01bc9da81930fd616d48c48840810316e42d9819324d901ee00f80bb01ee091c7a7812f00f602042f885b681031294091806e80f7007c05d80f7048e04bc7a7830b0073031405f801f1e9e00e407b87b500f6022400f801500464a1c1e88fa503ca17d41858081126e32c49eb8cf918de0bba040c30b031a5a140c6802307a2007c7d281e506160204b31418d803e3e940f2830b05ee2ccc177872916362d9c1ac8eae825f02ec07b812f032606540c683b304fe06442d781b10026007c0d99030836315942ac86aa825f17c483b403981ee02ec00f8587214200e4097815f048d04be2c385e7157201a403584a908f651ec1fe4039839a007c2c390a101ee02ec01c806f073a04bc0d88247862239bc67441b1807201bc252928b233504be05c8f4f0dae140430d4039839a007c2c390a10bce02ec13c80390b6631cc1d48123903a0c4423e94228073007c05d85870bce073401c812322b2207418894231932120c2ef8591025e210a091c01f0176161c2f381cd00720f841f390a107463d3c09181b0807309e41d783b3103a0c44a118be7090600e20e6c5870bce03dc05d876925d20ecc79380691f2a150208dc77517a2140455c806e81ef046c1238311103a02ec7c2827901ce03dc3ba8bd10a0201bc0c8c5f1157103de123831101ee11ec05d8f8501ce0f54af440f7823609fc1f280f70eda0e7c12383ad07420c44185881d003e02ec7c282791a12129403783ed008207342d5819117c2007c120804d20a240240de888f07a20bbcb3141cd8e3e07342a443e587ca046c1cf8247061602ec7c2827901ce007c2f892f717c10f9608d876d073e091c188830b103a3dc40ca80eb031a0f9400f85271a110f962b085550fdd0e7e08d824706220c2c05d8f8504f2039c00f85f1251640c47d285b30b6a02fc5e887f91a65091e00f80bb1f0a039c7a791930246091c1d883d50be21be42d991f7002a34fc1cf932a87ab046c13c928a875715f4af985c8873f007c22d8842848f046c13c928b003e02ec7c291931e9e02e42f88246823702ec7c2801f02360e7c1d4cf4f01720eda1cfc39f023602ec7c280e7103a0c2c188877d08fa16cc2fa80bf212e0f521cfc11b01763e541d48f271f0a321c3bb91ad258e4b2440e86d70172488208dc39f02360ea629c852b0ef1046e05d839f1f2a046c9648f27190d0e7e05d8f8501ce007c2dc8c590de5046e0378d57017601bca558f850dae1b2c0d840bb873e02ec1d5801f07523d3c08d80e702d602e40af81b70fc63c9c3bc83e50a1a3d5429585b887cb4e042ae8c3a873f007c05d83a902363d3c0b580e70246057c05c83ab073e0b4ca0687cd1e4e1bcc51c87790cee16e208dc01f01760ea47a783ab21421b642c48c2700d6300c21a801f2142046c2c480bb184e0ea4169818b031e1b647a783ab1892038c2a987ee823702ec1d5801f214216241d48f4f0db206dc3f18ecb01c635c49c040bb803e0f9405d811b21420a04898844d1cf2339416980151a7d113608d9131089a0f8c793444d82360f9414086d9003a008c9c084351d950ffe140805d07fd046e00a801f089a3d3c1d386d702361df421a877a82370104226811b01ce02ec23e85070aae0f442f88ab90b6e02fc44985d505de2cca2abc431085e03da293c5af17c1113608d801f01ce45bc05d81b181ce17c449286f721ee3af208dc01f0362046c2268e8e83630b4c00f8f4f0dae141c1d387cd0ef9046e21382d301ce007c188916f19d20ed436882790ed61dcc3b781b101864a942f7811a873b179c80d41b181ca515403781b10aae4a2c00f853b0b5e4eda0d8cd270ada57ea05dc01f06163d3c0d883df281a44c405d8a6c83630f9400f839d1036039c36f9131235a0fa460a904d0fc606c479383ff236e149c3f7c5f10d550e7600f830b1e9e42849bc8e9f14da030c0dd87ef0fc6211c13c839d1da5211e3b38779253646b23f1c7e3116d1fbe3b98767235a14ac29485b887cb007c09d85891b7e42841f284390fde0b643b391ad0a064a221f2c58905a659dc28486452552189c964827907ca0ed440e95a68fdf007c2c490a10c7a189428586f70e3f17c449246f781ce17d46a646c191e21f9a351cf2500dd196e17d81511202570232bc025004e0c9a31cc12516b117461e88bc881eb13cc27780f489c31b6456e40a9815a02a2258c70d0dea527222ec8291d5a1384682443f8d9a4c7a202d2950b950a4e17f88a280af28245ef8a0b05f2550c4b880fb00ad09461ef830b1da5055e44f89be80ef20ac360882b237601da060ceef186e06e40c48018815f30a480040898112174459d408981122ea40578b6506c603041498a5f112e22545d58bad1d5a2e948c58b5105562e9c93586bf02ae0a4c7568ba501122ea40578b6506c62a020abc40907760be45058a0918d625445ef83cf1c3233f4190800f072a03340d1815712e223cc2bc88a2818302bc044845d170e09445d690e71a6a19442028b3b16ee0a4c8c38ead0c724b2c37b80c1174a49ac5ca85f3096110165c380af16ca02245d4889725b22eaa1abc90904310b7619b830d01ce51c2149c43f015e2d940448ba906c62ddc14989cd10690a4e04480af1412) (q (ReplayFast.packedGroup 6 0x3c600b8887250d02ee00b80a10d961dd405e877704fe4a1c07884310026154c05d932681bb037406140f1802e4a1c4468017250e02f405086cb01c71ddc13f8f10817702ec00b9287017a10a4a3440bb802e02f494380a10d961ddc010877500ea33c42ae8f55153902863c98015002e02244268bb50efe2f1c53980bd250e11245cf8cc310522ef40508b6f06c602dc203842f0862004c29e8b810e62202c41a8a0b141234dc5ef92ab09262812050c0a11e4d02de10b809a814310a41f1842c8043005c05e801d05021b6462480e31d96154c010913107fe541c5fb4021802e02f47c28c49003a0a0436c8ecb01c6154c00b80bd184e062c0c786ae802f04ec7a8801702d20084188816b05021b64050877d1dca13845f9850905a610e2050c13b1ea2005c0b49098804304ec7a8801702d2058c28585950042187c84c86d72a163012010c13b1ea2005c0b186131e4e008200bc13b1ea2028405b8cdb0a16005a05bc0a10b2a142ca048624814304ec7a8831101420ed489882790b2e50243fb40a1802a04ec7a880a124f64b242818c490c7e122a050c01502763d4418880a10a121dc41db82d324f5028609d8f510142189c31185970502145c02e9130814304ec7a8831101420c4ca04848a814309e48ac83b505c20acc3bd881b0592189a00bd50b0aca1b5c13c942305660ecc8d482e1002d0216429860e8097303434787d9002501062d085a301a2298201cc01514de2d645e08153029e03d2011c30122b62b5200fc0150b5a2e7200ac01f017600544f980bb002a0e040918039024a007c01181e522ae524c0788b85160a2c7c84f83011dee0d941a6894b120a420c3458b8a802b012c1848085002a010407880bb00961d246be8b0502462c7c0228b3706e200e40928003122e007c5c494a513d61d0412d893d0456304423b84231719021694c804b810a012c3368085009602dc31e80a0816f29ec04240a1810a012c2c4803915cd02160988085016e02845c540b78bd602840428039024a079459b83c700460f4400f8e1b17122a6c58f40a18bd602ec00f8cff1f4a3f7c05080b70c9e14d425491fa8263022405d8039024a008c1e8816d16722cfc0988a3b0cc62bf420c92d70ac505b601183d103ca021404480bb0072049400f8003134e05b42be8663031a2e2c7d28fda831b022401183d1010a05b401c812503ca000c4d3805f024505b601c812503ca000c4a2802307a202ec00f8b851f4a2c1c20c835b204d048e0918b7301e2088a097c4170c2d048e01183d102462dd405d8039024a007c0f291571f4a48b459a8b030832000c4a28b1d114a4a645bd4123817600e4092801f004607947d289f30be20f444218b03245a2cd420c835500064772080c13b011103dea12854726a103ce3b082870ebd02ee01c8125003e008c0f280f101e62d8494c866d0be20bbc5b48b6716362d7c4218b330d6e0d541c18ea3060230248868949104a306c3279273096e0ff2050c5e70b0e16d48cd885f104902061ac82f9158a45fc1c3822f055100e608080bb062e00e407b85f10102323c8804081803e02040f280bb01ee40c439780a10072308c044812f17322c9c2be81231d8a093c73a8bae825f022400f80bb01ee40c439785f10046028401c812f0ae615f4590959907ee1d2c5cb412f803e020405d80f720621cbc01183d105f2028401c8c2302463b1446c8c1b26723ad482c4123803e191c07bc10103ca03c404080a101ed040605d81e501e20204177802305f2028401c8c23003e3e946be84d71d8e4e449098b8b163e1cbc67740bb8102028401c80bb147604045a08b3f0d7e094c58b8811056d04060f280f10102028400f89f301ef135c7638275171502ee0798081014200e400f8b6316d62da459986bf1c2e2d7c58d8b01221a204411340a583ee0a8a050c015008203c49c68081017602845c58b1f17121cd405240a181760054020843707a2224c9c68fdf01421cbc0528b668177005402080f1086e0f4404080390662028490940a5802a010421b83d1112603c40408039014a2e345c58b1f16c23ad48ab89d5130a2cda052c015008210dc1e8889300724e3412780811d8a308c1c78cff06aa02845b58b6905de2c6cb2b8b331d6a08dc68f89d513ba2c0469b89e1123e01143748a310ec2097410482b905d6248c62740a1a71a020480c810081034a64040808581e20792040c1e5010202143a487d1234a2ffc983408581760206638808516e6135c7638b1f00722e346118b37099a2e2435c87411cea02940f24039803e00e426b80a10d9603dc3a380810246324c65d8f34824700e40b681e481ef00e40f280f11716028426b81e501e2007c70d874b192217dc7638274817757d41e840a183ca03c401c84d7014202ec5c540c185a6436205dc6d1003e1f243a48f690e4602ec39240a183ca03c401c802307a257d40f280f100460f4401c8b89163e1cd4a5f8a57096a2cdc51d94a516e60be41ac8a9b160a0f641eb80451f3a2fd44a789150206318447480a0817707f4938877c81031b4413f8a691f0e22f203dc1fd1c1e0eca01cc0bb0072039c61b85891dde062400c81ad07fe03049d2403981ee007c850807b0072059484c403980f602ec00f8f4f0dae0eb4040877b08fa00e47ca9094807301ec00f8f4f075a1b5c040877b08fa) (ReplayFast.packedGroup 6 0x8060cb8200886b21545454431ab0e06ca1c3c3871d1910be41692ba870b15dc1c243398e860ce2216c37d1b01104e012891888171d0c28e405580aa2a521ffc74308e50ff60138a8687ef00a453043ed80da48021f2c37f115d0f563699310807b205c01e43d18b0e20fa1d6c6d1090d0ea642b8dd0874f17cc9b541138b16044a176c06d05d90e8e36888bc87431f44223439f881606fa1cecf790ba1080e3678202871b51d42e8438ba32a07221c3cf7b0ba10e0e23d9352870320cc0f443799f1e07a21b8c61f01110dae311808886b3189c0444015802a128a1a3c01520e10d0e00a84f685bb005416e4331802a131a189c01523390c2600a837885df005420942d9802a23d20e8c01503a1013e00a804e841f005410742c9802a230215cc01521450ade00a8e94827b005409e42ab802a48c2151c0152b390a8600a95be850f00547a2427d802a3cea13ac015191509ce00a8e4884a700549fd4247802a39da121c01524f5088e00a927c842f00546dd41f7802a0e320f4c0151655079600a8a6e83bf00545b641d9802a2f020e6c0150715072600a8bc6837f00545bf41b3802a2e720d8c0150bf1065600a8b8e832300545a1418d802a2c420b6c015105d04ee00a8bba81e300545d940e3802a1d32059c6070c1a069405940b781ce021c37c91f90b6d01d6150872280bb0be48d7402d802a01d43e5813b011239b402e82ab002e00b405b8d05028a038c5b68b4916ce2d8c180873101e22d7a071c7cb00ea0174155802d016e34140a2816d01c62d6a0b6c897002a1f2c03a805d055600b405b8d05028a2d64071c40901c5051600a8144805b0054016805d02da07e40a2416d802a00b43e5805d2b4204c40a2c8bb177504ce35d86bd145d04c609d86d124ca06fc7888a4b05b23c2445e84831d9500b6203805d0f9601d401691cd0556038a091c89716cd038e736874f01c503c635b857d1a26130407840e3802a04ec04480e3023e005c091813114de07445ce8b7f16da2d645e38bb30afa1ccc1e086b71e8e008c4b888f7120208ec11c810d021625944e389531c720e4c1ca814f026623e43f381c9051a112a099c9211192445c0f14131802e4d540988b4916ce2d8c180860082634d5409981310afa4b5209cc003141504ce35b8897176904c600b92d5024a225c5c0412589820daa091c01702760224091935506c62d245b38b5f16c60c0435b84c10afa03c2091c0150276022400b81d1173a2dfc5d9857d09821ccc35b80f192e20d0a071ceb301e2005c00a80c301c64d2c5d940f1802a15f4a5d8b9c81c700540618bb314c6263c5a98b97106a198418084e68187005435b80c31412305c0e88b9d23be2c42061cbdf1ace23dc9ec8ca106020d1c7018b4a812f00545ce893916b100b600a805d0f9639b403a808f0d0243742b7802d0d521abc04b81df0bf249a403585b91eb2432c4db40978f961a044438819102a0174ab390dd03b204cc09c8f731e4e3dc406e8507018500b63e5805d0d02559c44388151aae20648c5853d1cda01d409d808910ee4a2c14480e30316065c89880f10eea1dfc314954d002a025c9aa80170e124674b058835141634dc65b8a0b0e120be4273802d12e103c62b7868100ba559c8c587cb110e20546ab928b01c6062c40c8197076a02443b688b081c71f2c09d865d0a563dc205ecb5316162c9418088a480bb005402e861907220af42b787cb137a220c21480751c12005c40a8e6d10ee29f43a687ff100a27fc3bf8f2708a6115caae960f0d6218a49458195245a0de414485f9251e03ec04b8835141628248e289711ace1c3c2e5802c812f00545ce8b7f01e22e3a02ec01500ea38243e589bd102e205424486191cda51a405b93410cbe491c34082f1179a119405e951d0efa1dd47b8827d0efe017404b83f31a66062491680e307164bdcb3e40e3802a0d5400b813b10ee16e414484d914fa123406180fb01c62e745bf8bc7171e3c7c078d22f1765038e41a8a0b141225c46b385c9005902f63e5934128d21a0403a8619027602f43cb876d0a1a521400e8242817b00541788af480eb1f2c09d86cb0f2602f43ba80f100ea51a49a0855d0d0650b47aa8a37153901d63e580f1137a01d436587930eea39b407183912b02220c69c940081e31b2c3e587930eea02f409d93270ade3d54078962f002610c4ac040f1802a1f2c3c980bd264e15bc3658775027615c4714850d1cda038c2768877111202dc44693410556197c34f869b0d0609cc078811b17ba1cbc144804d02462e745bf8bbb178e2e3c78f868711ea03140a0412390ee0a2400b813b011208fc41a8a0b141225bc5ef8d670c0e4e0ca2c8dd51f7101d605e87cb0f261384365877500ea04ec2148cf128d24bec65240f18f261b2c3808d492151038e41493f10e8a0a8205ec79317e102ee451893080430bfc07a4017802e1ebc09d935a802f005c94387cb0041028618881448043005c94380bd0176028401086d701c5008600b9287017a02ec010831119ba3c42010c017017a008405080dd102a330c94340dd8eee01d43ba40bb802e4a1c63c8017250e223400a80a10eee005c05e80210eea01d413f8089109a4a1c05d8bb5178e101c2188429074e004c5b7850709fa0d8c0f480f1102e20ac4148b9f177a1cc461a880b069a303c07d80dd1625)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e243c381110bca17cc0d9818d020e027c1dc92c925d618e40e8819100060d6c4a289a72922303c8f9913b0ba2105c080860b0afa0d2409d8d8f0c2d027e2f9818d0bca06cc2d784ab095206fc04f900104e604ec0c8938503d1027e2f9818d0bca06cc2d585af0956079437d825705e607a40378365008a05d40ed8199107223ec04f85d10202182c2be82270275027e0ba86fb020e10f404f8063033605740e58a1a84af041c79f8801100e3afc34d86a708ca11a415082d305c20d542e88639002652440db894b146a0daa088c5fb09561dfc2c981110ba2165c687930b04ae004c37d87d91001165e17982f1251601bc78881db0d59095e687930b0542004c2258465111a1a7ca164111895611d4088813b002e12a40df81d910ee0d1c04f81e90e7608dc75a89dd1836253451582570de2165c309806f056a18442d8827303220c2417c8c090c2b101c232846103ba0732308c61103aa07740c6836523de18e41388a4300261fc40b386a88c27076c329861188ca1ab42038de68b2f0bcc3fe928b1eee076c3594257895612a4380881b0d9e095c179928b1a0e01ba12bc801275e0b8416d8465056a4e9a04fc6f50df6081443b813b095612a40ec81e90e7608dc75a89dd123e027c40093af05c2119423081db03ba42140e6409f85ca0bcc12b806f06aa027c184411189521b243a2900100c607542cb8653251616c484282f326b2013423481110399165e03181d5011a1ab4359900b277e1fd497c8af90e4d164e0ec85fb095611d40e487870f12005c0f2877f07724b2431c81d10b2e164c40686c50d8e1d5c3aa89b1072e255449588610c19165e255847503924bac0c892c90c72000c51381d9020211f425f85d10b6a37d4800813b21ae197c354910b0ade425c75f836a8b2712ac96481d1037e1dfc2c985d10c1604ec2cb867d0366180677181e88b2f12ac23a81c90c1604ec66892eb03224b2431c8003134e06fc2cb818d0c023a640d9857d1d0d182e3a28c0a8c0304ec6b287d71a71165e96e90b70ade0abc150844b1119164e255847503924bac0c892c90c72000c4ea894503a20ee40df81e50b26197c33181b30b0e165c07d85dd0bb620b425b813b24e607a22cbc3091f69164e20c87870f12165c43085928bf71dfc69a82aa8bf3053c0a8883088031b243a284010dfd17de41691768a570d6429c852b0a1d0ede18880131dd622141db45f588323a922f8d1290e8a17bc96490010be2109c2128f0b15f235b497c87fe8be31d142f7831120023c642f783110d9226841d8815f210917be36684a90dfd145e2c38fce8a07145c28145eb846e07a21dbc16b076d179e39787450bcd140e281806e8bcf3ad409d45018a02129400945df90de21b42818cca8bab1ae4134820d0472234a2c9c8510ea6164c91484190725165e428887f2482289c2c18951072a1b841c9459583a2490a2c8c6d5283d0ef61c98399077a16422c9c8510f7a1efc3a8860b02a2053c08e459182a22312219c8b5037d0c1e42b896f060e13cc303430792de25c488e8307136108a611488290b220644080802d0fa2026c9358cd723664fa49de8b39062648b42c5904f05ea344a098c7db105238bc0988a64845300b459a85910452306c507831303222cfc2c99631167908a62c883130b262cf42ca843303222cfc5a087310b9258c4598810110ae2cfc2c88b33148e282c5048bdf245a33f40a18fd3045110ce2c883130b22164c59e819b02022d0442b8191167e1cc4ad6922d1a262ce46918ed50865164e59f8591166606442ca85970b25172635f87b91951165e598802d16821afc08088570b222ccc3d28d35166e15dcb0d8b168b2b462c2ca40b392de215c74b8143060a03d405945958b222ccc2c981908b23064459a8309162e1d0c2c88a0b141e282460d8bdf0b2a48b40fc8077167e536459c4595820200b45a08b170b2a101c2cb8b390afa050c30c8b3e8b2f00b45a0867d181a3c843da9461167d1656080802d1682215c1a5834d181208ac07d8b3f0742413c4b885770afa2cdc4678b388b2320d40c8435f86c60d7c0f4458f836618e415c857d1e8d162e525870a8b130becad4456d8202281a2b1c575151904ce406813283e3203c0f8411b8dae046a004c7350011108e3a78422816720440594333901e0cca2acc4c1151d155e2bb93c8840301a410040dd89c203721c2c8570709155640c8c8087ab20b41ea43d18cf60f421d6c82d0759154e034879c8a8f17ec34945418bf6197200cc5fb0031006e2fd801a8a2317ec288450d8bf61432289c5fb0a25022631280888a731884044416b82d602220b0c161011114d630880888a0b141404445278c8a022228ec6490111145e32680888a171854044415d82ba02220b1c163011105a60b480888a13187404444ff89fe0222281c64b01111406344808889f719e404444f78cea0222273c6730111135e3218088899b190404444c78c7e022225fc63d011112d62848088894b1a1404444a389f60222245c50b011112262818088890f165c04444818b1e022223ec589011104ce407813288ef009454b447385f6291222dc859090108b632b891081e7215c079411b8b16046a004c0090459108e36e8422824f1b2409340b3901602ca226c367097d112e6d68c84888f0434422443990b24cfa21bc57b2409) (ReplayFast.packedGroup 6 0x38ac1268c890b96199423b849110c60d140bd82e9009d036e3c08194813f07e409d86bf0136205422481b3032a18b42bb885711ee26640f48cef0e5e47aa04cc02b032a07640f2877f24d618e40e8809903e60aac0e4809f0202182c2bb813b0d7e240c49580db032a04042bb81e919de047e39d81be81b71ee43dd87510bf24bb204fc1d903e607243c3878903a218e4935802b032a07942e88419023e18b406d8863013d047e2e881f303920aac04c81d10c7249ac01581d905ba069421a86c50d8e1d5c364877f0e8a018c27d81d50f0e1e240ca847512a621844ce811f018a104c0c896750dfe3ec4975806f09ae05740cc411f832a047c2d344359026255c21a84758832218c1c944359026255c47b8999032a0794134886310c23b7c0df96050b4612440bb80ab12b9069616e86390ba210640ec81f303921e1c3c481d124d600ac09d83470d7e110492088f71026218c43089d5144e26644ab8edf0726069413384350b7a23542a585eb0e3110d60ca81e5036619ac21a883902ee168a201c15d06d50b7601581950aea06cc273880d0ae618e42e8841903e60724155809903a249ac0ec81e50efe100c16e8815105a04ec1a3848306e214e4276814b09b611d40ba83f9126609a41cc89e70ec911d631c922308e9136e2b8852929961bfc0c6872f03d20d942fa44758832076403783490bb607a42f68475114a0632241c419098e135c03782f303d211d460488a506aa54340c64475928a25240018c1b0322179cb3a42dd8aea06cc273857305ba0d6429c84c709ae01bc1a482f30bc617645fd85ed0d424a84add911885bb15d40d984e70ae6074416e806b03b6135c35683710bda0d24a0a42dd8c7210640ec82dd244606442f185dd085e17b409d834703d206340df83650e7617d2201c1950aea06cc27385730c7210640e4926b03b20ee4201814b0312488c1ca8953128e275c23a85e305ba17740c885ed085e063409d88a503d111d60ca85750366139c2b9881508ea131c1b8940103d2179c37f447580de0abc23a440389ce18e420c81c903b20d6429c84c7032e4bac1a4840303220abc001894513aa0d6c40a8475989a0fa62f381e886b7178c2ec85ed01f606341ad834c8693120c85542dd8c72052c9118d1b0bba254c2f6893b135a06320f9c1f301310a8e363841281b715dc80a89010d8e1d5c3aa89b125fd027e4a98a2901b5026604c8313032218e40ef802b032a076416e82ab0392090c0808577000625143c486dd077610240f2906504560e8409d82a30d7e08e4a948589126e035404f91e685bb1dfc16e84cd10d90a7614e90d701b6199c3c188ab2d0d0b7601581950aee18e40ef809903220eec20481d124d607640f48111058a04ec72d820522a224dc651889b2a510b1635f961a822307a40ca85770c72077c1dd926b01e20ae47534099813236c415540db872a0e4c0a8814f0ea6099c3f3887f0cce22aa04cc1e90c7249ac015819503b202640ef813b0d7e586c2bb81011b62090a04cc02b09b602643bf8e910e8a280204cc77f080220a4121402b83b207943bf859b037e17ec01581df1a6a0724088831701321b248948745200217bc8429675043e07a41af929f010e05d407380a707d60b7497b88c3036646b40c688dd020e18e40e8804501b610241874099822200ac0ef85fb037e1dfc09d82c505ee07440f480990442087c94580e7290e063422281b30bca476437c4099848e46b41f383e90c9e12ac7bb859901310b160ec81110efe17ec0158d350392005c0ef81bf058a18e41e08409027607a41af82a30e7608dc4a28d9912a24e8a162c13b03be06fc0f4835f0e7608dc16281010892026c0d988170afa0b64a4380ed00e2193c64a42c5827607642e88287068e3662088c1d90efe17ec0158d350392005c0ef81bf032209f417c88930ba2040408886390812000c4a282c523ce081480082a303d10b1631c81e5126e328c1ca8393029e1d5c13488c313160bba08fc48f1d21044608082f9089207e40d986010275027e10c890b118500ae2fd877f013e0444015806b00da15c4327909b0d5214ec8ec847d0aba144a015c11103b21dfc2fd809f1d2204ec35f81bf08ea07243c3802b2592074408f843f0e0a1c1c3678325058a51540c681e9266a414c0d9411f855e37d4956402b9d22076409d86bf037e047c0c6832507ca1c1437f819103d20c24102872f05f200ac0d984c11dc6319423e8fd680570be410281dd0a2e00ac94580c51d420c8c2038e3b126d047e748813b03b2047c1a481b30b0e16dc55c80c50b3e446c0c888cf266a0be41ad85d10e0a1bfc102872f03d20c8c6318eb486933a440df859304e504463bf85fb013e3a440df81d90bca17cc0d9818d02224c040e4878704e60d242c945ab8d7e130485a4593a60207242b988110afa15fc2c084bf0b7203142c9859f0321164e08381bf06b6164c49f8d29025201140f445939e3a0c8c1fe81e8822317cc0c685e5036604442be81010bbe17440e4834925924bac31c81910832000c7004349902220342f9818d0bca06cc894813b0543414c0f441118be606342f281b3022244a4139c13b04af089c0f441118be606342f281b308ea4b2497581c90c720644001835b128a269ca488dff0ba21304305813a813f17ec0df81d903ca1dfc25584750392)) (q (ReplayFast.packedGroup 6 0x12d42a991b70abd17ae53486d109c21dd425a848b09120b4c00992c90141163636887dd0b19179e32f83708b9b22445a345cb8eea355c244806e8b5f4f0434645a7a3222d1a25ec4bd0b99166600992d30745164e086810b009d163625a87748acb1b246ba455f825a121c2a5c4b50a6313dc1b8452987c20f8c84d43798bda16321b9c31706e60de228bc2d30761080e0439079040609bc84d44db91462652241c5730aee0dc21a2c16b0a710c1e436824285ef462c31c42e98aee2144206887f144e25bc1c2830685b7198c4fc41f39e6627b20f5c06d00d215020e3c741213905ee00e86d3099e48742464167832a28a4513899d120226ec2d182f7032203146de9462817f13546b2843f0b6e088405f412d898e135c03740db8ade157caae938681731d14031409f85e20b6c4014099803602e2015c77f0056026404f81010ba2036c1008dad039205ec0e383df02ce07ac174812c83d7131c26b935f03d504b60c68167020210d403181e9027608dc0ec81bf0e764e4c4ed89dd1a52247c12e82e51aaa04b20b3c1e907be0c2c08085d103b21cbc3a283e9027606fc4ee8237123e059c0f9806b00da0ba40c6804506ca096c102833b2c32546462942e987be07741bf834d05a6118a12ec04506ca09720f9c74502ce076408085d107d2276c694830b025a0bcc17885e100de10d40ed834d002504b60df81e907be0c2c09081f3031a070c0ed804506ca01bc09682212961059e1ef830b0202131c26b806f05e6088409093ff22e258648e09519148656ec24387e902ce0d620e3c0db0132027c1008dad039204042e8817b03b21dfc0c882f90612071c26384d7259201bc17981eb0e5e1d1409d81e9046e18546cc41eb9e7e201c1699368838f064417c809f0202174406d8099040236b40e4817b03b21e24428838f005606540f2877f03d6101c1748345031a374c49e8c1b13ca10d424181db07d2018c09d86bf198215cc2ba81b309ce14e41b881c7227a347425b85e3102a5004b134483886a0d3400982f108eb0734233443582d213ec0ea853909020ada1a2c1010ba221440ee834d086a004c27d83450d5e15c49644435837e0774178951b0ae2448c6aa942b041e17b4397813b2bfe06ca1a6c56f09ee1aba174c09f020217440f58421083e101c0c880db013208046d681c903b207941dc83d907f222ac29e82e903ba5324009834582d213ec1d8881f0a710ba6155801303aa0b760e6846285570bc4151c1cd08c107ae04c80db0402027c6d681c90612064408085d102f60764015819510c60be46d681c90f0e1e2408085d110a207943bf81eb1ba60c840c680d503ba0fe40df88e104d60a8c2ba820f0366139c35642a385f20c846e988f7102649044cc894d06960d3400781a910c2104c85f84911c5509ae36282a283d704042e88851071e079449e893713ca32c45ef887f06960d3432f80fb038e23dc35f813b0e8a018c0b481d5084e07020e3c573101a15ec2bc837109da1d9413581eb038d080606d809f01321dfc15584cd29c9036e04f81010ba2026406d81a59126077a0bac7451ad9027e04c809f01b7462c0e440b3a992004a04fc02b032a15dc04c838f03b207943bf824f0f1218b404f85d103d2036c0ba83f911e2069410081d500c602ca100c1d9005602641c781950aee093c3c4862d013e17440f4817503ca0fe447881a501b6215c3bf82dd00c6066c1748cbf12de3a5c1a2818d040206cc33186090c0e05543aa883a8403018c42e93bf04010d160ca81e5062a06fa174c17501b610f40ec878703ca1e2441c88fb005602641c781950aee093c316809f0ba207a41fc88f1034a1dfc0bd82dd00c6066c0e5842710ba215c47589a7144e06fc17481b3143a4efc100818d06ca0114878812b032203ec928816503810806213808d299617b42b886ad04021502174c5770cc621fc896841f11550b760ec838f0aee18b42e881e903ca02ce09d82370166275408f88ec834b07943a285e7027602cc4ea4175813e174406d817b03d200ac0ca862d03b21e24127885d0aee215c04c81e50efe05d40d2813b0d7e0ba4037857105ba0d1439785e719de06fc4ea82f9060626cc65f819103660c541ef818d29924f04a6543458ae2076409d86bf03d217442bb885703ca201c3ff82f10a62004c2b281bf0e7626cc6778eb503660c0c4ea94cb197e0c540c642dd83d20b740ca42e982ea06542bb806d05e615040f982dd838607740c6836501a206340ca8dcb037d07cea8d8f4b275e290c00987f102ce1aba0d2c17501b6093c04c877f0e8a018c0ea81a508b201ba0d2c0db049e1dfc04c874500c6109c0ea808d20023a4405284a71f620c4452c417b849e07640f2877f0f6a0d1c3a2806310021ffc0cd82f30ae22694037817507f1036e04f885d0485027e0ec8789013200ac0ca81e5089207e40d9813b013e1ee43dd8751037e07a426086bf0c5a15dc11b8ee30e760c0c18290c706663bd4086899912de2394126817725d9027e04c809b102a07e409d8449036600ac0ca862d049e15dc1c781d90efe027c17c85eb032206940bd89b5133a275c4e980da834b026c0fc813b006a0b620bdc1e90d7e1e1c3c4885703be0d7c0bd8c610bfe06fa0bdc1df03d20c1418181950c5a15dc3bf899912c6036c3978dfd037e276c26091fd120a) (ReplayFast.packedGroup 6 0xd4c1a4830728490d4e6258826860f0d4c2f14047860e1e546d8804723161b2c64e886d1896349426682a502670abc621877b1b3a1432023cdb10612462c0238b71176e2d745a3839d106a282c6358a89165d011e1838db1231648b47518309001a225490d8093149e2d845b38b631666011cad78650808f1e543e486d10eee09841e78047106a1cf41cf40478aea282c5048cbf18d625444b88bdf1ace011c807839322e60f0c09943cf899a3e9a183c00d231649ac335866d060e0a245e28b5d177e1afc1808971141620d439b839e860f19ac1e7918b24d63a8c3d2800d112a088c90d8b6116c62da435f83010aea0c1c3db92410cc61332336cdb1061119ae1e781718f4a1d1436481711d2119965a383bb1be245a449b893f194623dc66483930d8e1b142d082650cbb18ac2094651801a225490d8b6116ce2d8c5b483010aea36c43988971061238d2323cb8d0d722e2231fc16909f614e21e7c00d10ba36c4184839f0c8e29dc5b88b93176e0ddc1448ba1178a2d1c39e86b9279a0be441a8a0b1a6e31ac4b8879f1c460f3c31f4647861222541118b6118662d9c5b18b330aea1cf435c82f917a518fe42b863a8c4f15dc21c454590a6199c2a286068abb120427385d8881f1aec209431d9a6e32fc4b8831d18b90e3627d80128127215404943458aee3fda0d5c4e7099a064e24083708313124427984b911ad030e2438344801b4b2c0068651224100360c492d90186077c32890e70c8a0ee40c98309001a06aa061d2d9031208a418981010c8a0e34762918b032648b4935800d081e25c42b9857d01862d8a207c94514163364b1881c4818706243228193001a462c935836f25b248b41c6865110da1dfc18981010b72123c204840f16f22dec5ba857d0185103e76293a91a2620d45cb8c2517350e360c490e70772191496c8229062604046828407071a0dbc93582fb0326003417a8835141628246358bdf063e3364adb82130d72191a1c6c829239a1f9466141898ca2448496c918b073e06240ef819101e200ac31c82b91b8607a20c4cd3525b20e7c6a9818906262d9c5b5873d0d724b64599918b16920bec935865121ce064c2ae90eb1a262d8a0c4cd5325b2462c935839f112a0e345db8bc50e7a1ae420781890c7e189a0c4c6510312439a149c2fd0525195e42d81512c69193642d895113c23f4c4b883a90c9919566e181be8c9b161446589de8ab7156c286464b83020c7a299d3a90a65164641694250bba133c2c8954e8c931224044860b8c1605a484c464796424dec68941938ca221c475d8d348313064c0c4847f8b72432c044400d8ca221b42f9847f001919162c3882b0f6506ae08081d910ae06cc2be822905f206fc0f2818d020e1914962836f197210246c281ab128a252c3308951120a0e541c9913b02a609a422d4645820e04040ec88570afa08a417c82b90b56477c538813a8c87216c04946418216116a31fc5870bca4d3231ec2f91a25157623e8193031215742dc4627912a2edc5ae8bc517421cf435c83011a25189641686908abb02247fd85388a6315f421c417b82f6133c288855d06311416282853088ff16ec23f8f7e8c473d3c536833a8b2b55c445944bd8b0e4c721afc35f047e077a241c66b097910760ee85f30139104610989d8881f174495b847d0486462c9cb8d12881b103c208408f811e208a0fdc8570e9e00ac0f2875f03f61d821b0c1950aee215c3a7802b03ca2364480924113ca26d420e876101e618bc3e042e98b2a18e2161c0390c4104460ca89c9037d00e601c813b1a4a1eb432a81110d921d146ac411185d200e409d84cd0ca234943d68851058606542bb81d10e9e0ae447b89371202278c07886390056079418b81670612403c08887b51e16066c07941118f5a494c08842e9985634920b3c72f1cea07a201cc70902ce077c3db86bf099a19440ca85771a4a0a2c31488510e9e00ac0f283611202254c4f1875f074a13cc8c58639081a0ba4134866900710d8669287ad1ece349431c82fb058732340c8416790a204ec3db874f00561afc0f28361031a06fc2418629099a194432a8d25032a15dc4e480f1231618e40b382c313c6074448044838906481c0e844839b5a06fc078873310a21edc3a7802b0d7e18846818195027a452c9198f570366271c2738c3f179e120a310c1bf01e21ccc42887b70e9e00ac35f95fd229206cc247813d0b0e4bc230fc9c718c23ad21b0c1bf0d7e21441b08ccb03d2340c0ca87b70e76187c43a87a501e24c24b0981908c3f340c0ca81dd099a495c2bb837f1cc606421b0cd03032a07743d5865522460d8443994e50bda197c0c881bf0c724f140d942b390da21c415983710a7230c4ad9461d896a0dc21dfc02b03b206fc0788195027a4a0c16a418f8ade00741888f7318920a040c783e30aba4594357406b803a3dcc624806b0a1900e631c81d900561d84133875f03ca03cc2788039077e4344027461b80de178419b81b111711856263812d25d60bcc3cc81cf08d1184e244877a8c2303745ed460b82c616647b9816a8b33122c36b87748b1b28b452143b5903a1b5c0b583b483731634244928501120dc40dc85988a1709e4a1182d30a164ed22ffc4b505a517ee77987130e2208ec54145f99de62a0c38b45af8bda1384534921d0b5d17d62f685ae8abf))) (q (q (ReplayFast.packedGroup 6 0x354c2818d86860f0b4c23241d782c64ed20a4c37f03ae03a40a442d789520582162c6c708e50abe1ba8c5e84cf1b2c28584b50aa507ee5828375166d065e2408501032d068e2c38a791e71065e30e853902d2004a041c48106e214e4041941c81ef208426780f682a72e642be946e816b0c042bb815301fe032405a418786ba198c20c82f91416282465f895112de3a5c8b08cb117be359c042838510fe45cc0118a2f0f7a0f0c22d414f8aee3caa011c10b00c9003e87d8370801b008c0a78101005a076442b800f224232d400681950aee077c1f78d250c720abc72d813b058a07a207ac577197e168c2d0905b12de215c07a849508ed03d642b8577197e25bc82d85a3114603d447991b8805332fc014905b030d053e0118db1045204040068313034600b40a78b6116d22dac17c85770fc22c6a0a7c1fb029e065c0078023224218a465a83b90f4a00b46d88229062604041338a0b106a1cbc39b8b7d0aee215c35f96051026123c4a095cb0e0d099e0fd814f004604042bb800f224218a465a83b90f4a36c41148c6b22a208141f7864318fd07ee0118db105f208a20cbc023020215dc0078cb52242065c31487a5005a068c6d88229062600345dc885705f234941578c7f141620d43978c4d0e0e1b346d3414f801e008c65a9121077200b40d18db104520c4c36e800d17162e349c883ef1a4a0dbc1459453029e282c56c8834829f0be4080885714ae31ac4a88fd302860c848a88393232e16141348267029e26c4464864d11b6241c28f85232a7608642058b728347003c01181098d92117202bcfd30f3625c2007c023005a008c080805703b2215c15c802b1b6208a417c8309001a06542bb80f103be0794007813b066223dc48188d9128a266449b892b13ca117c0428345075207ec3f3883912d622ac20681a3021206a41a5860f047203d20fdc215079a4542007c0571b620c240118101001a06540ef82291a0a07e420386390776335c31c81d910ae0ae417c857701e207940d9858f1f7e25c447b88d90cb616244a289a7133224dc4f280d5068a393c00781fb042a0b2c725811c80af008c01680568567010c80f8b4c80af0acc6d8802304520c4c080800d1d8a0c1c415867d1a4639b420387b5069248b493580570aee0b0a02bcec517122e2c39892ef141e0b5c02b4349804611241834057971a215c02b430785663b146d88023062621dc0068289231648b493582c392e2282c95888348567008c66b802302020acc2bb813103f249ac6d8922d1a0a568441483130fa23ab49de865f14960bd441a8a0b141225c46b390231d3a4a02159c02303f236c49168877001a0acc66b8288856700345c4802302622e340fc926b1b620c4c7ba8b1e853b3a24374428790ae18343ae839883571afc0d542238f92088a132c54f114d00a62bb8cbf005108ee1158223905a499a0d5ca0b12e2283c60d8a09066620ec74b8658804f1ae43c28026805325bc2d1872b2239009e10886e8804b00a401280272392291a099c1091155033e24c849103e61f9a049c21310ae15dc35c88351eea282c17e82ff1a6e32fc3cf86eb07ee02162bb862f2c65011e27b87e8807303444f74023808e174414380390f2a008c43681330999008e6d8819105f20c243a7800d032a077c078834902761adc8c5863901260eec1e78577019e240440985bf0046330432d890512a6250411d8253072602147278153021e445c49388e682e313ec61c408585b606fa01cc0470ba2076401c9121008e076400681950ba2021409d918b03a205c40d982230aee0b0a0b8c1d1007215d43104085808e03c415c85d103b221440158287001a06540ef81e50e12462c31c81d1010a06cc0d5857712e223dc4098901128a24dc4ab89e31b62064418483bb201e465c32b8dd301e6054c3de88d0810b074431c88510aea25c447b88131206251449b8957125602146d8819106120eec6fc8d31201e2a248cb8393001e41fc133891311e502162ba81d10c7221440f2866305d20e143de87bf077a09943ad87c1010a18bc0a889f6808f003402381711b620c241a9822302660c1c5c98bbf168e2edc2bb82f90d6e462c5ae885b12e2282c15941339b621e548c586cb193a21b414e8c4b02663492183c04706a6088c4298db1001a22545b08b6716d22ccc35b830686a705c41a4c7950f921b443bb829d9f4e13947a04171808e16f4006918b1d4649ac0b88223053a2dc45c98bc516ba2efc1b1857706020b1435f814311ee204c7a38023141624dc4ab823905661b746d88b47077637c432b91090b120e4c85f826506ae238a159d631176d0a76159866d008e05c4111918b24d63a8c0068895149e2d845b58b4916d215dc6d88cb5060228343db86bf02864ecc59983b9102624047a38a27126e403c32d831f001e255c4f1823b053a03ca159c1711d8a011c111918b24d63a8c0068db1061248b444a8a4f16c22dac5b38b4916662da42bb95290f6e1cc47a389c7126e49043cf8e230476403c33386690239088e266848109ce0aca0b8d18b24d63a8c023800d035605c45b88b93178a2d742bb83630602088c5db87a51cb63a446d88205091e1992111c30106c61ae44b88a0b00a22e0a0b8c171035600346d8926b044622545b08b6716661ae4183cf6b16bd06ae4168db1099a120427381ab0a72) (ReplayFast.packedGroup 6 0x15c40ed84af223616ea18ec0a100250c1e0ee94c90be902aea7e93c080b3005c02c85230a4a146437591c9101a1af435d91b90c1a23cc05588a2812b003400b8c6b1a6e166c3c8884f10961ae449a90e11702078c02282930b82025447b421583b60dba107c2f10025069e00b82b91cc9015e00b857700ad016e3e485ea80870ebc9da88191b723bc201cc01706422f544344033808603c4019813b032a06440df813d05f2016c184803880b700340e48101005a15dc316802b139100e6006813b0e661adc0e481e50ba200e42bd857900b6069c10688a3041e085418e86351095083e1ec86371a59069e7f78c5c80b7003400b81e50392174401c85770aea06cc27385790af61ccc35b80d30b3a0634107805b0dce090c60894cb03ba28842b786ad10d204b41dc83c705e60c1c31c405b802e034c06a878d0f1620e420988e30cde08e44a28ac50696069c0874039802e1ccc35b80392c2a0a7c47b9149073a25fc4ea8635138e1e3406692c318ba083402d4363802e389a18ec57b12660fdc3f385a9198a53aa14fc3d90c6e03548a0404380660a7c59b804306262e4c0168309001a2e441278b8908562c7a02dc05b0fce265c464856b092612ec2714313801a0c4a14fc033053e0c2400b8101005a08a42bb82f905850bde0b18f270c1509661dc80928073005c18e4033806606540c8803905ee04f418482f903d200340df85ed032203c40e482590ae620342bb8c4509ce0f1c2c8863884b31d041b18213149a0dd435e86bb04b10dd600b90f51fd50dce1e38a99083224ec0f842f7806606cc0c8830905f207a4006813d037e06542ba80f103921d0452682f70d7a1aec1b1825988261e2c767825886c7084c3c683d71d810bde0068017037e03c43a081950aea07244048c4510ce0d72019c01700660404114802d03f21f4418482f716e62e243238b4d0e7a0bec6898e6d17090bde0198229061207e401681010aee0bdc0068bc3176a36245ad8bfd17010bde44b82f7065f18645b342f78452040444b8577061207e4016922d05ee282c028861916bd0bde00b800327da25c2019c00d00660a7e17b830905ea20d4505829f065e0bdc18482f5106a282c14f8c6b197e34dc448837717062cbc1098ffd18ba40bc433914e853f003400b8c6b197e34dc5da8b81278e19bc0068b2d238e1a547fe8c5d205e078c8a78525053e104a1a4c4e7090217720fdc00d232100e6006801706c60404114802d03f200e40e48195031a00ac31c862d01a60f1c6a88868807300341b181f9045200e45c48b9103f62d340018a0b106a1cf45b94039802e04042bb81f9005a08a41b98309245a00e45858b0f0d720d2201cc0170aee450c5a98b570d7200e21b9c00d002e2ed46c48b1316b60dd406982fb0dc50d8e1b98362873b005c8874373801a00cc006835305ee0dcc1ce889116290e764488b2f197a2e0a1b9c00d162612145c0436381e206440ca818d06c607a21b7c3e3060d0d8e65e81be86a72ed4197c891176d0c4e4488b9085ef00342d342df801a090a159c169086a45640964025801a2f2c5db8b2f08222f1200bc017001b00346d68024839f10046d38e9080031d0c00040259b620092099c10700c900960068d03001a382401240a985f6282c5048c6b17be393c19183c50152036446d886b137503f60e78464804b009407882b9062606540c881d90aee07a417b82132a52271c7f581be804b0c4c006802501fa0dcc1598133165e2ca458f918b0c32215c2bb937b05850ace01280fd06e600345d88b89176e215c2bb918b0c3248b41614133804a03f41b9800d05f204cc5c68bc50aee462c30c8643058504ce17c873f06e6003442b86b9073a2e4c52b8353231618641448b8506de2e2c1598813046e1754677894513aa2b1438a87bb088d03f61148b46804b214c0128b2516522c5c58f86b91ed62c7201cc0d30dc500961848025167a2ec43e18b890072462c5a9409385a6004c0ea84628073298c17a8b7910a6460c36386c5083220d45058a09197e31ac1cf8cb117be02147fa8499068247bc7da884b0fce08cc09988a2804b462c184922d004a2e345a08b57042615dc39f885309d6282c65f8c6b0cde26ec1a28ff5081e0c8a012d22d001a00940ee830900720e740498b4c812b084c35c8d3718d6009c3758e4f0646126c1e285cf2a75024e109885309d63dd45058a09029e31ac5ef85ed06463ed40268094804b024c8c5802481270c245c68b41161e0cbc16f4025861200e41ce8025160900e659b86271661000617d80d30aee373441a862f0c56282c5088cbf18d63f5469485a51fea0c8c49683fd11f636bc00080fd039643c2012c73f20be13ac5058a0f1a6e32fc6358d77004e00940498b37166a15dc711849d008a110c01c85a481271cfc2758a0b1a6e009c507891b18d61ae4006843d0426024c1d586eb16e637dc24d836287571cfc2758a0b1a6e009c507891b18d61ae4006843d10ba024c10986eb16e61ba41ff8f7d0936124c15d82eb0b820a4c498436186c207621cfc577197e31ac74b8fd50b4a16847fa865c873b1cfc049436182760d1c35f8360873315dc3f04363909e011449a90e085873b14161435790a60d5a1aec0f1032a04f4a2343578cc60eaa1a9c07700190c4e189800c869315dc17c8f6b0f421b8a189c5df0f5a)) (q (ReplayFast.packedGroup 6 0x27d41759110874740dc1f740a18da211f425f863f0a961f7c00982d31df602821a5c4bf02ed03f694582f307c203f2161c82d0066179425f84e70aba0d2c1a440d98bca161c25f805909ce0364356882d0a72301c2ee40a184fe0e8c2458ce880f71b44416807b0e5a0eb41ea930305a6028200bc01705850d7600b835c8683005c1a04187802e061a014c017005115ae00b8c7e8357005c0d540cf802e033a0f9c01703e50ba600b82e883d7005c2d5400d801a07aa0b3c01702cd155e00b858e8a8300342a04125802e049204bc017012d005600b801481f3005c07c431b802e0c6a2a9c0171d2d153e00b8cee85df005c17744b3801a12ca290c0170a4111de00b847688470034211452f802e477a292c0172c35148e00b8d128a3f005c5494519802e39d2286c0171ee9142e00b8f4683db005c0f64503801a4db2272c00d0aad138e00b961489bb00349e344cf801a5012266c01722c112be00693b8893700346c44145801a05121d2c017074912560068a3c890b005cb024473802e57f222dc0170b85111e00693da84a7005c1294435801a37b2215c00d1eb5104e00b899a82df00340b74411802e460a207c0171075103600b911c8803005c8a443f5802e40521f7c01711b10f7600b8900879f005c40943cd802e23da1e2c01712e10f0e00b8eb8877b003453943b1802e18221d5c0170ec50e7e00b8606872b005c1ca439d801a2f0a1cbc01710fd072600681c8872700345b7438b801a2d121bac00d16250d4e0068b90869f00345de432f801a2f2a193c00d17010bfe0068b9e85cf005c1cb4299802e0e4a124c00d1769090e00b8760841f005c3af41d7802e21a20c0c00d1659058e0068b5a81b3161c0b182f705a6129406c40538f1a2852012c00d00a62ed40918053030200b40128ec50f862ebc0eb9355002e04046898b9683af01dc0c0c00d00a60d4a0bbc47d05ee058c2ff808882c704c417b92c9276a0ec413c831100de122c28e8088807316cc2db8629018a00e2098c5270f2e1922097c2f7076254ac169850101b312d41ac40558a020d62029c033004a015411480d9026204bc32282290202014c00b86b705f225c42be9464826301540128229025e00b412780d900a6005c35b81011a6e39cc03b8b210afa3e8a097c0550066009411480d90d6e1cc4b18800d170200b45e18a730202283c504805d18362f7c408857d0b0a160c2e48b9f119e112407d8b5b2a8604bc1a740d9801a051400b802d1d8a040403b8b99256218f205dc803148615c413f92c9190d020e2f28f270ca6076c1f180ab0d5901662f284bf09ce442c0414055804a015402c8891177e014c4488b2f04262efc69b8c6b1ce6218c73f40a981c6025684c87ff100215bc10740598b9a01560068025168a471c5e5839d001a2ef4029800d177a016444a8b2d14e634dc6358e731372148c02a4059801a1d3c5968053001a29cc69b8c6b1ce626e47fa8e4f0a460f143c8405585f21702012c00d004a2ed44488897065e2eda012c02502621f24368803305ea01544488b47165e2e0c02c8b5d1aae4a2c04a8ba1256e20b41e8800d0bca084c4488a77048610f42758a0b141e34dc635891b03c602a435e914f07720f5c18380bb162902a62758a0b18d634dc109842b0dd6218c1fa4095801a04c43e486d111222d746ab928b042629dc121843d09d6282c5078d3718d6246c0f18095101e1af48a7832307ae218c06280bb1ffa2c5424792b4812b003400b84eb141625bc6358d3711222d7410987c904861b4421586eb1c721dfc43088630f1a0dbc3ba831f064e15f427682fd05fe18340bb847680b3000c1244055801a00940988033168a471c006838b165a1b441218bcb0f922e040268055105a161c1e885e5012a2d6c6ab928b03ae016472c8b13083a0e7a02cca0b1a6e31ac4b780590dd23ff4407848f0a5e0c8a02cc00d087a29cc17c80590b810256006838f087a29cc2cd84eb1416283c69b8c6b1236078c7fa8095101a1af405d8f5b015102ee0228aad0176438202ac00d170210f43e486d10e9e166c5cf84eb1416283c5048d3718d6246c6b381e306ea2d6c6ab928b0532203c8a783230772031402a805b1e4e058cb554055801a0604406912d0d7a29cc331806520e621ac46d895901b20f747be82e700a90a662758a091ace283c48d8a0b1a6e10ac37580950efe0a6402d825f09ba3c5a1bac00d17022e7c2758a091ace283c48d8a0b18d610f4539870905f63fd419180c506ea12fc04a880d07562c4c2f981dd083a442c2dd814109f60eee5ee84ae875744b41ff8f7d1ca60aec265409589d6282c69b842b0dd6148c04a4375802e13ac5048d671962283c48d86630afa344c839912d123a106c4f8887f205a1f12012c3ab004a08a41ba8a0b05ea20d21bac1f91a6e000c1ba87c716310eae0068d89004a08a4019838b002e0034596810103f22d6c17d83ab16de2a2449b8d1317be2e7c46780fb15a90eae00b800d0fa204046898b9f07a2568c6064025873a22440128b46873f4b24183439d801a36245e1800d168a090c0198b2d238e0e2c215800d165a1e0c3c28835012b0034539843d1416283c5048c6b1236025417c864b1ac5017600b805c86eb00b40fc8b5686df1dfc02d824e83af016c0cb87971e4e109413f81d686971aa488586ad099e) (q (ReplayFast.packedGroup 6 0x39340c040b1864e1204273882d141e28246bb8cb117be3ed48f780fb04560d242f192670bda12dc3da8f0b03020dd41cb819b0e86011411994b70a3500fe2eb803f069102be3a285370f26237c057405585be038402a8195027617440c88151004a02c40ec83470d7e07a40a081b30aea06fc39d82f908e50506058802b03b206542738481034e06fc0c6873b0282275475a414181a61afc65f8c6b13c20e94107826109da0dc431484d7025a168c6ae93c3102205c202ac15101c2009402a8b4705be2e4c5df80b1178a1afc597873902822e841448835141e282460d8d672662326c5c189f9138606a470141418e7202c45e28a77065e2e4c0d38b83162a350406980451416283c5088c6b1aee306c694908d266217248788129033e146c46288ad0976257c149844080ab07ec16f805511220d3a02ac02502a202c402a8891064e05046578d4083c755746ae40b18d961e4c17b855f05a602c461b9099090e18fc2638267025901560a8802500aa069c448837503020c9c99b873902e5069e27381dd299617b435685710ade04b496482d3223d0156365879300a905460a88bbf168e2d742e8832f0006282c6a08b8282a305440c886390392000c4a282fb083204ec60481e882e7283c60d843482e308146674151912205420a6c7930d964242070c0e105bd05061a7832705fe111c372839c81c312fc012847d00b205040a68639039206442e8813b037e06cc00184c112fe27540f4873b1c2207643c9854b01c21e4c36581e9037e12fc23e818d213a123c2dc8705212e29d40b88538829b00940a0814d02cf0cbc0a8c34f064e058c39b883514122f7c0b98180829b00940a08891177e2d1c5c18b5d0e6e113a0a0c059097e11f431f80db00260bc410a82d31aba05b486f91c3039a119c230852925921a9c34e84ab0a7613fc06140db897e11f42b784f72aba0dc46ae84a301b503862f9910b022616d427d950f01c102563c9809481fb14dc53a8ffe80ab120417b80fd07c64b242e584890f9e015207ec48101fa022c178850081fb120417b808b22621294280823d05a61f3c81c40b185ee30dc3bb87750b96166413f84b507c60c72045c2f706b2122c25a83110a2d01a628e806e80731474293806e8067161c2f4832515725a2a012c02501e20644034802d0572080407e81df006607e431c865503d100ce01280f1027602c4012813b039203f413e81df00d200b410082b903b2064417c810101e200cc0a086390892026c0d988170afa069c200844107ba0e8c4e38937091e25144f1820d0072117c10583a9011623120a0c025039203f413e81df00d200b410082b903b2064417c810101e200cc00189451c32102407d88cf036603e42be818d034e10042c485f31432123c06285bb0c52075a07ec02500d203f430c813a81fb0094034802d04020ae40c880f103d20be408081c90426289439a83a3078e15f431c8449036501a6034802501e2031e0f48741037d02c639981be811707942f9818d037e4a8c2e9406980d20b7a040cd570d4501a601285d1032203c4019843d0102050405881b30afa03f431c81e9009a022c0ee841d021e4b2403482f305da11947a582d31e1615bc52188050efe3c9c15c8166811706fc10982f9036615f433181e5031a011408391d1018e0d5c50d9069084221ac045410fa516077420e92c900de0e9c9a2854881fb009405881b30afa198c0c880f1039207940198003128a52447da818d01f6042c20e81e9029a01341b9886b074e18c4319806f05161f9a058c025032203c40e480330b0e0f4441680b10c720b4c0f48213037e0be407e802b03b20ae4a6f89d112820c7c1dc8307031a0734022846105ca0a7207ec5e507a20b4c41687c9010616bc07e8a692782094a058c5bd004a064407881c903ca0bec00183c7122e25140f48213153206fc49e89371822328c90181e308323ed48f78edf053202c4117823302a2227c45488e31252043c1368045051a097a0a0c0250ba2064407881c9027605040ec81e90c3e537a021c2a707c20ab434c804284a735ec35686a903b607542b88013259201bc138804284630ecc84b90e882830094078813b0ba202040e48191006607a40a081b30afa1adc54d88630a31053617d8a9912820f3a0a0c5e5028218e404180e3012a075433f842701fa1ab20a0c1e901e204ec35b81c9078e20f206cc0910f9a290a040c025032203c40e481e5006611f425f80d90056076415c814d036607a410994df037e01344e389d117be359c4a08c670c7218fc17c8519064615fc2c080c5028206340838483010105062f981dd083a05041dd85ba829b00cc161805881b300cc25f847d004a064407881c901b20d2c31c8003122e269c0a6813b037e08c40f48213153224f460886e91ffa078c40686bd091e094c2f985b284a706fc0d9818d008a44b4729825b04be031c15d804e84631f2436880f103921dfc3bb81e904c22a6449b8ca308324cb20a6c0250392064431c83c705f603c40a68a2503d1053601280f10d6e07240c88639000627540d984c5122e0bec21e81e50066166c3c581e904262a64695893d126e304465183cd137215fc2c082eb029a25cc44f84a1046237ca0a6c1c9032218e41e3841b118a053412942eb953224dc65182130f161e34001891700a610643f3892f265a) (ReplayFast.packedGroup 6 0x11ac4d389ab092225bc60d839f09da07a439d89c503da076401486cb0f26066c84c87748067003c02f800d02a200940df813b036600840c6857d04ad008606a804d021d003602f813b0ba206440e48151001e00940df8033032a18b404a818d01a609344cc899f134631844b6891b1aee23bc01086cb0f260ca405393c10336075421381710d5e07a4006873b008a04a407d81c10296056c0b7840d25da01bc33384ed1f6203348db84b7091a0592010c1c9049a266461f8577027607940ec802b068e1afc1b183cd041e0f5c1ec82fd0041029e4b6857703ca072436587930176426429e818f0eea07a4276850721e24bb4053819d05f2104a04ac1950aee0be404a8331078a076435a879306521e3c2138118812b27544a281bf05f207a4604873b1d6a101c0ec81190d961e4c194878e80670094007815100be04ec2e8819103ca07242c385e5013a14a404a81d900560d1c06d86290ca64a2c0198d5d05e603944ea83e881cb0a2c35f8d0118d627840eb83a5041e0f6413084ef09e60ad44258293040a1bec7eb832281b717942c38529013a43a46bd85b300260b4c25582f1026e08547b0823080bf017c16f40958bca161c3c99099012a13841f5909b0236039204ac6cb2132355a02fc05f012a036a0c5cb8301d7156441a40db974229dc5df8b830e6e20d42ac8b2e819b11b40228235057e1c5a04ac05f168e0cbc5df8151001e2e0c39b8095084e027408c8b93162a18b4656409580be2efc012800f02a22e0c39b8b47065e02545c9862d0aee35046e68a0b162a32fc63581dd0f1e0214051905b0b422cbca64849105f20ee41fe831e812b2efc5c18737168e161c2f280db0a522cbc329928b019a35741798bc501d61afc58a8075266e1a9450791191836381a02fc1fb001e025402f410f83aa107422c810e81ab17cc0ee841d009a4b2408794c90f520bcc2c68012812b10f40a8800f004a1b7404a819b084e027408c889106ea0ef41a7832703020d4c99b80d30e6e15dc5058a111b9a231c6358d290c5e124484680d521e105c621381d50ae205a696482dc823319fc0ea85ed022a532c35681c10ae2062c2a0409d8cfe07542f2809d0d5a4e647a54095887a054400780250dba22441de834f064e1cdc04a83530aee35045058a0f142232fc6358c1b1a52021408c837501a6231c248818121e2011484682af033e03560e580d5052623f20aec2f9028504663c78435012202ea04ac34f064e1cdc2de92b7096614a406d809525160bcc075837502e64cda05dd09900260b4c17882151aba02ea075c1dd2a1a5324232801327824a4206dc5bd256e17942948d7b1bd6004c16982f1026e0a8a04ac5e50d961e4c0558095019a426419486a90ffa290a06acd41142234a45058c6b01a6231c667832109320a6c41c884f11f6243c0e590f1043103363298d5d25161b2c84c91190ade512c00940338bca4a2c17986531aba02544038801275e00cc35282e108e900ce945803326b217bc4038f3f2a9e1a5c6b285da8163194c6264075839a11a202fc89100ab0d3c17f83270e6e35ac02f400f804a015405881c90ba2003c03a81a4801f02c42e881910392009402a87450c720bec1e38119033606fc0078629097e135c0ca8d5d01b606cc81d8575019a035416f81c90c720f1c17d81e5015e00ac0ec81d7143e28644ce83f507ba328c05182c481b704b40e48003128a20b406d86a11126201c17981de801f015405881c9032218e400189450ba2003c0c6811901d652440d940eb89f607240c88639000625141e382fb004a1d14364882d0902036c2f2819501a6224c19081df126e02bc0ea8ca30d5e3b7c2b8841902960d6c738836a81b715441a4400f8162015408c85d105be00943648745007e036c0e980eb09f607240c886390006251413a857123de08ac00787ed0a720dc40ae81b728023ecc037400f8e8a003c3934119816218e401280550e8a046426b8d5d00c60b7a08cc0551e1602c40e48191000625142e8802502320634a4891ef047606ca08cc0b100aa07240c88003134e25142e880250e8a1b2401f80eb0366036c0ca857523de08ac6b684b721f6179c2e340b1804a0154058807505bd036e3a28817090e11f46d986c9102e3cd203ac17101b601d40d481d509f6109c0b482b30382046418841a98e8a3c2c0fa81db035101d60b887450d9207740fa8075098e1164096407582d213ec31f827506d6205c3ac807483eb1d147858113035335743ff88010ae24d7a089c4d707c602ce1a680b281b705c4894847d097e044c06d92c90c7e0b4c155801282e31d14364882d09ce12046ba8a1d02e205a431f852b09ae1f243c985ca82e31d14364858b076d02c6058832f02832d1c5ae800314162e0c7268b2e816307ec02a80b105bd03ae894847d097e17cc00285b52002470c075821c807f120441685ed007d02c6448802501620bfc057816302820d4c19384cf05f60e741de81811c9a282c5048cbf18d613344dd8bdf1ace403c7fa86c7225a05c431d84990b4a03347da91ef113e043411988c482e338fc715849904d50506012832702260dd40a08e5903010506012811306ea0bfc5048bdf2921044e25f847d0e8a077488580050226470c1a684fb2002134c0fa8d6c816322440b1842b0161038650580e08163009419380b101c3))))) (q (q (q (ReplayFast.packedGroup 6 0x2c63bf8e0b049d00264bd800880f7016416f4079862e000201ec3cd1431009603d827f00f100368cc93c0800b122c7d740038c7e152c0094001861200040128109001a0724002827d03be0004016802b03b208a417c81e5020204ec35f8003036615f40a183cd07ba0fbc4a28a19126e278c00a81d7063e0c841d486290c6218cc06281bf098200f42f981eb0786063408285fd041e0eac3dd828f023900f6080857d005a076435f85b50b76205c073848f0136078431c845f15aa164c279847880070004415800d0392001413e81df005a00ac0ec822905f2040404d8639007a000c204862d128a37e45528194801b003400087d1004a01c6364874500e102563e8807190521c6c682400d801a0004114802d0202025417f839d05f201c41a740a78e6e049204ac00d000a021644b8a4f00bb2da45b18b5f1636304c1fd400d800220ac33e8cd5000208a4042802d073a04041a786bf001a0d4c2bb805d1a820c9a042c0010cfa20ac66a8001089200141148101010a003444b8b611692450c580408580021124002867d105617b4ab38d231daa1654913921d0bb6007426a400d8c8a0002002c0010452003400281b30c320be403ac13b005a07640808601037d001600680010452001417f80750c320d3a03ac10105f200b41ce80718d7e0c9c010c7370a4500160008619001a000411480050202053c016802114ce2ee45c58b270c5a0be414f8b7b1c9a1d0c505841100060c6c3c48074804304040a78021182620d40ae8a0a804300b40324005801a0004114802d02020194002802114ce2e645bd8b0d164e0be40838e590e8601142918a0914221b1c3628bdf1ace34a4163815302520ac43d84021982620d450580210afa0572010cc13106a28446948a3f14122f7c5078c1b14162dd45838b210b920be4b1682370fc222940228fd507fe161483e820705510016012800d000208a4010922d000a130c5aa40058be6334400292dd083a165c68781dd004200b403281010d7e304c15e8465077248440378ea1054a112c44693410d2e0b8c2da91c3045603140f08321127a24dc60d8bdf079a1c5445f857d0b0a160c2a68a5b169e055c2184065977229ac5cd8b7d2c9603ac594403d8392075c50c8ca31442279431c81e502761afc1d482ef068616142c189bf113e09a41738605075500ce347888d00261ed40cd85fa801f2c3457d87e1161d003603b800180ca0cbc5a3800f000200cc0a782f91726174414f862d14ee00f41c78025001a03f45978bc517061d0c726841114161b1c03a878901e9019601e838f001e0004019814f001a009407e8071039207940c88195036600ac0ec82f90c5a198c0df829f049601d44a289a7144e019489690c1021a021436385930596107c1cb40858c5a0f7424289b5143e12641d881d702aa0f5c36040758c5a34042a980f507ae075a038c14f11220ef41c582ff06a606041ce82f90cc60c9c3a18e4d0822282c5078a090d8a1b1c65f8c6b12de2f7c6b38085070a45cc011912d0ac609ac44f88c5059608cc20f8f0304c60b3201ec03d05bd017e44880a6807b009400680af001e0004019803d065e05042e8403da45a053c01e81c903ca06440df81e90c7206540d981d9078e10643168663119a3efc14f899d12760fd4051822c807b053c44883bd0716058c19382ff06a606041ce81871c9900ce16f800d004a44a4000805f03aa00cc01e842702d100f6012800f001a000402f803301760094007800d0002017c058803383aa17cc0468745009a00cc57c803d024e001403885ef26b21bb2019c5f30e8a1b246268033037a0e9a02fc025001a44a400087450d92003c02f80d3259217c46ae865303b6532403a80130ff6557432f85611c6605d440c81fd075e101c06d80950322063406a81b281b72d1c5d08b1501ab15f417c91d0812b025444882f90715034e012800d0002003c02f80b1017717440f4818d0c720b3c0d940b1a45a029c4488b4717062cbc58a8b5d02723962053c32f0856025644882ff15c20dd202fcf0b0e8a017c40b8071000a4c1202fcf0b0e8a1b24391805f0ac2151a02fc5f303ba498485b80330ade162c750400180020b7a019c7450d9202c43564001804a00343a28565001e00cc02f808d012a00040ca818d03920644316914301a618e4126899d01fa287c01581cd04b2075a000c025001e0034019805f012a00041978b4717262e0c3168577162a37343a18b2e812b02ec04a400183f6009402f867f03aa023401987450aca00041698119143a03f428981cd01260f8c96485711f62029c6ae888a814f2244193835303020dd42bb87431b990006012805f006610f436e80af11220ef40b1832706a60e7405380bb06ea00040c040bb8f4e19fc0468745105a1b241bc85ed24c212b43f68d8d15f21c92053c02500be1d140198891064e0d4c2bb816305f602541ba80e101a632fc63585a523fe333a04ac67f03aa20b42f681cf0d59017e01987450aca20b4364801307363bac97e83831f9900ce3a28565105a1b24894858700663c2c0098ca70e4a0bc41688005039a12ba019c5e50b0e20b43a286c903aa19fc35685dd251602c40dd8ea0801b003416f40298eea25b4276839e801b017c09d85d1032207940e48151071e003c012800d0366198c2be8033032a18b40df84c113f2) (ReplayFast.packedGroup 6 0x1b4403287770b322ba494f93ff01de09dc04340a78202003c38485bd105a120405382f5112203542738bb717262e0c5978377162a3934022840b1416283c50885691a6e32fc6bb8d292a264274221853f09be26440e189770d5e132431485790b4102f62b4840a816b4a4c00040a78002120441687c90da23d4c30183d5091607f4623406588fa1b4403685270371018600086c92ce9012e09684fb0805011e0ea84fb056d00ce36485f6804320d45058a09078a2f7c6b38404801f003c0238375069e0604010832700663962023c00f069e06040108393008e00b41ce86bf02c6040429285770afa0d4c0a182fe806728245ef84948043003c1a78047005a0e7435f816302020c0401983750302012c1939053004201f417f404b83021ce4180803306ea00b41ce86bf077a040443b80e105fe012c0104033800200b41ce810107ca0604010c39906a5003e010800f028a225c44c4021801e011c016810110ee00cc0108835141228445ef8d29147e071403080650d7e02f2032cb6b173632e4587406196ae1afc0a040578982322402b4021800200cc0078021008e20ac33e80610b0e179418c90792ace357405f909a80c3011c0078033005a0404afc8145106a28446948a3f1416340465f8a090592225c35f8b610a062d7c58085770b46048c2d04033801e011c016803300ca051402381010d7e20d45048bdf28b2029c9c14033801e011c01681432bf205140238101106a28245ef95b923d21afc2bb8138801f0464010843d008e00b4080800f14ce2d545dc8b2700662c341808b7b1cb201145058a0914222f7c6b38d2900c22e2c03e8b992096054c08387d5082a198443e40619a0232fc31685770aa60c543c480da806700041bf81dd07222f3423393671e224d042288fb11e2a1fcc37f400f887a011c016810110ee01840078065106a1afc5078a091422050448d8c1b17be34a451f81270b9200cc070962d08622c8420b8237008a0caa02bc7d5019900ce57d845b160d003e0238061004200b4080807d0cfa566c41a8a0b141e2824508891b18362f7c6948a3f02a2003c18080570d7e11042bb858516e65624203803280af0c0465f8b2916fa2e3411b862d0aee168c05a80a300ae0ffc19c80d1052a212a091c49101a207cc09180ce801f2c142bb800e82a325bc65f8b5715fe2d2c58c8b4d0d7e08dc31685770b42168c20780a307fe0ce42a980d1052a11da091c3f901b5003e180800e80c30004023802d07ca01dc03288350d7e0182010c02102a2048c398814482a300840a28e3502a2011c01680211d8a0404afc8301112e418c1e24151906a011c322802102a2282c69b8cb7008e00b47628877017a57e20a8c835008e00845058d37196e050c0a3c89700b9050e00085f3105619f498d83192ace359205ec897017905065a78b4b014f15f405340bd96c603845804021a5620084023802d1d8a040405e8b55171615dc18083c51c6902f641a8047005a0084762806180c22822047d17303550186023810100ee053c1e68ca10602029c5a54021808e00b40108bb9175e2d540808b270602012c5cc857d0a19012e2f2804a80434ac4010883480970004668907907ca20ac33e88cf1b5607bc1f882f3261628dc025928d022e4f44548402180024ac4023802d1d8a093c0808a0b141e282469b8c1b17be359c1f28061004202f4955848f011e10c42be813986020f3209bc3cb03ad023e00083e519a220ac33e85e5026e3a6483c85b7011e0af2010c00107ca33449588d37196e27840168ec5020221dc20381371a2a01940938c5b06020ea400b8533004226fc2c28b210412227a09bc67d0bca30347068e9880c300041f28cd116322bfc6fe82370f6a1c5425b8061080e0af49ec85e5184101860808c0d111a01845a7412796ea03845814047808e0b7a092c0010f261b2c2cc8775253e208424394012009011e0238166823b15f4113404791222d7453b8bbf165e1ce4023818b1741011e597823706021ce453b843d170601346a08a0f1412246c6bb8c1b17be30248f98415082e03ec08d8b15008e0ffa08dc00103ba0dfc2f68146808f0ce407f8045052a132c2fc854d0a8613a2002c001097e001408e8d5d01ea0074802821f0d9e4a7c2558f7718aa4bac17982b504de011c2b7801309f64932023d119008e1aa207ac00108fa12fc08e811b1aba03d42dc870d024903d600084ab09521bec07a4125800212fc23e87050b72167c043857109fe44da08ec001097e11f40ed83f301de06642dc830d05ad046e0008d5d210a17bc40e86cf0e1a1be42dc86f518a9001600084bf08fa1b2c7a9854b0c0613640024119982611c2087c0010f264bac037822105e63144a3c93ad1b265004256847b278247049ff88191eda178c5fd9098821314e42458160820b000400e821f061a4a7c9fa96190a7103f6000806d09021b2c2449451250a140400e90051b4e0dc203ec0010b0e179483c909b00da0fc41108d5d05e610fc15a929f2a8a4ffc101859f278216c46bd807d0d5903d694f808727fd03ae053832681cb30d4a4840e18602041c41a8a0b141e28241e28c1b17be359c2c0857f181e47cc16384170472185c4b487111f061ee413240db8792075a018c2090062136c52a40d58002139c0ee837f0bda185435640d389ae3c9a05dc0c90081)) (q (ReplayFast.packedGroup 6 0x156000830b05ee00ec24380890006122409a405189ce064a01dc00105ee0a0489886d9235a1e5c30940378002001c01a800100a20cbc003803b06fe46c418583df066e0db406f84a70f4e3a4401b81dd08c6532407084270f1e0152028c00100760dfc00391b106160f7c19b836d01be129c0628d610f4e3a4408c81dd0ae253242318093084e13e43c7853b112218a45d08b931f2e1b6a01bc0010076001c1ef830b06fe46c419b836d01be129c3d38e9100da0cd401b84871042069c0b6403f91222e0a01dc03b01c200040038035007e00ee000800706fe0f7c01a8073065e0924026832700a2077409094c908c6109c3c782ff007601c2039c001000e00d46b0837f07be013417a8835141632fc0ee81212992118c213878f00e601c2086c00109020f7c185812e800f001c1b3838082171f7425a8a7e81ff161c2f2909a80cf00040ee936700de019c074928e81cb1d1407285710f4e1ffa072c0010e8a469c03093670bc2383c40c926681c30d9c0c0403b9416282465f8d671dba00ea06bc36906e9029e84c92b880ff266465f8ef5079901c600083e505e20bcc02f812d017a574413a405f89ee0e3201fc8911f2d00ce597837d1629003e16381a100fd001e0198007007e0bfc00781630fa20c9c038802d0202092424d873d0602148a01fc03319ae003a019c001000e058c1de800f05be0cbc01982ff064e00fc053839d03021d0c215830101ae017c33183e506a620d42918a090d8e1b146588bdf1ace0d041cb802322e60b2c15440d786020c9c0c08743009a1d1403082ff077a033409684cf106a03945058a0906ea2544266855317be359c05e8fb5225a0ee40868640807f000403c82ff064e0ef4124873d106a282c5048cbf17be0c040728fb506ea042c1f28353099e13741e28e2b0b4a21ac0c180d6807700041f281dd06a604fc06284e480670004003832f05be058c007842b01fe1d140538a1d006600ec92880e08067000419381810e861d1403086c9019a139c01f812d24a230b41ba8835006608140228a0f096e246c6bb84e904be15a417281e3100d03fe1938301065e0ef4124873d106a282c5078a09197e35dc6588bdf23de3ed407d812303020134119811b06ea45fc07f8045024e0d4c26e8577068a0f1452a891d1325049e41685bd256e17942ee93510cbe12dc1cb84e90a86146a091c249064e20b42de84e709020d242f184b30bda12dc1a9837509ba071c0c040db80021d141d0808d036a494410f81ff1aba1e9c2e2403b800244a43a285870aca19c421785111f5e4a7a003c00f000e1b2401d845d05bd033e450963a80ff01fc47f89ca80c700041bf85f3067900ee0008007001e1d14031803b24a2023405cc8911f962cba01dc001001e001c3a280610d9244a4975806f01de0c34073928b03b616e4254929f0076208476b80b880c700040078007014e1d1436480db24a202344488b2f14ee2d745c18bc5172639345058a09197e34044a8896f1ace018c31685770b42028c07a8491017e075c1e48839019e203c36389b125da0a1c27889be80c700043a29251011a0134030812d00c62e84144804b1aba0fcc0ed80bd056e197c7d5404b8e8a1b2437f9401009503d63bf88610f01023600087450d920232070c0010e8a1b2490e80e080c71d1436484e7143a018c025836b02c23572070c42f0bed012e3a286c90dfe018405c84fb03aa012c7d8806e81b7000400780070e8a0184364912925d601bc077830d106a22445048bdf1ace036c046c829074209040468a3725f9036e00080cd22524bac3a2806100de03bc18680e716ba2cbc1f2928b07d6076c1808b150b722e840cc8aa9095215f46ff8159045612dc0ba40cd800244a4975874500c201bc077830d01e9029e3a280610f9214dc7ff90a9203a30a41118af10e4d001e00380a701b6040417a824f0592225c5a48a4f16be2d9c0668b1a81b7001c30c800e819b1ae441a89d9041210e450582110b0a160c69b8d01119238e43f380bf8c6604da003c2df014e001c4488bb717060ddc39e937300a102f6000837f0242077417882f3069a118c00981bb09f604fc13a80e923a902d61bb8f5e80c720b450e850f0ae214b435781d500c5001e00080a7001e001c17a889116ba2edc5c18bc5165e0f9458a8e59141634dc7af848f016a14c45d040b5800220b42c386250bca16cc05b864f02f5001e00080a708fa02d417a88351416284469b8d2911222e0c5d080071ebe0f9425f848f162a16e40228e30816b000423e800f105a0f9427384bf0bca43a483c81af0691029e053802d05bd029e053802d016a02f417a8835141632fc039c89117260ddc0398ba0817b000405a802d087a029c44883e516ba2e0c5978ba1162a39642be8301020e01145048a1117be359c69482c70faa363c43e40b5816a00b4053889117262e0c59783770aee39343168e9a816b000405a8f270f3203bc1f540b5801e1f240008587105a1b4431287770c0607f41ea40a7800215b4080800f014e007405f8f27016a06c444881db09ae1acc5c18b2f06ee02f458a40bf8002029c007801d05ea20d45058cbf0f92040436887750eee16642448ae9253e4bac19d80c511220ddc710401d80021f2423e80650f2e3c9c3cc92eb01de14742a585b91eb2076c379801d050640a441b40658002) (ReplayFast.packedGroup 6 0xdd412487c9002e01ac0c080d7048213ac5048d6702660bfc0bd8eb6804300241a78021065e092401b80d702e658c2010c0070012092435b8127065e00341a9803706ea0ef400b857701ae58c45058a0f14120f142078c1b17be0c0c0c094f5046e37f46a5887b06a2040c5418326802f04d417b80cb00a90036003800d03f20b7c00b800d001200dc1ba800728e60cbc0c080d7064e39645048a111ace34a4010813305fd00860228007024e20b42c385e5013a0f4400994c9038604ac21680fb018a17748cc90e8802f073401b800906ea003401c82ff08fa001c12481270302035c2758107142234a425f863f064e011409581c301650036004800d073a00dc1ba8007069e00ec00b839306f60124010805788920bfa010c009049200dc1ba83bd0afa041cb188021141e28241818333060a306c6b387d500e501260048393112a0cba00bc03b00120d3c006849b073a092401b8375077a012403b80d705fe06042be8107046e005c22684eb218e0c0c18287bb141225a46b387d480930024006803706ea0cbc0c084351836283c72c8326807700240068101065e111c1a78249006e0ef403d82ff0302035c02484ea801b00dc0048375000e04d4016832f0076015c00680d705fe35ac0994057805a0b7c004834f007600b41978007049200dc1ba80d701060bfc3d18132807700b4003806900ae11f40bb81270076022c28e85351b690026036800903f2001a036c009006e224416f8bb714ee2c540478bc500da02645c9862d0aee2cbc01989d909d608441048a0b197e02ec1264099978a001c0938037162a04d45c18b2f0066396402289d9142208146948139018a03bc094842d020e070c5d094c9105a4f0404e85e5251901b60478891176e00dc04c806d165d02a621382b2813322440478bc5000e0b7c0938037162a2edc004813500722e0c5d08b2f006620d4022810713b228441028d29210e04e2047c00705be049c4488009006e04d436887c91aae00cc02a806b044a00fc5c98835141632fc12680c5027100fe6ab803f036e03bc793406b831e01aa02fc1352a56017c29c405d824e121c14091311dde142438182d2807300e400340578262001a029c007006e20b424084e70a72285c89e80c30bc61344169801304f6066a012c6d1024e037427080248073161c4168135010a068c0e986d302d600e201fcd5703c2138416981b701de0202006c6d1105a161c0cf81c48013003401b8007001200b47c08897020211240a788351416282469b8d67196e023c0038037026a049c0c584292c32066c5748138801b001c0048897001a293c224805c801b00240168ec5049e001c09a81270852066c574813901de001c214819b04c2062c01b802d1f02040441a800d0f6a22349a0868304f60262006ca0f1836282c4f0824314050026006803f001200dc029862d0aee22445978bb714ee2c540198bc509d6005c4ec8a0b03ce084465f8041015a0932006c2df007e002401b8007026a049c4488b2f176e2efc0198bc509d627645058a0f1412081469b891b1aee306c6b381391ebe0e1c24784b700ae00dc00385870bca02742d98f2d001a176a01fc009007e00dc4488b2f176e01b601980b509d5014e1898b92807f0b7c01b8891165e2efc58a80591bf600fa01dc47d026a049c0b6808503c62ba403640098152002401d8891006e2e4c5978bb714ee2efc58a8033174218b49e686db09d61adc24f849701a203245058a0f1412260c69b891b1836359c3748d2b1492322402988c480770b7c003803b090e049c091805f0115002616f85bd015200dc003810d11222e4c5978bb714ee2efc58a80330aee1adc41a8a0b141e34dc65f9235078a306c84494eb049a127406880ad07ee002442540a981520b7a02bc037165e2c545d08057170504c609a847d02620bdc0aa816f15d20572034c587026a04c417b81552a5605bc0cb827900d102a6003803711222cbc5df8b15010637ec5c1408381060274054408f828a0b245b0808f16c502d65058d370169048e212827f033503ae293851d02c2048c037403982d200e423e847e810b04d423e882080db1b641da4037806e001c036802d047e02141ce81f9011211241a784cf05fe1afc0754085800e01b401b81f908920212000c1490001068e0d1800083df186c00041eda00a00020f5c6150001078e311800083c3184400041d38c4a00020e7c4bd000107362b68000816f02dc00041cb8c0600020e2cab50001070625880008373261c00041b784a200020dace9f000106be51b8000834b0f9400041a198a200020cfc6910001066e486800083270c3400041218242000201ac035000106463868000831733c400041878aaa0002043c0870001037e06f8000830741e4000417b9a4200020bad085000105c6928800082df1d9c000416987da00020b3d60f00010596aa0800082c752ac0004161a17a00020aec24700010566975800082af4c6c0004155a35a00020a9cf530001054669d800082870fcc00040ef81de0002074c0e9000105065ed8000827f0cd4000407980f20f6a09cc33b000104de19b8000826b0c2c000412f87ce0002093c3df0001048e110800081db086c00040e186fe0002044c0010136205c18580ed290e4bdc94e94ab23c647344408d0c80e71cc432c4055825a0152036c03705bd))) (q (q (ReplayFast.packedGroup 6 0xbe004801b083203840ee811b01f60454927878f128a251c17883c508d20ee40f8400d85be001c0058005027600340d9857d000e06fc0f48063044e0632006c07d0015001616f8007005e06cc00681950aea001409381bf009a09cc0c68071024100360058005005e0032002c2df000e00bc0d985d1027607a401881d9068e1afc00281950aea074408f854e800b002c017816d000900c6003800b03d218e401781b30ba204ec01880370f6a426427d81bf029a074439d84c10fe21064160827506aa07aa01bc031001600bc0b681248063002c3c986cb005e11f40b68153039612a424581a1250900be16f80070016174409d81e900b206fc39d802f026a04340d381d900560d1c0c680a90d7e3ad411b8365008a00644ea89dd1aba278448f8243041e096c13084ed040a4f0c01d402f800e04ec00581e90ba206fc39d804d00b218e40e88237083200bc0ec83471d6a36644ee8365129a063492780fb023500be27384810f26035407e8159021e135c082810900a1002e16f80070ba204ec0058043005e001c00481b30cc60654316843301e100be00480070016010c0ca85770c5a04ec078802f006200ac0204031800e002400d813d037e06542bb862d027603c40f487350d6e014c0c68041006e3b64862878b060a00c44cf4053824e02ac09180e1299615bc0494043800e04ec005802f03d217440d2818d008606cc2be8227037d010e0038009034a04ec07881e90e6a049c09a86b70106179404e858703b200ac1a381831d6a275469b89e12c2e3d741218205091e098409f85b32516193c9e1804305a611542b78f428083001c08840319aee00c2017c007001600bc09d8009000e06542bb862d01e2074401bc007032a138c0df402f800e002c2e8802f0366198c2be81a5027603c435b8096805f001c0d2818d0c7204ec07886b70ba217942c381d1030610640f48735046e22944a4891b18363ad46fe81d90f6a3c9c0df80e304ba0b94400400b800e002400d813b01e21adc2e8802f032a00dc00b81d900560d1c0f487351d6a275460d8d3713c2103c51596171eba083c1218209092e0984005819b131a101c27a8396807704b40284037800e00bc0ca813b01e21adc2e8863903a207a439a8237007606cc2ba83c513aa00dc38a403b800e04ec0788735032a00ec0ec802b1d6a275469b82d5037d00ee00380f101aa06340df813d18f900de26081be805f001c07885d10276069402c818d036600dc00b81d900560d1c0f48735046e3ad44ea89dd13c225341d2802f04c2101c0cd4037800e01640e881b3034a063409d80f10d6e0a840df401b800e0792004c1c9000f002400381810e860c9a003c01b000e07e416f801b0012001ca3980b880671b4c0b5401b8232002200cc1db0225004607781911aba05d2004c007002207e400c80070022015c0048019069e060401b839306ea11141934019806e004400480071d6620d45088d29147e11240a34009800e0044214819b0316049c0048037026a00b400c9619032604e40b18e05014a223404882f129921a7c10a8d5d28590066008802d000e10a40cd818b020200240198185035a357400c801b035e027c142808702c500ce093813508ca53241798ef9014a04e40778f76802300dc008803301ae20d45048d67001200ec16f8745006e0dd41978007026a0154099804905fd00ee16f803700220dd406b8835141e306c48d834f065e00240038127030210d411b879302460c9c19c82e514860364060909880670024019803b00120104019c2df00220d3c01b83750012001c0c0807d064e0bfc08e800c8023002401b8007026a224416f8a77162a049c0198b2f00a62e4c41a8a0b141e32fc680891b00222efc364874500722f1402a862d0aee093407a8553018a075c09c82051706288c18a4055806e001c09a80a90351004644880370012001c16f803300a620d45058cbf17262cbc0938b15026a004412680c5027208dc10283ff170500464488037000e00cc41a8a111a5228245ef8a0f1836246c5978b1514ee225c00b8bc50d7e4cc411b8dfd281e1ee45c1804507fe097425d90d3052a24c4265801120fa2292029cb2f006e2c540208b83177e01f46fd404982e2391a020c007026a049c3a2912900c201bc07781930272039c02085f10dfa1c72020c1270e8a0184894806f01de064c09a8e46807700dc00381350e8a44a403081f702aa01bc077813680731b2429b87450f261f240fe90a900b61dd43938f2f17a2156a013c52709fe0dc2010c5870bca060c07f400d88fa05b404281c1032203ac2dc4009804200240038057006e00241ba800d06a6001c010802d01ae20d45048d67073a04042bb83bd149206ac0fc834e8043008416f401780aa04bc00b4021801200e41ce8021006e00341a98249007615dc0c080d709d614345058a0f1a6e32fc6bb8e23004e002400683530aee00dc1ba8249077a0c0c18280410c5e0fdc41c8a5d064d00ee004849b073a00dc1ba800d06a609241de8007026a02a406b8181106a282c5078a111a6e32fc2078d771a52388c013803b00a60c9c26e84230c52011422182090b4224cc4c8403b997e00dc1ba8353077a0bfc2678553008218ec0bf80d1183d000e3688123026a017402d800322d604b408582d28073008436880070246049c004832f006e) (ReplayFast.packedGroup 6 0x6fc09e90c508d626644ce84b91ace25b450f801f2022008c1d881d7031a03ec1dc817901c20774a86928f03d20bcc06280e90e8225d403785151305003600086190012001c0788005032a000c3168001027a43144cf8c11001606fc4ce8a1f03ae0ee40f487410dce1aec10b86b50dde084416a81d9134623bc6bb899912da2f7c2de843d0aee1c242e8800d031a0d9402281c702fa12dc2a28eb7099208ac4bc91ef12b601e2006c04d01c254340ee811b00a60bc423181150875002e0048007000a0654001862d0aee00043bf8201005a1b443e485d1027a002c0d98663218a00a44cc400b8012001c00d8863000a000410087c90efe04f401685d101e21e2c3c68195000618b42bb80250c720744862848513321aec35e8ca313623b7a001c10105be001c004801b020217440788005032a000400181b30016063408381bf027a07a43a0800d002e0dbc0ec82b9077e0b541ae8635138e273c6b38c9f2276259c52a400d800e006c0048005032a0d9402284370e8215d431c81d1083252442978945129221ac69b8cbf1aee2644a898a54801700240038003036603c400281e9037e01343a080710242049c0a1815903a215c4263827509f602c405382b906b9000e003843d01e200140ca8001105a139c24081bf027a002c0c681e906ca1d04022800303b200ac16a89c7139e2f7c6648d29193e071c80184b70ad214fc26f85e3038603ec35781290c5203442d08811001d000e0038009003600040df81e90e82002c0c68365000a139c41681010ba206540018639001a004425b81c712fe25f469b8cbf12a22b245ef951320421e344318fb501a2033c76f401180021f24368848109ce20b42f1872d227a07f429c80d30eed00360038009031a120408085d10c52219429c814b227a3b7c2f18953096e26040e3400b89ce03840ee85ed29961ab42b8812d02b20bcca864005800200143648745012a0b7c0038001000a44a43a2806100de0044066815903d2064c073808d0ba2018c010928b03b606340d985b903320b3c254815f0c71001600380010016063400281010fa200b415c801303d20d9400681df03f218e40e8840901f206cc4678c0d0376045a009c007000a00b415c80010fa20404005818d001a077c75981f90c72074420480f9036617944678c0d2b8e02da006c0050c320002002c2df0012001c00281350ba2002c0c680f10002049c0df8013001a06cc331857d020e16b44d389af1a6e23bc0f480c706ca011409480c50272081490181d90da21f24035803e802700240038001037e0014093800b031a03c4050847d097e0dbc15c863f00be07a40638f0b00320d94022801d102a004c013820515d203b414e819b00de0b9416985711e1e128c27b87210acd009e31f8019000205449d084f7069a0dc422a84a30711004e23e84bf0c7e0064093805f026a05ac28282d300260ebca64827100de009c34e81b8803b11f4042819f0065001616f800703d218e42e8800b031a03c400080c7037e01140e8841906ca00340d98107181e0b3c187894508fa001425f801d018a34dc0ec85b9091e3d5a006c001001620b42c385e503a602dc36980f68017002c04480070012006c005802d057200ac08081a503be03c40008639078206fc0e8840903d20d7c3a0800d0366155c2be822f07460f74200821112a6287c290849313620e52006c5f3105219f42c381cf02ae176432791328017069416f4005800e00043bf82010f920192000c007001200340ca80010202002c0d9857d000a077c09d802d03b21afc01581e9037e130439d92731dc60ccc03f89db0606286412680a3031200541e989fa801b001c0df80010202002c0d9857d0276003412b818c801b001c0008101001606cc2be800503be04ec01681d90d7e022431c852503d1002e0038009000200140ef813b005a076435f802b0202112431c83c10016065400a857705de2862005c645000100160038001020204ec00281b30afa002c0e8809b006a0b62005c0070002001403a81b2800b01dc000c2df000e00242e88005000200ac1a3813b03b21afc0f4800d032a18b42bb81bf0e76153c75a830313aa32fc68089e103ae090c107829109de13cc4fd824c80030004093800d026a002c091802f006242643e681d50eb23b0c04986b101c206c2018c1230f261b2c09381350eea355c0f08a4305a6115c229856f09fa07ba017c00b000a000400687930d96049c1228165243a06d4055802f2132109c0ea875902821194357815b0fe626242a0402f8246078452182d308ae114c2b7808102ce1aba000c2df000e003431c80050ba200040d98663005e07441b0402f8012001c00285d1000206cc331800b001a0654316857702761b2c3c981bf05b613044d3846b12de123c1cf81a103da13b49424001800e002400d8005001a06542bb86390ba204ec00081d900560d1c35f81d105de0ba41ee8a190cd2278c05f80f280030024003800b03d2001400681950c5a15dc31c85d102761e4c01881d1037e013420c82370e7600040c6804506ca229419f8945122a38542b54001800e00240ca862d0aee07742f68001005e197c35694cb0ae21502018c007003600240f48005001a065431685770c72174409d81d1037e013420c823710f200bc0c68365114a142c4a289470d8607c465f83c90629)) (q (ReplayFast.packedGroup 3 0xcb450d89a7135618e406280c9197e34044b78553123604d409381391c56028c0eb83b1073e147c102846f033a13c414b8255009d004600080030e8a018436480e103ba03943e98f0b00ce1e9c4c485711d221abc25381bd01be4a3a007c007000a065400681b30aea000400181e90e8a0184096804d009635740a181db017a0adc0c680470cbe4b5c0d48638801b00040018745000a061c024400b8006000401c80ae800700240038005032a000400185770016077c006802d03f200ac15c863903a20f0401e8014801b0b7c005c0070002002c30c85d080170024003800d0366002c0028195000618b42bb80f10cc6) (q (ReplayFast.packedGroup 1 0x25416f80010006036c0048007001600ac0ec8005032a00340d985750002000c0f487450ba2003c3168663037e05c4008818d008a391408392d706ca) (ReplayFast.packedGroup 0 0x400186c90e8a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h56 h58 h59 h64 h84 h91 h100 h112 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u120 Z2907 120) u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z835 65),Z3839,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1531,Z2287⟩,⟨⟨(R u71 Z301 71),Z3255,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1048,Z3942,Z1048,Z1048⟩,(R u65 Z1676 65),(R u112 Z2416 112)⟩,⟨⟨Z478,Z3477,Z478,Z478⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4019,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1884,(R Z2589 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3654,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1414,(R Z4111 u100 100),Z1414,Z1414⟩,(R u57 Z2080 57),Z2758⟩⟩,⟨⟨⟨Z35,(R (R (R u121 Z2945 121) u122 122) u125 125),Z35,Z35⟩,⟨Z889,Z3877,Z889,Z889⟩,(R u27 Z1553 27),(R Z2325 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3320,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1086 70),Z3960,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1715,(R u112 Z2472 112)⟩,⟨⟨Z529,Z3517,Z529,Z529⟩,⟨(R Z1292 u58 58),(R Z4038 u84 84),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1923 6),Z2628⟩,⟨⟨(R u7 Z694 7),Z3713,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1459,Z4131,Z1459,Z1459⟩,(R (R Z2138 u44 44) u58 58),Z2787⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3100 u122 122) u128 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z945 u84 84) u91 91),Z3904,(R (R Z945 u84 84) u91 91),(R (R Z945 u84 84) u91 91)⟩,Z1590,(R u112 Z2358 112)⟩,⟨⟨(R u65 Z411 65),Z3372,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1122 7),Z3980,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1754,(R u57 Z2502 57)⟩,⟨⟨Z575,Z3570,Z575,Z575⟩,⟨(R u27 Z1328 27),Z4058,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u7 Z1967 7),Z2663⟩,⟨⟨Z735,Z3756,Z735,Z735⟩,⟨Z1485,Z4159,Z1485,Z1485⟩,Z2183,Z2823⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u64 Z3172 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1004,Z3922,Z1004,Z1004⟩,(R Z1635 u128 128),Z2393⟩,⟨⟨Z451,Z3422,Z451,Z451⟩,⟨(R u71 Z1156 71),Z3998,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1809,Z2548⟩,⟨⟨Z613,Z3613,Z613,Z613⟩,⟨(R u27 Z1381 27),Z4091,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u71 Z2002 71),Z2722⟩,⟨⟨Z792,Z3803,Z792,Z792⟩,Z1509,Z2221,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2924 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z849,Z3858,Z849,Z849⟩,(R u27 Z1535 27),Z2299⟩,⟨⟨(R u71 Z309 71),(R (R Z3259 u125 125) u128 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1056 u69 69),(R Z3946 u84 84),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1684 65),Z2421⟩,⟨⟨(R u27 Z486 27),Z3489,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u57 Z1235 57),Z4023,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1892,Z2594⟩,⟨⟨(R u70 Z667 70),Z3663,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1423 u84 84) u91 91),Z4116,(R (R Z1423 u84 84) u91 91),(R (R Z1423 u84 84) u91 91)⟩,(R u121 Z2096 121),Z2762⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z3036 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z897 u84 84),Z3883,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1564,Z2329⟩,⟨⟨(R u1 Z370 1),Z3325,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1095 70),Z3966,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1727,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨(R Z551 u44 44),Z3524,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1296,(R Z4043 u84 84),Z1296,Z1296⟩,(R u70 Z1938 70),Z2644⟩,⟨⟨(R u7 Z704 7),Z3719,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1466,Z4137,Z1466,Z1466⟩,(R (R Z2143 u44 44) u58 58),(R u120 Z2792 120)⟩⟩,⟨⟨⟨Z163,(R u57 Z3106 57),Z163,Z163⟩,⟨Z953,Z3908,Z953,Z953⟩,(R u64 Z1607 64),Z2362⟩,⟨⟨Z425,Z3378,Z425,Z425⟩,⟨(R u7 Z1129 7),Z3984,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1772,(R u121 Z2516 121)⟩,⟨⟨Z579,Z3577,Z579,Z579⟩,⟨(R u27 Z1339 27),Z4077,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u7 Z1974 7),(R u120 Z2678 120)⟩,⟨⟨(R Z761 u48 48),Z3776,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1490,Z4166,Z1490,Z1490⟩,(R (R Z2193 u44 44) u59 59),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3183 u58 58),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,Z3928,Z1022,Z1022⟩,(R Z1639 u128 128),Z2398⟩,⟨⟨Z459,Z3432,Z459,Z459⟩,⟨Z1168,Z4004,Z1168,Z1168⟩,(R Z1824 u44 44),(R Z2563 u58 58)⟩,⟨⟨Z622,Z3617,Z622,Z622⟩,⟨(R u27 Z1385 27),Z4096,(R u27 Z1385 27),(R u27 Z1385 27)⟩,Z2011,Z2730⟩,⟨⟨(R u1 Z802 1),Z3810,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1513,Z2253,Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2928 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z3863,Z858,Z858⟩,(R u27 Z1540 27),Z2304⟩,⟨⟨(R u71 Z313 71),(R u64 Z3265 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1065 6),Z3952,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1695,Z2427⟩,⟨⟨Z501,Z3500,Z501,Z501⟩,⟨(R u121 Z1260 121),Z4029,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1902 u69 69),(R Z2615 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3689,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1439,Z4121,Z1439,Z1439⟩,(R u121 Z2104 121),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3052,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z902,Z3896,Z902,Z902⟩,Z1576,Z2337⟩,⟨⟨(R u1 Z379 1),Z3333,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1102 70),Z3970,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1743 u100 100),(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z559,Z3547,Z559,Z559⟩,⟨Z1307,Z4049,Z1307,Z1307⟩,(R u70 Z1946 70),Z2649⟩,⟨⟨(R u71 Z720 71),Z3733,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1477 u125 125),Z4148,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2161,Z2797⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z3116 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z961,Z3914,Z961,Z961⟩,Z1616,(R u112 Z2367 112)⟩,⟨⟨Z434,Z3385,Z434,Z434⟩,⟨(R u71 Z1142 71),Z3990,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1789,(R u121 Z2525 121)⟩,⟨⟨Z596,Z3591,Z596,Z596⟩,⟨(R (R u27 Z1347 27) u59 59),Z4081,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,Z1979,Z2703⟩,⟨⟨Z771,Z3783,Z771,Z771⟩,Z1494,Z2197,(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1032,Z3934,Z1032,Z1032⟩,(R u1 Z1649 1),(R Z2406 u48 48)⟩,⟨⟨Z468,Z3441,Z468,Z468⟩,⟨(R u120 Z1198 120),Z4010,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1866,Z2570⟩,⟨⟨(R Z631 u69 69),Z3629,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1389,Z4101,Z1389,Z1389⟩,(R u120 (R u112 Z2051 112) 120),Z2742⟩,⟨⟨(R u1 Z811 1),Z3820,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1518,(R u112 Z2261 112),(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z2938 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z3873,Z868,Z868⟩,(R u27 Z1547 27),Z2315⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u64 (R (R Z3288 u48 48) u56 56) 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1073 6),(R Z3956 u100 100),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1704,(R u112 Z2465 112)⟩,⟨⟨(R Z524 u91 91),Z3510,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1272,(R Z4034 u84 84),Z1272,Z1272⟩,(R u6 Z1915 6),(R Z2620 u59 59)⟩,⟨⟨Z682,Z3707,Z682,Z682⟩,⟨Z1454,Z4126,Z1454,Z1454⟩,Z2112,(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3087,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z913 27),Z3900,(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1585 u91 91),(R Z2351 u48 48)⟩,⟨⟨(R u65 Z399 65),Z3341,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1113 7),Z3976,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1748,(R u57 Z2493 57)⟩,⟨⟨Z566,Z3564,Z566,Z566⟩,⟨(R Z1319 u122 122),Z4053,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1951 70),Z2656⟩,⟨⟨(R u71 Z727 71),Z3746,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1481,Z4153,Z1481,Z1481⟩,(R Z2168 u122 122),Z2818⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z3123 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z974,Z3918,Z974,Z974⟩,Z1624,Z2372⟩,⟨⟨Z443,Z3408,Z443,Z443⟩,⟨(R u71 Z1150 71),Z3994,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1797 u100 100),(R u121 Z2532 121)⟩,⟨⟨Z607,Z3598,Z607,Z607⟩,⟨(R u27 Z1377 27),Z4087,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u71 Z1994 71),Z2710⟩,⟨⟨(R u112 Z778 112),Z3789,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1500,Z2217,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u64 Z3219 64),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1039,Z3938,Z1039,Z1039⟩,Z1661,(R u112 Z2412 112)⟩,⟨⟨Z473,Z3469,Z473,Z473⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4014,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1879,Z2580⟩,⟨⟨(R u6 Z641 6),Z3644,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1393,(R Z4106 u100 100),Z1393,Z1393⟩,(R u57 Z2072 57),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z826 65),Z3830,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1523,(R Z2273 u100 100),(R u120 Z2898 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R u120 Z2909 120) u128 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z840,Z3840,Z840,Z840⟩,Z1532,Z2289⟩,⟨⟨(R u71 Z302 71),Z3256,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1051 u69 69),Z3943,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1679 65),(R u112 Z2418 112)⟩,⟨⟨(R u27 Z480 27),Z3479,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4020 u100 100),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1886,(R Z2591 u122 122)⟩,⟨⟨(R u6 Z651 6),Z3656,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1417,(R Z4112 u100 100),Z1417,Z1417⟩,(R u57 Z2081 57),Z2759⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z3026 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z892 u84 84),Z3880,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1558,(R Z2326 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3321,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1089 70),Z3961,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1716,(R u112 Z2474 112)⟩,⟨⟨Z533,Z3519,Z533,Z533⟩,⟨(R Z1293 u58 58),(R Z4039 u84 84),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1924 6),Z2641⟩,⟨⟨(R u7 Z697 7),Z3715,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1460,Z4133,Z1460,Z1460⟩,(R (R Z2140 u44 44) u58 58),Z2788⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3101 u122 122) u128 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z948 u84 84) u91 91),(R Z3905 u84 84),(R (R Z948 u84 84) u91 91),(R (R Z948 u84 84) u91 91)⟩,(R u64 Z1591 64),(R u112 Z2359 112)⟩,⟨⟨Z417,Z3373,Z417,Z417⟩,⟨(R u7 Z1124 7),(R Z3981 u84 84),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1760,(R u57 Z2503 57)⟩,⟨⟨Z576,Z3572,Z576,Z576⟩,⟨(R u27 Z1330 27),Z4060,(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u7 Z1968 7),Z2667⟩,⟨⟨Z739,Z3757,Z739,Z739⟩,⟨Z1486,Z4160,Z1486,Z1486⟩,Z2185,Z2824⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u64 Z3173 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1008,Z3925,Z1008,Z1008⟩,(R Z1636 u128 128),Z2394⟩,⟨⟨Z453,Z3424,Z453,Z453⟩,⟨Z1158,Z4001,Z1158,Z1158⟩,(R Z1820 u44 44),Z2557⟩,⟨⟨Z616,Z3614,Z616,Z616⟩,⟨(R u27 Z1382 27),Z4092,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u71 Z2003 71),Z2725⟩,⟨⟨(R u1 Z795 1),Z3805,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1510,Z2222,Z2847⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2925 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z850,Z3859,Z850,Z850⟩,Z1537,Z2300⟩,⟨⟨(R u71 Z310 71),(R (R Z3260 u125 125) u128 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z3947,Z1057,Z1057⟩,(R u65 Z1685 65),Z2422⟩,⟨⟨(R u27 Z490 27),Z3491,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u121 Z1249 121),Z4025,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1895,Z2601⟩,⟨⟨(R u70 Z668 70),Z3665,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1425 u84 84) u91 91),Z4117,(R (R Z1425 u84 84) u91 91),(R (R Z1425 u84 84) u91 91)⟩,(R u121 Z2098 121),Z2770⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z3037 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z3884,Z898,Z898⟩,Z1569,Z2334⟩,⟨⟨(R u1 Z373 1),Z3327,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1097 70),Z3967,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1736,(R u112 Z2483 112)⟩,⟨⟨(R Z552 u44 44),Z3540,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1297,(R Z4045 u84 84),Z1297,Z1297⟩,(R u70 Z1940 70),Z2645⟩,⟨⟨Z709,Z3721,Z709,Z709⟩,⟨Z1468,Z4138,Z1468,Z1468⟩,Z2154,(R u120 Z2793 120)⟩⟩,⟨⟨⟨Z164,(R u57 Z3110 57),Z164,Z164⟩,⟨Z954,Z3911,Z954,Z954⟩,Z1608,Z2363⟩,⟨⟨Z427,Z3380,Z427,Z427⟩,⟨(R u7 Z1130 7),Z3987,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1783,(R u121 Z2519 121)⟩,⟨⟨Z580,Z3578,Z580,Z580⟩,⟨(R (R u27 Z1344 27) u59 59),(R Z4078 u100 100),(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u7 Z1976 7),(R u120 Z2684 120)⟩,⟨⟨(R Z763 u48 48),Z3778,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1491,Z4167,Z1491,Z1491⟩,(R (R Z2194 u44 44) u59 59),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3204,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z3929,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1640,Z2399⟩,⟨⟨Z460,Z3433,Z460,Z460⟩,⟨(R Z1187 u56 56),Z4005,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R Z1825 u44 44),(R Z2565 u58 58)⟩,⟨⟨Z625,Z3619,Z625,Z625⟩,⟨Z1386,Z4097,Z1386,Z1386⟩,(R (R Z2035 u48 48) u56 56),Z2733⟩,⟨⟨(R u1 Z804 1),Z3813,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1514,(R u112 Z2255 112),(R u120 Z2886 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3864,Z860,Z860⟩,(R u27 Z1541 27),Z2306⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u64 Z3268 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1067 6),Z3953,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1696,Z2434⟩,⟨⟨Z504,Z3501,Z504,Z504⟩,⟨(R u121 Z1261 121),Z4030,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1904 u69 69),(R Z2616 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3690,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1450,Z4122,Z1450,Z1450⟩,(R u121 Z2106 121),(R u120 Z2780 120)⟩⟩,⟨⟨⟨Z88,(R u64 Z3070 64),Z88,Z88⟩,⟨(R u27 Z903 27),Z3897,(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1581 u91 91),Z2339⟩,⟨⟨(R u1 Z385 1),Z3335,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1103 70),Z3973,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1744,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z560,Z3548,Z560,Z560⟩,⟨Z1309,Z4050,Z1309,Z1309⟩,(R u70 Z1947 70),Z2650⟩,⟨⟨(R u71 Z721 71),Z3735,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1478 u125 125),Z4150,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2164 u122 122),Z2804⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z3117 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z965,(R Z3915 u100 100),Z965,Z965⟩,Z1618,(R u112 Z2368 112)⟩,⟨⟨Z437,Z3386,Z437,Z437⟩,⟨(R u71 Z1144 71),(R Z3991 u100 100),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1794 u100 100),(R u121 Z2528 121)⟩,⟨⟨Z599,Z3593,Z599,Z599⟩,⟨(R (R u27 Z1348 27) u59 59),Z4083,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u71 Z1988 71),Z2704⟩,⟨⟨(R u112 Z772 112),Z3784,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1496,Z2201,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3209 u122 122) u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1034,Z3935,Z1034,Z1034⟩,(R u1 Z1650 1),(R u112 Z2409 112)⟩,⟨⟨Z469,Z3445,Z469,Z469⟩,⟨(R u120 Z1204 120),Z4011,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1869,Z2573⟩,⟨⟨(R Z632 u69 69),Z3633,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1390,(R Z4102 u100 100),Z1390,Z1390⟩,Z2064,Z2745⟩,⟨⟨Z814,Z3821,Z814,Z814⟩,Z1519,(R u112 Z2262 112),(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z2942 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,Z3874,Z876,Z876⟩,Z1549,Z2317⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3317,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1074 6),Z3957,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1705,(R u112 Z2466 112)⟩,⟨⟨(R Z525 u91 91),Z3512,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1275,(R Z4035 u84 84),Z1275,Z1275⟩,(R u6 Z1918 6),Z2623⟩,⟨⟨Z686,Z3708,Z686,Z686⟩,⟨Z1455,Z4127,Z1455,Z1455⟩,Z2117,Z2784⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3088,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z916 27),Z3901,(R u27 Z916 27),(R u27 Z916 27)⟩,(R Z1586 u91 91),(R Z2353 u48 48)⟩,⟨⟨(R u65 Z403 65),Z3351,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1116 7),Z3977,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1749,(R u57 Z2496 57)⟩,⟨⟨Z569,Z3566,Z569,Z569⟩,⟨(R Z1320 u122 122),Z4054,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1952,Z2657⟩,⟨⟨(R u71 Z729 71),Z3749,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1482,Z4155,Z1482,Z1482⟩,(R Z2169 u122 122),Z2819⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z3124 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z975,Z3919,Z975,Z975⟩,Z1625,Z2374⟩,⟨⟨Z446,Z3412,Z446,Z446⟩,⟨(R u71 Z1152 71),Z3995,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1802,Z2537⟩,⟨⟨Z609,Z3599,Z609,Z609⟩,⟨(R u27 Z1378 27),Z4088,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u71 Z1997 71),Z2716⟩,⟨⟨(R u112 Z781 112),Z3791,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1502,Z2218,Z2843⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u64 Z3220 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1041,Z3939,Z1041,Z1041⟩,(R u65 Z1670 65),(R u112 Z2413 112)⟩,⟨⟨Z474,Z3470,Z474,Z474⟩,⟨(R u57 Z1223 57),(R Z4015 u84 84),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1880,Z2583⟩,⟨⟨(R u6 Z644 6),Z3645,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1394,(R Z4107 u100 100),Z1394,Z1394⟩,(R u57 Z2074 57),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z828 65),Z3833,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1525,Z2276,(R u120 Z2901 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R u120 Z2910 120) u128 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z845,Z3841,Z845,Z845⟩,Z1533,Z2294⟩,⟨⟨(R u71 Z303 71),Z3257,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1053 u69 69),Z3944,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1681 65),Z2419⟩,⟨⟨Z481,Z3486,Z481,Z481⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4021,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1889,(R Z2592 u122 122)⟩,⟨⟨(R u70 Z661 70),Z3658,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1420,Z4113,Z1420,Z1420⟩,(R u57 Z2083 57),Z2760⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z3027 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z894 u84 84),Z3881,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1562,(R Z2327 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3323,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1091 70),Z3962,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1724,(R u112 Z2476 112)⟩,⟨⟨Z548,Z3521,Z548,Z548⟩,⟨(R Z1294 u58 58),(R Z4041 u84 84),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1925 6),Z2642⟩,⟨⟨(R u7 Z701 7),Z3716,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1462,Z4134,Z1462,Z1462⟩,(R (R Z2141 u44 44) u58 58),(R u120 Z2790 120)⟩⟩,⟨⟨⟨Z161,(R Z3102 u122 122),Z161,Z161⟩,⟨(R (R Z949 u84 84) u91 91),(R Z3906 u84 84),(R (R Z949 u84 84) u91 91),(R (R Z949 u84 84) u91 91)⟩,Z1595,Z2360⟩,⟨⟨Z421,Z3375,Z421,Z421⟩,⟨(R u7 Z1126 7),(R Z3982 u84 84),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1763,(R u57 Z2505 57)⟩,⟨⟨Z577,Z3574,Z577,Z577⟩,⟨(R u27 Z1334 27),Z4061,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u7 Z1971 7),(R u120 Z2674 120)⟩,⟨⟨Z745,Z3763,Z745,Z745⟩,⟨Z1487,Z4161,Z1487,Z1487⟩,Z2188,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u64 Z3174 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1013,Z3926,Z1013,Z1013⟩,(R Z1637 u128 128),Z2395⟩,⟨⟨Z454,Z3425,Z454,Z454⟩,⟨Z1163,Z4002,Z1163,Z1163⟩,Z1822,Z2560⟩,⟨⟨Z618,Z3615,Z618,Z618⟩,⟨(R u27 Z1383 27),Z4093,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u71 Z2004 71),Z2726⟩,⟨⟨(R u1 Z798 1),Z3806,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1511,(R u112 Z2250 112),Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2926 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z3861,Z854,Z854⟩,Z1538,Z2301⟩,⟨⟨(R u71 Z311 71),(R (R Z3261 u125 125) u128 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z3948,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1687,Z2424⟩,⟨⟨(R u27 Z493 27),Z3493,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u121 Z1251 121),Z4026,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1900 u69 69),Z2607⟩,⟨⟨(R u70 Z670 70),Z3670,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1426 u84 84) u91 91),Z4118,(R (R Z1426 u84 84) u91 91),(R (R Z1426 u84 84) u91 91)⟩,(R u121 Z2100 121),Z2771⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z3039 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z899,Z3887,Z899,Z899⟩,Z1570,Z2335⟩,⟨⟨(R u1 Z376 1),Z3328,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1099 70),Z3968,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1741 u100 100),(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R Z553 u44 44),Z3545,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1301,(R Z4046 u84 84),Z1301,Z1301⟩,(R u70 Z1941 70),Z2646⟩,⟨⟨(R u71 Z714 71),Z3722,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1471,Z4139,Z1471,Z1471⟩,Z2156,(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R u57 Z3111 57),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z955,Z3912,Z955,Z955⟩,Z1614,Z2365⟩,⟨⟨Z431,Z3382,Z431,Z431⟩,⟨Z1132,Z3988,Z1132,Z1132⟩,Z1784,(R u121 Z2522 121)⟩,⟨⟨Z583,Z3579,Z583,Z583⟩,⟨(R (R u27 Z1345 27) u59 59),Z4079,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u7 Z1977 7),(R (R Z2697 u84 84) u100 100)⟩,⟨⟨Z766,Z3780,Z766,Z766⟩,Z1492,(R (R Z2195 u44 44) u59 59),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),Z3930,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1644 1),Z2401⟩,⟨⟨Z463,Z3437,Z463,Z463⟩,⟨Z1191,Z4006,Z1191,Z1191⟩,Z1852,(R Z2566 u58 58)⟩,⟨⟨(R Z627 u69 69),Z3620,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1387,Z4099,Z1387,Z1387⟩,(R u120 Z2040 120),Z2736⟩,⟨⟨(R u1 Z806 1),Z3816,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1516,(R u112 Z2256 112),(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z2936 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3866,Z863,Z863⟩,(R u27 Z1545 27),Z2311⟩,⟨⟨Z315,(R u64 Z3271 64),Z315,Z315⟩,⟨(R u6 Z1069 6),Z3954,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1698,(R u112 Z2462 112)⟩,⟨⟨Z507,Z3508,Z507,Z507⟩,⟨(R Z1263 u91 91),Z4031,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1905,(R Z2618 u59 59)⟩,⟨⟨(R u70 Z677 70),Z3691,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1451,Z4123,Z1451,Z1451⟩,(R u121 Z2107 121),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z3898,Z905,Z905⟩,(R Z1582 u91 91),Z2346⟩,⟨⟨Z391,Z3337,Z391,Z391⟩,⟨Z1105,Z3974,Z1105,Z1105⟩,(R Z1745 u100 100),Z2488⟩,⟨⟨Z563,Z3550,Z563,Z563⟩,⟨(R Z1317 u122 122),(R Z4051 u100 100),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1949 70),Z2651⟩,⟨⟨(R u71 Z723 71),Z3737,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1479 u125 125),Z4151,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R Z2166 u122 122),Z2806⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u57 Z3118 57),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z972,(R Z3916 u100 100),Z972,Z972⟩,Z1619,(R u112 Z2369 112)⟩,⟨⟨Z440,Z3390,Z440,Z440⟩,⟨(R u71 Z1146 71),(R Z3992 u100 100),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1795 u100 100),(R u121 Z2529 121)⟩,⟨⟨(R Z601 u5 5),Z3595,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1375,Z4084,Z1375,Z1375⟩,(R u71 Z1991 71),Z2706⟩,⟨⟨(R u112 Z775 112),Z3786,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1497,Z2205,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3210 u122 122) u128 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1035,Z3936,Z1035,Z1035⟩,(R u1 Z1658 1),(R u112 Z2410 112)⟩,⟨⟨Z471,Z3446,Z471,Z471⟩,⟨(R Z1210 u84 84),Z4012,(R Z1210 u84 84),(R Z1210 u84 84)⟩,(R Z1874 u5 5),Z2577⟩,⟨⟨Z633,Z3641,Z633,Z633⟩,⟨Z1391,(R Z4103 u100 100),Z1391,Z1391⟩,(R u57 Z2067 57),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z821 65),Z3823,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1520,Z2265,(R u120 Z2895 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z2943 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z878,Z3875,Z878,Z878⟩,Z1550,Z2320⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3318,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1076 6),Z3958,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1707,(R u112 Z2468 112)⟩,⟨⟨(R Z526 u91 91),Z3514,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1277,(R (R Z4036 u84 84) u100 100),Z1277,Z1277⟩,(R u6 Z1920 6),Z2625⟩,⟨⟨(R u7 Z688 7),Z3710,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1456,Z4129,Z1456,Z1456⟩,Z2124,Z2785⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3098,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z921,Z3902,Z921,Z921⟩,Z1587,(R u112 Z2356 112)⟩,⟨⟨(R u65 Z405 65),Z3352,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z3978,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1751,(R u57 Z2497 57)⟩,⟨⟨Z572,Z3568,Z572,Z572⟩,⟨(R Z1321 u122 122),Z4056,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1958,Z2661⟩,⟨⟨(R u71 Z730 71),Z3753,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1483,Z4156,Z1483,Z1483⟩,Z2170,Z2820⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3158,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z976,Z3920,Z976,Z976⟩,Z1627,Z2380⟩,⟨⟨Z448,Z3415,Z448,Z448⟩,⟨(R u71 Z1153 71),Z3996,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1803,Z2541⟩,⟨⟨Z610,Z3602,Z610,Z610⟩,⟨(R u27 Z1379 27),Z4089,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u71 Z1999 71),Z2719⟩,⟨⟨(R u112 Z784 112),Z3792,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1505,Z2219,Z2844⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u64 Z3221 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1043,Z3940,Z1043,Z1043⟩,(R u65 Z1673 65),(R u112 Z2414 112)⟩,⟨⟨Z475,Z3471,Z475,Z475⟩,⟨(R u57 Z1225 57),Z4016,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1881,Z2586⟩,⟨⟨(R u6 Z647 6),Z3652,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1395,(R Z4108 u100 100),Z1395,Z1395⟩,(R u57 Z2076 57),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z830 65),Z3835,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1526,Z2278,(R u120 Z2904 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R u120 Z2911 120) u128 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,Z3854,Z847,Z847⟩,Z1534,Z2297⟩,⟨⟨(R u71 Z308 71),(R (R Z3258 u125 125) u128 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1054 u69 69),(R Z3945 u84 84),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1682 65),Z2420⟩,⟨⟨(R u27 Z484 27),Z3488,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u57 Z1234 57),Z4022,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1890,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3660,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1422 u84 84) u91 91),Z4114,(R (R Z1422 u84 84) u91 91),(R (R Z1422 u84 84) u91 91)⟩,(R u121 Z2093 121),Z2761⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z3028 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z895 u84 84),Z3882,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1563,(R Z2328 u125 125)⟩,⟨⟨Z368,Z3324,Z368,Z368⟩,⟨(R u70 Z1093 70),Z3965,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1725,(R u112 Z2479 112)⟩,⟨⟨(R Z550 u44 44),Z3522,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1295 u58 58),(R Z4042 u84 84),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1935 70),Z2643⟩,⟨⟨(R u7 Z703 7),Z3718,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1465,Z4135,Z1465,Z1465⟩,(R Z2142 u58 58),(R u120 Z2791 120)⟩⟩,⟨⟨⟨Z162,(R (R Z3104 u122 122) u128 128),Z162,Z162⟩,⟨(R Z950 u91 91),Z3907,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u64 Z1602 64),Z2361⟩,⟨⟨Z424,Z3376,Z424,Z424⟩,⟨(R u7 Z1127 7),Z3983,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1768,(R u57 Z2506 57)⟩,⟨⟨Z578,Z3575,Z578,Z578⟩,⟨(R u27 Z1336 27),Z4062,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u7 Z1973 7),Z2675⟩,⟨⟨Z751,Z3775,Z751,Z751⟩,⟨Z1488,Z4165,Z1488,Z1488⟩,(R (R Z2191 u44 44) u59 59),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3178,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1019,Z3927,Z1019,Z1019⟩,(R Z1638 u128 128),Z2396⟩,⟨⟨Z457,Z3427,Z457,Z457⟩,⟨Z1164,Z4003,Z1164,Z1164⟩,(R Z1823 u44 44),(R Z2562 u58 58)⟩,⟨⟨Z619,Z3616,Z619,Z619⟩,⟨(R u27 Z1384 27),Z4095,(R u27 Z1384 27),(R u27 Z1384 27)⟩,Z2005,Z2729⟩,⟨⟨(R u1 Z800 1),Z3809,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1512,Z2252,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2927 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z3862,Z856,Z856⟩,(R u27 Z1539 27),Z2302⟩,⟨⟨(R u71 Z312 71),(R Z3263 u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z3951,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1693,Z2425⟩,⟨⟨Z496,Z3495,Z496,Z496⟩,⟨(R u121 Z1252 121),Z4027,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1901 u69 69),Z2610⟩,⟨⟨(R u70 Z673 70),Z3680,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1428,Z4120,Z1428,Z1428⟩,(R u121 Z2102 121),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3050 u91 91),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z900 27),Z3895,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1575,Z2336⟩,⟨⟨(R u1 Z377 1),Z3331,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1100 70),Z3969,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1742 u100 100),(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z556,Z3546,Z556,Z556⟩,⟨Z1306,(R Z4047 u84 84),Z1306,Z1306⟩,(R u70 Z1944 70),Z2647⟩,⟨⟨(R u71 Z717 71),Z3724,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1476 u125 125),Z4147,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2158,Z2796⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z3112 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z959,Z3913,Z959,Z959⟩,Z1615,(R u112 Z2366 112)⟩,⟨⟨Z433,Z3384,Z433,Z433⟩,⟨(R u71 Z1139 71),Z3989,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1786,(R u121 Z2523 121)⟩,⟨⟨Z590,Z3589,Z590,Z590⟩,⟨(R (R u27 Z1346 27) u59 59),Z4080,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u7 Z1978 7),Z2700⟩,⟨⟨(R u112 Z769 112),Z3782,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1493,(R Z2196 u59 59),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1031,Z3933,Z1031,Z1031⟩,(R u1 Z1647 1),(R Z2404 u48 48)⟩,⟨⟨Z466,Z3439,Z466,Z466⟩,⟨(R u120 Z1193 120),Z4009,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1860,(R Z2567 u58 58)⟩,⟨⟨(R Z628 u69 69),Z3627,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1388,Z4100,Z1388,Z1388⟩,(R u120 (R u112 Z2045 112) 120),Z2739⟩,⟨⟨(R u1 Z809 1),Z3817,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1517,Z2259,(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z2937 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z3868,Z866,Z866⟩,(R u27 Z1546 27),Z2313⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u64 Z3277 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1071 6),(R Z3955 u100 100),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1701,(R u112 Z2463 112)⟩,⟨⟨(R Z521 u91 91),Z3509,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1269,(R Z4032 u84 84),Z1269,Z1269⟩,(R u6 Z1912 6),(R Z2619 u59 59)⟩,⟨⟨(R u70 Z679 70),Z3696,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1453,Z4125,Z1453,Z1453⟩,(R u121 Z2109 121),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3086,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z907 27),Z3899,(R u27 Z907 27),(R u27 Z907 27)⟩,(R Z1583 u91 91),Z2348⟩,⟨⟨(R u65 Z396 65),Z3339,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,Z3975,Z1110,Z1110⟩,Z1746,(R u57 Z2490 57)⟩,⟨⟨Z565,Z3563,Z565,Z565⟩,⟨(R Z1318 u122 122),Z4052,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1950 70),Z2655⟩,⟨⟨(R u71 Z726 71),Z3739,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1480 u125 125),Z4152,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R Z2167 u122 122),Z2817⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u57 Z3122 57),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z973,Z3917,Z973,Z973⟩,Z1621,(R u112 Z2371 112)⟩,⟨⟨Z442,Z3403,Z442,Z442⟩,⟨(R u71 Z1148 71),Z3993,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1796 u100 100),(R u121 Z2531 121)⟩,⟨⟨(R Z602 u5 5),Z3596,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u27 Z1376 27),Z4085,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u71 Z1993 71),Z2707⟩,⟨⟨Z777,Z3787,Z777,Z777⟩,Z1499,Z2214,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3211,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1037,Z3937,Z1037,Z1037⟩,(R u1 Z1659 1),(R u112 Z2411 112)⟩,⟨⟨Z472,Z3462,Z472,Z472⟩,⟨Z1216,Z4013,Z1216,Z1216⟩,(R Z1875 u5 5),Z2579⟩,⟨⟨(R u6 Z638 6),Z3642,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1392,(R Z4104 u100 100),Z1392,Z1392⟩,(R u57 Z2070 57),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z824 65),Z3825,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1522,(R u112 Z2268 112),(R u120 Z2897 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2944 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,Z3876,Z880,Z880⟩,(R u27 Z1552 27),(R Z2323 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3319,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),Z3959,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1710,(R u112 Z2470 112)⟩,⟨⟨Z527,Z3515,Z527,Z527⟩,⟨(R Z1291 u58 58),(R Z4037 u84 84),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1921 6),Z2626⟩,⟨⟨(R u7 Z691 7),Z3712,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1457,Z4130,Z1457,Z1457⟩,Z2126,Z2786⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3099 u122 122) u128 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,Z3903,Z937,Z937⟩,Z1589,(R u112 Z2357 112)⟩,⟨⟨(R u65 Z408 65),Z3353,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1120 7),Z3979,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1752,(R u57 Z2499 57)⟩,⟨⟨Z574,Z3569,Z574,Z574⟩,⟨(R u27 Z1325 27),Z4057,(R u27 Z1325 27),(R u27 Z1325 27)⟩,(R u7 Z1965 7),Z2662⟩,⟨⟨(R u71 Z732 71),Z3754,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1484,Z4157,Z1484,Z1484⟩,Z2181,Z2821⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u64 Z3160 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z977,Z3921,Z977,Z977⟩,Z1630,Z2382⟩,⟨⟨Z450,Z3417,Z450,Z450⟩,⟨(R u71 Z1155 71),Z3997,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1806,Z2547⟩,⟨⟨Z612,Z3606,Z612,Z612⟩,⟨(R u27 Z1380 27),(R Z4090 u100 100),(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u71 Z2000 71),Z2721⟩,⟨⟨Z786,Z3801,Z786,Z786⟩,Z1508,Z2220,Z2845⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3237 u59 59),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1045,Z3941,Z1045,Z1045⟩,(R u65 Z1675 65),(R u112 Z2415 112)⟩,⟨⟨(R u27 Z477 27),Z3472,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u57 Z1226 57),Z4018,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1883,(R Z2588 u122 122)⟩,⟨⟨(R u6 Z648 6),Z3653,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1413,(R Z4110 u100 100),Z1413,Z1413⟩,(R u57 Z2078 57),Z2753⟩,⟨⟨(R u65 Z832 65),Z3837,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1528,Z2283,(R (R u120 Z2906 120) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
