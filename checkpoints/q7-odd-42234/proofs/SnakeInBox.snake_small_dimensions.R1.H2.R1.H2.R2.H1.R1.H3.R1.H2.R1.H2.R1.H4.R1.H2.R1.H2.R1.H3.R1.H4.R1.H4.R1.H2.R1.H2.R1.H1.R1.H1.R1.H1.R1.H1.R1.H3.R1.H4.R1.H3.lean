import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2450276 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195149) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 17046683665) (lf 55528894341157) (lf 55528894341157)) (lf 1614019) (lf 9298167940976811344076)) (node (node (lf 647185) (lf 3350935) (lf 647185) (lf 647185)) (node (lf 3020251173) (lf 123159530176596) (lf 3020251173) (lf 3020251173)) (lf 1663051) (lf 141302345441489)) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (lf 11363464594523139899412) (lf 15101206735) (lf 139104127639725)) (node (node (lf 6241361941) (lf 17046683653) (lf 6241361941) (lf 6241361941)) (lf 4094124077) (lf 136903762026649) (lf 1711436586065690716))) (node (node (node (lf 1597587) (lf 3326229) (lf 1597587) (lf 1597587)) (node (lf 56628003266595) (lf 98967321215016) (lf 56628003266595) (lf 56628003266595)) (lf 125908377182403) (lf 52232909938767)) (node (node (lf 1187857) (lf 3162443) (lf 1187857) (lf 1187857)) (node (lf 15906218149) (lf 125358956118106) (lf 15906218149) (lf 15906218149)) (lf 7315497035) (lf 1925283)) (node (node (lf 1253401) (lf 3375485) (lf 1253401) (lf 1253401)) (lf 12349390998) (lf 51132995624981) (lf 16040943791)) (node (node (lf 4228128799) (lf 14227767303) (lf 4228128799) (lf 4228128799)) (lf 103916399665309) (lf 104576584825608357357961242) (lf 69827243663423))) (node (node (node (lf 581639) (lf 3359011) (lf 581639) (lf 581639)) (node (lf 2751766537) (lf 117659824472116) (lf 2751766537) (lf 2751766537)) (lf 113812943986883) (lf 140202833862815)) (node (node (lf 5570224147) (lf 3408215) (lf 5570224147) (lf 5570224147)) (node (lf 12819243183) (lf 139653278580836) (lf 12819243183) (lf 12819243183)) (lf 15906611405) (lf 16040911015)) (node (node (lf 7969714099905612644488) (lf 139269) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16711622837) (lf 1761367) (lf 17248936113)) (node (node (lf 14966579351) (lf 16912449543) (lf 14966579351) (lf 14966579351)) (lf 8523341855) (lf 68725987057755) (lf 141304359002361))) (node (node (node (lf 368645) (lf 3260721) (lf 368645) (lf 368645)) (node (lf 32438747504683) (lf 15704997946) (lf 32438747504683) (lf 32438747504683)) (lf 5436416071) (lf 53332690051105)) (node (node (lf 83418980732527781374738436) (lf 3440993) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 797232803100295312) (lf 13893198023) (lf 15906726059)) (node (node (lf 120407194820755) (lf 14362001413) (lf 120407194820755) (lf 120407194820755)) (lf 94905178124558541550665770) (lf 122060220711062) (lf 25233924152)) (node (node (lf 1008894837687255184) (lf 14362001425) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4228259873) (lf 123709890978005) (lf 3252619)))) (node (node (node (node (lf 548871) (lf 3326221) (lf 548871) (lf 548871)) (node (lf 99517413499043) (lf 102264782405656) (lf 99517413499043) (lf 99517413499043)) (lf 1613893) (lf 9298154428528259072156)) (node (node (lf 647215) (lf 3522881) (lf 647215) (lf 647215)) (node (lf 7315267629) (lf 136353669906516) (lf 7315267629) (lf 7315267629)) (lf 120410416455883) (lf 9445746397716005191840)) (node (node (lf 10256777027746147745798) (lf 3506547) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 103915996881045) (lf 8265082710607389065360) (lf 16980484301)) (node (node (lf 12684861595) (lf 1105937) (lf 12684861595) (lf 12684861595)) (lf 68723570860085) (lf 136903761928345) (lf 1711436585126035516))) (node (node (node (lf 73733) (lf 3277079) (lf 73733) (lf 73733)) (node (lf 11342766243) (lf 117659019165736) (lf 11342766243) (lf 11342766243)) (lf 125908377247941) (lf 69825364451359)) (node (node (lf 663569) (lf 3342667) (lf 663569) (lf 663569)) (node (lf 3288719403) (lf 138553095848026) (lf 3288719403) (lf 3288719403)) (lf 6241755205) (lf 7315693605)) (node (node (lf 10330428896601853558792) (lf 3506557) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3825639465) (lf 1531270608053633044) (lf 17114718415)) (node (node (lf 6375596059) (lf 14630469639) (lf 6375596059) (lf 6375596059)) (lf 139100905971885) (lf 122610379350219) (lf 1720444884832075838))) (node (node (node (lf 1630343) (lf 3227943) (lf 1630343) (lf 1630343)) (node (lf 92919941079177) (lf 126455917625396) (lf 92919941079177) (lf 92919941079177)) (lf 127007486189767) (lf 140202699612367)) (node (node (lf 10403094675) (lf 3539287) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 139653412798566) (lf 16040452267) (lf 16040452267)) (lf 5436465223) (lf 8121016421)) (node (node (lf 7969822190145161560200) (lf 10200743941) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973658265) (lf 1540282755446358038) (lf 17248690353)) (node (node (lf 2214846489) (lf 10200743953) (lf 2214846489) (lf 2214846489)) (lf 12819325103) (lf 51133398294557) (lf 141304358969569))) (node (node (node (lf 630829) (lf 3391797) (lf 630829) (lf 630829)) (node (lf 102816082665643) (lf 116561655005256) (lf 102816082665643) (lf 102816082665643)) (lf 119310502125765) (lf 12986944728738600452128)) (node (node (lf 117108257235091) (lf 3391845) (lf 117108257235091) (lf 117108257235091)) (lf 3959840803) (lf 16040714439) (lf 15772246187)) (node (node (lf 981871590655615122) (lf 15033171973) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124557991190806554) (lf 119311441764505) (lf 140754200232120)) (node (node (lf 11208532131) (lf 15033171985) (lf 11208532131) (lf 11208532131)) (lf 1441185969646010400) (lf 121510733455565) (lf 3350935)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260687) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229469349) (lf 119856968712216) (lf 125906229469349) (lf 125906229469349)) (lf 46734412161093) (lf 53332690034767)) (node (node (lf 1695889) (lf 3195205) (lf 1695889) (lf 1695889)) (node (lf 11879686315) (lf 123159664394326) (lf 11879686315) (lf 11879686315)) (lf 120410416439491) (lf 1892581)) (node (node (lf 10671562903) (lf 3408249) (lf 10671562903) (lf 10671562903)) (lf 103366241058964) (lf 5704933395) (lf 9298226494919463764140)) (node (node (lf 14832378013) (lf 11274616839) (lf 14832378013) (lf 14832378013)) (lf 4094074909) (lf 9150562459341049888920) (lf 139104127525053))) (node (node (node (lf 1122437) (lf 3490073) (lf 1122437) (lf 1122437)) (node (lf 11745419427) (lf 126455112319016) (lf 11745419427) (lf 11745419427)) (lf 1630279) (lf 123710025195735)) (node (node (lf 1712273) (lf 3342673) (lf 1712273) (lf 1712273)) (node (lf 3154468903) (lf 15705309280) (lf 3154468903) (lf 3154468903)) (lf 13758980293) (lf 15906676933)) (node (node (lf 101715094462613) (lf 3408255) (lf 101715094462613) (lf 101715094462613)) (lf 66524279119913) (lf 121510599237781) (lf 140203773485231)) (node (node (lf 10805829787) (lf 15301640199) (lf 10805829787) (lf 10805829787)) (lf 1135011022429913244) (lf 122060556427466) (lf 141304358887647))) (node (node (node (lf 110512261243017) (lf 3457321) (lf 110512261243017) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 139650057355316) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127008023109831) (lf 9371954918371161194702)) (node (node (lf 29138736029715) (lf 3490139) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 138555109113976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6375989323) (lf 8121016361)) (node (node (lf 10404224882845128286226) (lf 12080021509) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1116994424494424216) (lf 122610110881991) (lf 1153052362329948336)) (node (node (lf 6509830173) (lf 12080021521) (lf 6509830173) (lf 6509830173)) (lf 140200551866527) (lf 68725987057749) (lf 17249050849))) (node (node (node (lf 1679505) (lf 3522869) (lf 1679505) (lf 1679505)) (node (lf 102816082649251) (lf 125357748158536) (lf 102816082649251) (lf 102816082649251)) (lf 119310502125705) (lf 141302345490653)) (node (node (lf 99516339658901) (lf 3424615) (lf 99516339658901) (lf 99516339658901)) (lf 33538930286643) (lf 53331750412361) (lf 68726792429613)) (node (node (lf 2214830107) (lf 15435874309) (lf 2214830107) (lf 2214830107)) (lf 105015911211163) (lf 136903762043081) (lf 8523849851)) (node (node (lf 1368227) (lf 15435874321) (lf 1368227) (lf 1368227)) (lf 1597507) (lf 139103053766813) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 15704719384) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 97926681079912863791333380) (lf 69825498701911)) (node (node (lf 1433759) (lf 3227975) (lf 1433759) (lf 1433759)) (node (lf 11879686309) (lf 136353804124246) (lf 11879686309) (lf 11879686309)) (lf 1053955576194228418) (lf 1925351)) (node (node (lf 118208171532435) (lf 3506553) (lf 118208171532435) (lf 118208171532435)) (lf 12416508055) (lf 6107586627) (lf 1648378493358686254)) (node (node (lf 8117414157133615939732) (lf 12482723847) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570810925) (lf 52233044189211) (lf 139104060407996))) (node (node (node (lf 1105927) (lf 3244315) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 139649252048936) (lf 1384489) (lf 1384489)) (lf 47834057990211) (lf 123710025162959)) (node (node (lf 3422724115) (lf 3473749) (lf 3422724115) (lf 3422724115)) (node (lf 7449468967) (lf 126459138850916) (lf 7449468967) (lf 7449468967)) (lf 14832771277) (lf 1892455)) (node (node (lf 101715094446217) (lf 57349) (lf 101715094446217) (lf 101715094446217)) (lf 8120639513) (lf 120960776315028) (lf 17248936173)) (node (node (lf 10671579287) (lf 1916935) (lf 10671579287) (lf 10671579287)) (lf 4228341807) (lf 122060489179290) (lf 140754603065534))) (node (node (node (lf 237585) (lf 3309867) (lf 237585) (lf 237585)) (node (lf 828759099802173576) (lf 119859250413626) (lf 828759099802173576) (lf 828759099802173576)) (lf 8486466157489704943750) (lf 9371954918370892693662)) (node (node (lf 46731190542357) (lf 3318163) (lf 46731190542357) (lf 46731190542357)) (lf 11215841098488869093392) (lf 14027448523) (lf 6778593321)) (node (node (lf 102814874558611) (lf 13422362629) (lf 102814874558611) (lf 102814874558611)) (lf 67624059232283) (lf 122060287959238) (lf 1007667)) (node (node (lf 123705863938201) (lf 13422362641) (lf 123705863938201) (lf 123705863938201)) (lf 4228358201) (lf 68725718556749) (lf 3187075))) (node (node (node (lf 1679533) (lf 3440955) (lf 1679533) (lf 1679533)) (node (lf 1053937981860438178) (lf 138551887888456) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 936859236700815496) (lf 123710025113761)) (node (node (lf 6641530511650192507012) (lf 3309933) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 93089501971846011145191444) (lf 114912858317001) (lf 15906726093)) (node (node (lf 2214830101) (lf 16643981317) (lf 2214830101) (lf 2214830101)) (lf 103366643761306) (lf 136904298930389) (lf 8523833403)) (node (node (lf 55528357404707) (lf 16643981329) (lf 55528357404707) (lf 55528357404707)) (lf 5033746499) (lf 139103322218701) (lf 3211529))))) (node (node (node (node (node (lf 286725) (lf 3244301) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 17046839422) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13624729795) (lf 8265136760400524181660)) (node (node (lf 647175) (lf 3375425) (lf 647175) (lf 647175)) (node (lf 4094009387) (lf 125358553464916) (lf 4094009387) (lf 4094009387)) (lf 50032947060803) (lf 141302345441441)) (node (node (lf 47830433718291) (lf 3359091) (lf 47830433718291) (lf 47830433718291)) (lf 11363464596172608667668) (lf 123709085556937) (lf 16980484325)) (node (node (lf 6241624093) (lf 17046741118) (lf 6241624093) (lf 6241624093)) (lf 8389107771) (lf 136904298930377) (lf 1711436586065690684))) (node (node (node (lf 1597603) (lf 3162391) (lf 1597603) (lf 1597603)) (node (lf 10846892702916925472774) (lf 102265856147496) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 117111747322053) (lf 69825364451415)) (node (node (lf 139273) (lf 3195211) (lf 139273) (lf 139273)) (node (lf 15906349229) (lf 126458467762266) (lf 15906349229) (lf 15906349229)) (lf 5436448837) (lf 1053968771944300706)) (node (node (lf 18143619768341) (lf 3391869) (lf 18143619768341) (lf 18143619768341)) (lf 104465954029718) (lf 46734814781461) (lf 17114718439)) (node (node (lf 6375612447) (lf 14228185172) (lf 6375612447) (lf 6375612447)) (lf 139100906021045) (lf 104576584825608357357895706) (lf 69827243532351))) (node (node (node (lf 1122439) (lf 3227941) (lf 1122439) (lf 1122439)) (node (lf 89462576903014139050622984) (lf 119858847760436) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 118210990497987) (lf 122610245099727)) (node (node (lf 3422773267) (lf 3424599) (lf 3422773267) (lf 3422773267)) (node (lf 16040468655) (lf 15705358438) (lf 16040468655) (lf 16040468655)) (lf 8707854109071898132676) (lf 15503777959)) (node (node (lf 7969822190145161576596) (lf 1187845) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416524441) (lf 52232641470487) (lf 17248919761)) (node (node (lf 14966841503) (lf 16912539772) (lf 14966841503) (lf 14966841503)) (lf 69823216705583) (lf 53332555816989) (lf 17249067261))) (node (node (node (lf 630789) (lf 3309873) (lf 630789) (lf 630789)) (node (lf 10994520702001000833058) (lf 136351925076026) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5436416069) (lf 53332689952801)) (node (node (lf 83418980840616371454885892) (lf 3490145) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3959857203) (lf 14966972619) (lf 16040943819)) (node (node (lf 120409073901723) (lf 14362386518) (lf 120409073901723) (lf 120409073901723)) (lf 94905178124558541550665754) (lf 123709622509781) (lf 141303956054201)) (node (node (lf 1335331) (lf 14362484822) (lf 1335331) (lf 1335331)) (lf 4094107681) (lf 123709890977997) (lf 3260675)))) (node (node (node (node (lf 286739) (lf 3162383) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 109961363914776) (lf 125906229436579) (lf 125906229436579)) (lf 46734143692867) (lf 9298167940976408625308)) (node (node (lf 9961593105864873607174) (lf 3547567) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009381) (lf 138552693194836) (lf 4094009381) (lf 4094009381)) (lf 129206509478091) (lf 9445746397716005126304)) (node (node (lf 10256777031044682629126) (lf 3539315) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 103366442524836) (lf 5839167571) (lf 16980484269)) (node (node (lf 14832345243) (lf 1187975) (lf 14832345243) (lf 14832345243)) (lf 68723570860077) (lf 9150593986187843240136) (lf 141304224653533))) (node (node (node (lf 172037) (lf 3375385) (lf 172037) (lf 172037)) (node (lf 11745435815) (lf 119858042454056) (lf 11745435815) (lf 11745435815)) (lf 7822338331541218279556) (lf 69825364418639)) (node (node (lf 1187977) (lf 3178833) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 139652607492186) (lf 3288719399) (lf 3288719399)) (lf 7315497029) (lf 6778560549)) (node (node (lf 10330428900450345598984) (lf 3539325) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3825639449) (lf 12544200348022960848916) (lf 17114718383)) (node (node (lf 4228112407) (lf 14630838362) (lf 4228112407) (lf 4228112407)) (lf 139100905971869) (lf 122610379350171) (lf 1720444884831944766))) (node (node (node (lf 1122313) (lf 3260711) (lf 1122313) (lf 1122313)) (node (lf 101716705222821) (lf 15704948788) (lf 101716705222821) (lf 101716705222821)) (lf 127008023060679) (lf 140202699612319)) (node (node (lf 10403111059) (lf 3359067) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 16644915320) (lf 12819226791) (lf 12819226791)) (lf 6376005711) (lf 6913040457)) (node (node (lf 1269787) (lf 10201636888) (lf 1269787) (lf 1269787)) (lf 136901614280873) (lf 1540278906820018198) (lf 140753462198480)) (node (node (lf 53328528793625) (lf 10201735192) (lf 53328528793625) (lf 53328528793625)) (lf 12819325087) (lf 68725718605901) (lf 17249067233))) (node (node (node (lf 9887797121271134814212) (lf 3424565) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361732267) (lf 117661166649416) (lf 129204361732267) (lf 129204361732267)) (lf 110514274869385) (lf 1585320401457250336)) (node (node (lf 99516339626131) (lf 3424613) (lf 99516339626131) (lf 99516339626131)) (lf 3959840787) (lf 16040845519) (lf 1071986469458493610)) (node (node (lf 981886983952629915) (lf 15033475168) (lf 981886983952629915) (lf 981886983952629915)) (lf 105016045559979) (lf 123709622509769) (lf 16711876792)) (node (node (lf 11476967587) (lf 15033573472) (lf 11476967587) (lf 11476967587)) (lf 1441185969645944864) (lf 139103053766869) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 123155503644696) (lf 125906229502117) (lf 125906229502117)) (lf 55531042054213) (lf 69825498701915)) (node (node (lf 1302663) (lf 3227973) (lf 1302663) (lf 1302663)) (node (lf 11611234469) (lf 125358687682646) (lf 11611234469) (lf 11611234469)) (lf 129207314800843) (lf 1925349)) (node (node (lf 118208171548823) (lf 3424633) (lf 118208171548823) (lf 118208171548823)) (lf 846777897163456660) (lf 6107619411) (lf 1957999)) (node (node (lf 12684861589) (lf 11275395112) (lf 12684861589) (lf 12684861589)) (lf 8389107765) (lf 9150593986187843141784) (lf 140754468831452))) (node (node (node (lf 1220741) (lf 3522841) (lf 1220741) (lf 1220741)) (node (lf 15503515811) (lf 15704850472) (lf 15503515811) (lf 15503515811)) (lf 47833655337027) (lf 123710025195727)) (node (node (lf 1204243) (lf 3375445) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 136354475212896) (lf 4228243499) (lf 4228243499)) (lf 14832738507) (lf 15369543845)) (node (node (lf 119307280507029) (lf 3441023) (lf 119307280507029) (lf 119307280507029)) (lf 66524279119897) (lf 119311307415701) (lf 140203773452495)) (node (node (lf 10805829783) (lf 15301927012) (lf 10805829783) (lf 10805829783)) (lf 1135011022429847708) (lf 122060556427418) (lf 141304358887615))) (node (node (node (lf 6198790635083801870468) (lf 3162411) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 828759099802173604) (lf 109963645616186) (lf 828759099802173604) (lf 828759099802173604)) (lf 7896134315035445444742) (lf 8265145767599913156766)) (node (node (lf 46730922074131) (lf 3178845) (lf 46730922074131) (lf 46730922074131)) (node (lf 1450033) (lf 139654620758136) (lf 1450033) (lf 1450033)) (lf 7449731147) (lf 6912811049)) (node (node (lf 10404368998033204142098) (lf 12080685108) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1531963) (lf 122610110881943) (lf 140753461969072)) (node (node (lf 6509830169) (lf 12080783412) (lf 6509830169) (lf 6509830169)) (lf 17114325167) (lf 53332555767837) (lf 17249018081))) (node (node (node (lf 1286277) (lf 3178809) (lf 1286277) (lf 1286277)) (node (lf 129205167055019) (lf 126457259802696) (lf 129205167055019) (lf 129205167055019)) (lf 119311039013061) (lf 123710025179345)) (node (node (lf 117108525703317) (lf 3457383) (lf 117108525703317) (lf 117108525703317)) (lf 31339638579237) (lf 53331750395977) (lf 1639370194458083372)) (node (node (lf 1946378261) (lf 15436128358) (lf 1946378261) (lf 1946378261)) (lf 104466222637226) (lf 119311441666201) (lf 8389615707)) (node (node (lf 1400995) (lf 15436226662) (lf 1400995) (lf 1400995)) (lf 4765294659) (lf 123709890928845) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3227925) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 136349643374616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 97926681115943859833552900) (lf 53332690001951)) (node (node (lf 1695903) (lf 3342663) (lf 1695903) (lf 1695903)) (node (lf 12685025453) (lf 138552827412566) (lf 12685025453) (lf 12685025453)) (lf 1679437) (lf 1892547)) (node (node (lf 14429642899) (lf 3539321) (lf 14429642899) (lf 14429642899)) (lf 12819161239) (lf 6107586579) (lf 16040943847)) (node (node (lf 1302559) (lf 12483354682) (lf 1302559) (lf 1302559)) (lf 68723570810909) (lf 51133398278171) (lf 1153060608667254972))) (node (node (node (lf 73735) (lf 3277083) (lf 73735) (lf 73735)) (node (lf 3288670247) (lf 102266661453876) (lf 3288670247) (lf 3288670247)) (lf 56630687883331) (lf 140202833862871)) (node (node (lf 5570207763) (lf 3490133) (lf 5570207763) (lf 5570207763)) (node (lf 7449600047) (lf 15705342052) (lf 7449600047) (lf 7449600047)) (lf 15906513101) (lf 7449927751)) (node (node (lf 119309428007061) (lf 1105925) (lf 119309428007061) (lf 119309428007061)) (lf 11511308765289616048152) (lf 118761551593620) (lf 16040960209)) (node (node (lf 12819095707) (lf 1917063) (lf 12819095707) (lf 12819095707)) (lf 4228341791) (lf 1810525) (lf 140754602934462))) (node (node (node (lf 368657) (lf 3178801) (lf 368657) (lf 368657)) (node (lf 828759099802157192) (lf 123157785346106) (lf 828759099802157192) (lf 828759099802157192)) (lf 1646665) (lf 9371950412022486253726)) (node (node (lf 46732801155093) (lf 3342687) (lf 46732801155093) (lf 46732801155093)) (lf 11879702701) (lf 14027448519) (lf 8120770601)) (node (node (lf 120407060603027) (lf 13422862408) (lf 120407060603027) (lf 120407060603027)) (lf 34638576115739) (lf 122060287959190) (lf 679987)) (node (node (lf 725166411895472272) (lf 13422960712) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228358193) (lf 68725718556701) (lf 3195139))) (node (node (node (lf 918828892453732484) (lf 3522875) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944578930204834) (lf 139651399532616) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 972888033719779464) (lf 123709890961617)) (node (node (lf 7822122132367603810436) (lf 3285391) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11363464596172608782372) (lf 14027448525) (lf 15906726061)) (node (node (lf 4093911069) (lf 16644087928) (lf 4093911069) (lf 4093911069)) (lf 104466155389082) (lf 123709622493337) (lf 8255135803)) (node (node (lf 55528894275619) (lf 16644186232) (lf 55528894275619) (lf 55528894275619)) (lf 11880072519325024026691) (lf 139103322218653) (lf 3293449))))) (node (node (node (node (node (lf 155655) (lf 3260685) (lf 155655) (lf 155655)) (node (lf 99517145063587) (lf 92369177608216) (lf 99517145063587) (lf 99517145063587)) (lf 1630403) (lf 9298167940976811344028)) (node (node (lf 385055) (lf 3408193) (lf 385055) (lf 385055)) (node (lf 7315234859) (lf 126458065109076) (lf 7315234859) (lf 7315234859)) (lf 1486230763086635074) (lf 9445746397716005191888)) (node (node (lf 47830836387863) (lf 3391859) (lf 47830836387863) (lf 47830836387863)) (lf 103916265447589) (lf 14027432137) (lf 15906676941)) (node (node (lf 10805813403) (lf 139271) (lf 10805813403) (lf 10805813403)) (lf 33539064504365) (lf 123709622395033) (lf 1711436586065559612))) (node (node (node (lf 873787397950718084) (lf 3211543) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10847144907794593103878) (lf 109962437656616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 125907840344261) (lf 52232909938719)) (node (node (lf 270353) (lf 3244363) (lf 270353) (lf 270353)) (node (lf 8707709976289488486564) (lf 15705260122) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6241787981) (lf 1876069)) (node (node (lf 31338296188951) (lf 3416479) (lf 31338296188951) (lf 31338296188951)) (lf 12752044182) (lf 1531274456545771588) (lf 16040911055)) (node (node (lf 2080595991) (lf 14362001415) (lf 2080595991) (lf 2080595991)) (lf 139100906021037) (lf 104576584816600607743361050) (lf 69826438225983))) (node (node (node (lf 1237127) (lf 3162407) (lf 1237127) (lf 1237127)) (node (lf 97318121824421) (lf 123157382692916) (lf 97318121824421) (lf 97318121824421)) (lf 127007083520195) (lf 140202699612375)) (node (node (lf 5570256915) (lf 3473751) (lf 5570256915) (lf 5570256915)) (node (lf 11745452199) (lf 136354877866086) (lf 11745452199) (lf 11745452199)) (lf 1695823) (lf 131407143297191)) (node (node (lf 7969822186296669536392) (lf 1089553) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16711622825) (lf 1540282755446358086) (lf 17248919729)) (node (node (lf 8191210140627843104918) (lf 17046683655) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705567) (lf 51133398294605) (lf 141304359002337))) (node (node (node (lf 368669) (lf 3277107) (lf 368669) (lf 368669)) (node (lf 1342097980676988962) (lf 138550948364346) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 12101424440460528091144) (lf 1585320401457348688)) (node (node (lf 86321931657363) (lf 3514795) (lf 86321931657363) (lf 86321931657363)) (lf 3557187619) (lf 16040714443) (lf 16040943787)) (node (node (lf 120409073868947) (lf 14630469637) (lf 120409073868947) (lf 120409073868947)) (lf 94905178124558541550600218) (lf 119311441764553) (lf 17181909208)) (node (node (lf 2885984291) (lf 14630469649) (lf 2885984291) (lf 2885984291)) (lf 4094042145) (lf 139103322218715) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 3211535) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 116558433779736) (lf 99517413531813) (lf 99517413531813)) (lf 46734412128323) (lf 1826911)) (node (node (lf 1302673) (lf 3391811) (lf 1302673) (lf 1302673)) (node (lf 7315234853) (lf 139652204838996) (lf 7315234853) (lf 7315234853)) (lf 120410282221763) (lf 9445746397715736690848)) (node (node (lf 10268893331) (lf 3252619) (lf 10268893331) (lf 10268893331)) (lf 103366442524820) (lf 6107603027) (lf 139104127590605)) (node (node (lf 10805813397) (lf 10200743943) (lf 10805813397) (lf 10805813397)) (lf 68723570860061) (lf 8265118743802991411352) (lf 141304224653501))) (node (node (node (lf 303109) (lf 3408153) (lf 303109) (lf 303109)) (node (lf 127005338443943) (lf 123156577386536) (lf 127005338443943) (lf 127005338443943)) (lf 8412634141899923931268) (lf 69825364418591)) (node (node (lf 1319057) (lf 3211601) (lf 1319057) (lf 1319057)) (node (lf 4228259887) (lf 125359358771296) (lf 4228259887) (lf 4228259887)) (lf 7315628109) (lf 59930162274341)) (node (node (lf 10330428900450345582600) (lf 3359103) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 8120639541) (lf 1531274456545656852) (lf 140203773485287)) (node (node (lf 6375596055) (lf 15033171975) (lf 6375596055) (lf 6375596055)) (lf 851282596235411612) (lf 121510733373595) (lf 1720444884026638398))) (node (node (node (lf 40134926082057) (lf 3375401) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121808009) (lf 136351522422836) (lf 97318121808009) (lf 97318121808009)) (lf 118211393151171) (lf 140202699579599)) (node (node (lf 84672462880915) (lf 3391835) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040452263) (lf 16913350780) (lf 16040452263) (lf 16040452263)) (lf 7449747535) (lf 6913040425)) (node (node (lf 50031738724379) (lf 11274616837) (lf 50031738724379) (lf 50031738724379)) (lf 136901614280857) (lf 1540282755446259734) (lf 140753462198448)) (node (node (lf 6509830175) (lf 11274616849) (lf 6509830175) (lf 6509830175)) (lf 17114325179) (lf 68725718605853) (lf 17249050873))) (node (node (node (lf 1286289) (lf 3473717) (lf 1286289) (lf 1286289)) (node (lf 102815948431523) (lf 119860189937736) (lf 102815948431523) (lf 102815948431523)) (lf 119311039013063) (lf 1585320401323032608)) (node (node (lf 117108525670547) (lf 3457381) (lf 117108525670547) (lf 117108525670547)) (lf 11289668610479358230546) (lf 8781650092566125297862) (lf 1941613)) (node (node (lf 981886983818403986) (lf 15301640197) (lf 981886983818403986) (lf 981886983818403986)) (lf 105016045559963) (lf 136904298930391) (lf 140754200232120)) (node (node (lf 1351843) (lf 15301640209) (lf 1351843) (lf 1351843)) (lf 1441185969377509408) (lf 121510733455517) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 125354526933016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55531042086981) (lf 53332690034719)) (node (node (lf 1433735) (lf 3293509) (lf 1433735) (lf 1433735)) (node (lf 12684992683) (lf 126458199326806) (lf 12684992683) (lf 12684992683)) (lf 129207314768067) (lf 1876163)) (node (node (lf 14429659287) (lf 3449251) (lf 14429659287) (lf 14429659287)) (lf 12819308711) (lf 5839151171) (lf 69826438291535)) (node (node (lf 14832345237) (lf 12080021511) (lf 14832345237) (lf 14832345237)) (lf 8389107757) (lf 9150593986187708924056) (lf 140754468831420))) (node (node (node (lf 1351813) (lf 3162395) (lf 1351813) (lf 1351813)) (node (lf 15503581351) (lf 136350717116456) (lf 15503581351) (lf 15503581351)) (lf 47834058006599) (lf 140202833862875)) (node (node (lf 1543675923) (lf 3391829) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 138553498501216) (lf 7449468971) (lf 7449468971)) (lf 15906480331) (lf 130307497435301)) (node (node (lf 119307817394327) (lf 3506559) (lf 119307817394327) (lf 119307817394327)) (lf 3825541145) (lf 121510330671253) (lf 140203773452463)) (node (node (lf 12819112095) (lf 15435874311) (lf 12819112095) (lf 12819112095)) (lf 1135011022027194524) (lf 999920078253801626) (lf 141304358756543))) (node (node (node (lf 7379382255801213173892) (lf 3195179) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 792726454291169416) (lf 116560715481146) (lf 792726454291169416) (lf 792726454291169416)) (lf 8486430125394151096454) (lf 9371954918371161194654)) (node (node (lf 46732801122323) (lf 3195229) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719401) (lf 139654889193596) (lf 3288719401) (lf 3288719401)) (lf 7449731143) (lf 8121000009)) (node (node (lf 87421711769747) (lf 12482723845) (lf 87421711769747) (lf 87421711769747)) (lf 34638710399003) (lf 119311441649815) (lf 140753327751344)) (node (node (lf 87046200935750735069642768) (lf 12482723857) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 17114325151) (lf 68725987057741) (lf 1157564759124410592))) (node (node (node (lf 1417373) (lf 3359035) (lf 1417373) (lf 1417373)) (node (lf 129205167022243) (lf 15705112648) (lf 129205167022243) (lf 129205167022243)) (lf 114912455598217) (lf 141302345490649)) (node (node (lf 117110136316053) (lf 3309929) (lf 117110136316053) (lf 117110136316053)) (lf 31339638579221) (lf 12396576851988690042896) (lf 15906726117)) (node (node (lf 4093878299) (lf 1916933) (lf 4093878299) (lf 4093878299)) (lf 104466222637210) (lf 136903762043033) (lf 8389615675)) (node (node (lf 1351717) (lf 1916945) (lf 1351717) (lf 1351717)) (lf 5033730115) (lf 139103322218709) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 3277077) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 138548666662936) (lf 1368103) (lf 1368103)) (lf 117111478853827) (lf 69825498701903)) (node (node (lf 1695919) (lf 3424585) (lf 1695919) (lf 1695919)) (node (lf 15906250925) (lf 139652339056726) (lf 15906250925) (lf 15906250925)) (lf 5436448843) (lf 1892515)) (node (node (lf 14429708439) (lf 3187075) (lf 14429708439) (lf 14429708439)) (lf 12752191654) (lf 1744981) (lf 17114718443)) (node (node (lf 2214846491) (lf 13422362631) (lf 2214846491) (lf 2214846491)) (lf 95509714816837451367415836) (lf 52232909905947) (lf 2089087))) (node (node (node (lf 188423) (lf 3178785) (lf 188423) (lf 188423)) (node (lf 3288670245) (lf 109963242962996) (lf 3288670245) (lf 3288670245)) (lf 56630687948871) (lf 123710025162911)) (node (node (lf 1812127763) (lf 3539285) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 136354743648356) (lf 11879702699) (lf 11879702699)) (lf 14832738501) (lf 1612349146650951718)) (node (node (lf 101715631349897) (lf 1089543) (lf 101715631349897) (lf 101715631349897)) (lf 12416622761) (lf 120960574849172) (lf 16040960177)) (node (node (lf 14966579355) (lf 16643981319) (lf 14966579355) (lf 14966579355)) (lf 8523341883) (lf 53332555817045) (lf 1153061708313116862))) (node (node (node (lf 630801) (lf 3211569) (lf 630801) (lf 630801)) (node (lf 1400875) (lf 125356808634426) (lf 1400875) (lf 1400875)) (lf 44535120453701) (lf 1843297)) (node (node (lf 46732801187861) (lf 3375457) (lf 46732801187861) (lf 46732801187861)) (lf 11879702697) (lf 14966989007) (lf 1621361843262521384)) (node (node (lf 120409073885339) (lf 14227767301) (lf 120409073885339) (lf 120409073885339)) (lf 34638576050203) (lf 118761685827734) (lf 203417839091762)) (node (node (lf 1008894837821505680) (lf 14227767313) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4228358177) (lf 105180088500219139439820828) (lf 3219847))) (node (node (node (lf 253969) (lf 3178813) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 117661971955796) (lf 1417261) (lf 1417261)) (lf 972891882211819656) (lf 141302345474265)) (node (node (lf 7822230220957683957892) (lf 3309935) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464596172608782356) (lf 123709085573321) (lf 139104127639781)) (node (node (lf 6241394717) (lf 16912449541) (lf 6241394717) (lf 6241394717)) (lf 1548349) (lf 136903762026697) (lf 2072701)) (node (node (lf 29140078370853) (lf 16912449553) (lf 29140078370853) (lf 29140078370853)) (lf 13356277955) (lf 139103053717709) (lf 3326217))))) (node (node (node (node (node (lf 286727) (lf 3293453) (lf 286727) (lf 286727)) (node (lf 125905424130211) (lf 98966247473176) (lf 125905424130211) (lf 125905424130211)) (lf 1663171) (lf 9298167940976811278492)) (node (node (lf 647199) (lf 3440961) (lf 647199) (lf 647199)) (node (lf 3288703013) (lf 15705210964) (lf 3288703013) (lf 3288703013)) (lf 1486237360290627659) (lf 8302034753247350751392)) (node (node (lf 10256524826167014998022) (lf 3424627) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 103916265447573) (lf 15101206729) (lf 15906676909)) (node (node (lf 10537361557) (lf 1187847) (lf 10537361557) (lf 10537361557)) (lf 33539064504349) (lf 136904298930329) (lf 14020088513050138345532))) (node (node (node (lf 1089541) (lf 3227927) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 116559507521576) (lf 96218610196643) (lf 96218610196643)) (lf 125908377215173) (lf 69825364451407)) (node (node (lf 401425) (lf 3260747) (lf 401425) (lf 401425)) (node (lf 1433647) (lf 136354072559706) (lf 1433647) (lf 1433647)) (lf 7315529805) (lf 7315693637)) (node (node (lf 10330428900450345598996) (lf 3441021) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1515577) (lf 1531274456545771540) (lf 16040911023)) (node (node (lf 4228112411) (lf 14362402902) (lf 4228112411) (lf 4228112411)) (lf 139100906021021) (lf 104576584825607806998102042) (lf 1720444884832075870))) (node (node (node (lf 1368199) (lf 3211559) (lf 1368199) (lf 1368199)) (node (lf 101716168335525) (lf 125356405981236) (lf 101716168335525) (lf 101716168335525)) (lf 118211393167559) (lf 122610245099679)) (node (node (lf 10134659219) (lf 3490135) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 138553901154406) (lf 12819226795) (lf 12819226795)) (lf 5436465227) (lf 130857387475110)) (node (node (lf 7969822190145161576584) (lf 1187973) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16711622809) (lf 12617996332616565440534) (lf 15906513073)) (node (node (lf 1318945) (lf 17046757502) (lf 1318945) (lf 1318945)) (lf 11732696719070832476190) (lf 68725718605909) (lf 17249067257))) (node (node (node (lf 630813) (lf 3375413) (lf 630813) (lf 630813)) (node (lf 1342104577880981547) (lf 139650460008506) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 114912455614661) (lf 1585320401457348640)) (node (node (lf 99516071190675) (lf 3375461) (lf 99516071190675) (lf 99516071190675)) (lf 3557187603) (lf 14966972615) (lf 131407411765419)) (node (node (lf 837756402579759250) (lf 14630821978) (lf 837756402579759250) (lf 837756402579759250)) (lf 94905178115550791936065562) (lf 136903762043093) (lf 17181909176)) (node (node (lf 10699336765825203077155) (lf 14630920282) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 1441185969646010416) (lf 123709890977949) (lf 3326211)))) (node (node (node (node (lf 548899) (lf 3244303) (lf 548899) (lf 548899)) (node (lf 125905692598437) (lf 117657945423896) (lf 125905692598437) (lf 125905692598437)) (lf 55531042021443) (lf 53332690034775)) (node (node (lf 1433745) (lf 3178821) (lf 1433745) (lf 1433745)) (node (lf 7315365933) (lf 119861129461846) (lf 7315365933) (lf 7315365933)) (lf 129207314784459) (lf 9445746396616225063072)) (node (node (lf 118207768879251) (lf 3375481) (lf 118207768879251) (lf 118207768879251)) (lf 101167217803412) (lf 5704933443) (lf 139104127590573)) (node (node (lf 12684894365) (lf 10201653272) (lf 12684894365) (lf 12684894365)) (lf 4094074925) (lf 9150593986187843240088) (lf 141304224522429))) (node (node (node (lf 565253) (lf 3424537) (lf 565253) (lf 565253)) (node (lf 15503532199) (lf 125355600674856) (lf 15503532199) (lf 15503532199)) (lf 8412670172895966150788) (lf 105784551419033653416149022)) (node (node (lf 1450129) (lf 3260753) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 126458870415456) (lf 7449485359) (lf 7449485359)) (lf 14027432139) (lf 1603340847750348836)) (node (node (lf 88520954929301) (lf 3383707) (lf 88520954929301) (lf 88520954929301)) (lf 31339638497305) (lf 121510599237829) (lf 140203773485263)) (node (node (lf 6375858207) (lf 15033491552) (lf 6375858207) (lf 6375858207)) (lf 1135011022429913260) (lf 122610245001371) (lf 14093884496544365527102))) (node (node (node (lf 79791760605864921497911300) (lf 3408169) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222793) (lf 138550545711156) (lf 101716705222793) (lf 101716705222793)) (lf 127008023044291) (lf 140202699579551)) (node (node (lf 1220629) (lf 3440987) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 17047568510) (lf 16040583343) (lf 16040583343)) (lf 5302214727) (lf 8121016393)) (node (node (lf 50031738707987) (lf 11275378728) (lf 50031738707987) (lf 50031738707987)) (lf 136901614182553) (lf 12617996332616565440534) (lf 130857723101360)) (node (node (lf 53328528777241) (lf 11275477032) (lf 53328528777241) (lf 53328528777241)) (lf 140200551866543) (lf 53332555767885) (lf 141304224751841))) (node (node (node (lf 1417361) (lf 3506485) (lf 1417361) (lf 1417361)) (node (lf 129205167038635) (lf 123158724870216) (lf 129205167038635) (lf 129205167038635)) (lf 114912455614601) (lf 123710025212121)) (node (node (lf 117110136283283) (lf 3408231) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 1712209) (lf 68726792429645)) (node (node (lf 1286173) (lf 15301910628) (lf 1286173) (lf 1286173)) (lf 103916399583387) (lf 123709622509721) (lf 140754200232120)) (node (node (lf 11476983971) (lf 15302008932) (lf 11476983971) (lf 11476983971)) (lf 1441184869865881632) (lf 139103053766861) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 126454038577176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 97926090784102505085681668) (lf 53332690001999)) (node (node (lf 1695879) (lf 3342661) (lf 1695879) (lf 1695879)) (node (lf 15906218155) (lf 15705227350) (lf 15906218155) (lf 15906218155)) (lf 981897982156300482) (lf 1876131)) (node (node (lf 10671546515) (lf 3473785) (lf 10671546515) (lf 10671546515)) (lf 12819308695) (lf 5839151123) (lf 69826438291503)) (node (node (lf 14832607389) (lf 12080701492) (lf 14832607389) (lf 14832607389)) (lf 8389107741) (lf 1794139) (lf 140754468700348))) (node (node (node (lf 1613957) (lf 3195163) (lf 1613957) (lf 1613957)) (node (lf 8486285992611741450374) (lf 138549740404776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 56630687899719) (lf 123710025195679)) (node (node (lf 1812111379) (lf 3424597) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 139653010145376) (lf 4228243495) (lf 4228243495)) (lf 14027432133) (lf 129757741613220)) (node (node (lf 119309428007063) (lf 3539327) (lf 119309428007063) (lf 119309428007063)) (lf 8120639529) (lf 120960776315076) (lf 9372022478413690945710)) (node (node (lf 14966595743) (lf 15436144742) (lf 14966595743) (lf 14966595743)) (lf 1564735) (lf 120960977551514) (lf 140754603065566))) (node (node (node (lf 7379454313395251101828) (lf 3260715) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 828755251310133384) (lf 117660227125306) (lf 828755251310133384) (lf 828755251310133384)) (lf 8486466154191170060422) (lf 9371954918371161129118)) (node (node (lf 29139004497941) (lf 3277149) (lf 29139004497941) (lf 29139004497941)) (lf 3288703017) (lf 7449862223) (lf 8120999977)) (node (node (lf 120407194837147) (lf 12483338298) (lf 120407194837147) (lf 120407194837147)) (lf 33539064422427) (lf 122609976533143) (lf 1007699)) (node (node (lf 123705863954585) (lf 12483436602) (lf 123705863954585) (lf 123705863954585)) (lf 1144019321196232862) (lf 68725987057693) (lf 3162371))) (node (node (node (lf 1679517) (lf 3391803) (lf 1679517) (lf 1679517)) (node (lf 837765199746654370) (lf 136352864600136) (lf 837765199746654370) (lf 837765199746654370)) (lf 972891882211819716) (lf 141302345490641)) (node (node (lf 117110136348821) (lf 3195245) (lf 117110136348821) (lf 117110136348821)) (lf 33538661834773) (lf 12396644407632502292496) (lf 16980484331)) (node (node (lf 6241361947) (lf 1917061) (lf 6241361947) (lf 6241361947)) (lf 855787295844155546) (lf 123709622493385) (lf 8523833435)) (node (node (lf 29139809902627) (lf 1917073) (lf 29139809902627) (lf 29139809902627)) (lf 5570601027) (lf 123709890928797) (lf 3178761)))) (node (node (node (node (lf 1335443) (lf 3293461) (lf 1335443) (lf 1335443)) (node (lf 56627600613411) (lf 139648178307096) (lf 56627600613411) (lf 56627600613411)) (lf 117111747289283) (lf 69825498701855)) (node (node (lf 927837191354318982) (lf 3457353) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992677) (lf 123159932829786) (lf 12684992677) (lf 12684992677)) (lf 5167996997) (lf 1925315)) (node (node (lf 7895918115861830975622) (lf 3219847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12752191638) (lf 51132995625029) (lf 16040943823)) (node (node (lf 2214846487) (lf 13422878792) (lf 2214846487) (lf 2214846487)) (lf 103916399665325) (lf 104576584825608357357961290) (lf 69827243663455))) (node (node (node (lf 319495) (lf 3277089) (lf 319495) (lf 319495)) (node (lf 3825541157) (lf 116560312827956) (lf 3825541157) (lf 3825541157)) (lf 98531217785703672605851654) (lf 140202833862863)) (node (node (lf 3422740499) (lf 3359063) (lf 3422740499) (lf 3422740499)) (node (lf 11879702695) (lf 138553766936676) (lf 11879702695) (lf 11879702695)) (lf 15906480325) (lf 16040911047)) (node (node (lf 6789122479188201341064) (lf 1106053) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416622745) (lf 990910679573102740) (lf 17248936145)) (node (node (lf 12819095703) (lf 16644104312) (lf 12819095703) (lf 12819095703)) (lf 8523341871) (lf 53332555817037) (lf 140203706269886))) (node (node (node (lf 237573) (lf 3244337) (lf 237573) (lf 237573)) (node (lf 25841543503907) (lf 126456320278586) (lf 25841543503907) (lf 25841543503907)) (lf 4899528773) (lf 53332690051153)) (node (node (lf 83417800140907063963435012) (lf 3408225) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879686313) (lf 16040730831) (lf 15906726091)) (node (node (lf 102815008776339) (lf 14228168788) (lf 102815008776339) (lf 102815008776339)) (lf 32439015923739) (lf 999917878962077846) (lf 2039929)) (node (node (lf 1008894837821472912) (lf 14228267092) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4228325409) (lf 105181121517887267174711324) (lf 3227907))) (node (node (node (lf 385041) (lf 3277119) (lf 385041) (lf 385041)) (node (lf 3288703019) (lf 119860995244116) (lf 3288703019) (lf 3288703019)) (lf 972891882211803272) (lf 141302345474209)) (node (node (lf 7822230220957885309060) (lf 3342703) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11363446580124630417428) (lf 14027448521) (lf 139104127639757)) (node (node (lf 4093878293) (lf 16912523388) (lf 4093878293) (lf 4093878293)) (lf 4094124085) (lf 119311307448473) (lf 68726792364093)) (node (node (lf 55528894308389) (lf 16912621692) (lf 55528894308389) (lf 55528894308389)) (lf 13624713411) (lf 139103053717661) (lf 3178765))))))
set_option maxRecDepth 524288 in
private def p2450276 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x87402f8003000224e41db82b70446211c3ee883702a20d6c1aa8323068a25e40168b7d12a22e8e5c482fa8573040411d894d043a0ae45c7c97916bf0d1419042b982020694092823b129a2e8c10e805f1282000449c8b7d064a2544171895502a22d7c1e68837098a26043ee880d0ec2022c48782b9171d2e8e092823b17452e9648787609747253410e8101174300b40158b9f96fa2e325cec4950b712e6e0e989690f56183431189650bc216ca5ccc71701152e5e3f98870972b193c5c9c72b013d2e465c388b4971f1fd449687a8971b25445c5c2ff171321a45c3c7eb170b24443b04b838f522e065b4876096ff1eac4c04b7d867a0c825bdc7f111752de629488ed120222e25bbc2ff16eb22ec5b9c8e510dd2dc649288b496df0d2c3b54b6d962e21b25b5c5630ab618ec31889810eee25925b4c90f16cf24bc496484b8c8a1582424c85702a51f962e0878484c71f6442982648477087409281a5020200bc016802b04c608ec3f28b5312f22d1c4a8884b10921d5c3ac82ff10de1fc445d852912ba074c4b485790eca2d063e487cf13021dc44be4b2d92aa1dd44be4849898a08745a389510296250c02f8941005a00ac0138001127221244aa8151106e0c943ee83b7079a20344c0808b03a60ae44b487a9125a1fd4433830306fa0e4c4be87cf10eb1e5c1bc87950bf613045964849968e25445b382e310ce21bc3fa87f110ea22ec0e9837f12d221241b0484b968e25445af895503a60dfc5b3896910d221bc3f587f1110a22ec1f38849805e00ac1db83bd13021f243dd87650c6a15e44b2895d0a2614a2112c941000624e40458225101e243442447e584c6087409281a50202017c4a08001127225845a9897902162d1c4128827105225443ee87e10fca20dc407884b02a2054c1718b510ef6219c3fa88751682022c15b837f06c12d065a98979000624e404482250da625640e98571168225a25a9c6d116a625c25b3cb4716a225425b2c1510ef6054a5b1c36116c31fd443a4b5f864a2d764a1893b07960f2404f4b5b8e461b1a5a8c2e306bf00b401582fe86bb25641abc44b16990be6213847e85631bf43ca4263843a04940d28101005a00ac158826306ba0d7c1ab823b16a21b444bc8b4712a20be443487eb110a0f9a5acc57d0ec92d5e3e3898096ab230c48a893296a71b5c348896c9133243444c46218a26188421e854496a30ac403080031272089442387dd10aa09925a7c50d0a512d362b2855c96971c8c3a94b498c761a32580cb0110d1215e41d87e510ae09925a3c34106412d160e98969168715b45a0c7d30ec92cfe22585710ab9098e030805f000600040a8826310762cf647d885696770b8c1c482fa967312f403d4b2b89662caa59bc5670ab52cd627482cf013d2cce3e387b69663101c597c69d00492cb614b807a8dcf1b9c5584b2b896a1e4a594c26906ed2c8e1e883cf013d2c8639487c30f6d2c06492891095ff284c06d8a4491e724044794af9819e149a373caf90dce2ada57ccb21156a2bfc57c827304ea09bc4f589af12d61ddc5808a9f092a124c2478025013e01ec0b285f116451b9e1e68af915fe2c8455a86e7164f1f0c3dc4b2195fe2be4139827504de27ac4d7896b0ee21dcc55b8a9f092a124c2478025013e01ec590816507a22c960cb837496470dd40e185b296432bfc57c827304ea27ac4d7896b0ee21dcc55b8a9f092a2c6c0128b1f82ca16ca58ec3cd06e92c5e3f788ec9617104c2924b07962222fa57fc9af12d62c1c5858ab70eee2bfa585cb07135e25ac5858ab50ee62bfe57f8a9e96172c1c57c8371162d2c1e5858b070b722a7c3bb8ab716330f343df4b0b935e27ac5858b070b722a7c3bb8ab715fa0f441ba4b0796162be4139826f160e2a7c3bb8773156e2ad437087950f6a0dd2583c9eb135e25ac2db8b1b156e1dc455a8b070be201ea585caf904e627ac4d7836f16162adc58c8ab50ee62a7c2dc8b1b8c96192404f4b1996162adc57c836b162f1f0c38e87b8962b1f6c0084b1381aa149a588c7f511652c3e3fa88bf0a892c2e57c836f04de27ac4b587710eee2ad454f83a7161d2c1e2f785b695f327ac4b58af906f22c1c5858ab70ee21ddc55a8a9f074e0e94587c5b7161b17bc03d4b0b960e2be41bc837b13d626bc4b583d1079e2bf404f86eb16122ad43b98a9f0c9216e2583caf906f20dec4f589af12d62c0455b83d1079e027c2458493160d2c261d38700960f2a7c3b98ab5074e0e9403d4b018ee22ad41d38b0095f326bc4b58af915ff059457b4af9960e06244f5896b153e2bfc3b98af8960f2c1c0b28a9f06e61ddc1e68ab6960f26bc4b58af6960b0f341b94aff953e1dcc55a8aff13d625ac0c483a500f612cc54f8773156a1ddc55b8b038f861e4a580c9eb12d61dc43bb8ab5153e0e94247807a95ff27ac4d7896b0dd61a7c350802502ca057c54f8777156e2bf6398872f013d2bee406880180d61f744004af98e022ad23ebc7d700212bde34f86a100492bd6008806b0fae24743ff4af195e2202a579c8a115e3247445547018e021bfc03d4aef89262bb632485b095d70e4c3c14ae988961562573c41314dd2b96008808b0fb6247c4064ae3901a022a570c7ed124d2b7e1a1814695bb04542ae4adb81ea14ea56cc167002601ea56bc0330192061c0b3808d00f5) (q (ReplayFast.packedGroup 6 0x2f825cccae1116d20de08081a504762ed45f58c1317d60cac19a8951129a2d1c41b87ab0fa618644b4483792a2309c49687f5116608bc4b8821d106e2dbc2bc8be112b920de49987ed11e224b43fa88dd00be00044b486190cce2dbc2e885c112ba054c2be883712b21f7421b880d1731309e3e6897c97d700ac014812d105620bc3fa87ed125a221c5f58bdf12a23064613898102960df458e895506fe2f7c4a84c27805200ac096882b0fea24b441787ed110e309c1f64c298c321eaa5f5c14b07d20fb461389810f8225f45f58383079a2552613c05f1282000449c87ab0f5218ac31182af17d12ed611d8bb5183f0ce460f4c2589d21d4a611c4471699308639987b6983f00ac0148bfc983b08bc5be4bb580be06940008939021620943ee883702a208ec0808979176a0edc1aa8bd512a20cac60c4c1b96ce237260cc02d005600a40968303181b301c4164b958f722e543dd4bb592f2017c0d280011272042c41287dd106e054c0a88961047604046068327176a1d9a60bc4c709093056165809e98270c9c3b34c118fda23825dacc0d06a600bc015832b066a25444a68bd5176a26043e087c90f6a25f44b48b37070617044ae852d181f22ec3c287f112512ed6017802b0f3a2ed45fc896912ba184c2de87ab0a5a2c46588892c981b00bc0158029025a20b441787eb0fda21a445a888711c22d444a88b4717aa0b2c6078c0d0ada159c4b4895d0b7a14b2607c35307d20e0c4be87c10f9e26041eb89690386184c59b86670b7a2572606c3410ed1302e6038884981320c43f889190ec1133626687a6980f24944344c05969e2594601c6310ab5300649288e897ff1c2c03d4bfd8ec204b448c8bfb91ca20c25fcc56716dd2e664a0893917321af25fbc4230a6d2fd63f6891297e7247441a4bf1922624544434bef8f56135c3d44bed8b760df43cb4beb86fa0e0c5ee4be98116054c4068ba1923e20da5b2c05f00022d925a4c57d0ed52bf62a1886691a71d845b487aa909f151426a87a68a871fd449687aa84772bf4092814b0202074c4b4823b109e25e45d08542909f2d245f588d3109e26025a4c759005a00ac5a48bd5130225443b882ff12fa1f3c5f44ba197422fae4be8bd98eea1dc44aa83cd13012e864a1893b109e26041e983d517272e4c04f484f8ef21ddc4aa896512ea2d742f28633092616d22a1c759005a00ac5c6831f067a2e8211dc23b024a04042a183e107ba213a5cdc3a306e9213e1db802d005600a45cd876112f22f544a8830310d21fac4278243129a2efe1a2831e97370edc016802b00522efa2a1c54303a625a457e8125029600b40158b9b12f22f644be8be517be25445f4839306052fa643787f111762f844ae8be78af21d925f2c7d312d12f8e2bc876a97c300bc0158bda97b300b401587cf11a626045ec8be112a20bfc18182e306fa255443ac943004e21d25f0c7cf17bf0d043b348d38f9e250c49d83d307aa027c31f88d29737150c0e98969024a250c49d8b9b13020f341e983d512aa027c5c9897d07061d8448889130fd61fb449188870f060f9c37682d30f961ca42808750972718fc3e288d38f6e1cbc4ba454395fa04040a5812503a625a45c98981034a018c02f8941005e00b40158939173625e45ea895117be25f41c9830310ce21a4435886f0fea1fac3f687f1125a221449388bb0f521eac1f387850a8618ac31182af0a52022c2ee880b123a234a5efc10117aa25445c98981005a00ac5ec830306fa0dfc5eec37512a92f6e285852897b321bc3f888bb10ce1fd449687cf005e00ac3d587650a8615e45ebc52912b92f561a0831e97372bf4092814b005e00ac3b0890f12221fd43f5892d116a1eac2a18529173625725e9c3830f092d263e48b4897a31d74433892f12052e4e3e58b49928624ec3dd87b90c7e19045c94afd9692071c57e8bb0979f190c24985b895fb25840d2814b0202017c0008939179e260457e810b079a20944aa87dd0ef620dc0a94bcf8ee21ddc4be89650bca18c42d94afd95fa18ec4b287bb0ee61f144be4bcb883e14da5e0c70f00f52d265a48bcb17812f362e8852c979725840e9896917962eb44c04bcb834a017c0008939077a05440858837123e20925e0cb49178225e25e4c7230f712f0611d812502022f025e3c44f0ac12bf64a1893b0c8a16cc2dc8561038a1efc20184b309c22bf424c4bc592222f0e492892297830edc016802b00520f841ee8761177f244448b87eb0fde21a44288303048625444a6833d063d2d264b08b49168a25e25dec5670ed52eee2b3876897730d043b54b998e2a2e625a7c02f00562d3a5dbc56d0fa61da25dac56d068a2d1c18f822b07ae2ece31e855a9763074c4b44baf8ae21d925d6c56d171f1f243b24b49824a0694080805f000224e40858825104e1f743f08837101e05445a48b8f12e12eae30987aa9753074c4b487ab0ac62e9e306855a971f2e3c5d0cb5312992e3e1178b7d12a20b8c5c74b9f8ac618ec2ad4b8f805a00ac1178b9e96932d244b04b7f8da225325a4c1c703a625a436789590ad6141c42389810f962d22423c94112721d8448787f5125a1eac3d484d717310ae6017802b121e24443fa87eb125a22d4294895d0ac6156c306863b16fd08ee09281a50202087411d894d108e0ae45c78759129a08745d04847929a) (ReplayFast.packedGroup 6 0x24ec1ea83cd07a6255404f863f0f961edc26f868b0b7617d45e9897c8573017c4bc802d005600a43b0891112321fac3f8886911d220c409681d312d20ae41818b5106fa0e4c4aa897d0fa221d215cc0290056017c4bc80610ec224643f88831025a074c4b489110fd622d45f0895d121e1fd44968121020224ec0138951057225c440a83b70f56183431189650bc216c43488b3112da03bc36a85390aee256240ac9431276009c18f833d129a014c36d86d712b225b42bb850705f10ae602f89790d922132030c05f12f20ce44b080610202017c15c897889ef059406642b98ec21d5c017802b0052244448c87eb0fe222d44188529025a25740e98b6b12d10186080805f12f225840308333005a00ac0148761122224643f587f110d220c418182ff025a0f743ad81d3057225a21aec7d112d1018e36886db06b9018602f897906722584080802b0052018c27b8981181204b40e381d300c113de031805f12f20ce44a88961020200bc0158029000224e43b0890f1222245c48c87f50fd61fbc3f8892d116a227c418812d038e067c0e9810b12d2209c3f0880f108e25c441a895d0a5a30145a785bb0ad625944ac86311029018e02f8979067200ac01480631302302409681d30f9625a2031c05f12f20ce44a889610202018c4a0802f005600a400089390ec2243c488891712321fd43f587ef0fe224b445a889f106204b40cf81d3021625a441188270fb21f84455880f108e25c441a895d180a15ac33a89590ac210c423284f7099b132c266483583a625a45d48563076e156c19286391069211e42383b7063e0cf45bf406192d21d845cf895d0c7600bc01580291222245c3f587ef116a227c030856b0a5a25642dd88158ac21a2c21884ef08c90d761ae89708fd300bc0158bcc873b236c092c08b0fd22052030cb9f180a257202fc101073a017c0308c13024a25440308759005a00ac01482ff0eca21a443787eb0fe220b445d812d17c225742bc8bb0824b2f7c030c759005a00ac014806112a20cac17f88690fd620b409681d31681017e080839d00be049445c8c12968b0edc61448ed87120d8a45cc8b90656254245ccb4517aa2d1c1938121066a2534117897117ca309c1db89431276009c45c89550706303c4ae857d00aa256447687f5125a30a45ab48ed91060fac16986cb04b608444b648b9876e0f344c08c29125a1fd44598be112ba15f44ac86cb109b21344b6405f873a040402f8ba70eca00b40158bff03a625a42bc895d17be25445f088b911761fbc3f888ed10de0c0c1be839306fe25f44aa8875928600bc016802710ea1e543cb818b0dda130403d86af0e1e25b25ffc02f005600a4096882b105a1fd43f588cb116a2f7c4a88c1917fe0df44be87970b7614b44ae85790bd625a44b28c2d8a26183c2d04ba7974e2f925ffc39318312e9e5d3876303a600a4015812d105e1fb4443882b0fea24b418f83b707d230a44c087c1079a25f41c18954974f074c5dc895118320e4c613439d820225841ce8ba718262e9c49d8027065625443e38bd513021de43bb895512ca25d45ae8af70c86124c0b285b8974f2e9c5ff8969183f15b43b24bff8eae00bc015802917fe159c4ae8529116a1fac41681d302592ffe3b28ba78eb21d5c5d38b41968225a25d3c93b005e00b40158029004e074c096882d105e1fac3f68869116a238417f852912a225742b38b370aba183433385bb0a6e14e41fe80ef004a1a7434b897112da2dbc366894c873b2584080839d024a304c1958ba712a22ff61db8bd4974f2d142b689690ace25743e38981064e0cac19a8951129a2e9c5a34beb916a249446f4ba7805e00ac3e6897d0ba214b445988b5116e1fd43f587ed125a237c49387a90cda1e143c0871309de0df4376874f048a0c2a5a2c3270ed50e764b08101073a2e9c2b6856712d225745a283b7005e00b4015802903a604b44168bd50fd625445eec869116a0bfc5d9c75b0a512d162b689690ace2d144ae4ba7873a1d925a2c02f005600a40e9812d105a20bc3f587ed116a221c29683e90b7617441be879712f9150e1fe8454873b04042a1839d0ec60edc18f439d92c20404017802b00520e744c087c90f8225a44be81d3025a20b441787eb0fda22d44708b45166e2f344ae4b458c1a191433385c112c90e762a181ab076e25840808941000224e41df810b17aa0c7c413832512a20d143f0821d129a203c1ce808b0fea2e9c496883712e21b0c2ae454396ae150c4ae8be5005e00ac01481d3025a20b43f588b50a5a1744613454392c204040158029166e18342a18b450259150e2a1882a96cb0e8c3cc4b2d82ca0dea43ec70500f521363498974906f1c543d34835928624ec11a8bb3013d0e76016802b00522134433824307b60c0a1acc30306ab2b843c2423b8e861ada02fc101005600a40d2823b06aa017c41b897880bf2d9441a87d910fa017c1958c1312a201865ea806113020f343e08b2c80c31dc4613405f82961d64030805f005a00ac014812d105a20bc3f587ed10d2221c17f895117aa0edc1f4837d06b225541ce8b1d0ee226021aac23b06aa307c4bc4bb58e122ffa41bc33917f90d5611d8101106e0edc5ea835512a12b86570886a86ab0edc0a5832b18320df41aa8bdc906f2ed411d81a517d620dc4c08c2b8f8e304a607c5d1181e))) (q (ReplayFast.packedGroup 6 0xd145f24c6386fa1e62630c34b0ecd317e285852698bb072c3354c27816202ac36c8c2698b717943cb4c59893216e2444c7c30f291fce3f9888898af18643d34b7996f21aba62ac3270ec1314e28a87d698a31f443c94c4f81ea0c3a626c50f0a222bd258ac7cd0ecd1f6e48f87da8fbb1f742078b149897074457dcafb0115312605880af00e201bc3918b4b188f1c443a74c4585160a1c1f74c4381ae0bf25edc0db17b531060e9866a987f0cb461ec2e306fe0bea5a5c0b1015e1f0c5a54c3b8ffe01aa355c6ab0a511f6630686130fb130e62858c3781b6149a3ecc5b113cd1f5e3ec87d6986b10dc2a24c3387261e12618c2e3185f036c17e4c2788f2276a607c08b0e32204c46c88fc9813247445043b187fe12c421743af876201d41d74c0583d20c641874bff8f2e1e542ff8bb497cb08bc12c4bdd9656125a5ecc4c100f617ec3884bd7897a10aa5e6cbcd14de15b45354bcd8ae2160c5484bb1897a10ba5d4c7270ea52e9e05680b113c627ac2b6868c972701140248561134d2e3653d86d915812e2e197804d02592d4e54e856715192cc65868a730db228c2586c6cb0d9a28924a0c55b08da158248bc5f11619240639484ff0ea523a62c2868c90d315a42ae4001800225345a982b88fdf112c2ae400180be25241a182b90002256408086cf12e20896117832080031fbc4a882b90002258402f8949044a15fc43442258fde2544000896105720894434c95d17c222d43f589110cf30cb43b042258fde254402f894900a204044348147028a0634112805f129204040288869028a03a415c867912e2227c49d8027088a2cba112c2b9065a250c0ee809b0449227e283847c8fc30b743a946798a0e1f82000c9431276040402f89490ae601444348147028a06342ae84470ab606dc04f800103ba19e416e8753059a0962434c05f0686252240ac75505861d2a3f7c05f12920d243f743db8fd6018e46f866680030ae400080630572000440a83da90a308a4190481580020c9c3f7c2b900be2524080893b004e2df43f7822f12e21b244b68211061e039c34a80248fdf08a45be47ed9202227a1edc32d12a10d7631c84470abd018e19b894c80030ae4016802b0002254403187591715018e15c800112a2018c4ae8b871661018e03182b900022544080802d00560f6c4b08761121e24443fa87eb125a21a41818b5112aa0c7c1db83cd13020e4c614835d12f90f6e15c800112a2017c4a481010ad215742ad84e7044b2e2408088e880c70ae4000895100be2524016802b00520d0c4a6806312c21d844878911122e1fd43f587ef117e24b4434885105fe0c0c3ad839312fa1f443e189691302186461487a70a8a06ac1df83db0da2135411240638572040403147e18d9211fc213896c80030ae402f8949005e00ac0008757171a1d8448887eb116a14a44ae857f12b21b3c4b8869912e906b611983208213183c3334001971a205415c805f129200043b089110fd622d45f0895d0afe2564367897105720404190822f0db62532000c05f12920404000893912c215bc2b4896912ba042418f8827076e1f8440782b9128200bc01589390ec2243c48889130fea1fac3f6892d116a221c29687e912fa1f0c4c087a90f56135c0d6866101160abc1f64b8d902a0ae402f894902020c7c1db8b8d12c21d8448889130fd61fb445a888717c2257407a8143061a071c1be83e8971b0404190831f05960ae45c6895d1722250c49d8b4f12ca15742ad864709ce027a5c6c05f1292040407a8b8d028a09241874b8d80be252408089431276009c07a81450a7615742358056902b017c19f8948857325e415c8327102a1d9a3f8c7970f2a17c438042b9857225e402f8949102a1fc25aec3470ed11fc63ac8757005e00b401588b912a20bfc43787f10eca22ec5ae48b9869a1d9a40ac81511712d762c08bd6917325e415c875700be2524017802b0ed616042c485870aea25744ac896912c214a445987f5117e22e44c0861912ea151421b869912e122e63e38978902b22e44bc42b992f20ae460982b912f22d7440a4b7f96d61e025aec32700be25245ae89610ed616042c3895d12d2309c1c98c0e96d72d9c4904b5d80be01844a4481592a20ae4193897900be25243b58575102a258215cc9790572017c4a48b41868e1d9a1acc71d16650ae64bc8be50572254402f8949168216044ae8359184d2d5e3fa892d18512d0645c876a966300bc016802b17b90d661c985d106b123a65a8895516ba0c7a1acc02d00560d6245cc05f068e252243ac619185221365aa8544908f24544614835960e1512418c92f117d0ae65ef82b9102b2d5c02f8949069a04045fe876b0b02161c4ae896917c22c4461442b992c2017c4a48243869a01862ba876a80bf017c4bc833900c2017c4bc8101005a00ac15c8759171a1d8412189810242250c49d802b0052244448c87eb0fe222d44188be1025a25740e98969102a2f641ea83d3172625f2121c759005a00ac3bc87710eee25544be896512ea2e34017802d07461d8448887eb116a23a45f0895d0bd61e6437686fd0d5e25b2112c22504850ae6030805f12f2040415c8981024200b401580290ec2244448c87eb0fe221a445a88e9124620c45f0812d12ba071c0e98969106a20544a8830316a20df41c9895512fa1f1443a48359286) (q (ReplayFast.packedGroup 6 0x112c50189e30c46144c5b987811286249a5b9c0b1015e1bb4677874e85f31b3c17c49878e261ea24a1c9151186151217cc2f913b524b61db83bd193d22fe2898c3485f302c405582f8917710c42a247ff8fa21a32050c65b00da01c4661865d0cfa02844f18ba70ac615ac4fd860913b61b543ff89ee916b22ec5b982fc8fff02c405787030ea916461de87a88143330c4f3806d00e216ec28980a113f615e42c189df0c12276c2c889ef08261494459892f125a323450187770c4632e465d4591814227ec66185790b06276c2c389cb13be279c289867d0b761ffc50186230b22036c62f88b3125e22fc2a284370d2227ca3ffccc30cfa02844fd85790cb61eec2c389cb13be1ffc1e689d68fff16ec3ff8c5f117623944378bdf13a6203e195880d86fe0b8c17e47ff81b616465ef89d288bf203c04540a193ce02843118a03198619f467040a19986279c289867d130e02842dd859114061ddc22f87611222244c4878925122a24bc45a88cd126622fc2cf87a70f5615142a482bb09aa06ac1fc808b101a247c45187ff13be17d466689fe8fff149424fc49f0909117e2c88a031986279c2dd87ff0bea277c19c89cb0b0a276c3bb851308be245446789330b421eac0a583b7065a328c4e9445f916e230c292845f0a891ffe661806d00e2250a2c8ccc300da01c42c887ff128718242bd833913951ffe19c89431395164666189e70a2616ec3b08911124a22d43ff85f513be14942048591128716146744591921e24bc45f854508621d7c2a080b1015611e42c847ff93ce144c487892f117e15144888925119a248c05089430b7627fc3b987810f0a167c2d084a102ea0a3c26783f900d61ffc450c91d11421212661c9e700da01c44f586030c0e339c2bf858113b627ec6718cc31405338e2b489e30afe276c3bb85bb0a26183c6788ce299e7022c40888fb1052041a678c933125a245449788c311ba1514230866499df1c6c4fb4ced8e062222673cce71406196c3e18ceb99ba1eda674ccc313b5339e4e589eb0b76184c63c88e311ca24d4309877719c7338c3d34ce587f21212671c7131979306e60d866699b70ccc3b04cc38d9e2d2c4f94c9191ca238a5e9c02102ca31623fac71d0f7d1fae1a3876a8f631dd45e9465b8c1a336c32d8ce30f8e27ec2dd867113d6330c64389cb011a024432985ab19221ec43da87f513fe01bc0368327067e1d844e983b512222c743f589d71246313e3ba8c328feb27fc4f18c87139601bc0368c4f121e24443fa87eb117e248c67289d3076a30cc58e877513ad339607a831f061a04041be85490eae1e12627c0b1015e262c038806f128e1d8433c874f066e274c4e78c4f063e08440868af70e21338e32d8ce199ba02c4057875299bf0f343dc4b87970e248a66ec71d13ed336e6618c91012202342f585f50ca5196e6618c910122023432c85e10cb533363b880b1015e333266bc39319b1330e6488cd713f633146614cd996d61e12661ccc319ae1d844fd4ccd8eaa1d4c37687130f022dac3d34cc3998633344ff8cd714061dc430685bb016202bc48789110fea1fac49689230f4e1e0438986ed0ea219c43ea4c75816202ac36a8c7499af32442b3876b1922159c6618a03199a27fc3b8860d0b760244046806f00da0d041da89d307261e1449087f5125a1eac1db83bd13ae1d943e986570b560dd266ac66719a71e14668cbc311bd333e1a38146999b3244048808d0bd617d432b4ccb8ace1d92664c3b70f71331e0778310998b02b405583270672272c08a8569028d330e03680710c7619143038cbf8f8631b2652c11510d132861ee8666992301c40368c91194218ec322860299433284306807100da280c65286030b5632fc4fb4cc18dca0dea65fc6f7016202bc0558cbd0e261c6c3aa89f30f1e1f344fd8cbf125a1fd448787610d921b44193832d13de273c4e9821104b532fe3d387ad0ef20edc64f4cbd816202bc3a9878b0e9d32ee05880af0f9a1d4a65cc7130f4d32de225857108f932d62b8876a9967036c17f4ca58cde19c4652876513f523c648a88f0995724d45bd8524994b280c6528cab13a532c637b8736995f036c656cb910a4d32ae648863113ce1ddc4ef850d0ce2328430685bb016202bc1968ba50fea232c49685a10f4e1eac0a58713076e0ef44eb83750f221d42652cc910c62279c4ef866f194216ec501860d0a1a02b40558ca50fea243c62a8ca7139632a608a8146994f0ce43b04ca58eee232c49685a10f56052c1db8ca38f560ef45cd89d699433244038806d0c1618c43044c9f86ea275a64ec7c10ecd324664a8c9119371a4c4fb4137827604dc0664c9193e6277c4f1860d0b76324264cc01f00421a8a64bc8c1124a241264ac69913ed0f6e1ed88b4992327bc6498c9113b5324e2858437082615145838524992302c40558c8f080a100423c4c8f816202ac048898b00e2251c22c842f08f132363e08c6d98da27da597c98b128e1a6c5974c8b93e6322636489ee990f0ce40e987610cce30466088912990b0df43c24c838ce21d9241ac83518bd320645f87f518ff23743334c7d81b6317c45a87eb18f7237c63cc1d30ccd31de487867898eb11fc4ed4c739062243a638c47d13b531be0a08317029131b605880af0e3a1bdc3a84c6b82022f52634c7130e9d319e285852498cb) (ReplayFast.packedGroup 6 0xdd26a7c51314f9353637c86fb00f5352e38087949a9309bc1b9480b9016022a6a3c29704f135162eb8d4387361e126a0c61f0f55035e06b839b05f934fe0c082fc900f01ac46c88069a7b188c69dc5130a8934e60ca86869a6f170453f4d358f0a34ce5e188c09a631dc43c147db8fb6004244ac8d91129343e687866a912724344494d2f84e60dca696c0cf05f934ae4568891923e22423b6c5890ed934a60f5821a9a4f014409f4d2583de0dca691c6930d2e09e41b94d218ee617043c04d1f8b76199a68ec05108fd248e49289230f05346e2c4876a9a331cb43df4d1789ea2bc6578808a9a2b19143df4d138d9e29a2688c51314fd343e277847c90fb1c1c43e4d0d845e0c72685c233064934262f587971a0f16cc2d882a303122cac03d417b924e23842eb817b0f09341631687aa9a07114c26d84e90e9d2cd61e58b3497471d645d14d018bfe17f403d4cff8bf217ec03d4ce78b7a184c6434c8d8c2e19ac2648544982b01dc03c83ac972b070c1eb4b93861e0c2c0c980fa96470e0c5304ad989761422438c87115b201140238b47132d2b6656c8c8d0f8e2e541e98b22920b24143ae4b23991a2b64591487195b21f1c646854110e219143dd87b717261cac591c3d5013d21c65918870979b011c60a4b2395b232343e386f70e3a22243dc8ce706d62c8c375801d17b921c656c87c7191a21c45e68cfd8e5633ee1e787b8979b26ec5e64cf5868a1d9a56cc64d164121c63e38baf10e2222437b8c8d19f233d43dd8b2107aa2b6267cc72b19ef0f4c3dc4cf58c9e193456c4cf197fe33a601980370a752eb652a8a5314b22c6e2868b0a90e3339c39587290e3a32343e3854110e22c6c32285ef0f762e4c04f81bb037e16e42b0840309312c6e43881970f8e323467387290e561c7458d80791376027c32787bb037e2eb459b8602963721c40cb82ef07592b664dd809e90e31f1c6468ce70e521cac58d854116060a8c38187090ece1d9419385750ada2b644384c6d87aa1eea56cc6450f7616cc0dd818915b12c6e1718ce890e31d7c3be8c6d0e3a21c455d872306fa104c58d8aa3155e285c28685bd01b622d42924cef85360eb2673c37d191a1f1c3db87b90c76193432787670eca159c2ba8571068a0c9c1e98ce7013e0b8c4cf89af1326268c4c7804d03a6036c0968c0d981a0bf2675c5670a7133a66738bcd008a011c4614bcd813e2c8c5e64ce79336027c671c3d5179b193c3dd4b1b8f861d9c19387650d9621c6581837d0e56256c5e6899f14162ed406d818905fa2c6c4388a6d111614342de88bd0a4d33864df809e992f06fc2b04c6d8e3a325c6368a8696372c6c2d94cdd831216da636c7230e3a31b466e86cb19c21d94565480b923a202a670ca750afa2b2a66ecac50eca1d9c2be8345166133363658aa2998b0ffc24c4cc3954e15f45364ca38066064c5da4c978e3a2aea644c75d192e1512636c7c30f8e2b42624c033006e14f25fec3b70f7d238e17182fa91870f34192465b8f821eda050c0a10f9a31b405087cd192a328a050c0a1191217844f582f9192a27cc32d85bb189216042be89cb13b610dc4ff8cc314061dc430c81d30cce238446f88e3122a249447288c3124624d42a68c33185204045fe89d2989331245018cbd8f8e1d92624c2f9192a322465e80b1015e023c048879d18921d3c3498736997b150465e89ee998733745994c578ee2315a65fc7710f0132f64f986cb1962276a644cc950cb602c4056806d00e2182c3e9868d0b06276c4f986cb13de02c4057875518931bd44fb4af79732149245bc915116d23ae48a88ea85f327dc32d89e305f22bdc2b042f993c60be44fd8c490ae2262c0488405192a1152624c9e30cb63122417c915105d275e37485b8913b245444e42f993c601b40388c8913ae0be465e8cc50c152ba62b28ae8997b196c05880ad197e1a342b78cbc997f196c33e855b022a32f665389ca85f3275c17c8a0313fe1dc405880af00da01c42dd89111226249448a892312661e043c286ed198a182c65e87510e260f643d449d785f2275c3af87d5197b196c33e8c499892156a4ebc2f9140627fc3b880b1015e023c04885bb0ec224444898925122a248c49987810f0a1bb465e837d0ea21cdc38987a9076e1ec44eb86e506e532f605880af0dda330a0bdc17b0ccd32264f1865b197e158464486bf1979330e4fb871b0ea132264f982f9011e024465e87370d26322265fc9e3189327dc57bc11b128e262c57b42f9997e0be432d87cb19d50be603680710c160be44f986990d22312217cc6c90d9e27bc4ed856505f1327e374837a98eb104c2964b4b81960dd23ffc1d30cd9028632d80b1015a01b403880a11696180c3ff86089697326c4f78c9f13f6028432d894700e2330c5a589e30ab2113c225842d18e931c63e18ba78e461eda5a5cc9f13f62e9c2fa89eb13ce183c2898cc3193627bc05080b1015632f45a5871314061ddc3d38933122a230c2a284310daa31c2661cc9f13f6326c6454cb991e62312658c0b10156262c048847d08fe107422c4b6996d21e9a64fcc9f01421d92651c0b1015e023c0488cbd19621d5264fc7cd174f196c05880a1015a01b403886070d1a1f4c4fd865b01620284056806d00e2181c34689e713fe1dcc64d89ef015616ec36a86c913b627cc23e87cb0862)))) (q (q (ReplayFast.packedGroup 6 0x319c62f85a1081e037406a8dac9b77360c6d98dbb151a2a0c5138afd147d36ee6d98d831b762a745478a410f5614346dfcda1126136ee6d98dbb15562a846deca2b15fa290a6ddc50b1b76291c56082e31b561eaa6ddc50b1b7629445228951132a1eac2de8933126222dc423888d0a4a317c2a285490b3e105420780b51b6936ee6dd87ab1b5228e26ddc2e31b73142c6d5435b8f76360c1ad8a5b14aa299c4aa899913aa297451d8a5914ae16f46c2850d1b462dc4446852518be16842cf840f01ba03546d68841106224d446e87ab0f4e199c0d084d3057636de6c881509b5b15240d288c702a20b943ef88389b47295452d8a590a1a36142de89d51332230446f89310a8a152433286670f561e9c264819f0576049440288b11076368c2d088cf116e2eb4292845b082a13d26d1c19f017a05c40a8435b9b66360c6d18a51147e29145238951132a290c52085bd0a1a36b45b8888d0a4a16842cf8415081e053c6da8545108224d43d5835b118d36d626788c71b370ba46cd4db38ef21dec5554da39b06368c5468a8315fa289a6d1c2e31b06368c5608a931542144c6d74da385c6360c6d1850d1b5236c651c8daf918e36b64988d869b57231c4984da98a1a369e1718da58eba2e5c49f4da39b062aac57e8a2a9b430b8c4634d9f8b9e367620a85249b3712143ef88a49b3329146cbca430c1e29026caca8114fe183c53e4afd877a2bf449f4d9394461b5c52e4d9197422b8a6c7cae31032037a6c6c5130a91362e19b832d144136264878b671b0f0ef43d5493f86fe24fa6c2c7790eee29626c1cd831b0a2a7c3118a909b0b184c30c8a8e9b072adc54e860f1555360613586ea9aff2acc2e08aa69afb1934327801c9af71374273847c9af335b4202855c9aef1b2454a4d7588e61d3a6b9cab70b822aaa6b8cac10dae28e26b7c77514c135b602480450ab935ae0e986689ad3139c22c4d298ee62a924e3cab11387170455249bf837a059a4ddc0990cb1195601a8033061d194632a809b0ca126de04b80930cb126ce3ba877114cd26be0e0811e935707b418549a78156015a4d1ca5b18f228224c9caad0b822a82492c98f124a264c3c0499f9336181c29b499b8a76065429b499782360c7a4c9c783071229142e08a42931f1dcc3ba8a5892cf007c4b3493b83d624ea4c5c347140d26260ff8b3a92ff0d1c50a496781de251e187830d128b0a7c10b4925924a29643b98780927f0b8c19481ff05f524f60e9833507dd24ee1498214924b296c2e08a58804b258c012491f92be249248ec97f123d24564b5891c921b25ec48a490b93062432484c9771215241e4ad8908920b254c48349039296241247dc973120523de4b788fa91cb253c47b48d992ae239246ac96711b1027e4a3809e91a3251c46a4881928a2342021c031008500e649e8038804f009c440492f806a34a202bc03100ad014e018805280ab00c402a404f814600ec027409f927e027a00ec01d013d006e00d809e8033006404f4025934e0092492c9a30049247e4e18024923b26bc0124915937e0092486c9c70049242e4dd80249213267c0124907932e0092482c98f0049240e4db802491f726cc01248f793260092472c99b004923664d5802491ab262c01248d19312009204ac0950049024e0498024809301240124047808e0092021c043004900e601c8024910324ec0124097812e0092022c045004901ae440806a8023220400847fd91021ff2410c8811041022e46c808a8ff723643fd481f91b2207a402c8fb10091f9e47d87e68fc723ec3f148af91f622ba453c8fb114d218647d88608fbf24343ef4843921a210a413c90d104d206e486881a919b247c47b48cb923e2352451c91f1145215648f88549033247c40c4853923a214a422c91d1089208e48e88229023245440848c7924a24121fdc92507f5223649288cc90ef249443b4809925e20220f3c92f03cd222e49788ca90f7222c43d4833911620ca432c8e511a1210647288c68ebb242c3ae481392121d72408c9070eb92026481875c87f722341fd42ed90ca0bb20f3c84103cd022e409808a900b2044045406b901201aa401c80300d51f9e402806a80231f9c00847e38fc600423efc7df0021340e0248d02996315f4658476d869e1db259ac04916690b6605382d883ab02940ea40e180560382071c02b01c5080e0168202821700f40854107807a041a111c03f044510fe020843e883300bc20c4417805e105a20dc02f083513d605484f4809f00a402740df8056037a6b3c77115d534a61498d2895b302c456c45438092150a5ebc03717ad2ec601b8bb088b3012422c44538092114a22bc04908ad1156024845480af010c02b45098162142207cc03301f103ee01980fa81fb00cc07e42e1815e0b820edc0ad03b5077e05681de80a7010c02941e1815a078202ac04300a9047e022811e885700dc21540ff806603fa0eec0ad03b908de0238236885f00dc217442d806e10b210dc0350435085e01a8216843300d410c4215806a0852662c4b119890ec601b83b09acb074c19583e89ac7065c3058d6180f20ed26afc4930b61357627584dd0ea5137e3a684df0ea91fc63f88a869ab7014423e492392461d826acc0510291355e17d886b922a21aa489c91512261d826aac62314fd354e21286b69247248c4884d51837a) (q (ReplayFast.packedGroup 6 0x14b42098df49c4319842908e211c472bf45084e2183fe0cbc17f886f17f638465c58df5975e29b25bbc32f01b62ddc61b4dc992660b8c6fa8a891b922a9a6facdf51c22387e6f58aa09c2f143c28887d69c231d942b886d914d937d649b87f3126221dc499886b05c60ef41bf83291aca0d8c47182fd06c20f9c0a6814f03ee07f416a826510b2207c0708dc98a1a2042678c50d0b7a2c2a0a1ca27145614342de861319e228d40a186131b0d050e4998935116e2fd464885270a4a1d8466d86650cce033c2318327140a071c5128573022a050a678ca2b0c260ef41bf87ab126e1fcc6b28a0515fb15d45ae459d9b6637d46788a9f155a29141718a2d156e0ef449f837f15fa219c5b083630b3a2022678cdf506b636cc7088e171442291c5278a430c260ef43d589370fe637242b3876919e238760e9898a99e3159c3b4832713a60fa41be8cf09c33146c3ef4e179c2237d41ad8db305c6385c70c83310dae2a8430983bd06fe1eac499893710d61fcc6ff82fa9c3336cc70c8aa1157a184c2b38d870ed224dc3f98e1b877a0dfc6b2897e9c3336cc57e8613154e159c3b483bd127e0dfc60388851aca0d1c5084e179c2237d41ad8db3145e28ac5198613077a0dfc3d589370fe6359450285691c2e28d436486991461385e5ae8a049c2b27c44da8afa9c271b6c5384e119bea0d6c6b88ccb15a5383e49e8347143d37d66fa8dae9c1b15a4704c1150ab537d66fa8dd70c2637aa6facdd71bea3822705c6910da22b1a704cdb31b0e24cc5fa8e051c05381e2df8e009c0b362c3b04e038d262b2a700c4f30cc937fe11e83e69bfb1c0c3a54dfb822a0c7a6fcc3851bef07f417d4df599960d6a6d7c69315610d6e6d7835a9be736e46c34df18a2636aa587cb0f121d37be64886649bdb1a4c5254deb8d262a926d7cdd71b5e37a63498a969b5f1a4c52586931b5e2a926f3c1970c0536be6c18db31b5d37963f188289b5f144c6d74de38ece37861a3858c9b5f0b8c6d74ddf81b616f42934ddd8eca16041de837f143a376e6148d651bb31fcc49b4dd78d262b3a6eac933126224dc43588770fe6374e17e83631aca0fa40b880b7033a372e0a980e1103620e26e3c93317ea19e26c4c2d504c703841318816975b36cc6c344cf89b614221adcd830ca236cc1a9835b099e2ab45238ac1175a2af46c389370fe60ef41bf8d65142a16044bf8768975b28bc450cd891b31133e328835306b6133c6c18db3175a22846e54dbd878a0f0c57d4d9986621d82450c8a11b0636cc6cc8ad3147236b649f8b010cf1366657e8a351b161d841de8b57121d22866c18db31141133e6c18db3099e2eb654e8a2915fa2902452c1230ccd133e6d984cf1b7a2aaa450cab715fa28b2267cdb3114236642678a4f175a28da267c3b70a2636b45288951132a30a44998931126a211c408888d1922151417482eb1b8e1f7c4528dd30b3e1994267849d0909374e6d88a4a9b8f10cc5ac8a3c9b6316ec6cd4dad876e144c1718809118e219c49887ab127e28e26d4c58116b936662898db31b3229445108951132a27441de8c29126624d449b884719221fcc2a48101063e0c9c4c5810503a619ac64683e907da0e0416a880b0cce12940c18c3a9b4b040418f4da3829e2bd26ccc5131b660b8c6cc8db09b371bdc3c94d9985c6144c6d98da498ef206c4014bad95fa2b524d1c0a9014a19aa450cab7145a2bf4522435b86b60edc6d188a11446297451d89a30dae298a4f3c88d1b5a16824d1ca5b14aa296428685bd13462dc45d6852701b6370450449a394b2296c52b860f14aa16f446f8b411345229e41d88a7090922864508d951b3237444f38d9b0ef628ac55381ff18ed366e6cc8d9b151e142c6d44d9b8a1a371c3078a991b8a28a24f3cd9b0ef62aa44f38aa49ba32ab4549860f1541366e6cc82e31ba22a3c548850d1b353746171850b1ba2183c6d28a2a9ba30b8c6d28a2c914322843bd8aa11456290c5548aa503fe279c5538c7786620dfc5d149e78cb60b3c39783d511ab279c00e801900362352450c8a118ee2a0c55e8a2f148e2a4c19882e31b9f142c63f4c7798ee289c53f8a7d147e2a242898dc49b9b0cc463f4c7798ee2a645148a8f1482370e198850d1b8531de63b8dcb9442372636b8a4c98ef142c63b8da9945637145534c7785c6142c6d48a35101231da6e3ca2d156629146e2c3311b870b8c63fc761118e2442450cc7f15062ab45238a9315420b8c28588c7114136ee20c8011112d228628582e30b7a230446f85450cca1324404881311662194292859f07e6117425184191142223a63fcc7f144e29fc53e8a3f0a26369a63fcc7f151e2904548850d05c6366e2de8d9b1b6b20244594d9b8a4e149406d8413141e37045354c7f8a1631fc5158da7148531fe2858dbb0b7a370c4a889951b362dc444688c70a4e14942d0859f05d20bac20a840f029a1f5c6da88170a8a037c41881d318fd366e4ca89510b7a142c46088df0a8a15243328667099237144598b7b111616842cf814f07f212746cd88129b8b149c29281230826281c51e858913161da26e1c5bd0a160b8c6d4881316f6142c293852501b6104c5028a251b8316245ae4dbb8a1628b46d38a449b4736ec6c18a5b14aa299c4aa899914ba28ec52c8a570b7a36143d58da30a1a24cc5b8888d108e) (ReplayFast.packedGroup 6 0x1f7c41d845f02a60ad41b4459d9016117c5718c3b1bf20e143ef840d8a22035465643858a1e103429242f982260e146c886190c1a0b8c1de837f1816167417c86d7127e1b3450d8a9910ce2b1408a8b610ac20d8c227845102961bdc3848c5885f30d4c17c4e3797ea21e217cc6fd00da01bc17c8e388b3b165c0898385077a167471b87a88a4722745fa8761137a27e454c81150ac2156c218857314ee20440168df50a4613cc12084649b23165c2ce8d86987b1334332459d926621ac6e48e2105c624dc3f9893110ee0ef41bf8e2b07ce0d8c1b088e305fa0b546c8438585c6165c4e68991146a0ef41bf83850ec21ea43d589110c3e187460388771c420bf41b1836101aa388a089cc130226167471e82e306a638ec71f860d0c321e9471b8c3d10f2221c720879706fa39161b18e43829616ca720c5f106fe35945da896315fa252a71fc1131c7a30f44998d869c7b38b40ff83531b0e183471d86fd1c6d38ee036806f014238e61d687968dfb1bf471c870f122e341a71cc6fd1a0e17c471c4e378e260d4c3ca87930be20eb471ac29b0e9938b671a83c51c5938d62cb8e348b3b16742c88933187b21ac61e459d8b22044c71b861d0c3e0ef4499886b1c4207fc2cb8e3b126e1fcc1bf83e9014a167438189b09c7724cc4358e21126221dc0fe81f705c6165c3ca837d05fa0d8c1b080d502a620ec59e89370fe60f9c16a82649c6f1e9c49b87f31c6e0f147154e398e022aea71bce3702251bf64b786fd12ed38de2cb87a71c6b24cc4988877126e1fcc7184e338ae211fa718c86b1c420b8c1de837f07ce238c17e836306c20b5416b81f701aa2122089ce310c3228a408983270ed215d4714c32b1409044e4e7894f1c62183430c8a291a0e17c42f782e306a638a43d2837f02262814605c0db1aca302c17e41138aea156c2ac8113021e059c2dc84e1080612643508d6c9c53253c4e78597139a2644718861f0c1a341c48b827d077a38a43d44e3185c60ef41bf87ab126624dc3f98d65140a0e1419387690aea389c5144385926e1fcc4988877126621ac1bf83bd132227342cb88e31c560e147144e2f8a161522716c9370fe638ae1bf81cd07d10e161c282e305020ef41b04e29926621ac71089370fe624c443b82e3077a0dfc2ce83e706c60bf40448861816e054c41d886105b1389e28588109c430b8c1c38dcb81ba0bf26c8c0d503ca21222cec9370fe624c443b893310d60b8c1de837f06c60d8417e83e7016e054c1548d90899f050c1a984cf0ef2280c51c8ad5151a2b3c2f5835b0f262b4c37e86d71581133e0a184cf0b3a372a70fc01d0032011a66eccdd1535382e17e817306c5372e51b8ad11b96382c55f4ddd816e054a6e5c6d715a1337636886db158e2ba453c459d86a616744c18a0314722a3456985eb0f2e1e4c68382a30dae2b0437e8cdd075916762ce8a89144e0cc44d089dd1b96187c30e87611a13244448d8c0710ee1fcc56bc2e3077a0dfc70f459d8b3a0ca42ce85eb0f2e1e4c1518c4906a637746c3860d1a1216cc2d88071012227ec56b86d70a7a27bc37e8cc49bbb165c3f8459d946a16746eac9331ba7362c489459d8bd631244e78d070c1a361a267c143099e2b545458ccb0b391fc649b87f3126221dc499886b05c60ef41bf8dd28b3b377454d44cf86a6133c501835b1519133e17185970b3a277c4af8a2713ba26846e5860d0c3e187430c8a7d1a0e17bc48b8dd50fe22a0c38783bd06fe388426787a9110e2214435887705fa0d8c1b080b71c4b05cc711c2b517d138861bf82e3126624c449b886b10ee1fcc70fc2fd06c60f9c6b283e9016e05c416a80e11036117a6eac327065e1da42ba8a0c8fe3277c4af8dcb0c1a186453e8d07122e17c42f787f1110e24cc6ea84cf8f2a0df414d83bd1aca1ea450687130aea2ebc3a884cf0ab1341e3cb8d070f251fc60ff895f13be21ac471837d0fe137563808a869b970b8c2cb83bd06fe0ca46ea87aa9b6702dc6e5459d86a616741adc5eb0f2e1e4c1518c491a120d6c37e870d00f633760c481930b6e14f44dfc4e3198916762f587970f260a8c1a9806d07590d6e2f587970f260a8c6248d0906b6064c03d8b2b0b6e03244df435b854617ac62485390a7a15f425f842d00f60ffc66e41439b6616740a1835b14a1387636b8a470da2370e3488a4886b728fc5228a4306b637b45234bad9c3a1d9a1adc613132a25441ad8d8705d60ba42de850d126624c449a88b7111a3244292859f0cca103c20a8413098e1f5c5bbc8ab09e90d6e3098d870a1a36aa0a1c59d02860d6c5598db3153e2a046e18a2c8b8b17146ce435b8b3a050c5408a9f0a1a28b455a835b175a387c5568afd1426036c5bb886f16f6149c2dd8d9b15612dde1718b769c3f28b449f886f16f62ac46cd85bb186e373657e8a12975b0c9c19787690aea284a5bbc2fd06fa0ac4558414385c616741ad8db3028628e45468aab0a1a2ddc6e68ad296ef2a3457e8a1f0b7a14341718db5186d050e2ce835b1b66050c5bb8bad0c261b5c70f4df98ba6173c4004dc985c637e25d6c8a102852dde6d98dc9175a184c53f8aa716ee387a708c37f05f937d60fb81fd18992dde30982e303fe37d47088b771c4538466fa86130cc2388c06d8da1105a38426fac61305c6388471181ff065e036c17f886f16f6))) (q (ReplayFast.packedGroup 6 0x18342dd82e30712306474780a313c238346758b371392033c0808c0d02553a3e62786610c32187c30683890f062d8c2ea8e0b05c63a0c3f38005007a00ec4d2883b1c1a054c4c68363025620bc43c4e0b85c60e247054e8d9ca221647454e638b2e0b8c1c48e631d03249c490886b16c22d9c4718dc905fa0d8c1b087a90f5607dc05b82b50c3e2122731c59705c60e2462787830b7617545b18e631d021eac499893110d621dc1af88e306c60d8461d81f71ca2214c745c08504c93a0662783890c1a18643308e81183330644b08e0d12913a0673d8e830ec226f273ece7d06523a02705cd45124e24844358b611c153a064d089dd12ba165c1718e811d123a1c73f4e899a8a2b8406b4e878c3a187c17183891d06249c490886b16c22d9c17e836306c21ea4742c0d11c453a0e30e861f05c60e2462787830baa2d8c400880715c623e474187a9126624c443588771ca20d8a741c2e307120ad41b086f310f221ac4c44b6385c62d8a740c9dd12ba0b8c1c48e810c3230a4499893110d6211c5e18dc905fa313c6a28e730baa31de63b80e09d03165c734860d1cff1fc43d54e7d93ba25742cb8a8906621d8473dc2e3071224444878bc3180e21dc5b38c4f1a8a0d8c3d585d50c3e394273cc9291922199a700c5d51c0139de0f2828104c939d630686191c1a28a2739c0b50a2e152211fc23f060139c630686191c1a2a62737c8071cdb23e43794e6b805600a402f81289cd328346d88a7c9ccf109c35b4e65822a0512731c2e3071227e44ee86d713da1d844888c0705fa033c29e84270db62762730c86f17f604a272fc4270a6d39764718dc91cb707dc57a4e53884214da728c2e31b920bf43f380b71076054a42bc11310ae2adc51c8c1386521744627892717ea21ac171838906a626cc3b082fd15a6036c50f8afd1c4e2a7242bc11306a626cc1de8857145a3644609832905c60e2472887ab126624c44358847178621dc17e8c4f06c6036c29081a51426152457e8a909ca30b8c1c481a90c5a0d8c548887910d60bf406d8dcc9827364451685971ca6304c4f4896905c60e2472c8e510f51396638b8ab10d322aba729ca2d0b2e26b44b489e90652394a72bc2e31cab20444934e5385c60e247278bef1ca324cc498886b178621dc7108dc9189e0d8c2ec8bad17e630ea727c2e307122014405883b1c6a313c3c185d90bb630ec5b1cdc9050a2d8c4334e3585c6249c490886b16c22eb41b14d91945a30f655986d7099d215e2e88c4f12422d9c3d5861d0c3e1ea41c482e316c20d8415a8363124e21ac45b85970fd22c4c42b89cd13222014571883b02a60374180852703ca392a42bc32910ad2fb606e830090af1eac30f87a9056a21ac2cb88e31b922eb40fb8856975b0b8c71082fd01aa054a589c5111625213e315884e92a713542a246fd8c56213441b43858c3a30f20a1c80b070a2b8a089c143022629445278a4514421bf452683bd1bda291c4a987790db228f45d787651482162430c8c29140e24d449b81d319221fcc3338bed1759254e19a8952975b2eb41f449539682281a46dc7970f2a1c3c48b46fd8ef2293c51083bd0dae1bf2450c1d3140d1bf64e989531b161d844878b670f521eac389860d0dfa1e543c98e35122d0e1661d83850fb50d6e30c8e2e8227050c1a98113156e2ad44b589eb145a1de446d8a810bd60d6c6838ab30c1a228246dcab7145a27a44b489ad0b2e05c60b8893f099f36bc556417186520dfc1de877905c6219c4378c0716c22d9c5bd888506c60d843d487ab07d20f9c0d482b509ae05c416b880b15c6049441e8c3b1742236c0ea81530c5e036c28b8c5f095214a2089c2e30286133c0898a3715aa364450e832f077a3922726cdf9186e392e28785110fb538c60f782769b2328dc1948779146e165c6c88ad1077a2bf454d8c29126624c449b88770fe638ac7184de58c1a36c62ba8e089b231de44fe89c10ec2244460383bd0563364461f4113899e0b8c0a181130eae1de451c8acf1bca287c19780db056221bc5bd8db1186d0ac617e82ff06fa07fc1588ac09bcb1de45678a391bca2b4c6e08a7b0db210e26f2c779159e28e419887611222301c49f84398d262b02089c11314720ca417184391bca287c724c37f18151fbe2858a9c887328e421c8ad3140227144c082e30fde2a742858de5143e036c1bf83b90776074c17e886710de301c4188b7b1922221462f8c8d127a174c2e7880b05ae30ea6f2ca3908722d0456947ef85c60dfc57e8a1f01b6074c17e886f17f62e2c5d78a7a887328044e2898105c6165c19887611222246c5b88c0710ee1fcc7108dc906fe30fc17e81f701aa390421c8e2b02a60d8a21cc3310ec2244460382e3140227144c0837f05fa036c06a8c3f03ee3724710890f10620ee41dd87ef0b3a2a7430b850b0a92151408384391bc9390641c883b0fbe1f9c2e783848fdf0cc43b08911180e0b8c1bf82fd01b6287c17c81150fde1b4456442f98db629ea089c11305f239046c58a349c8f04543f74e4186520be271fce3d046615843218e1e8fdf15cc3f74e3d8466114470f4e3b882614a271cc5731c1137d615a8afa8b3b1d844888b710b3936463b0890f16ce1eac30e861f0f5224446038e2110ee07dc01682e31b2200b417185cf1bea231a6c8c40d1b22143c4634d918fc6) (q (ReplayFast.packedGroup 6 0xe1c06e823f1c4109960e58bf51b32286c43586190c1a1de4171837f0652238c29182fc83971864306877905c621e40e58387034a0d8c5688a1b1532052c08a85b30b72156c2b085ef080613842b984550d3212620e5c88710f2187430f85970ef20b8c1bf832907ce0d841b182d505ae072c4de8ae31742054c5d68b751625072e2cb840d02a620ec59e8805000e09920d2c3310ec22c047104113834a044c1a989b314a2072c5228de51cc6387449b438b87161e0c14283609c3b1fcc51f8da9140e38743b34e63834a044c1a989b314a2072c51f8de5148a361c30c8ccb148138761938df1877a37326f2c1a51b87370c526419981da06626eec36106ca0bac0a94dc39c3a28824b2cdc3148d072e5108965066a37745228a07149a17441de8de5039624c26f2cc290f5637945204ddd9b16259261ec4af0a1125965228965149a0ef461e892112562d9c3f98c290f5629043068db1140e37361c18d3783a60fa24e9c9d30032007400d8904987b2914609c5d10f61259652285d1124b1d8432fc91103972f0c3d841a58226069432f8a39124a2a340e58a39124a2a346b98c4f125232444938bf5156e1d8456989651b5231e450f492598262ada32fc1a506a6044c4d9865f124930665e18c4e8cbf0ca432f49858ba234da32fc1a502260d4c4d9865f124b28b451583bd0939197e0d282e302260e241a989b30cbe2a7c1de892510ce2e5c5b08b6712560d8c3d58599189d24961de8c3d124a2a04171838906a626cc17e80cf128624845b387ab12cb332c6c14943953e0b8c1a989b3189e16ec6758d83152237c43d54925953e0b8c1c483531366171c6278927124221ac5b382fd0f56036c6e68d82922724cc42bc4371285197e0d28353022626cc1de8e0b093a25944d489e51cf61d84553865f10ce2e5c5b3892b1d061eaa32fc49d13ca26a44b28e0b0cbe0b8c1c4835311c637240fb885714223a1c3d58931178621dc4928c4f06c60d842568c1890af127442b892116ce30a457e8a8e90af127460643f79002200c44983f68fff06440a4465f85c60e241de849d12ca26a44f28a7f0ba2313c4908b6116ce0d843d487ab17de0ad430f8e4e893b17043098c4f08cb2dac3d5441b890a22a403589850021080e24e8664834b215c1018a39151a06940e5c331065e244c56941a590ae080c5468a391402260455b859705c6044c1c483531366106c70587ff15a61194433886f172e2d845fd892b06c60d846278783050a17543f3883b017a36a450f87650afa29ec026812b0252072c6ee40bd834a02f40a94465951a1ffc56983531366382c500898105c60e244718dc903ee197c490892916c232441b183611cc6119460c4e63951a244e6d48a1e8cbf0e2417182fd019e0d4c4d98e0b140227144c08c4f0b76175467585390a7a2a742c0857d0812287c53d80d1009a397428a84330cbe3724403885911c607dc171836306c23a2c72847ff97121ffc44ecb87189d1ffe1c482e305fa033c6e48a8d0dae2b041a989b31c1628044c085bb0baa244c29e880310f2109c40d83630ec229ec72880b7123206940ce80e117f60134095441b90ae080c5468a39156e165c171811307120d4c4d982f915a6106c493892112522d846488da9143e119474487fe88cb175423247ff85c621ac51c88e303ee372450089811cc6201c1b388590565119654687650afa29ec27987fe88372a3451c82f915a6165c1c483531366313c6a287830baa2274436886710de1fb44188bfb08361bc421cc439159d106e5468a01138a26044008803112636a450f876516a615f453d804d1d1e0ee41fbce8115c610d423285450d4e0fdc20d4e8f83560684095446589e210d42324e81835e185c571489d8b7628044e2898105c6238c6e482fd03ee201c067885919d614e429e8a9d0b0215f42048a1f14f603440268e5d0a2a10cc1598e6306ce197e43c889d108e119432f85449cc7069c72842f9970e313c2dd8b8907122a3436b8ac105c60bf4067853d084e0be2159c2b304c9080e42b859706a6044c4d98203145a0ef41948be993d225a44d682e307122d8c493892110d62d845b382fd06c61ea43d58bef02e602dc72c81a917d12d8e1718389189e1e0c2568b631bea05dc0c083631c530bf443588789beb17743f388d690872e2417e420390ae165c171811307120d4c4d983bd1cc6289c4e6894d1bea0c9c74087ab126624c44358bc310ee313c6a2878306c60d842ea82851006206c4218203146a38a42c0876884070ccc1014e8d80362392101c2851d1a038418081e504053a3600580b70602080e35482029d030c9c30c8a291d022eec51a4e81866639d673a8a049beb25344e682e30712382c6fa87ab126624c44358bc310ee238c17e8c4f06c60d8414081e5016e175440387e710b220ec74581529beb382c4c889cd05c60e2430f861d1bea249c490886b16c22d9c17e836306c21ea405b8e229beb1864514861d0c3e382c4c8894d139a0e2462787830baa37d43b08ccb146937d61718911121e301c43b8b6711c60d843d4828d1be9398e1a989b30652398a73ec01b121939c67388a1a9cc739f42cb82e30712382c7318e81181b382c1718389189e1e0c2ea8b63181a1eac4998931126a21ac43b8c9106be238c1b1836103ee268c60cc8071d19303662786610c32) (ReplayFast.packedGroup 6 0x73416a8ae296c716ec29c4ad78afa38b217ccab70662098c17c44398146044c56a87cd0871250e2858db11539015e51c8a03127a0fbc7078a1f038e052468d805690f3074c07047f18a1a149221cc0a314722b4c36b84388b3310cc711432f83a2060433341a58aca14da0b8c5690a71028e17181130ef2069405189ad12d227a451687cd156a0e241de83290b322a043f887ab17de1ea472c832f02e2249c490892b10d62d843f98e2106c60fa40d4887903a905c64b489e9135a313c2e381708fe30ca41c482e3126624c449b886b178621dc3f98e21189e0d8c1f485c70bb20674728459986520ef41c487790a3a1fc45f485971b0616646278927125621ac3f98dff16751fc628e8329077a0e244f489690ef20b8c3d58933126221ac5e182fd16c6033c2cb8942865f0e24171832f1cc6219c5cb8b6112560d8c62781a90b8e393a2ccc2e30b7616646758363019e38a224ec86b05f9028e3bc82e315ae1df41c480a3139a26443f88a270ba2313c4938921116e2d845b383bd093a0d8c1b087ab17de1ea40d482b50c1a2b8c5d08a2b0296289c2d985b90966182c0b78b1302a51fc60518ad7034a1de41de849d14561fc43d58c290c1a28a473a8121065637344a688850b7630623f8c51d0ef21fc4193832b1b122812051cad7071206943bc82e3181a0ef424e80a31c161744627892116c22d9c1b187ab18522fbc3d481a90c1a2fb2705c0a30ef2127419487f10f5636ce614860d1cd1028e1c482e31d060cbc3bc849d014639fa5f6ce0b1b660b8c4908b6106c20ad41b1892710d638744028ae31076395c2888e4b02a607dc5f64e838ba2398c73dcae1189d028e19780a30ef20b8c744849d12ba26847434e63865e30ba705c98d1b6226926d9c9c91b622782684cae105f9028e4ee85d101b6028a606cad7071206943bc82e30a3a3424309861f077a398c1948e0b181a249c490886b16c20bf46d983629cc7184c3bc832f181a0cbc724c92b0fe63732684c51d0ef20ef424e8d090f5538b6213853a9c4714542a24e1d805600b41804e11989e33443324db98b82313a6c4c5810ed508fe195823e95af2b5c08981a50f9a28da56bc1a5022636243e68a8b077a0ca411f8a1d15ae0ca41de823f143a1de417187ab1b722a6c6f2c34700c1371e2858544999f04542ba8cce9b8b0d1c68d4d898ef20b8c28e8dc51b8e2aa430983bd06fe0ca43d58933126224dc43588770fe6238c17e8dc906c20d8c6c383e703ee05340a78d889bab222c46e4dd3865e0a046e488009b8b14742cb83bd1b8e34243bc87ab1852183454d8dc50ef21eac30f8bef0f5227f44e0859705c60cbc1bf8d87070e221c442886b10ee0a0417e8e8506c1371e0d287cd02252b5e306861915ad37167068a1c9b2316043f54d3f8afa397a56bcdb11535253667581cb0b6522764a685b0834b044c0d2877d0fa9098e2e8889c834b36440d28dd5146a0ca413181a51baa2a24498877905c62b5c553850d118d2b5e0d282631baa28d454487791c59207e05e836284c7069469f881f146a2a9c6cc83290ef227e44de851d126e1fcc4988877126621ac1718dc9077a0dfc7158ad706c60d8447182fd011205340a781f704c5366649b87f31b0f0ef466ec37f1ac9207e0d2893317ea34fc66d851d19ba28ac49b87f3126221dc499886b0ef20b8c6c583bd06fe30fc1b1836107ce0bf4143814d029e0aa416c80e1103e218a66eccdd034934fe0d28dc70a3a165c51a8d098ef20ca43f84cdd92662fd46cc41a5834a3642621c699156130463bc8d86834b1de40d28d86975b06f4066494d837a16da43cc805107d148e33584a50ccd072e0c380c901f106960d287790c1a184c0e58ad1154e17ac2d9814b077a39c41c3c2e306fe35941b1836990ee22120e5c6190c1a06940e58cdd146d072e0e583330ec2244443b86130c1a06943bc82e306d228ac2f585b302960ef4158436983960ccc3b089110c3a187c30981a50a3a1de41de836913522794684436990ee18343bc82e30bd616cc0a582b08397069430c860d1cea072c4e48e0d13c1072e30c860d03960cc46cc861d0c3e14743bc8d0885070b8c1b441cb931a38344d241a58ef2072c5598d871502069454f850d145a1de46e241a5945a0cc454089e9135a1de42cb81a51b3224446038877077a1ea45f7837f04cb0b8c17e836306c203540d48e2283971de40e58d870c2626a44f28a2b14fe2a9c1de826483971de40e582831b0d0da61c38d3e850716ec171860d0a4628d451385b3029626444a689cd0c3a187c3bc83bd0f520a0c6e9887885070da41b18283056a37e45714b3d895a2002291c6610c1a16ec3bc82e30b66052c1de837f06c62d84441832907d10ac61bf836284cb0cc46cc8911180e1de415841cb8ef2072c1328d86881b07dc17f426585c6099451a8a270666336c06d8911180e3842132c61d0c3e1de4197826513ba26845448d0919b50a0617183871885099619783bd047f0b8c72440a381520294051866d025a20bc47041cb8ef2072c51a8a271b0e26444a689cd0ef20b8c30f861d077a1ea46c5837f081a1d844888b71180e21dc61f8e2106c2079414082b50285072e3bc8d870c1a18640e58a89141a29f408a855b0ae61b6c53441cb877a072c05480a513f219b46088d9883970b8c0e5886b04ca))))) (q (q (q (ReplayFast.packedGroup 6 0x19fc486897712de3af41938017002a004c4bd891f0cfe243432a89050662253c01880351ded19fe1938017002a004c32a89051d5e05260398033006236a42c08149028a38ec0d9867f03b925ee77f8927108e3bec4bd8f051e063bf46154f05802a004c00b83270caa3abc4824e658aea3992781c0150026005c1938655120a01cc01980310652253c7828f089dfb00540098017064e1954482831f020204544b18329129e3bf478188fa9e1300c401a82569dff3bec4bd8eff185730ac4c14f078ba2319a782c31b027e05140da858703b93bfe77d897b064e3bfa781c50b006e00c400b801500260d6c2a5896b086210dc483858308f53c063e387669dff005c00a80130caa1d9c48287d30f9a25ac76f891c9dfb00c401a8e569df70c9c77cc97712de00c401a86c912e63be44bb86d712dd3be64a78ef7845e095a77ac50b0a953bce39786490f7d068e0d081a30f55300e08a856f18053bc61658236856f2f0c44242ab856e0aac1f344cb8cda132c27a4eef881e1492776c60d0f8e1eea75ac63f1d693bae2e387730f093ba63e687649dcf14342e385269bef0e3c6fb4ee5871e0bec143c28707cd3b8e2e88c4e9dc315a429d4edf8ba23ae276ec38f05f93b6e139837a9db309cc1e7837a9daf1dc42e3862308ca3ae276ac39307cd3b4e13c83789cb707f472d4dcb8722372a5f8c76117e20fa2768c62b086a1512580c39316013b3e1c980db0ba20bf4437886b16f6249c2938757186522d606d88b518713b36162827898e71d84639854a989331244b5497792ee00dc01a86b69d97184c3bb87ab0b420edc0a5837499d3159c6744e93802e0054009856d0b0e160c4b1890312b6104c7494b758a1a036c5ba4e2b877638aa758c101022a3ac2764c779078a3502763c33316013b162868526894b128c2528c668307060c0bf8c5e9d8718d43dd4ec18712248a75fc201071e0bea624c017002a004c2dd85d11892247a2c8c7790b213af636488fa9d771b544ad4eb98ee230ca4bbc6f512ed3ade31f8b209d6b190404f4eb38202071c09f4eb19c5e258a752c72b1d49399601980311cc93abe19589029d5b161c3b54eab8b061d92754c7cf0ecd3a9e0a4814503660772752c09f0e5e25da751c929192231e2750c415081e2bd274fc4e30b6d1e2637883950f113a762b185389d3703d41864e9980ee01d43884e97887610f45724e9587520eac03d4b398f2a1e4c1d483ab1671377e2868dde9d27142c06d88b50a513a461fe84589d1f141c3474e8b86ea0a541bd4e8986ea0de41638d469d0f06dc0ed4e858eea3a0e3738a5a9cff27ac00d8019122939e617288109ceb0e6437887829cd30b944634e6186820c725bac3890b8e0bf45ba85269cbb1a6c72cc69d121110ce28a84330a95395e117834504ad394606882e705f9393e21181a49c83006c00e80448c4f189c41b4e3b806600dc29f4e358aba139c2a14e298a1a168270ec0c701f1383e3e887969c1739dc1b04b0181b6336c58082fc857305dc6fa412981b604a2014c02b00520ae41af8e61129137fe41988c89ba72484445859e9b87313c69bc87b1255053e0a7814d01c1318e6da8528985f0cac6174c0d8a16289a5e0c5e10a7118be06d8e3a873b0e743174b8b8f9e1d925a9c63d0c72387a4b2c70d17812536020803d0a9510e603588b0822724fc550405780ae29445108a45022610e44b2860d0c2618645218a41129a1ec449587f317d22d4a4a6c5bb0ba228fc2b38ceb166e2534098876a92cb0ef43bc8a4514421eac5c58a3d0db21b4c4b24be9866a37c25c5c93117861ec42e88a3f0b7634fc5238a4b0d321b34524438d8bae0e343c24b63908e22dc717812318bd23fe47f87188227015c0898a4f0f9a10e25a9cdb1140d250e2dd8c62927b28f4503898b1a3523e619a81d307d91fb629b84f387fe12c4216443980ae370a1fbc5b3070f072c29e42f9877a34da02bc0a3087228e419480568287334433440579472015c5608acf0d9a035e34c8ac880af28e417c8ad307120d4c4d98ab700ae21b4433886f172e301c3f6883117f624ac4428c4f1a8a1e0c2dd8ab70ba22a3406b8a1f0b022d8c29b80e908421a5c48540d78b762adc2e88a8d1a7e29ec2ea8389147228044e28981009a035c5a98dcd127a0ee41dd82d707ed035e2dd8ab70ba22a3469f8a7b16c6033c0e98b8a80af28e417c8ad3156e035c54685d1189e249c17183891472398c50f83531366015c306894305c6204202bc98114722cec0fb85d1189e249c45b8e21140237244e2838905c60bf406a8e4112561fcc7318a1f019e0d4c4d98e1117da07341c383e700ae0ee42c4814309e229ea1c3c9211116249c45b82d507c2050c71a84c70a1a167a06bc8f914720be4569838905c60bf40678ad714f614741a989b3140227144c08ab717d216045a98a1f0c1e186c30b80d703a60e1c2ea84f3189e334433643879ba6394457183b9070d2fa659d838905c60bf40678a39156e2d8c627892b0fe608f402b48f994720be4569838905c60bf40678ad714f614746e486a506a626cc50089c513022adc5f4858116a6287c06b80d103a62fb42ea88071cba23e428a84330a8a23045e186f30f052fb673c8c4e97d3033c1c48a39140227144c08ab716c6313c7088929125613cc2788c910fe60cbc33380571002) (q (ReplayFast.packedGroup 6 0x23e647840508f102362c4857d01fd01b605080ad13be14dc3b280b1015e023c04887c700da27bc34886930d620232036c7650fa627ac3e38a030f9a028405689df0a721dac19386e3165e2dcc03646e380e2028405689df0a6e1004352842d0ed60c9c3b287d313d61f1c50187cd0a7202c4057808f00de024465886e300da23443508711011b1cdc3a7406d93fe1dc4047808d00de01b404880c901d203bc4e589d3076a074c1c98aeb125a278e15b83e88dc702c4057808d01221bb43a789f70dc61a8446880c9018e16dc32b855a815b1d9405080b101560244038851d193627bc3ec87cd0f8e1f4c23f89ff140627ac4ed85d1015a32544f98c9313c627dc350869f11a2115478d47d9880210ba056c0b1015a023c046809100e21834787868713c627ac2ac855b0c261f6420288d5093216cc35080cb11a13c6e08d855c9e3305942db4f17880210b278ac9f70d2627ba789c4011cc92ce60378c6104362ce26d5c5131b563bda206c2e508190bb63f182ec9e231bb43a74f0f816202b430686190d0e27aa786c0f50a713a4623e8e9108fd3c2e1d183729e130c84778831e9dff0c3c18581931dfd3c161858f03873e0e8403d4eff854601ea77ec6190f4e151426a843e9df70d2c1a680529ddb159c29b4ebd8982065c03d4e198a32386275dc88d0eee167c71487ab09a6069c05b81730576201422f883b0fbe054417488c68bf73ad42fd8cff176a36de1d287948b4f169c2cf81a702ee36da75ac7970f260e9c5da4eb38e020eac3cb4eb18a0e15dc3424ea9970e1e14330c66117e13a963d48bef03460abc5714e9f929227244034e959d3e16ca5f5c0dd1c462fac62f4e939396006c00e80191205388e0e885d30ccd2ce605780ab04a9005e100801687e70fcc711401380262ce2726c0131d292d4e0098b529c83004c7204965802625926a5c0131a95341e0098d0691b7004c46d4e3d802638f270fc0131c3d38fe0098e3e812b004c04a49b7802626da049c013012501160098044812f004c04b40478026011a6b6c0131ad9012600980489af3004c6bc4d018026340243ec01310f933fe0098cfe9a9b004c6a64b9380262e4a5ffc01317fd2f660098bd8976b004c5da49178026245a03dc01300f51c0600987009613004c584495781b6074c4b18957025a39343fc804e9cf7065c0c583769ccb12fc2164e3b8eee188c3d34d278afe050264ec4b1092d31260c48166967717d46284983852609da4bdc30d06220d2c10b49778c3219924b9c7c50f2525be364869911f525ae0098047008a0b8c46188d892c707ec17282fe92bf0d143b740319cf62cea00bce7507322e8a00ac1b9023d004e0188973002e0054009895b8d3224224abc38f04020c0a4a7c43711cb144c30785448cab11542b0403192ee25bc00b8015002600c447283450ca923964bb896f002e005400986cd11c9252e2dd8c328cff19f42d946558d9224320a4c11d064904d62f28792813f18ac41b40738a26252a01ac4ef00670b4c3a7403180660054009801700e6243471d8957002a004c00b8655120a0dfc039890d12ee25bc33f8031006a0edc3b086d71236253c3f9825b006f0b4c1f34033806e00c400b8015002600cc0128135120e052404f84ff088e11e20a4c017002a004c0398e3b1219027e1e583c9013d04d600b8015002601cc48689770daa25ba019c0150026005c039890d12ee25bc75d814912be005c00a801300e6243433f8761121e20c428580330862152c4bd810112e60c7c190823508920f2c04f40338a82257c01b8033006211e423d850709fe163c09a896b027e04040888eb106b6027c30689830e560f243df494b8c461522093c1d3024d1da60e38d2680e7005c00a801300e625ac3b48ea912391da6039896b0fa601cc4b58017002a004c3b489070b061dba3b4c67f0292257c039896b1296260c00a8013002e1954482839312ee25bc20987691d26161c3ad890301b614a445e88b7172e249c18186a91acd252e00a8013002e1954482839312ee25bc3e4894b12ae0b8c749876e92970f343dc831d0f760b3475a4073802a004c00b8655120a25dc4b7814912be00cc018865d1892260c759894b1cca01cc2c4813512c6256c09f84130222327448e85d118ce22dc4938c4f11b21f1c7528cde9d6731244c1865d002a004c00b8655120a05244af867f0242036c0e98eb3063e0404093882d16e233a448e87c11d7a1da43dd85530b1933a62e88ce89d7b1da42b889af0f753ace1db83cd047e255a624c7670026005400b8c490f9a2472039c073006600c47534c49802a004c00b8655120a05244af867f0ba23ae44938929116e211c6488c49004a39944818ce99d9e1d6c61b4c49806600c430c8c3906b6199c759894a8293005c00a80130caa241475e8ce90292258c4818eed13061d9c5f1896b03a618643e6891d1892199c6688eb89ddb005c00980151d7a05244818655120a3bec7768c9d12393bb64b58017002a004c1c98c491dda313c46c89090f8e1c7466f4eed83a624a44958c910fe6359433383b71dd93bee2bc87c90ed13be61e08afa9def1ddc31187aa9d7b005c00980151df22432757c7c30f7538ee4bb896f0d921b5c4b98d0d129d30ae289860f0a9104d6039813503ba06d418f497b92ee1b244b7467f802e0054009897b123e) (ReplayFast.packedGroup 6 0x81418550138f2e1e4c808c7091c99403e1e9801aa01b17d44b9500b8e6a1ee2804c379037605a2803c3c9003540161d383a500f5400e3cb8793074e2592800c7c31ffe2ffc1d28d009fff1f0c75a4ffd879a3cfc3df8325068626ba2fdc7d10bf53fee19b8a28981f1ea45f78c0e9e1f29245428a31142e3c3c53940ab851e02aa143c28b050d3fe60b4807b03760e9413683729fef1ee43dd82c909d600627fac71f0e4200623f2c597131e1f927f9c0e91e393fc67f88a2f0da22ae27f8c6c90dae28c275ecabf0dae28da036c06d1d793bee0368efa9dff01b477f4f0580da3c122fdc06d0bf53ad60368eb4802701b40094e4d80da39325a9c06d16a5259603689649a9701b46a54d0780da341a46dc06d11b538f60368e3c9c7f01b471f401b80da006a00cc06d00310076036801c9afb01b46be4d0180da340243ec06d10f92cd60368b3499ff01b467f4d4d80da3532651c06d19452ffe0368bfe97b301b45ec4bb580da2ed248bc06d122d014e036805280ab01b402a407b80da01ea380c06d0e012c260368b089fdf1c947f6c4490d8d3fae5548ef715a93fa60368e1f0032007400d80490d8d32a61a18ca89fcf1bdc3754fe580da17b42f4807a9fa70cfc07a8fd29fc70a7c10d4fe1868637ea728c32b1ca13f7e15083109cfb01b400e8e7c99c301b4324864b19c13f760368fdd0c9e193400c4fdd80da193c326801b1afa24327edc7b91ea60c927ecc4bf098214f27ebc7d3175d3f565c08ef69e0701b47814fd39d360c3c7e8c29f1f9f065c1d94fcd85460a841894fcb8cca0cbc0384fc980da11e423b858900a53a36036801d1d193f1e2728fc58b72212c2d88fc383163dc26a8c1c31aa13f0629c853d0aee10b22f9c06d0be617dc03d4fbf8bd216da7decfbd15aa1dcc5554fbd8ee21ddc5544ce795062af45508ac119ce28527ddc3d51f7301b400d8019003a23627d9cfb30dd53ede739810701be20644124fb58e3a1bac3dc8fb38d420b1c13b4fb180da17bc2f88e4d1a953ace0368eb30f253ebe0ca830c975b07045d64fad89c2100c24b4fab82360c927d4c4531f4f008408f4fa58e6a1efa7b8c1b91ee104be0978fa3831a076a7d0c5c7197d3e7e3648a489f3b0b043a74f9b888e15627ccc3d507a6274a7cbc2d304b13e5639487b6823304640494f93924e22dc6334f918ba21864649850b0ee224cc4988935116e211c5e18c9118ce317c2a28cbf0f0a25dc20a817f087a1bc40384c9b8ea61d3427786ed193619927c7ce91049f01b41278052987b136461e4f8d80ae28ea7c5c56d0ab13e2614f83729f0f24b47c2cb6b18213e0e5b3888b0f561e9c2cf82bb09a6303a7c0c58308ed3dfe25984989efb183c3324f7b8a163de672a87809eef29740ff8a229eeb16e42d8818b02cd3dce03a860a9ee3032c0b34e4180da00647204f6f94922abc6238a16930b261454085c7153d3db61d885b90b62062c25e860a87b7074c1ed8c369ed708ac18e412781b60cac0934f6983ba077c0c6805102893d9e0c983b49ecb1c745664f63868a0dec0f782369ebb0f4c7ae4f618c9a3d7e39787b69ebb1cc43dc4f5b80da006c00e801912393d6623d847d096e10ba7abc23f14393d56204847a9ea70b3470f4f51823a156a7a7cecf141d387e0368e1e9e5301b43278d7d0036006402380450649028e17780a28c0b01b40c3807a8c03180403b860493cf144c4f34e9780823a5a1c5c7750715028e3ce80a296eb0b8c5ba4b0186722c0270ac9711c293b3e1958ece9bef0ca46fb438d8eea0e32789c7751e51189e3bb86269c630b147184b7389c22dca358c6b11e25260e0f589829cbb1a6472e4f4d88f6136c23f48fb80da006c00c801d11f5005606580149e9703a40664bcd80da2f3270fc01b1c3d3d265458ad506b62a6a7a3c4270a792e465c885249e8b17043d84c4b839a312a7a1cb7118cd3d0617d830305ce038217fc0d105fd3cfe1e6831c9e7b153479dcb5518513ce608a833f06413cde00f80f89e6b2e4c21c801f1e113cce2e88b87197d3b063ba8ec09e6323045e18c329e5f187441b4f2d81ea0d241874f2b867a0c2a794c3890f053c9e2c08f25869e1daa791c34d0ed53c861a787669e3f07ac10b4f1d8afe14e278dc0f50a793c56114831c9e1f0d242bf80f51ab10ab61f483ef055a0b62699c01f03d22e4a674c37d061933463778afa9977008407c4cb199b21ea264dccd1197d325630c850b0ba215146998cbe991f0a2414783ee991712b4253866c988f0cac6744c2783d2085a5d9c25b04b207a410d4b738806115259cc3b706492cbe0be83e894070d143b549ff8f5627ee0d5854893ef0e5c4f9c5db0f0910462ec84110a4927be2c387ea93d707bc1bd49df81b60c0a4edc1050c5a15224a9c4d712a5213e4188b67109d273e105831093972e64773492d8eea0e0c3c148d1872a0f9a371c4950b6110e618780c7172502c606d8bb2815f101422a40ad880a1162055c28907cd02860b28378812304ec07f406d93ee01b44fd86990d26322a047c17900e310e427a406f915a13d2036cf150d4a01b4038808f0afa276c78b86cb00de27ca047c6a500da02c405580710fb201bc4f986cb13b615c4047406f8d4a01b405780ab0d321a7403786c10d7e309c4e78b390ec60962037c0b1015e01bc0388cbb188d))) (q (ReplayFast.packedGroup 6 0x45de4d987850706299c75c8a3aa2eb1e141c18c33147545ce1c1839314753e4e7c987b0a2e30444720516f8fe629845668ab114662fa450c4131863a04c4192516d9c3e3904191516b89ce11528b4c0cb0089459e02b8a5aa2cb299452d85d114a9458e1de8a5ea1234244569516196ce457e8988ace8fdf1fbc54651118b2229948888a5aa2bb0ef48adca5b0c32295a8acc32d14a1455e7dc8c1120990ace1b382b306c544f63ba913ca2ab295c8a78c4ea2a72a1453e8c3514d145464d189e8a29f2a442e88a7ca29b031c022514b8ba22aba8a4ca9b1516293c5ed8a1ca28f0834883514582c2024a8a1c7bf227e16c28a0c20d061544fe2728cc4a27b0e241b3513582c244d2817c325063a40bc022513b8aba44e608d86a1008944de2d8912d0b6d38c67188324a26b1a84049513395362b1c61a8a78a2632a5c5589121185144be6ec82f8a25b06f4857512b846a0c92894d1210f55449e1de8a5ca24b13cc21684bd0b61448e1de8a64a2430ef4530511f8032059a88ec5e11761446e16e822b05a1446600d8908a2274094889855c9da70f2476951178dae28ca88ac6191561444e3218e40a1eb070c87a507f9c8241fc24986eaa223315c52b4d378eea0e0c69b8c4ea21f298c6278a4ca1df008424a90eea21b179c03d510b9516142c54d5109832a065c1885107867a0c3a882c33f061d440e0df81bb019a024a69bcd3706c144063d88a5ca1ff2ac487ec619152d43ee00e90f98036432a87bcc9902cd43d604d81bb198a16e2879cb230f0943be87785b8a1e30cdc51950ef831606ec0b350ed9e060c426afcd5f003143ae0dd85b2a1d30b3c6c08fb2a1cf2c7c86d85b0a1cb00642718f18a1c7174454350e194c629341718362a1bf10e419049499cd62522158c2e30561437602b8a6696a32d444aa4b01951a299c5288a1f15a60b8c58050db998a0ffc04b50d98ac6435286bc643003a00646b650d58ab61564720811b089a0122869c6730cea1d4285cd0b9182143461a4830ca1432d9c41887ab0eae29d48508ac2a19f35b44db50cd803a432e00c8908a19306247b850c7959e1de453050af819242ba862cd6f1599430e5328a4f127e28da860c07700f20eca85fc393148d42f61c98922a177154422950b99bb22fa285bc3cf07a2006a859d095216542d64d9877914c942ce84e8ad4a01f0f5480750b181462982857c18702cd42b602b8a64a1570b8c47640fd828a051c0c680fca1532abc52f8a4919ba285a853c05714c142962858a96a147295c2858a54a14330d454b508da11a2a0a84fc1ff146542763b88acc8dcf243c48d8b670fe61eac3738a4b1aca286284dc34b0615426656a8a9b0c322ad2847d08f1525425e55786191529424e8498a9ca12b1dc45675093956e3c1c546509195321864559508f8c322ab2846c5d11559422e1d3807aa11311cc25b842aa10f06fc0dc837aa09b006c8265085896e12f4347508387521c2c3ca50819d2a33142db48438a7a033c421507f8e3e1c84720507d98ce14942868a8e91d3141c474507b85d6202283cc5691b4603d429c84bd1a02393410683129dc315a47864da381ea3b820a6c14d1b4541de22586c6a0eb06240b5505b8c9e416a839c7c3203d416e3268e1e95ef104c57b502f821a0d427d5c3d50c821efa794c1bd06f6354414a82788e5b193439687b51e52396611a905a9afb006411a8faa8e5b1ecc326864f0e5a046c00c83d31fb51cb63d9864d0c9e1cb43dc8ba787a63fa2396c7b30e6a1cb46be8e588f6740bc3d98ba6a05f007c825902f07a60f54822502fa0961efc3628faa8f671ecc3df902f1a1641842b05071808e0c923d9c3d307aa1ecc34e8fe90d36025a837c3891e2634dc1b1506d86f60b141924b278e562c9a835c5651f3541a61158324a0cf0f4c1ea801c81f314ec4cd80f8a0cb08ac19146718cea19c429b505da096193c82e414984520522831c5bd07b53fb63998feca0c3113c024502f823a40ba82fc01d12114176825864d0031416e1928fab207505261ea8148a0b30e4c1f44b3588a22cd41e483cb1fd1415e0e98ab6a0ab1a64567505392323244335505186ae413e08d903aa09b006400e890aa097046c2b050498e4a1c9c720429d8ea61d2c14e82e0a08f0cf46865045889e114400c8048a087063c0ed4025803a006400d8024a08308d471e8560821702d4085503f8b823352721c7b106c616ec72150178706373480b8884a07b0cf47b5503b8d3a1a6c0224b93972603ec03a8216a0732f0c6905037978633a43c2503589b6114a819c57b0be614e2818c23507a60c72817c7330e6a3902816c1970a79162e4d3858b02891a0e0a2813f030a077434187b6a0571c84814c2dd0e9d32262858c8884ef1bac0f98276983733f43dc87291c811e463c8830d01e22ed21ecc6190ee21744814878507b21d84487891916ce32446508c2887b318641ec83e3183630a2814c5d10ee21864493892112522fd45b38c910ec230a41ef86668b4b171c2d24b3d8b6616c40ae848f00f505f61c98771110e249c4998ed507d2359c61982891d4a05f459e5027868e0d1402950258ace15626a4c3a51a91408e2be8a029dff0cf477f502186722862743c68f1d0e1a1280fcbff2022406a80ec57d1979406e3ca87930bfa393280cc3d31f49405e5e187e4a02b) (q (ReplayFast.packedGroup 6 0x4b5652b8a5514a6296c8b292d0981b303451452cfa59e156a969c3410d42460c784869f22994b4630c8c92a59f15645b98fc2a1970f5480790672195497e2f58d068e1b1c3492f4fc38b623f0c2dc520f85d2483a966c8531ced3dee2e88f7a9c4f389c54c52cb94b6295451d812714114b262728498a58f2ac40e98a18a58b084488352c3875248ba960c3d30f7d4afe1ea87be8923026c010849102ce16e295ec339140d4aee14f92b9831201ea424c3e707d20aa40ce8848a56f245c3c7922ea56b0cfc08f52b383b21a1a7e3c4e91f8d4a163dd82cf25094ac60da81bf028d4abe26085b0a55b2a2c54d8c39149d49ee1e891e101253ed638e86f51f6a49ec3a552ab950a452c91452a992224a9e5e19280a54b174454252a383120eca94fc3d507a64a7a950c4b30b714a7e87f90faa3e71dd48f9529d8b6614f40dd90aea537245c3858db6858f0b1c7f385a91b354a6656592978f8649e294ac3d507a643fc73e4fdb8b2614ea60dc3cd18363f6a949c01b003a23da946d28d14e147562d591d4a52314f44a3830f04123f92947d0e315994a3655c8a83233e2a4a945c2d324814a2652f8a5714a6428c61a528787aa316688f801d18b14a161ea8f5aa50724445e18acd2503431487190f290870dfc19682e3108549fe35080949d1b006474686d711ed49be00c801d24dd49f61e987f4a4f749e432485089f6b01dc03c8fb4a4f31c743db49d782ca275c05051e580ea4792937d26f1239489e53c91ed244d49de3dc90ff201d49d633392689f6b3ed403d5273953645f43d88a56a4e32474911926f8f622362936c33f128d49ae00c891e821f043c0224fb5891e3ed2934c7b114b5499e0798f1c9b971d6c6e547018e0217c45848796a4cb1ff444b52638bde40143ca4da18ef23682930c57f0a6d497e2f78792a4bb1c043cc525b865a292292cce091e7237ec321864717993ec67d88eb2a4af0df47955255831a063c186525394121ec450e525199461e4a927c51101bd3c362bf8f0ca0f7385c83d87d6a49b0d9c1dd8152a3bf16e40ca91dea4970b1c1ba52498bd62ffc6cd8793176a328c0c49247a10214f2922c01d1cfd36066a687211b01490e0a582b0a4830dfc19683e6a47f295c1718a40a47b296c1718a44a47729ac30c8a6ea47302a4052866ca46f304451d52358456387a910c5d50dde32fa626c52d0a4a037462651d98df648826dec7710c3a187c1c68dbd187647643d45233873e4502918c92d14c148be1068f2aa45b025c24c522b9ee24772914c7b114bd489e3d88a52a44b123c0ca807aa447247c2e88914a4430e7c16f826f041a0a9290fce230cca20042649213915a484a90ec16324373a2c8f752198ee2249c0be8ef9877e3be290bc86b02f93176035880111622b8c27a8c5ca42b0f2c1e48e7ca4272b8c27a81cd0cd12cf67f28b3ca4231be42478505084617a4261520f85d63a5a906c05714b9482e00c8e8c811f16ec48b85270cce199413e808ea11748046a4908aa41339343cc4dbd871a36f2903cf0324030dd41b9815d24013a0e3bc8e82a40b1bc41ca8d30a4071dc430e861f15c620042eb83970f094806137807a965f246c3f9891117860e5c597878491a3245c59e42d785ae23424f9c39b13e53c7e1498f1e9df327dc77c41838bb6060c3c251ff836206160c281da9d63178475851fd8236110c0244eff9dfe430479551fb866e0ce450251f981de14f28fbc6370b65314638185e518a12b6e2bf8adaa3eb04340224387a3de3f941c351e581ee47928f9c38905c60d828f8cfe51d2947be7f285b2a3db47a453c505f8c96192482f51eb89323c6282fc09520bd47a653485d114dd43968728b1ea3cf0f341bd50ff8c923e52803c3cb200d428687f90a0a3cb3f9429e51cf82ca473c58f51e38b6616c40ae848d00f547860b28b1f1d160dd42dc8fe5221a065c8efc4b30c1541c68e290709cfb006473e510d8bc644327c4cf89042947765b985608cab00747208654a3b714dc29e80f50b25476638b880aa3af412c8e851d59d163f9210fc1f705ca087c0f351d3892200727b9c0791ee547468e28560a39f16e42598f03239b3b4c1ba51cb909e38528e4c9f5137225d40be8acca38f0a7c1da51c58d2a1a5c02251c3803a058c2dc51c1872629328dfc61914f946f68908acea3772b4c8bc8a62a3732b3c75c8a4aa34743b414991a2a35f1f1c8d751b7956a3e1452d4b29874a2ca2889c567222546d653c8a370db22afa871d0e3156146ce55d91b194ea1b6451951af8c92192c3dc872b003946b6324919b00392c8e3f98acd156228645258b23224235928d5c351063d46a65b38831225229ec54e8ac90fde30d28d3ca3f03fe289a8d0c90f1062468453a51a594962a1c55881271431468e7818372a3432a1c5618a97233f142c61a519d89ba13ac3a8519b8f8e33f264fcecf123d16be2d78c9ea33309d41bd5197885243b28cad1171595464e0b186370b6944660b19118a3230d6c54a49bb813a26ea8c7d1370a71463611a831ca317453478451898d9a28e28c3d137210233148c2c09b215d42968528a86a2df45bc49b518386820c3c0f68946a3031b34513517fa2962a128bed14f1535452e8a58ac69d871f247614913956629dc5698a992122244c6144f859f0a1ec28bdc9b30f0945e63d88b6b0b21) (ReplayFast.packedGroup 6 0xd0443d85d122ea249c45b8db514a24374623834f143d36d64d985d122ea24ac3f98327264228ec6f8898a90f721ec54648ed903e0c9c22c92db11da2ad44b489ad13d22a0452d8ab71d0a2a441de850b0682291491e881102f923b64768a6515162b5454d90990a1630444988da10682293a476c3411c8a17441a280571b6a3e3240fc459103e2ad44b489ad13d22a0452d8ab707060ef447691b7148a48f46688db11425334619580db093b12740be48ed903e2abc55b8aad156a3a1452d8a8113d226b44b48a910a1623b4522923d1b42204449889272222027c6088aeb13ee481438b862d19a123b622c920d11da1daa6ded13116d64a02476c81f155a2abc2c486cb14dd207e40f910911da297c5638a8514920b8c7678db1142d23b6884881f11da29945458ad52246293c11f8061143923b6884881f11da299c5468a5105c63b3c6d88a1e91db442440f845910f61dac2e885710aea4c3a43dc9b314aa25744ee89a1150628fc17183bd0b66052c476906f10ee21ec37786f1126224ac6de8c10a213442496dd17f262d442640f910914ca2a2c56a8a9b2132293c96ac50b257730446d08930a213207c2cb92bb22121daa722d2bb1366295453e8a3f05c60e0c1de8c29126221dc72252bb9366299c54687ef14a20b8c2e88e551865442695185d12212162498a8db514754a8e4d98a55150629f498d83830c32175c2ea8f870de2022240fc459103e2b1c564917f22c648a44d9892116ce30a48db8a94903f11648db881ea3db3dbc186830f21824aea8dbc76b0aea483240fc597103e29944be89c113fa2a2c55f8ad51536426489190b50a1630444998931126a22dc423881110ee32446cf8f490a8a0ba41758e23020210ec21e8bd5168e1f8c3ef82cb1076200c1eb80bd0702066c1b2826108bd207e2cb89b3236e45948be908d0ba2175c2ea8a8d0c320e0c7c386f10ed602264ae89dd00d622c4403886318762fcc546917d0c32304449b87f3126a324449888771266211c1de881f08b6162496d8a0d0472074c33583eb09ea022416c481fa2fa47b48a984370eb6207c2a651b788b21dac8db920ca2c34584490520d8b663dbc187830d2306083495151b78b1244249798ac0a21347a496a4f6f8192061c07d44599ee648347e785bb0b2e3dbc22c8ab5135a27a45408a5b156e3a148db926907060ef48bc84d7124e248438b88b716c206a491e8341265506a61b188110352142c1ce4f6f8b762b1c9148927116e4c5c542910925fe3dbc96bc5751e4944262dd91090ed60c9c1a68e48a2133dcc7e787630ae215d496b445988b216ec991876b22120d049908a3aa2134c8c3b5932708b24c8c3b585591ee63f3c77d92cf08862ec423f84b90c16065488481ed12f54cb63658a52a64711642ba85710b764cb4987d30326464c3a996c4590aea15c490687631ee63f3c96b532b8eb62be418652d7861a065407d80212096046c4cb8455168e0b2c04d83d69b6b4c6c4aa89d514ae299c53290a314ba18647c890b522ea1e9c61489270e2e0f0445b88471cf22c4c3f5ce970a89116690684590b764c6c3f5876b06820d1402b90dd1f1a4b5c52b47eba41a1fac22cc5bb26361d8c6da858d265625544ea8a5714ce299452e8a090c323e4463e8459246d4cae2c685bb2636116498ad31515aa287c528932985c63b3a98ad0b525a20b8c7a7931ea5a3290498c8a4e88b33dcc7e7830d0616065407d860b003e008406384bd0972085c5a38bd504920b2c23c83d7013611626dac589262a16242dd931b1b6a1d6c17193291482291c52892d114794ca62c48f731f9e16ec186830b019e04cc0738527168e22cc45b81e91062249c02391330d3e4a02990d321264e299c53290b522ea249c45b8c471b622822993c34500ad4c8652a9313069e4c8298dd31b14a94c8e9918a5514ce299450490b522ea4c965cc8c46a6474c849918f5795aa448c7ab532385c63b3c3658a0aa63f2a6c84c8c7d14393d3e8ba89271022142c7a74db5a63636d498f91e9157d4c7e98d91e9153642646498a789c93297c5638ac9155e458c50b8e49245148362dd8767263e2ebc906532195162a345068a3f22ee0adc6c3520d86820d149068b0d25fd4c7e5a08341068a4c7602b90dd1f1a295c52a8a5b25af282430c8c7c9b6b2b5456087ef14f626cc2098db4a3d347a436592d6a6372a2c5468a7d263318647c2531794be2b1c56490971f094b6e5458a8d144e29f496d8a0ca62b299c96ad2d514b9130626084b90ea94c4e02b8a54a6231b4c5175133a13244ca987c6cb14794c3654888b514254c2e01092c90b714c2608d8f08a60f236c3868e4ca60b29ec36c8a38a60729745238ac115062ab450a9301877a08fa97fc05714bd36d66da8524a5fb16ec97dcd9b14c14be65438a9706b62ac297bc7cd2106245c8095011a0221e5a97ac3b718d521260fd8848a5e71b2c53d52f18dc616c45b992ef8d4215848258044a313462456052ed94ca2a2c56a92eb956a28745279123047d4ab69568a1ca5d3084c18752e78126025c04a8c58a5cb17842bc8536a5c745344a352e1882629ea96fc29905360c42949c01925254b763658a6aa5b7186485c4b5d8b0e2d7290bc95d13ba26845138a3f127e0ca41de9216a5b307a402352d7a11e3e128f4d1e924763e1243ac43710e9)))) (q (q (ReplayFast.packedGroup 6 0x149a906c08915662a64544850b14c64a6404482ef15a202245319217252e48327fcc0411ff13aee2868eba9f9700ac7e5501786a6405a0b6c01f02d936ae3bb8daaa43f007c98450d78c8e435a794c1c31e5141e61a490788b4b14342d250f38fa2420c67f901292af0cac4ab4ff99346487a75dc02b1d75099626b826498bb268c62e4663814a198a7e5c9a31f953e0e3bb8f829df31dc477c4ea5814e3a92605c32b181534de1718d369adf35bc879416d9ff205b237ec43d0df93ca604c8f2897d7174c5f551a380f2468a8c3c535230d43ae0e190ea97571ddc5d545a58ee616927bec5bd1ef93f163228fc49c7f08d471f52598bda499a89ec33f24b1360603a8d80a1df0b8c89e50aba1de1b8a7c0c775215510362838f8086630cc42064e3d846a38f285dc5eb0a6d42d627390ba993b1e7485a43ff87fe3272036c2a300d94a6617185d10eea395462747eb8ef24a6456943bb877607345f84663839a198c3f5461b8c364b6e0e68666a53f0efc38b87aca5132b24938c6c91581485e5448a99149a2b4c84892d4a41b022456551fd986647265e286788d0711e421884e10a96040409f868303ba06442da51718f7e0c7c395872922e146de5378a3d1b0e282a8d2c82f2349457e6d08a4a8f1b1e346a98e4c9a0f15c42ad91fd0ab121ee9828ac0811321ec04487cd25ee341c6cd85bb0bca46dc5d78cf516824c72683c0890f9a341c2f28c5b0f262ed40c485b29a0f02243e687652112457c5d791b71a0d42263e688db0e061e4c34a8917053e0a6c35b90890ea9457e43d80890f9a2d048af85f1122e2ed43ca829b0e9a137c39b8c9901320b3c166811f064946de2f785f1122e2ed43ca91a9853645863aa84df0a11457e3e68d0690f7022432d87c10f760b3c94b90ff219504f65f981528113022409e887b0ada156c722c11b238921ee722834110f537c63d882b71be144763698a3690f7391409e8693223a1f1c43d511d827a1a4c04487650aea36d4852cf8f164629949758a8a96472c8c5434db58f6e1eec87f872b1b6921ee8528a6515162ad45278ad5215a448c43d50a59c8a02246d883451f773e3c7c680a3164629527c7d0a515193916044876b0aea3e3c044813d0ed615d47dd8f010d26429459192eb14c92c8e5918a5b1c8a284a591d0a50ba245dc591892aa14b294456a8a67156e4ca450f506f985e284a7ddcc9f02793c96995837d22f539fe1088f2a98a7145c62949f18fa62f7a044c089027a19fe3498acc811302244f8834117be27bc3b591ed0cfd37ce2c38f24830b1a2c0c285b493e3022409e87d320de11645a08cf50ece0c9c3498df314be25c44da89f1150a292456488e9142d37ce5308c1f0706286452582e3185e21ac56791212391307e53486d3144d23a61de8c1e88b31f4c755408981122ad422c8ac715362b54545850b216a448c43a8a791f7602245458a9b14ca293c171845915aa426485a8df288b302241ac8acc8113022447492da811342944d98459027a1a4c0448a5b14ae299c30c913116aa4a22044c13d08b239fc34990a50b2e0d043b5858d01122ac42e889b30d2a1a5c8af8785223a49c28afc9b322c102264d98a8114fa2a345348383077a18648988875235224c43ad892111ba21dc98d838d1c020e2c044511d86fa039c1864e7f88b242948848e7f0279442652d916514ae299c8bb8619124e211c9444e7f8b2e015c73f834f0ed644246d789b30ba245dc4908b670d26457a884c38313662a0453e8a8d147e4c6c1de86190bae17540448c291f0e0a14498887723e5429622c8de3997a1f1c6f14fbb868237147c7445988b2392422c83411f1f47b4476c8ed0b65116622c8f8f1f5f295452d916514ae299c51d861918fa37145044f8f88b2015c4bf8e7f936639fc7c78faf1c8b48f47224faf8ba24c52722c38312d226b44f48a451c8a2ada7c7ca13141e287c2e893189cff2a0453e8a8d147e28341de8d871bb230a2724c34d1a35327e3498a8692ff0d3c68d4459966632f43e3872b0e5216243dd8fbb0f8e1eec59987290e562f7c807906707aa3e6473f8e9300320b8c64f413d88b22d0c4bf84591c9204f2731cbb9149d04f655f8ac719a21f4c2c1876f027a3e3a724c97f158e2afc22c87c90eca160c668c6cb14f1307e1c182e319a12f4621884ef08ed25fe22c87d3183e116472487d3068a25fc52e8a230db23aac529497f9c920d041c18775068a3ebc852897f1526291c517850b05c62f4473150a588b21f4c3b28e49068a11642c18b30a0df1f4c7618359253d23a61ac8ac2827b1f4c28388e90d0a04f423f847d07fa44727c7c7d30a0e1a343428191221a076c04d80991f1e1d543a986fb0e6d3ebe52a8a8306820d1490b8fae9c93392422c4faf951a0d645434e498fa61d9a722c3bd19a10ae61c582b906c523b62dc8f7309663f3c7d7860a88b311643e390ff16664a1422c87c70ece0d0422c8359156211643e387bb21fe2ccc395876706b223b49404db58ae219540dd81bf23ba16e2476c927116e2a1c1a383d51f32311c749481fa502249c852881088b3207c4768db508b22ad44b489ad13d22a0452d8ab7077a0e0c1a08a45247a015c668834f142536d6193917f1b62392222cc81f08b229945458ad522460d0452790ad10f708fc1a78a1c88b323b440f84591366) (q (ReplayFast.packedGroup 6 0x10ec43b8a890a1626f44fc8979157a367c46382eb05d21f5c3ef8c3b10720e0405e836504fe09841f581cd1d2d23b64af83fb149a23b45688c0d8f86420c48b9011160523b61fd895f1512298c54c850b1566293456289bd12f21df43ba8c890ba21ec43068617124e24a445b8e2719223c1c62f82eb05d2033c6068abd11da102419e8c51146a1b4c53b4c5195660cfc19e8a1b0b1e014c0e9847f09de19b2476d32b25d20ecc0c488ec981b17443d889291922249c45b89210eea367c209840f20f6205c45584f50cda074c0e880de92bf022430683fb12be2abc5428a9514be292460689bb15922e546088933108e31ac1ad4c0d950a2abc52f80890c1a2a545248c89158e1f047d88ac292bf02241fd895f14760d0452b8a5514b6428c97b8a6522ca30344dd8a6713662e545ea810106b623045b88bc31e4a231a4afc3fb18a2257a664c69325a532165b88bc3118e32149954c898ba2142c3ba87b1124e24a445b8847102232445f08f0718be25341f982eb05d2388c33387d703a6205c06f4c518112322462892f7199131464dd8b950c1a3d5c5ea81010382390426e84eb18a22a6c55a8ad522463d243bc8f3a98a32f540808e61068231442858f110a9223045e192270d961dac8f4858d0d2e04cc11b821122093c4628581010ed616242a48439118207a45e18237125a09147884f5794a2291452785d125a13226044864b0c9232249358e411c3e2d1a644c9d31f32241a4afc3fb147e257c97b8c889d1f08dc1088438991332245458a8d1502165c35292a31771257e4af8c89993e2a0a4afc0890c96192404786a5150e0f4c3ded03d25a50fee01487bd07f618d45318a891532142c30692bb15a5121e1a1906487f700a45448ab31532298c3de82ef242e142c94c8ad119c21cac3e18acb058f0b1c59342b98b06257a014c7bd005218d430682b9150a2a5452f92d515910ae63de80290c6a18cc31b860d0572295c8518fb914ce29542cb83fb0bca1f3c97d43fb854e27544aa899914ca32747478a53086e467c64486fd1182211c17282e716e224cc20887ab0782049457188a90fb6121c20583fa9d1f160c5328c9d0fa62054376876f1ace24845b39129068a1bd4287ca230d9a297215cc7bd005218d430682b90f9e17943cb82ef0f260a8c1d6818f05c61bdc8638a870a1e2a5c28588131082467c53a450f8b063a3a15cc7bd005218dc31986350c1a0b8c32e859705723d5c4f08a9d12c2269454d87791f0a0ef41bf85d90bb63044499893110d620445e188770a22143c290838b06c20c0440181e50fbd455e6178a1e9eaf142c1718f570eea204c40488c710822484498919f125a455c3769305102b1f4c2838814a60b304453d52ff985e285297ec2dd0e990ae617189dd12ba2a34545837f0ef23e141de8f87182212b44988bc310ee0ae28f4cabf158242348f44ad98ea62b643a65277a48a3a4c7678f5a80531ef40148a95150a142c52f860d24ee4aec56452959262304293bca950c9619245428aaf14be142c94c8ac70f8223ec7ae8ac2a4d70f4c4834e039872287a047c019003a023a483c7c70e561ee240fc019003a006c483408f8036247a014c7bd103e18340148a650f9a422452e808f14123704996408f94b6295452b87cd25fa31f2014c7bd1c06207c3068029011e3d5c3e68b409eaf2a6c96a8ad4811f0bbc0478cc980ae2dee3e68cf4811f3d5c55a40298f7a380c40f86490c961f1c01490890ece0d1c66440298f7a207c70180291e9e023c7d78b7a98170f4c5934b7b96624c44538408f99a22afa014c7c70c9619243068cc905c60dfc04780290b1a32f2047ca91004a283c59383b7181500a617187c70ece0c9c014845b22aa023c5568a1518fa16ec6cd8aba811f142c1bf82e32302219c437883116f632442a29151087a49ac2dd930d1b3e023a935cd9b241b1b34519518186fe0b8c617893f140945563e38cf499930b8c55a8a1d1eb60dfc605872b1991442614d87509c07207c5458e03221142263e690890ec944263e682ef20df33d402b4e039c06422465e4e039c062a0a7d7c7cd1e413d3e2c48cbc9c071f3467a91809a3f324468f481f8efa0bbc40f8c0d1f5e4422606c6490c961f1c67c8fb8903f18341718775103e3034628850b10224a644998c11156d31463be917d1f0a2a72606c77505c618342cb8a8d13ba29f4540895d1f0a30447c383bd0b7612b42eb8933126220445e188770a2e3e041c5814b187616dc5f984e302a6066c32c481f903e19243258c510f8e1c743dc8f4f1c063d3c837850b22aa2a4c49386cb10d629ac49f876d181941be3ba82e310124a64490924515d60b04376874c9e9f1dd4171877d05de41bc285917d1e9e2a42837c3830eea0b8c404929910ce41ba628c7c70e3a31443dc4e039b823ed2628c71d1eba49dc833926a903f1dd4171877d103d1fae14f86b68f7b48343de80890fd6314455e47eba41a1ef40448a6315322a2456285e506fe0b8c28587d10fd61b2c4048a7710ce141c61786850b0a286a6adc5850a0e356a3dec08915a20224531837f0eea2a2454c850b05c6202449087830f6212b44fb88111266483456287bd1c062af23dec775137a27e44bc86f1159620043de8ad30b22304438b862d0dfa2b8a3dec71d0f964a543de52eb81ba174c293526781ba) (ReplayFast.packedGroup 6 0x88c1558dd70e2a1c5c6f686190ba2142c75c8c7d124e24a445b884719222c4c4a6835b0c36268c67942ab8b1e422433f42238b1e088c6d742419d1609e2111c75f017a088c7cc875f017a163c111870d0482249c46d91ad072617443c287591d9e41ec6e28de28447163c6f6858f0446090449982ab2112375c62b911c8557236c120858f0fee24cc49387f905561b7656a86dd143d0aae30c82aa8ff3244c62b8c508fef42242c74223848224cc2c7875f017a088c7cc8a5118ae422452742238b1e0904499892711c2236c111845b2266422428587f9186a2c1c3fb47f9a1321744619869321291fde3fb85d11e0e118c33247f795aa0aae3d386932139088e46d8241124e2384443858f0ebe02f415591c30e1a452411188bd1066223c36ec5d11d9e1d646194223a29208e435282230c1a30e42dd83cd068a3cfc58f8f150d2a011a111c22320f50aae12088e1110e236c2c7875f017a40448a481d30656036c11c86a50ebe0aac45e8833025a013c3fd88f50db90aae61c85bb04721a94111860d0c322c7c34b86951215088e61c85cf17b6142c9758be103a60cac06d8d0f134600f408182ab025a22541118cb907e50aae416882b180e20c41f984191b76225c1728edd00d5088e02788950fee1fe4007843b108a200435e838f0556088a808c58f1b8a40428e1c97f202145263498a18a26732f43e38f210b1940463498a749f6332444bb4895809e499420c488f956a28740938101079a2efa27bc10d2389090642388b711b6163c3af80bd226609045228a5121120d6c52781010ba2317c06786950d2e13dc4824241a266236c2c78fb12386163c46d88950da6142c80886a52112142c423894d116e2f84194886b105e3d2484c8a1d255a452408183f301b6074c2e78419025a223c12087d705ca32ca7d8cfb11b5d225644a91c3a1122ad244ac50b20221a943af9089108e22dc2859099255a452461a83f30b9e1b7420c889511e93ec634985d11f6144ce46d858f0ebe02f43869155235a44cc8cd87c721fe3d8c92251ada3361f1c87f8f5b0c964a145995133916e3e64623907b0d263d3c85bca750da628ca83dd19b0f8e43fc7b18e92a023422442390109f631df47d8506598f2281a808cdc522653ec68598c3312422d9c62b8ace9f33466c3e390ff13a63d8e3258f5787a21eea46dcc9f0b1d1c363e088db0e1a40120e7c1cf0ccd37fe0e6866a9a1f049c6ff8e2e98d7498c3c94b5787a22d5a3eec7dd02ca3b625abc16323320264325927b168b12548e147dd8d3e49fa2c7c75f017a163c331c7cd25363ad22c7c75f017a163c33187dd13a225445248a41147e29145238a4f14a23e443b88c29076e292c2498f3b1e320594585cd6306e91f76331858f0fba2afc5458ac7013a026c3af80bd1a1e16ec8728f3b15991f762c78b450ee21f748be8c6b14f91f762c78b450ee2198c5ab850b0fba2ab4847908d186631f44938a15116e211c783928d0a8a102427f8589086211da3eec771098a027404d875f017a1f7458585bb21ca2ac479dc69f0d42025a3eec50b0ee217446198927124222dc73c8b670fb92d5e2c78b450ee2198c3af80bd15022a1c24986a10d3e025c78c81650b76358c619837512420edc5ab46638b1e1d7c05e86630cb226ec0de81c103863c9618f8f6306493c4618f8325068a08da331c58f0ebe02f433189d112a229245208a3f148a291c5278a511f221dc461483b714964784350869f1209198e2c78663157e2a2c563875f017a343c2dd8b1f159a1a8434f891c9a1f426455a8a9b263e324c628c3471a3629e2331c58f168a1dc4628866322fa31ae54a8a91152630cc49388b7188e283c1a38d1b25b9198e628858f168a1dc42858663155a423c84683db186628544938929116e211c6488f07251a151433284090b122f42331c50b0ee21d7c05e8663155e45fc6198927124222dc73c8b67109e1f767838b131852104c1df87dc8cc71dc43318ab10d3e31ac585c50b1866249c45b8c3914260d1c68d8b0b14dd198e30c85d10a161dc46198927124224a445b88471cf22d9c64887e916264a7c33286630ccd31462c78b450ee21d7c05e8a7d15022a1c34f8c5112622f0c6198c6b8b762c7c350922298a31dc461483b723c21a8448f4b4595922a3455b8ac1168a1d647678a1f068e346c9794b45951a2adc2e88c33124e22dc8498c470826257e50f89139b8a29ea2c7c75f017a466c3e390ff0b1e183432591ad13a63d6c00c88fb011e006c01288f712d6488c64992771e9e207a3eec6190ba2142c75c8927125222dc4238c911b3e3c1c5f0894d13461f7490948ed9eb6006447d808f1c3e390400e801b248a00943b8832511ee009c4408f911689163e3e3919b0f760d6485b83d121990e061c08a3b0b1e20e63498a608b1f02243198a5f14ba4cb43e985830a0e1dbc77d8e90870327c41c043fb8eea1de456a4381811218d452886370c66274c1538a411492183451f850b13a2254491b8933108e467c51e8dc5140e1de442388110a8a276c90740bd92be0fec53188ed149a2a645699091158a2a242858779077a244c60889311266211c2a2843115660d6c08089351922388c49b87f3116e165c6448ad1017a1c0c1c086970b1e0cfc784458f9566286c2c7805303a6343a1c0d307256e08443c68798817b))) (q (q (ReplayFast.packedGroup 6 0x88c3e98cf516ba2c341c0809d0a020a7427281850bc6179c886887d0eaa0a6435b840108550e0611185fb161a1a4c1c083c9200e43321c0d1e118b500a6014838098d70d145af8bcd063d2bee24c8e8b15f5316e34b869520e12d160d183e896472c440b191e12332024a588c09901362d12586c16307963a2c88691f695f701dc1da44bb8f9e179462d8c6b074e401425d8b2b0d161a148c9858703b5088e11180fb0c8a1f1c6da876493af36c455d4913879a1eea482c94719322e4a47ac0db060123c640f920b0db24a4a048c1650032033407f8193012123be4ba89b913ea2bea476c96d136227b457d48c3809201142b04849856221241b04895822a0d1c44a8dfa908b0f5c8b6482b85ba08ac12c4555a5562b1a257c5d124a6074c93a4461958e1b2c55f40fb88c2088c07d80890c8e190c1a08f050aa61daa230c0fb044620ac2aa84af215a4a046f284611f1915562aa80fb04461f345bd8baf15fa2cc4981482b844603ec04486470c8620ac76790ad1bca3e3c8b38f8d2626015c10e8a0890571f346cd89170b5236041eb87019c3e39041924555844603ec8448693095e42b42aa8dc51f75155607d90ad0446269c59185751eb112be96b90a488c3249c45b8a871562311c50c40ffa4960de207dc22308c215c43b5866301f60d04813855501fe342464c84470886012480381f306e635e46b185570b623db424c84af1c6503fe2b886950d2e35b407f8d068aab088c2b886a10d3e341c86780ff81fe32e2161c7550e960b0c1704461844603ec23088f50682487c79a81ed111e1a548c18f1f1ede2112230c66301f6088c2308ad5151a2adc52888f5143e4c9436e44618e0211843318a87159a292c558821d1431118607d86930aaa1c048da8461150a2c34541446184461a7c35084610c86191c41588c3043a491407f8914843b174410e48c38c8e190c4e980ff120920ae32386431d2603fc481446184461a7c35092f10b76358c4eb84611206087448a4701844603ec47a45558f9a1c0207dc2231e7603ec4768ace88c31a844eb8904843b4c9475c40fb96222dec111891300aa0d1464a854119ea230c3b58c99216615546f18561023a19542628f7f08720834102882b008a01dc24d848909f6478c07d84ed0b760c34389874106fa096410e8ac30b2e2b343c28bc311de24c435e87a70f52118402081af13d20efc1ce44618f4e187c3d48acd14321e14493892911e2324435e8041077e074c33680a908c2345a7bfc223068a1dac4618de31efe2ac26f1c345192a378a7bfc223068a1dac4618b11193215545bd89130ac204045438acd0ba246e48d2892692270d1442889129623088c8448345192a1a5434b888f02ca046c4cb80cd07962c44872864323bd3dee17c8a069e0b3c145a34f59a27a04541a3921f01f93cee2b88a029e0b2f345ea4edd94a61b645114ecf8c8e190c1a28a030aa63b3691a83209bd316e47bf85b29bc7190c32385531c3e2d7a2aac5710aaa02bc2028b5f0452025a6d8d20d158535e66bc8d0f83e20c92684c47b08023d6265cc6430c8e006c86b4c9587923daa628c7990986401207fc16511ea046c1e480cd06ea064c07f4b1182362c1e1e483cb1c3e0c824d1c2a30769214608a8850922715d46d88dfb0792435a47acdb1022a0d1c6fd8643200e3c22380c70118d523b611188c3868a1a7c350888f132e059408d83cb179e22565e68320911f01140238320906b15d46d881150c8602bc2ae47f99a121e12176c7710ba218643d58b1118bd088e3af80bd05da088c8cd87c721fe3d8c012422385da088c54b47bd8422426a111c2230d261a843de42ed906a2a1c41a875f017a0bb48cd87c721fe3d8c87d42ed84464bdc41a90b30a1622543fc875f017a0d4c1a082ed155e2b24563917f11850bb61a08ab1157642cc28582ef111e2b342e88f7b0f02321449388c1116e25345f08f0718be103c06780b9128e078c1764895844620d446d8895150d236e3e38c60912b20d4561822325ee20d41a587f9156242cc285888f159a174464289311129230e64288c112620d6c97a8c28912b2b3c64a86bb18ad223e5588abb2166142c5668acf0dde1bc42e8861912ea27d46428c931f22230446f929f1ff21512422c30906f120d63af80bd0d4220d43ee87c706b243fc32587f6906b088c3fc87bda5a6088c3fc869f25ee1d7c05e8835108a0f243de4845908a3fd41a5869f00324394249888f21360c3c036914d0dd60dac5ea488f908a00640b284930b7213747fa834b0d3e223c050830d0dc245343a78245168d223e422801902ca124c2dc84dd21ca3fd4184806d019a41fc3a7836b048a3982422c3cb022e2f5241acf3b1216025404988ec905b142c41a47f98ebe02f411187f90d260d041e68f3f17aa1a5434b91c5229a05948d18ecd06f51fe611186930ff120ae781807b02ba47323fcc75f017a0d0434b876b0d2a1fe42c687fb0422084c35980531e1200548e291cd239e3c0c6b4850508f11fee78287051aa51fe61a086970d2a1fe410884f789ee3c223fcc7f90e0a1a5c88286b701ce12f44db90e68ff30d342c7cf031e0a0c3410980f100f5088e1118de90b1d088e2c7822305571a4c56142238b1e36bc3af80bd04461c4c1558b190c92192c8cd87f79c3e3904461470d8c1a2c62155c8db0b1e) (ReplayFast.packedGroup 6 0x1b2453850899586412e3648aba9fb71b245614a718d9e29c25d3c2df04b60a843a7448787a6121a1d8c01b076104c634c813084d32ad45328cdd149d04c634881310e4634541ea813104d21c8c68a8fdb0bd22e9c808c645013a11448258f8a9fb709a409887231a2a19142d884f325393f4e0b08de89f7f29d47d2c6d5157509a6098864504d104c634c8691202204c47d285e10b6213cc94e87cb0f753e968088fa50e4642242f585e90b76139480881310f7e3efc7ed909d1fa60f4c7c5509d95963eec6c58b849fb740447df909b1fb53efe04d8fbea1371efc1e9822f1fd213843634fdba0221efc09884e51f8616e40dd90af044a0d0c7ed5089a02204c42d884f3253a41fe39187bea0f71a6c34e80929fa73f4c0778fdaa0bf4a743df50118c9619243918fe90d36114c66c4fbb980e2f0c6b790c3157d364e4968d9299f71f0c92447358e6a08b47dd86c692172f0c43b8aeb12130ac453241318d3204c2399c3cf23a90ec67ac8908826304c43488fa5026226fc34e869b0d22404478c905e826304c4134c90b16320f34399921d0fed04c627286490c9618d43918cfb1fd21ed4134853d0a6e164c11a813086ef1b5436b8a2484d33f942f485ab04d20b6c28483b106ed139680e84e4a0e33f0c24c8de900ee3dc2808c5e91e2d402e11686c6a00f07441f44ff981de397267dccfb1fd13fde876839f05260de27fac1d314293efe3df81bb0d3637a27ddc69b08a53d8e3918b329843259c72e44e589ca1a6427286911e02139461084f31ec63e94324864b1e2e01dc2f48fbf231e447c3b18f989f4b1a6c8924f6389e6139434e869b1e2e44942f486490c963c6404a87f698430d041a2834709ca3d8c7d2876318423e647dd864b11e13eee2728f9918420e1c3dd807900ea4a1a7d2c4e50a6e14ec07c85e90396031c7d286490c9600647dac3d322553e969858b329ec70d041a384e5079a3e943b18c211ec63e643fb4fa5a17614dc07c91d523c13e661e9900a9f173dd48e9869d245913963e384e49eff0ca45024f6b8c92192c3da8f6b22d93d66324864b00393cd600c801d008506360ee818d032214e2791cc991ee93c16074853a9d8716047914de58afa2dba6e1c4f30d621baa68cc69f23f20252272ccf509ca0d6432590ff183613941ac8635203a3ed448244e59a3219243dd83cd09c9358e1a5923289cb3464324925f0f6e13942d885b9029616ec3dd83b717be29845668a4b1b863e0268cd26b21961eec8d7864b21f130863248c2097272e4c4a34185811202840c2864b07a2058c7b18d191d861f04331837506f6379479a466382c60f44641465b8e463fa20c2c0a1011206141e686630042059432d8b2d06ea19247fb87f70f8240c43ee8341097526de34d8094922b49540ee465b81120284485801f02ca2c7c00c85b90e66124c244865b1e09242e1e78fa48cc7397404440a18112028434e86990cc6058c0e18c828cc7061433180890d321a7434d80a1136e190c44a890300320f246be49038d3a1a6c81d8915008e242c48f8095123a240c5a3821d13a526de32c89bb136e139c26e84eb02ca439436382411ee608bc1708ed3076301b43a7418581121a4434d80a10c6218cc63583b1030a114c3938cd9846a1b1a25dcd611ac647aa1d8c089014219bc25d86330d221a6434e869b0b061d943b587cf07621afc0248fe902ca3c6407f89bf093211fc77d8d60876311f423b804307623c62641c099048119f63b88cd90f4d19ce78f8378848309041bd466f8ce619dc3b244bb8cde320a050c0890d3202845e98e5c8143028425d80890d3a1a6c04b816523c22c7c2dc84e509c21b1c18a87670cfa1daa701ca8d1c062a72050c0890cc61a7434c8e5d02ca2c7c5e985b91ee6027424480a097a705945e98b1e9e6b358c2d94d6180ee3582782cf730143182c13c8197014109b6136837897a74a845e9447188e20952767c01d0036230a6f2c1ef1cc1378e1a28d0c906b2a0c5498ac1211e371a044c223106a18d404483cd1d8531ae6da8e4118d536d61a28c949b63138423b4835844600a43188f8b1fae2dcc2dc87d30ada20d405791ff0a021a32698cd4d0dd500a6111845900512d768c48ac896971b3451b4b318b06280a586c6950d2e0252048c6950d2e025a014c2230ebe0244014490596622c3453841858c6618dc478409184461f4c0488b4b120a0612586d311157106160c282230fa62c3416482cf059a2d72586c18507922c3268bc7710f562dac6984b0d961a088c3e98d170ce61d9268bc185044617ec04887d30ea61d2c15e8d171d32268c1b94d179a9a05741bd4b5d96ba0c9465cc01506f52c360c28223013217ec3e98b5d0792478408f8325058a0afc1b9837b0e9a05744d1490584462d7496983411e6a07b44824185844602445a581850c6618dc90592930d9a23ea0c2c2230fa62f7c11185fb01222d2c65c91b50fa62c3468b83b711e2140414e87130e3e13940c285bb1b6232c45674db1a36242fa6bcc6d9103d345e58687d323c2047c1928f25046e387c0ae8d250a02268c1da829b0ea932e64f7822299631dc46584c5b85c20a4414d83729697088c57dc7d319e90e06150821a8123088c2fd87d317be1d943b38693070218cc31b866f21f60f2462d8afb1696024257dcc5b0d2a059457d8f188703)) (q (ReplayFast.packedGroup 6 0x77c67d8403075e09ac238819924fd11c62728131056e086420e846b0e3a35343508d75012a14e406391aa88d73fcc93f426ba4220b6c350807b012a49640ef81988433192c32484e5056e1c7420182190bda3f9435086930b52353434f8d810dd6338470f8f3513060a4412a8e8c8433100c272864b0c9209ac10c8f5d056d086620184e50c96192410c826b9086338210cc7b519f6100c1d78131056e484438e846b08e2353403d86a104d60a94349911b043106660ad819888e30adc201853d226e03b424a927e88d70b6c350869f00f60254076853c8807192c324910d056d0ec60108fd2856f0adc1d8813108d617b47f285e90806109c20e8535214a3f7c96f84710e4644fc39486a31f86403c687447182624b043df874f21ea13fc62c440388d63f942f682b7080621f48ef440388e204c415b8adb08d617a47f285ed0762100c391872b0e5231641ea87bb0e7e11d490780ac88eb11dc23c8531228e014a201c5e90bda04c496087bf07aa31642018c9901de3fb48da83152521100e2f6849109fe2b6c2f48fe51eea059c97384031b62082423c8531220e014a238c46b1fca0ec4852446b856e0ec409885b10b6611ac2138cc5013611c48c384751932436c62481ed062111d68c385b302623c342d88cc520d60054213869d183a3fb48a18315128d11c61d885b1235a11ae15b81311e1a0ec42d985b123f2069400a846b0e461cac394909d253a11c434b8695235e48b2238c325080e07c4351446b87623c1482f42b7826211c4211841d084e0ec42728fb5056e1c8c89f872b0e5216c42dc8fc30bda447c3998fd321ea4b9c114832486d3014469342b79f6a04c42388423084e139467d83b106d216ec2f6846b25821efc1db90f5056d11ae23883690a5e17b47da91870262108c21383b109ca1efc87a81dd07a631bc62c846b08ea014427687330b5a3fb47c5831b1e950da62388fb5230e33ec8628131083a109c27283b10b6216cc662814b0136027427f906b1e3a00548a183b71c6e0da46c991e31222246c8f087f3205201d474c815b0e9e025c16982e104520c84193890b149540a621390f69b27109c8da8d930a710da61b48ab29b27362c7028911123647845e187f31b261bb43bf80371ae938de71b8ad09e3b04c42388fb5230e3c727dac13108e210741d88f05227e1cac39485b917a64462782c3b1163111c68148fb5076204c423885ed1fca17a4782887d0d2e1adc34a829925ce3f4c39484ff0e9d3f4e7e98c589e0b3c1423885bb20520ec467d84e523d21efc391920ca41f15947a8520d9596478c4888bc31ade47de55f91eb8d922b1a8f1d1e30ec147a681484710b763c142f485ed1f6a139467d83b102620edc1ea82b798b2478415b87611c0a46d48f1d25b231e443e3648a46856f2acc5268a6315a2286c88782b719b94786488891b17861fcc9298d6f04d146d61178fec9e0b11c42f485ed20520ec409891b50d2e3c1434a92e6a36b04c42bf84710bd217b48148fb50762139470691b518b20f543df87bb0e461cfc8e28732a36b13fc23f847700a211243995193880616e21b4d1c106d2286a8c7c6c919b62852814c3b108e242947f24db189fe36c27dac3b1198f1cac96047339fe22b2a238d1b5076304c41d886490c960064238872b137e1ccc7da842321023c648c7815b00f60b6c6638d748e670ec4324864b003211c43998fb59fca0b6c09884270e560f4c64c82350d8e0b4423382970e9d384602882548e67192432583b1003204c42389081019613947f991aa88e30ec4238873323f203bc7f28fdf23bd1cce27283b108e2192432580190e56183467d8fb50b7617b47f2873310fa0b6c86286b70e9e083c2778e111c0a244448c8bc3192245d48c94fb582621cac010801f23c214f4076913710fa126435b80790a0a40a410a44718c92192c1d880190e5604c423891f901de3f9429d8fdf05b6326411a91e316b538465598a4d14c6384456844718c92192c1d880191f6a3f9416d801f00421cac09884e51e0a32641e991ab206208d45ad914d06a20b4429d892f08e146ae1e991aaa3c711b43a74fb58762192432580190a7a031c7da8c98a3c3008467d81651e320f3c1ba8d610931477e10986b6a3a70f4c11883248763192c32483b1161a04c42728645159646247f891cf135e46c28e7c34300a220aa8d5d1b12355331e15182a1198d47160288e909fbf01b47ef4f058afe3c128e1c09b09263dd28dac3f702613b065638a491d82297a8d8c3d320d138de71b8a4e880713842018de8a35f01dc246809302cd0fde93083f6a35b44fc58c51a5a41239347ef44a98952128c33251938cca2ad28c4c69b0d3a02528b6c93f14692d5e5ab8e7ca2cf1b8c89a85b2a29329cc36a8ab8a27b0b7c3a7511d8d962ab2866c75b06c504c627290cd0262447489e8ac4a1af13cc21686eb096e435a89eca770d9644ce3498abca23b433488e912b8d2629c288ed0cd026229cc36a8693157144363ee87f6a1f31bac148874ea1af0af43a748439f72210c4e950cf867e0c7a866c4e5159604c456190c38d9e29d21b4ca4d21c20da46b250a5879a429285dc2df041a096a856d0c5159a45d44938bf50ec2496c367832d1479429658c8e8b0e561ca484ec1630fed242e485877f07cd24264848a4e9c6f242471b867894e3) (ReplayFast.packedGroup 6 0xf548b849b7936e1b246539293142a0f542d549b791f6329c1ea85ab142d25be557895b8d922ab2497c7dd0e7e1ccc09892a8921704c4953447188e24b12421c73f02621ccc0cf890b24e6249c3918bf50ec20c9c19b88431451242e14b87330e7e04c43ee928f0d221c8c0cf81312502249c45b8bf518be1d84067832710863814483c69d128d210e3df83d5044a426c7e147dd8e662b3239fc4bb033e2c641e687290fee198c0b181f306f51cd610886b68e6712ec0cf8eaf1642432a324c5cf1875191614982788b5b0f443df41df8032387c0ef45ab8222433a2d4c041007a3bd44d2458b94ee104c55e44e595022b9c55644bb833e331a23bc3831c8511c685785b283bf0c7495a8324833f04c4324864b033e3d6400c801b03be256c04441df8c9619240cf801b1eb2006444080270072491432280250262023c3068ce103be23ec2388f5b0fee3ee413dc27b191111c60cf86490c96077c47d8ce100363d6400c8881004e00e49228645004a04c4047860d0fee3ee460689d304f70b8c5f58679065a0dfc488890f1232246c1dd8ec716e2301c4188c910fe60bf47178dc701aa10f4679810707722094772827a88d7274c5be920a83bf067c7ac864b0c92006400d895a833f067c0ef8131058f1a6404442b7807a33ca135c6c91505077e098864503be09ac0cf87dd017a0f4c15b8a9514ae45f454d877523fa2904368903d14510ade098864503be09ac306819f0fba02f415b83d3058e11ac3b086d1065a11dc895446b82621834322819f0fba077c05e826b056e0f4c163846b1222243c5e188311c5e040436486d108e2304c3498abe88e346c4516446b8d921a4c52e42c7955e297c2aa8ac722fe249c3ba8c8723fa22dc4238bf5142e292462f8e2f0ec211c419f903d019e04042c542b782621834322819f0fba02f41e98a81150a1b3c36486d114d22a0c51386f5239e40f48158a0d147e13bc66d81d320a509ae0cf87310f860b1a0efc699033f1924098872b033e022448387c705960b043b286c715b211b45d4419f8c8a1834098826b08d6067c05e81df1522302c8be9273190e249c5078bf50ec20cdc8e78a2883bf04c40cf860d1816077c15b8a8688ef329c23b84bb1912288c8e78a08897728dc8e78a1c88ef28b48e78a1288e3329c19b8a17239e28c215bc2ef156229846448acc83bf04c4605826b0c8a067c05e872b150e077c7028761064e3dac67b41df92222f0c5588a6114963b8c566419f9596191454b846b0c8a09ac395819f08e2077c15b8ff083bf11c4586419f8c9619240cf8e050ec20c9c7b58c1a833f04c43068a870a1611ac22d82a71222243c48c8b71106232446e38e2f129a454455881df0ba23c1c33286670952132427a819f15e1077e0ef8acc88d709ac098864508ee02f42358a95094b1b3c535446b82621834322826b08d6303423b80bd150e124486182ef158e322452f4491955e1b3c537447795960f3c098864504d6183423a91a10ec20c9c23b8b2d161911de1628f3e88eb29c48a4446b8c8a09ac098846b017a11d494790ac88eb1cac32487c315b20b04593446b9596192423586450e5611d415b8e0488eb04c4306864504d6468215bc22b1ff9077e1e781df1ffd09ae34881310c8a18341358c0d056e1a744db8471150e2b2c11a903116b60c9c21887611222243c5e188311b8e49ca238c72b079e05945968375057a3c0c282874f00da12d478c42b78c92191439a82b7157a0b467098a2e856f0ddc565426b8c920adc34e89b708d609ac5308abb1596292c6d68a3284d71a7439582dd045a402c168825508de0f4c88d826b0e9d0b46395892f04360b4415087b50e9911ae0108131079e059459384bb01fd0ade09886450c921a7439a82b707a62c9c56592831c090ade1e782350d3640ba14bc131150d09ee6fc8801094a1992135c29704f5077e48b85ab165106665408c5f152104c609881990c6a1f2c7584199856e1c74350869f033211ac0ef8093226a03bc06681bf0f7d077e238846b02620adc38e84e504d63f942f68d4d08ee1a842dd81df19f639f47ad8f351f721ec44938bf50ec20c9c19b90bb241511ae15b871d03324afc15b84e5026206640ef826b08d633ec38e8fe50bda353423b86a10b7611d473e447789fe124c87c447593a64724937426b856e066438e916703be2bbc09884751e1a3a4c6af801b0dc6139473e8e410092212c0128cfb1eb6220401c8027248a0ce413581d30ec2244448d8bc30fe611dc7dc926f125a0e346e685d5191e20041dc8e8088ef0adc0cc81df15de42742d94475856e2bbc0ef81990e3a459c4e98cfb1eb6139473e85b3029619e4488887708e23ee45fe8f8088e30adc0cc846ba14a2cf20efc19924fa0ada0ccc64b0c92191430684e502620adc38e819903be33847ac8fe91c82491400d8f351ad209ac74980f50afe06340a0426b80363cd47f488fb0672074c3b08919192219ac2778479084e1b24949421985a60fba0efc2b70432066409884e5056e484438e86a103be109c20e809501de1a6429c847304d6056c2db86df2056100e7f88abd158a0b6e3668a3484d7353403d82db1ae9077e3508d1883330adc0ef819904333f942d48d8083bf04c410c841d084e13943258649056e338400c801b12de4a4a0ccc64b02620adc10c841d08d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ee42b38b151e0216ec4f89047045e089441583b7037e1a6481d810107ae412487286c71b0610c44e38a9b1fd62d542a640cb86822c547808bb90b7627c4348889b135e04cc1128b57019640ea099c89b030a0d045dc918302660c845ea89bb046a06ec1eb49bb913606141a085bb06422f5411a8b950b6526be4f88341162a226c0c28f01177216ec34891ed16ae26ec4d785530c8e38fc19049bb93e216ec1a08b15113606148f685b2818f251c0638b92935f0d044dd8b951cc22f5411992e3004226ba5abc2250b6616dc2a984e30f152cde5468927125222dc64885250cda098c2778cb696631a645664b2d950213942924673831619ca594ca910a162a0257bca9b1526453c53e8a6b15ee49ca586c61918522d546e34aed84c6299c8498b990f611fbe3f7808f0cc72bb43318a7c95e33b9c2948aef94f2104c55f4aed8cc634424dbca0f18f22a42497c09d05c1243631e856d0ab5242e299910292133a2c7b383748363063c0d881dc91eb159c5014649a28201ea2e9c5671c6a2cda07cc53b01f2031c0108b3722d61572058cac101621b5456940b188b6098c5468ac1116e02c455b88f503fe07ec1008a3912122a3450089c513021fbc70b8a030aea287c06d8c750ba6192247ac8b7151a116c13180b1156e21ac5c68a3912121d6c3f7850d155606145018a670aea287c65988f5064e0e2458a8ad4921314a429280db0ba2287c7d78ad48163242422d8263151a02c46f9887a816321ac45b8a1f0162455a484c39306fe2b542fd8a6691f3084c03d48d183ea0c0a337c86b116e0cac0908a8d185e036c3ad82e30606299c0508aab1bbe2adc2c18b311472014c0ff8ac117162b542e38e030a56102423f866f0d2e341a0e7c5c3039d226e4c28aa9156a16f4545484b948e2a84556850d20c512761c9849c908701b480d484188623d523fac4230a7d1f760998e61180a251a3c5c1c10ca510fe092889b0a1638bc2a28cf3001a10fa325c5050c961c9425f874e8e7f2a54397c6c9152519663648a848ca7194c04786588b17198c2c585268cc714342858a8e8c97112427c84788c6b1b24568458b930a16f45544555840a08a412b44c585aa0ee447c42ff86660b9c17f44bb868203dc187830d0d6640b2244c427133511ae17082bd05820dca226c50d15550c4e19583930b8e22d214bc5eb0bea29643098a5a84c72a349708ac08293162c544413183fe2aea047c1310292023c31a9278833f13f468e41679c82387c2354131829243fc0a48167026243ea0b3c08f0c6a05240b0c3d30f7505263e5808e8263192c636408f833e023c0988f6301110246420854a811f067c047816104c6059c04881311de61cbc2498bcf15de470c0ad8f730c164abc7d94091812212ec73e808f0292059a131c19f252e059a0b0c1610122023c25d816716ae2f3c35081650d3e24320b3c0911595058604884bb033e0a5c56540bd82c637a2048c08f033e02440b08263017a059c8eb42458e0e1d3a0b3c19f1f8e026c25d8131088e138422684db1eea16c42dc8fc31ee62f5c0ad887d0e9e1adc170824b048a0c8205ec263033e023c0488fc71a2a05842aa84c5076e04c404d84bb1eda198c4258fc520ba045418b848909b202f423c805302ce16cc2dd8f731f9e182c38881950e9e093418991e123c5059e02990c5029642bc62481671d321d3c126831323c624445e1887725022422331cfc71a2a1554262809b09c23c8a262c09b08a240442448fc484c702440cf872916310586048819f1641024604784bb033e11c404883d50fe905261ea871d1a2902f60988595259d02460cf84bb011e11c42628d150f76198c39c811d1096156c04880af088611a46f486b702c24b641924091811e067c25d8471023a212c2ad84c50cc604c404880bd04c6110c6f48161009205247f8426384d629842ca85ab14e22abc563925b04c62922135c26b1509198e0cf808f097611c483f84c5837e06ec8c9884a88e3006476740bd811e12ec0cf8bd31d9e058c33180231bd102460cf8eae811f02442388131011e1a6405e408f88e202440cf84c5011e155477947338d922972341d25b1d8116b63648abe8aab124c397813123862bbc2dc8f7302b635347d9408f833e12ec04886990262131423887f5076e42ac80783d5004a3d6c7dc808f0032491447d87751102009c01c838304f63aa4193888e898b02440cf9296852f0a5c73e8b1107a213142d64471812212ec0cf8471079a3bcc59187f688e3024425d819f08e10a5e39782970f6d13160b1919901261b945964471879a3bcc6a4908b0fee245c24781630b690a5e2498aed11a21e2c0efc26f0dd502465658a970fba1cfc0cf8843052e04c439984bb125e1d8419381df15b613143648ca70da2026c0cf85550d2e02442388f09021a2812238c13108e208447b98fcf1e55155604d850b033e04c49408ff114e2423450a92a70e52249c27f8051118222dc34144c595b613143b0850b218a04c44b889b5155e45fc2aa8a5f1216329c19b89271242230446f8a31116e186c62f8c67019e4b1455c88090daa103c17582e900221f8c44d8829087e041c2a5468398be319c06784090d05077e3b08327136e2b6c34b8af103be16ac18e8e8f063d2bc61ea906715cf00644474adb8ec20cb452549b78ec20c9c4db90fb23c6) (q (ReplayFast.packedGroup 6 0x22d4573834511e2009447b8089175e006c00e80192416012440f86d925262d0c32b91d091ef482c00d801d003239043488b3f1af223da478c01b003a006448f88b515ce0d148268c051d26390470f8b4713a601240218c130d2223c4606924512060c9430c83d718fa16ec75a4c13a09a006c00e8019123e23ec04488d50c46304c28580db0036007400c8049008620b421b881f181a0f6c9224c138112235400d801d0032247c2dd85c718162472606c583113d22d67208e1f168e274c6028e930656007400d8019011e1f1c60d896b11aa23645ba837f123a21c401288b50b76302e6cd90fa980b0d1c5734be98bea366a573c01d00362b9a5e9c5f50a712e363b0833717170cb40b34b038e062c0a5bec5fb11b12d5e00e801b00321eac614860d1187230c0124b378696011a577ca8d0ba22b5256ccaef0fe22aa2131cad904c60a72596cb9918652c5634c8a74922b1ddc75d87a6836b0d346678dfb036a245257bd04f18392bb6603837f05c60bf4067869d2205259e748809b1af6076e342868d0322076a2d2c4e908f90bde4f2808f140102e65e18b710ee6143477587810a4a0a3c0bf84ab0fce207405c80df05ee231a05cc0b9118d13463b9800d016e169471484d1090925166f7893489cb15e45e042ed8682011a131c50900f20b820d4c0750c0d06669638666818f184c7c24047808e27c4348876b1e022c545be826305da06640638d830fba090c2b8805509ca06a43098a11128a29620d4caab143e299c28681d3166e1ec2063cf010d322b3c34c8b15159a1a4458a8b7d008e0bb40d486991ade24845b38927116e327478089f10ed6098c0cc82430ae2015427289671412294c52e81d318ea033c57687a9076e2f546868e61180a031a576c7a519d245ec49587f307d60fa4169833517ca288a4b3cb1505da327434889f1008e1dac7808b7d04c6066430e861f0352090c2b8805509ca165c3d883bd0706249c4908929116e2d9c5b08c91247225144c68a151416104c292852d0b221d6c28883631c4a0d824a2c691162a2df402387b112561fcc49388b707060ef478082ed13e21dac1318199048615c402a84e503a62fa41f582d317ca28945178c75019e241a272ca8d1516295450687b1077a0e0c6f881d312560cd43f98a2707d608bc7cb41a98d2227c4023876b1e022c545be826305da06640d491bf151906a678082ed162a27c4131909913661a44023876b16fa066417781a902423924576908f0c3e187430c923b13c226949398a5715ee104c4938921077a0e0c3ad8511116e2d9c5b0859106c60d842968173056a363a0d4cb151e0227c413190990d22011c3b58b7d05da0664272861914ce1ec449388b7035113964f8876b16fa163458a8f0104c64264348804705da06643068a9d14ae283c6f88335145208bc11286990d363fbc83841a9808e2c545be826305da183462f80cf061e47b4186829f1f9e16ca0cccab7156a3a14540926914b6249c4908383116e2d9c5b089450b2e06a4548819918ce033c2728e49061e47b4186829f1f9e2d5c48341a9916e0ef454089e9135a15c4596875b0b222fbc1b082b5035125165408d83153e15c42868b2c85db098c5be8f01030a1a6417689448fbb2b543098aa885db2b3c3098aa484c72df41318699150d098e4a2869113e2011c3b58f01162a2df417687dd12ce2a741218571143e098c0e9866711c2237c45b8bc30a4a1ec42868a67030a2aaa4b3c04717162dc446f86670d2227c4023876b1e022c545be82ed0fba1dc445b89270f0a0df41868b8d0486259a5c6cb7111be2e344db4b8b8d2227c4023876b1e022c545be82ed0fba1dc45c58a9317a6061483e858b0826033c535830d1c920df466989b697a73e1452b4b8b8d2227c4023876b1e022c545be82ed0fba1dc4121857117a614b45c580cf206e24c25e9cbd3030a30342098a1518162a82606ca0b14da302e0e98ee70cce033c81b88de97a72e4c2098a0b1d46489a5c9ca151d4644025c5c2430a5a033c3d583b717aa34347308997180a2e4a3eecab515aa2a6c1218571143a2bbc0e9866711c2237445b8b670a4a30442868a65030a2aa2176cb1516623c0482a869113e2011c780876b16fa0bb47248b8b0ee22f4c4908b6718520edc5ea8d0d0fb92ff67a188c097a71dc4023878506fa0bb41868b8d81ce39725c5c54112d226b44f48aad156e3a145408b2909ca3e146338a5b116622dc0c28b671116213c4938a9f0f56167c65f878909423be2176c2ed128b27c462142ed8d2227c40238f01162a1dac5be89450a8216345c5866703a6287c5068f8514121a741769047045e08946da83cb128f3fbc72042ed818e251c5ea80cf076e0bb25c5cb7d0d223c04023905511ba2d9c46f8bc30ee21e14614837d076e0c2c6868e6117aa07a406349458a82287455a8a8b03a6199c47088b7108e317c7a480cf02020c3c1868c1d0d3a25125bec1331b122d2402a876b0ace1d9c58a8f0113e2411c1178225076e1a6434d82590202005485987410d8e10c485a91931b062ac45678f3d152d259e34c92c682671a4461040cb8d3a41ec8c480971fd1011e3488341019604cc4b3907b008d26ee6b98ad4935f2a4454d85c1151d011e1a08691019604cc4b38bb90ace362408f832104661a6c02341338682032c6c48b4900aa) (ReplayFast.packedGroup 6 0x1fac3668a29140a28b463e8a268fd72a145578a1718fa2a5235fc6cb14d9180659c884b150517e653382e314a1045e04686f70e1601b45da818b0f9a1d9c3008b4108e61d940ca8d0104962f6438485f9022d19ee67c872318e2240400c81c30f71045e2c6867b08da1afc3a94045822e011233dc67b0d8e1a6c0658319019919ee39d87d91f9117e63858d0104961bdc5ec88710bf118061ba837903e63b4a2fcc57115622c54981887b0db228845118a052602289a239c7cd17bd1136530877b15490ec62268a8c81f70d2c186408d8f9a1e4c3ca81970eca11cc03d8e4d200a0a6c3aa874d09be19ec8b0857d011a31bc04780fb0d32274c393907b175a0ec2239c7cd032e01e42fc85fd09720b0c3008c610759092e3e6870308e61d9c3c98795032e0a6c03d84bd09721adc12582c288e71c0c3e687550eca1e4c3ca867b0982065c8b0807b08e61faa167c2cf0649325e6d28c2a9913188c6084945928a304263fcf611eba338c00c4c779482365c30c808f14a11ffe07887fe98df1e4c6f3879498b30b843a7497398b20ea41d5896512e531663e28c5898db03c462f497399fe25ca62fc33f061931663ca87970e1e33fa075c0eb0125190631f864098ab3ca43294c49869a3ab2612c4eb0ca5308647c830a8c83190400c4aed88a640d4612481389ce070400c40918122204a1c0c32715d904361178d0d044a06fc824903b0d3a1b1c08d810d070240d402a8ba70436095a1c0c22f0d8e3fbc00c82dd1056094c23783810e9d038e8118a7b1bae2b0482a86cb159102d6095812d016a038a38fc71f0e420062609c44315b9302e3b1855a93bf0e4c4ef4c0587923b6a5c9c09b013a0f5a5c6c5bd155518060c28b7b0c0100de3318a07148a290c0e980370ccd229e26388a69097212c50a4b8b94862a7c1ed8a1096fb193c00c4b1f8bda0222076c0ed01251b8e3718b1f01252da61a08f09013206fc11b8e6084eb09d41bc4b578e2e0f0c3d44b558b82374c6904b53a3762b425a3c1b30d0d0a8607b85f70a71085e1508216967f184c5404b3995822ab43098aa0909b15842ad844b0b29025e0e18c96812b144c42640938126025c04a801882af055c2db4ae79512171c55349d38e4e1c9400c496b96a615824b1cad10cfa2b4a48fc3150f7124765568abf1ba22e4a481c33f1bf523ee2bb8e5e91ef03d42bd8bd291b314347bc48d59dee2d54039484d8c46213477b48c38d62004a45ac1fb0016258c17d817f18ed227e19e92331a022d92447c3d307aa46d400c488191162482434c0511c12045465481b71ed11fde3d382bb0f551eb600c863f1ebd1db64e489cd13f21db44ec479f87aa0062380c7ef1012219c177837f05f61c048c091a68227044c5154701a5fe2a0a32ac3410619090e29b8539097e1812024c3a30091059e1218a7c80934024785404386822d2201ccb6711163b2a01bc8df11ba22345b38eca804f184c608402587521e5200cc01925261a4c87d4019903e39f400c86d7241500762548524803715dc44f4019804e4a4c34888fb0f3e00e401b904d003a006c00c896b103e39f43b08911011e235435c80250a261fdc46c877b118d009601c881f1cfa1e7c3b0891b0fe6006c00e80190f5a247c3808037209a01247208025173e2d3432a8869248a183474981d319ba321c82c88d90b763ffc48e40398472207c5c58e7c804f1c0401b904d011e235411c881f1cfa007400d801900863d6c5c6816712361fcc4888c070ee622040138039065a25ac77291fd07262cbc2e582fb100621160fd8e19118d010e00d801d00321eb448f8037209a1a940218e1f0f86407c5ff8fe3108a340414d8254908b00dc82687c318151eb601b904d011e2354286881f1cfa08e400e801b00321fdc46c81670ef60cb44b58c7e8e030edc38040379c82387c59c80368f43144c31185a719ca151201bc01d0036006401c80271102207c73e88b517ea00dc7ad84710f3f08e40b34471865a05f201bc8b5121e2d9c3cf9245003a006c00c8471006e1c4c3d04471877a2df201bc79f248a22d448d87f3121e2d9c40f8e7d21f61bdc87989d3065a00dc46a87771dee1eac012860d08e100de3e885e50f361d341be80368f43007400d80190b222df23cfc81f1cfa2e3442290fb0032006c00e87ad0f421e7c461891b0fe6246464887130dee223c19383431d26074c1f680350cd521164878b67108a1e7e3d6890f16ce1e7c47b48c3921e2d9c7ad8771118623de3d28b5691871dc44878b67108b390470f8b390f551eb640f8e7d11861eb47ad877116d22e323d6c8c30f5a24cc5fa881f1cfa1e7472088f7108a089447d86c9252619e44e983a31cfd23de40f8c551cf91eb67208e1f16721eb2461c01d003600643068619118522d640f8b8d1cf9207e40f88b511e31f4c5f348b58032006c00e881f11ee194c45a835921f522d66028e93248a074c00c801b003a207c47b80251c82387c5a389d3065641344788619116a2474924832511aa0edc1eb877718523ad468f893491ef159c6b648b58ee222d2478cae7248a41346028e9303a6390470f8b4713a60cac00e801b00321f343b18f5b1ada1dc401288b5864a0edc6148dd920b1207e6028e931c82387c5a389d3003a006c00c891f116a413440f87cd0fa63d6c10e9244903f006c00e8019123e))) (q (ReplayFast.packedGroup 6 0x3c0401b8a5d068229940448a5914aa171c0bf840d0e0113467618088895f1a64530413582fe04d4226c869089905fe53283fb011e263a09ac1350f5a299a09ac17f0dee04d46c244158daa294a0bfc7d11939021e117832480e3135c157880a801f14342de8525001e294c209883914b9003e32e850d006e299422d8a5b0b821dcc4aa89d505da297c00788b316e222dc44588df124e05ec2cf86650f0a1e0425084c7051e01c2007c03714ca143452d85c10a4a116c3b98087001e2484494888b1922167c33284a907ea131c20c8d2b09e9003e52e8a650a1a296c2e085251dce116c3b9895513aa26643c28781051e05fc255806b112e1a5c34a84191c9202cc00784af1baa2bd2043c03714ca143452d85c10a4a3b9c28e845b0ee625544ea8d9f081e10344fb878918762fcc6048087111a237c49884af1f963d3c3138a66810f14343b985a10b3e13440a880870909103652a85c70a1a249c4908929116e211c4458c911dce14942048413082a294c69385a10b3e02dc0b9840d14b632dc3328151098e13d4457883a881b3f5c20688bb14ad349e6938a5b1fae160c52b8cbd0c46299a693c6130c1e299c52b87c7175d347e2ed8d1981b232b268ac76112222f0c2ec8b91095632fa688c7171a2134161e08d049a230efc3d44cfb8c3e068c33340b996e202e47734869811e431a3e2c3430ae621a23d6c7c50e631eb43984cf38c821eea672c69b0d3a4532671c04502aa0332670c57b0a72394c074456f8ade382257ac02b15e90996710826488ef1dd423b40fd912a03f22c5c51d0b15320e3be928096af186479e47218e42435a4efc77916ad05a619589de81df057c6414029811e00a2049c0ef012505660ac809282ab0554049415f82be024a08dc11b01250396072809281d303a404940e781ce024a0b2c165012503260648092816702cc0494021804205a200fc01f02d1047e00f811e99a728345088eeb1439157e22385730abd331e0e38686996f16f496d4ca9813a0264329927c95bf014456f4c9995522ad43078a9a98fb2ad40e98a1c98df16ec29f4bff97ca1eb67ae83d50f592f963e487318f761ee4398864097b32bbc55b4bd38ba230da4cbc9971e2a024a0adc15b01250fee1fd89b314c92c3e2858b0f0ec12dfe3b887ab0b762dfa5d6c50b109d2e462858b9091a31e6435b837d11a10d762b5835c8093065468085eb01de0a4c02441b5864207c478440fd822a0d1c4d3921f036a03f25c6c0f522092bd62d0859f02e60fd457a4b0995ba0e945848d010f252b763cb85ff1a95077618f8147028a4ac407981dc86ab0d5417d417d82fa0e4c6ab4895868e15d47048add08a22e340e18894971b265c83085571a1518167f285370a7242042118604967f03d47534b399e4e08b6501857d1719086e4e986c68143086c1a78d1b04360d3c044808f01422cfc1168b3907ae3432116c09d045a1b1c34d92d708a52cfe10d808913a62ce61a781110449086e0448b39167e0d1465a869d00aa395c10d8be4967f2ce40448b3f171b01545b6c3451cae2f9434e821b8532086a59fc03716722cfc04780a1120211646de92ec967f023c0508a030b063e3a59ccb3701112c9e2c18054963b08bc36349cb83260a7c18483ac9203240404780372165245e2be8a86920300dc425487187a20062425cd2915991c3e8018d010e1e36da3f5c985139630ca3f0cc3301b6272a36eca1f0dba2e6461b47cd8f9a3dfc50347cd86560cd4510473d8c9a3e52380c98f22e919ee5c68a8c8c5f22dc5438ab114322a946ef8a4a8c0318bc5024137967e29fa046cbff0bea49445e940378f9a023437b80371d6a404c5bd86011d561cf409b424b8136026439b413796f61f3401b90130ece02343b286010b1215c409b83271d6a1c2c37b824b159e023c67c844d05c219ec380406d9d6e01b467c879e8e7b42c4525460196f6023437b824b236504de3e687650ece2dec04680370f2e0df48098eb50dee092c92485670afa15e42c08601224204da300cb7b0f9a00dc3b3808d0f2e1d942bc857d064e328c38586ed0496180439e8ac08c03180451c873d99f20b843f582630e462412300d0130c021b6451e46019d6a3b740ff879706fa238c5b681ff0d5e102429e41378f3a360c09b844d0f5504de19389370fe604dc3008edd236e1b645028d87145918065568e1b14b904de5228f7b1475033606680928197274c3f0801880db2c9c3208eae806f023438587cd00da1cf401b87b9058233d417040378f9a33d401b824b011a1bdc3858bd9122e18046c18d010cc601b439e8bb5032a062c3e687671dd20bb417082c1057e0af43638e7b0d36032c218844d019a04dc080884b247e1514464883300ae4b2a425c091152d18065bd806d011a1c2c170809d01320b0401b8d7d231101b63e68767068a01b2239c6131561045e3dc81c30f6d01b623987cd0ece092c04681170c0221c44258f4f00d91cae00c86530e562cca036c70b1a021e7437b8327176a062c48b806d163a1134380cac31202291c3808a5c920311344808b158d9a288a480ca4b0e030b8c380484b8f9a180443887650ece02343858d0104961bdc5ec8de08fd735745904601822e00de04686f7049611cc3e687650e16340448b8bd900da16ec5a089050ae2360c5ae8601006e3e32300c6011b06) (q (ReplayFast.packedGroup 6 0x19e633c862b05da292c3918acf0e4e274c3898ab10262315c007893107962f0c8dc85c1154a058c34e82408cf318ac00087d319ea1122315c0010a8f3e9456544499abe28ca1c0c6db146504e6543850d0b8e32b2060cacb00362b3c84a8761121e2d9c6828acb00361d8448d87f3121e20c45b382d3013a1a7434d80c1146604e431540c18d361a74392822f0d8e139c060810122d201cc8c98aa4818308bc60e832514960edc76a401b9a560ce4196869d1432292c34d91f5183900063768a75070234ac6868a97000202743928d2909fe1a7434d874f00362b2c06087cb170242545678d2b1466341409c862b0ec104e6170829b0522316c1bc83b702ca3bdc55240c1959634ac558876112222f0c0608acf011e2a9417085c105220a6c5828d6e81831df43ce87d4803700043928a7509fe11243768d2907020bb400d87c71b8a292c5588acf1432014c10e891708f9000634d8000803730340608052800329d4000801b13a6336400c401b870204e40298a190036292c2a3867915960e046958a3319b624446038abb1312298233ccc0d001e04c455845478d3a0f2c077401b8d3a0e0469582ed1596006c3b0890f16ce151c07789111786066c6868a97070234ac5198d6f0efe18ac567808f0e462a943f28fab156118ae4888bc31ade12b43bf844d12361fcc4878b6714c230441de862b165e0f9c16a89fe8a8f0edc1e583d5062a113456789870d8d006e1768acb0036343454b83811a560c7c1db81c307aa06ec5678fd51bd22a9209cc69d070204e4073926c8273006c409869d070234ac5258547063e0c941a382351596006433c85070b0a075c23e8139170a1df47dd85bb0d0e06f40664679889a2ac433c891123fa2f0c2e08c83154a03a48a280cc8a8f0e042a3882507aa429a412c9d3179a1b1a409c813160e0c7a409c69d10260c9411a80ef0031204e18a84458796086a000ca75070228cc2188445000203044e1454781822b2c1c083308a8b274c7ce80188663204c51940c18fa63702000c01b1a1a2a5c1c08d2b14663714558812115961d84488890f17ea301c5b3883111ca2a940478acf212a44546148b0f02f615342a283b7007a030400081ab020e145418f8825067e20643ed8a4b01c20cc2222c43114ea0e045198a19088a151c4e1cacb10271b5c55d45479a1a2a5c558890105da292c098800f0a8e407456791150fb22a9434e816518aa37a23ecc5130b823cc42a2454792022a1c28585d1165a2f4a222c38100a61bb428384450a8e2b2c40a85830fa623c400c847f036e421421745478c1a141c218801b1a1a2a5c1c08d2b0dda151c3a587cb0ec22b3c84a890f16ce20c43d58545076e144c1928aa5046a18dc00c44458a0e0e040298a190862006c6868a971a561bb42228acb0a8e1d2c3a787cb05a61d84567891b0fe61f64543857710260edc685831f064a0d4411a809325be0b82409cfd507da2a940e385e10d0d1f663b0891b0fe6142c6398b0f1a3e04143158d1513fe0efc1f683e702461dfc656454780360e0469587130e461b145679095064a0edc5c144458a0e160c3e988f11781006e6868a97070234ac376801b0862112422289c300a600543ec8acb05da292c2a388150b06141c3e988f110262f0623f8bb10d09151e4808101152e2ac43c58de9154a183c28985c11e62151a3ecc1010ec231cc487851310622a942a6808f159e1f6488a49c38d3a47d23ecc50b0a262a1c55285770d3a45345e0401b8d3a006c34d804480371a741c086ed13a61b1c34d8ce5046a0c6418d91f522d2241c00c80530482292c27f844d08f211f43a782e100f21f645a4801b0a5e2b2c5588e95138647f2686c69d1aae112c7238a1906ae15842ae8a870c1a15ac2b88ab11596174464343818efa1bb4686846f067a292c1a28acb064e08bc34e869b008a1d84192891107960e045304d0d88de0d141178fef0032274c16e874f0e9a41dc28387d50ca64062237c22f1fde343411281bf0032274c160882b201611bc3a74d698c8e190c00c44df8e9a137c39b41319ad234ac519838905c60d4c2268d6d154a170409883549adb35a4177865d011e015a6b4cd73159e35b454b8d69154a23d40504d73811e2a941c482e306a635a46b98a969ad34b5c6b4832b143135ce0478aa50fca249c2268513102135b632e91151f0a17445438353089a0d146c48a191b3244a26b4d2d714322dd447a8a869abf1b6455d465b8f8e3e643918f6317921d2c1ea84dd0cb5357602b800e9aaf1a6c08d4897889e225a6a5c343022a08924ffcabb0de223ba316c62d13fd34ae5198d2b064e0cdc1948acb1496011c68d90b7158534ae5198335143134a627f874a837334a40dc801e9a5345a40dc80209897199433384a71895349e05d887897d31f445f44c9d8c520f043d54c8187263baa58ac43111c92b7606d87ea94b306fc08f49d58d42024a007c4af001d22ee2c08cba915f187c6ff48978d3a046a07ec57501f921a608d85d2801f20e40074843a58a1eb634b86950125143e2e084d78c1e32044a7440d95ba210c759400f94be003c52e840d0afa4cb2206ca030a1e297a007ca5501122964286840d14ce135c50487ad14b616f430981d307b6199c51d88e1116e003a3d6ca5f14ba4cb42c18a5d14062c5226bca5f14ba1b2c6e28a52881b) (ReplayFast.packedGroup 6 0x27bc51640a7978608744fc80a714020bdc3e48db913d1029e60189dd043a27e405380a5180e2f0c3ba838905c60ef475c83eb0b76220c5b38c83139a32dc06782fd06563c9c4e44cb799d627846148ef713d213944f24c83810201fc03e805d00b2016c49f89ed0d2623ba62bc59b118d087602e805900fe020402d807d18aa23b45e18f13043a020403f807d00ba016402d86990d92385262ac69313e9300e5e18c4f180e17444f48c0313f2315406d89ef139131561c482e305fa0c9c62a8ead139131561c482e3185d300e2e389e50ba227a41c482e31d8e2724606850b18062782606c2e30eea231a605cf391de237ea5ffc41d197614ea5fec20d061e2f9634f809297a7084492b4bd182ca0de25e0c6d114712e0e0478dd696d71a4427b4b598d9e2b225a2d0e7137e16da4f1c6970d2a039a4ddc9871e35185630a8cb693670ba4404495f9f7a26ec3c28ad482af065c0c98157092a033247cc0e90a7521ee14f819300f50fee7de818507f5140e5b58fa0884b140c212847e90df355453e466f98ce10243328bd11b8d12ee5c18b450cde2944437857d084e2d2425d8efb10fa11fc35b850511f121be43d8b83168a19bc5288691006e2adc5ec80891b8a0d0450f8cb500c7074c6c189e300c519be01b8ad5168a2e0c22d887b14720ca41c9886f17b226cc61989270cde257a437cab71692109c5ac857d006e2b541c98dc5204e287c348847b0a7611fc06784ef09fe1d0c35b8697015a07d469f8d07060616ec306886f192235aa5aec53b08fe072c27f8909180a0f2c00c4b45a0aa2d724d9cb4513652e3e01b8ad5151a2a74500898115920224555894f017223024f1c03715aa2a345b88bc3188e1ec4528800f030a2aac77589e31dcd2e2606786548257074c19a812a9707415453d8b83147121ee22c8a7b147221ec5c1c6d3159121ee22c869110f52df62e386230cf92dd61b983cb16db0f2400c4b45830a3ef259fc10502062b92448c88f1bc510664488418965b223c8234b0797fa371a33cc56719d619e429d41c98782072482c45af8d3e1a843718165180a16dc74a801921d616ba4f1c0cf13c527fe2b3856d21c615b42b389850d32088a4f1c37d0ca9274e36480d69387072c48449898d6a261e68083a9130d1ad64c4896501ee0eac29e86b5062126263d6853d085248224c3cd0104261eb4188496797120c0a452c60f114a30aa04bc641012d245e34a811a902b173440147c98f922e3a3f0c7b719ee19023e4c0370f922ffc3f085790b0e003c047881490e3171c3d847e1879a1f84438490d944228ac5138b751409225e5368a3d14d22dd45054871801e2f942c385790f92023c01b8815959a2a945438a190ece0c9c5ba88968fc31f248cd8cf28b4b1b5451e444985da2db2127c729012f21c43dd4001889229d410e8acb0002371450c4001843a2b2c0008a87089229d404b902314661b3455d40018242112453a821d1596000437687e1121a15c448b87d30a0e20543b787550e96093c2d28736922f112453a821d159624342b880010a3a0224552890115ba2ee4525490d8fc22b3c10e8acb000214740448aa50a1a171c4808a970c4624343e98ab115ba074c525866711be0d04642490d843a2b2c000851d01122a94090844914ea2404376890d15ba225a486c5070b061d543b788d3849e259a3f0c21d1596000428e8089154a171c48087e1043a2b2c3e3889797be292a312c5130c4a04142a440b98b8e02e23a8c3ef05a61d42409c349167d1c9e1e08d4087fb01442aa85070b0a356c23f83fd01ce47d40a246c38c7241aa340c63d1ea119e625e8f168c570f045a24547867e3a6a2a2c9e30f0912be3e38bde88a7159c5dc834701f1112604b86cb15750f560de8f24870303a40a2421da096025a09cc50d190904c63268b7c818317346a1409780022b0a00dc7cb19fa19043db400180361124000401b8036025c54b862b0002116c3768b1d0d36340c22980c105da0d14086401b812e2a5c31580010dda023c552813107aa0f4c00c865b15960e0458e801b0862139c3b087b7121e1f2c41888e5156104c6376865b0efa023c552884b00022b2c5e487cb156217048fe8a4b208e0e0204bc097026204e408e86c3064904e609880971c7a225c1924131812e1df422884af00320f541e5862b0002116c09c822f14660874558826302621f5210ec11d121a19e209cc09708a212bc00c83d5159e42540dd83cb038604741db844f06420c9c34e91930ab6440c55280cf043a2ac45a1856302722b2a10ec613043912be04b862b0dda1df404c823507a60b0425788970e9a15141908c0b0fa9151622888970a8a1d34340855a895f025c1e98acf212a0f2411a83b7000218342ab8321064e08745588b430a8d08764698acb02630bb400781311495025e31586c70dda18ac257904f0e4e2ac42ae8561012e1df411a8bcd20b61374567874b0faa225417685671432292c10e8a868e4f025c2b0855d0c72434c392c2c100311b1631c863d003112be3158b1d146600042578ab1168619e2257c62b163a1a7437686c515960bb4525869b0d8e04c408d831f095e08d42ae8c5b0ec61d32362c62b163a0e0400046798db62b2a315c62b13a619e454b811d0e462b3c44a82ed1432292c4868ab10262003c1e583250d8a157410e8567150d)))) (q (q (ReplayFast.packedGroup 6 0x176454848480b717646ce405986be27e414280a513ca022403e807f00b6020402c805d1c2a0b1c4e689f52046276434986cb11d902961a7858713fa166c4f0807d00fe016c040805900ba0a1470a835f13f20b1c4e680a50152165c3b9867b13d20bdc2e0866911c2237c26b88b71786276481189dd0f0a377c2c5837d1712274233dc35f13f20b1c57d89cc869f0d7c4fc82c7139a27241a7867b1d5a27a233dc59b13c20d7c4fc8285139219ec04489e50dba280431189dd0b0e27f42e3807d00fe016c040805900ba385416389cd014a02a47be84d711c2276445b88470b12014478388411b8d1b764e4867b13ba161c4fe835f13f20a1404489e50b8e0b1c03e807f00b6020402c805d1c2a166c4f080a50f9227a426b87c70ed919ee1af89f9058e3c9c4e6459b86be27e416389cd068a0d7c4fc8bbd0b3627a4142835f13f20b1c4e689dd011227942de923911c2237c01b88b7178627f47738eeb0ee630cc067837d01f627422cdc35f176e27e22c3c35f006e27e2244c5650911025e3e5801b19fa1ca404b45218f5a14f2265c211061512ee0428b8485ef183c30c82f68763307434e869b23e90d9e4f192c486bf020403f807d00ba016402d82851c2a1b2462a89ec860303d4796820d206501b63e1806c831b16047068ccf036e0632163c07d00fe016c040805900ba0a1470a8c550d9a23b2142c08100fe01f402e805900b61a644774283883a14da0f2c9a91c7626920d3d1f5019906065c180e2825f132c33340e39582031603189d315a502ee1378378816301ec2f98bf680c7018c3e98cf50975029e6c1866e80c7018c50184ba80c7038c55b84bb151a029c2b8858916f61fbc50f8bd90dba2944176808900c5029e05380b1124e00dc56a83fb17b230ca058ca7b1bae02c2053ca7b156e294405d80a70b1902ee090857505da2e3a053ca51151a2adc25d8af71592022455583b10cf600dc053837d12be249c45b8b1b15f24b1456040a78976294436587bd15810216097821d034e2b4c1778283010a45640c04085850604bc0d380bb005a029c43b8bc30eea0e241718353156e1f947898785051a12b43f3883b118e0314042800b03ca4932141c12f034e08745698c0717861dd41c482ef0f0a456414140c597861dd41c48785017621dc8f98f8103ca03120d3cbc30eea0e243c280bb10ee0b8c1de91f31f0207940bb88c7018b166c042c0bb17863c4c146877507121e1425680a7005a201c42c87e7107621dc17182b3018a054c04281a706bd06063ba82e3014e02ec0168bc307121e1478984ad118e0a3440388590cba21dc60382fd0a4237d40c0859b000e0aca0c0c0bb17863c4c146877507121e14256802d014e0b1c40a40bb980e0b8c1c483010056029c5e187751e261e14256818101761a947378c07187e0b8c43b8bc3071604bc10e83bd15a502ee60382e307120c045e187750f0a060401588e3181a148405d828506560382142cbc30eea0e243c28f13095a04bc053887705c6205c40e8bf30fce39d4142838b15820d9c1e2859b02a50b1e5e1877507121e1443b82e3058e231a1afce7723e506ce3e58730825f30345e1877507121e1478984ad02261974047821d014e21dc60382e3025e2b9c1968c3f06be0bf4141828d0a4237d440189a1058d04be5e1877507121e142dd81130f9614742c3863b0ac62e7c34481b3025e3a722c3c1130cba023c10e858717861dd41c487851e2612b40538877180e0b8c1968c3f06be0a0c1468df51006144c4d282c68b0f2a9c2898a9888ef26f44bc8ae4858f166c70c81e521dd044e1c48bc30eea1e1404782c70226264a163c08f043a301c5e182c7154e3c4c3548c3e858f023c10e80a717861dd41c483531e261e1473a87e5095a35fc2e689ad12d2200c603877505c6211461f421d858e08745e18f13000221dc03086ed0eea0e243c285bb0f921f1c80e83590e3a1ee41db81c323e609743758dc309c63bb439542c7858e018623b802917860e240308aab1dd62a32030c47717861df43e4806088ef00a423b808f20a911de0478089058f00a4071421d843a023c01482c71832301c1c4877d05c611dc04780e381c612ea23bca8d17b2161c8ab421d858e00a45e183890efa0874555895f1dd615e4546421d97861dd41c487c904390b1e0148a0309761f240478bc30eea0e2410ec78502271a4c4e340619136313a014c87717861dd41718d67077a3ae47c080290d4a000403086990226022462b8a7e82270ef443b8bc31ace00a4352800102260b8c23b860d1d7216ec34c8c0707120bbc1a98c11126e1fcc16385790afa160410e42c78ed614e41938d2c82272f0c75c8877077a00a47c082c70d4a301c3ba82e318ae044a163c8f511e22f0c6b383bd00521a9400086990f3a0bbc1a98d83182224dc3f98d912046087685486cb236d01866038bc307120b8c28e8ee3185e3bac1638c0717860e243be8113153e37cc669402997863ae443b83bd1f0205dc6b384ad05c60e2c0538c0700520d7c737402997863ae41778327065208740148a271b121f32014cbc31d72359c10e832b064e21dc1de8f8102ee12b4171838b0efa300c6f980611b122a0c44d86910051300e74f8e6c843b0cac5e1877d0a3a3b8c10e8c0315f6284a601cdf311362ab4441c6910111087619482ef0f9a) (q (ReplayFast.packedGroup 6 0x3c9c50881d3068a2ef46c18666912b3c9c50847cf8ebe330c3b546bf8ace3bb44cd86068827029c53f8de5139229b2053c9cd137a2aa44dc8a9f0f9e28443e380630d7e2a8c59b8a431d72249c49488b7108e32442098a6d0b12391c0538a8e882726f455487c700c61afc5518b3714863ae449388b70f9e28446f58aa10826225483e46bf9bd62a8435f87cf12fe28424e6c7cf1e4228424dcc7cf1be628423e7c9b90f9e290c46d87cf148627345368b6f0ae2160c6c1877d1f7a14743318a9f0696321463d49cd8f9e290c4e4cdeb15422cdc66647cf81b637ac550875f0f9e29b463a89c900fa2aa23e7c9cd15520bbc090851d1e76198c67a87c10f9e360c5c549cd81b6272461c8527151e1d5c3ad8cb5064e0e4c3fc49c9916e249c75c915500c506366e285751406269c0c680fc938f1a5c5b549c592763e224e0c1d319a926f63af807c937300dc554424f801e466c12787b689d70f343dc84eb24d6306c0e083d4936b027404c8652825b06541d5830c8217074c19a812b021604b24d8cac7155e285c85c8a30935b226422f49a999722f524d2c11b1e1111ee0498b691f4d02b6213847b08fe136c05642638f8e2ccc13184dd0539114e4d2842108a52696229869710d126862fe8d010f1e46a2003c5ff12ca001a4cec09d0e5231620d4c079035126661029106932b024c29c41618ca6058400c492f858645844978508932302ac4284939885224e24c7ca6b0da62a5218cc3190199263608781408e631cc4566479f87a61e7a4afd23714a1255e2bf853e929b05945a248f391e600623fdc211067a1fea49cc7050d6d24566b49193204902f648a869f0179245605e802302c60264479c3cb048122765c3815780021e0205ec163017a47bc1e58e8a817b02f40e181c123aa055c44e40bd813602f40e191d5113a126403b816306f603bc0f78d5102c6420429e81c1038623cc183832291e7058c84085370a7a07040e18f3702760c8a0abc16306ea3a2c247919902ae01ea476c6970d2603ba474c6932101238e34a869717a1121e08a84871fb919be5598a992122183c0478aa6827b04f41af406b992219ba02ec06b00b9234e184830704b523262d4883a918b0e4480348b58b0e0d7a23bc54d06bd016602c847690a3016473740b980b202e2002c00500b22cfa422c00500b2312a038c059000a01c2420c00500b22bd20bec059000a05f2419c059116920b602c80051cb520560028059122911c602c800508e11e8602c80050f4110fe0028059087d202e00280591d4112760028059093909ee02c800504f50ade02c82b6900f00146294805800a36ea401c00500b223a2400c00500b2255a3f3c00500b248623f1c00518b90e7602c800507391f7e00280591df11f6e02c800524051f5e02c800518991ef602c8005181d0536002805902991dbe02c8f908edb001402c8f828b4f001402c85a68ea7001470c4725800a3a9236ec0591d2d1af60028e4a84cb016400282648b3b001402c859c8cf701646fa4011800a00422d4c0050fc5166e00287da8b1700143ef4587800a1f5a2a7c00500b22b8a22fc00500b2117a2a6c059000a202a092c00500b2049226bc00500b22012045c00500b2022a265c0590fcd01ae02c806a88370164401437780b220021afc05918750d3e00289e685a31b2c50b41e580b2001431185c71c761aec4168dc7160e2304207891482ff0ddc16841178642296418e40a58be63a72041c0a502fd001600289b50d3226e2020c44b209e157201fccf9026100f61a1885080771adc34b869510fa03ac18840138aca38b2002c4d706be26c400289a50d961b344ce8f3b1321001600289c500261f1c1a789a90a2600f402080130a9a153c4648833000a27143e489ad007633d44c886d3133a3d3c095898c802726f436489b1069e26a400289c50da2264400989c1010600fc37a89b881071dcc289803d00821f2c4d688e50c1e17043ec88c118e626545e183270f0a0df4265403f8026270436489b10da22644367899d069e26a404189a11cce08444ca803f0a26253201fc013138200144e2803f00822304462808511e6266435e871319bd020e3b985410b52171c4608b711786319c20486b7042230cc4ca40138d9226c436889910d9e267400289c50a8200fc02087c30e061e4c00389a10b52231447986bd0e261edc6fe87b90e9a045c26e87248013084400986b6800f399c1078d00800b26e400289bd0d921a4c4d8400580820d3c4d48513007a188c2a788c1111a2f0c3bb80830012001c002893903ca26b401b89c10b82167c2d085871a421e1437886ef02ea106a2c3c34f1352144c01e80410c46153c0f289ad006e2704460888d178624e42c341e580820d3c4d48513007a188c2a78847126615040f289b90a821ae438987d30d2626c436586cd133a26442c185071be61dbc46987528b0f01643b985c11a421e142cf85a1051e12840ba8e6e8a9b188c30780630f9226b21a7c34f09af26f436489b106bf1a4c4dc434f8d720d3c4788088869f1ae4044808f138a26b430c834f108e238449989b91b22263460881d3001e199c2dd85ae869f023c4e289ad0c3200f4020854c85ef1a5c34a88f8858f2ea41608bc8850b056c06640a9867a3074672830c814b263c3bd8aa8810331dc522407f81362dd203ec037154d) (ReplayFast.packedGroup 6 0xf7422f8eeb103609b2189c50d0ba232120b0c5d1126624c449a88b719221fa40b0426d8a1a249c4908929116e222c64885270b4231e471180b701bd05d603085d100c6028403e86131f0a14343be851d07f605d46f68eb90726248433e8b6711161fdc64e859f0b42134c26b883b04761faa0bac34b00c2018c050807d0c261df428e83fb0ba209b44a88a471492112c4fb9221240a0ddc03186130efa14741fd831302ea11b638a88948897249c49488b719222c6c63c893c84db01842e88063014201f43098f850efa14741fd826c869701842e88063014201f43098f850efa14741fd869102ea1eac64e83b704da1a4435c80610ba2018c050807d0c261434523834b18f21db446e434b8c261434503898b1bf60c7c5208101102a0d6a0bac0630c261df428e83fb0ba224c449a8175178632446e28c3320c90c4e03186130efa14741fd85d10f4e19f449a8175072632446e2906481431474044818505da003c02b8691014109b6309850d0ba23ae41c98927124219f445b8b6711161fdc64e859f0b42134c2a78ba1114608ec29583f5093d08ee05b817302a105d63be851d07f61744031893117861e1465f828f111a24cc45b850d0c26167c2d084a102ea09b458d83931f0a28f400782ed047509b64b6885084771df428e83fb0ba2018c4988bc30c26165c3c2837d126a324449988b716362564539839318f21dbc51e8a0b14d64b5c1a6834a8447036c05c41618cce074c05c40fd8c5e249a030c0fd0a3a01842b88cb5204e05841118089089634220b0c0fd00c215c45018a2d196a0d04522834715fe284c81387650a3a01f44c2850d1902249c45b886b0a5605a420481f503fe11fc11d8aac80c309b455b87c70a3a0184044807d152203f47a7876714260d040b08a45247a0c4a136c0fd1b8a01845578ab115221474044898500fa2ca47428a1315ba29141a0826d03ca1a4c556426d990a24c2030c0fd00c22adc3e3876504da11b444882c684db1f1c3918f01123e2d6a030c06100fa1474594838715223a141768a4515ba25ea030c51d070e023c0c2806305da003c0308a4481fb3a144b4851d04da291407e8a1315fe1f74031899b030a19fa4cdc51d0fd601f23eec51d011e1f7207ec0fd12ff1f1c5a040fd82421474031897f0aea280c07e497f84da291428e8a91070e2ca44bd8185001e0186030929492f70e4c74289690a3a01f44c287eb1dae02e433e80d507820efc4608953056e01ca3eecadd00f919fe401800e84db36bc1364601851e2142136c2ed04d911863008a2484c700dc035cb3108c2116433f8abf158e2d2c4bd8a8b12fe2a6c0448263156a1f7444d807d0a1a19fc55f83fb15aa20540358f49185204041db8bbe92ff25ec0448263156a1f7444d8a8b00fa1434230899b13720f6c4bf8a1c937328dc33f8abf0d9a2b1a4cdc4610ae2398a035c935192224cc230897b151601ac333858916c6287240ac8c1108e2dc44998c670a4e103c40a406b926601ac49a49839262223449988b70b92149c0b985a0912b32743fb854e88c32b3433f8a790d321182050c0890d320282395c72b03a916be2d780bd0d3e2c7c7f2871f0d423534137889492f719fc55f8b31158e25ec2be8cd092f719fc55f8b31158e280c5a544cd899a20fe2a68b768e57135c41f44eb83862f321acc1590199088e3488222853b4b14784426384c61f2456687c7175e0d6438e87b9136a070c39584ff22aa0a720b0c7c909d60582131d1550f9249ac7b2826282571f243918f63136a098a026c04d025515463e387230eca22d4599873d0c9e154441248b58f8e2f223ffc18903710e1e05187ff0f8e360a10ec0d501ba22d2051c08f00c6266c007821d098a0e1c17680a301010e1e0478cc900ad087610e82230d32131210ec3450efa023c031899b001e0ef43068f272046015441584c50d421a4c34f9125043a020485d91e501260ecc4bd421d9e4e0154007808f00c61dc4177821d070e24c437d82df0f52096c3898983174e30f4375499b830a131405e860d167a1c7c35086fb04de1a7c44ac6eb02ca124c413cc0500311ffe30684c506b2360c413800f030a1d942be87fe904f1314306835917be41ba409c69502ca486a14ccaaf05322a52262cab1152e0a6630c860f00c6023c03e410b809a131414c810a82c31eec3db83d10e5205823ffc0bd167a1a8438f86fb04de1a7c3758bd1187a4422136ca6f223a2aba0b6c5fd1a0217ac802816d04d91f3e21382f689f3141423f4449868647d4190438181e606446ac434980a20d243ff88128533209c22f425980a20d0c224807b1e9a107412b822923ea0e0212bc25705320962224c42309f211fa209cd7b0f16194c0db814687ab0e546478922858f1c8c163829c849f1f1c1a984eb049d0d2e186830b1e3e0de403f8f6f030e007c01080e680fb2a946f58aa100fa28ac36682b98d322a8a053c57d0d3e1a6489d86a1088e341c08d865701320f2c1ea406b916e211c035407d8ebe01f415c8aa30696029c44d8deb1be6280c2c1805508910ae61a580a711361f4c20982b914d9104e6f586cb15410d2e44a841314862cdc2098a4306961f3c6f58ccd1541104e0908deb05de104c1168aa2882737ac55083450d961f3a053ccf50826290c0538a7f006e1f1c3e98aa900c62a7c75c89291922))) (q (ReplayFast.packedGroup 6 0x469c3498a8292f7256449d88b585da3322127c3cd116a093a4acc03700d60184543493d955e4644542493b806e0d1449d893d05da1a6c086493d80d6018457d8a81030a226c49d8a8312ba01f43b9834506a6093c5428063026e002c49e92210f0a1e241cb8377112a24cc49a88471922199c0e98a0d25ae346c3319152912b189c44a493d924e2484494884716ce32443d58667076e074c18f8a0d020201cc396400b8ee60e4c619867d19aa248438a81d116ce002c1ef87aa927701ac0308c9e923f07341e083e8805b00ac01683029177100429b88bb0a79166e0078a6288db018c56940e18ec200b410081fb03fe247c487880912361fcc4878b671222301c28687530a32146c42f859b0b5220742368a6706fe0ab417e81d303a20382236c61317561e9c2369162923f243c5b3869920aa23168908baa8f4734041414391865a3afa197c7590722231417e87a3065d22461be900507de126c0e8835e8c930c846998f0880df0ddc037444f8dba0b9c44843198d321a7434d80ef02364104192413b822a38242b0844f166a37ec1928d0b02760c640af8e3c824f0484093810110990f967268c6d0c9109fe1de872507ca2e841bb827f1bb9243619f8e4d18da3082330c3bd1702198460846b38f5a1acc8cb4521930e10a4290429d8d2e1a444f191f5067e0a722afc9030f3e0454326855e883310642a741ab839a06ac1f4428b96e23004292852d0a22037c40e84cb05160a3c357490781ea434247fc79911d30dcc1378d0086d71c743e1836b0f71238e173858a8bff15fc14144518b7614dc44d421b88a2086a0b6c5ff02d9007e0c4801e86971f0c5e441ab835606bc717407d954a01f43498aa085070a0c1a548d181d2024c1a848a185062652092c12511fd19de3a686770e9d225e5ba87ff8ffe0dea448c517118d220e283874a90f71bbc1bb4863979626521a4c57f06923c32250c57f094121862048c6e847b1ffc1b9419d86fe0b8c1968933126224dc43588770fe630fc17e836105620fa477283e7047a05e4154819d10c10b6642d82d88fbb3abc590879e85730f343948c250f1606f43ee407d954a01f455386c905712106564808f154520b63b0890f0ee2213c68a847690372a2c8fe8a888fd7072c43d837887ef18346c18fe507ed0d560e08b46869714dc29c842301da01ea0b9c56701f21eb429d40318eee30cc570839306aa00c4181875b05ca16842cf867d02e6134c1a547cf8afe1f3a1e8c42913750f3e8ce8b2086d70f441e780190e521bdc59084e30dd60dac3ca47dd9e5227ac192473d8e7a33f400c81311ead1ece638872317922c74273879e8ecb1e043c289f7051e12ac42841a187ce06841f740418ad60102396ca3f120629f236cca170f8a29ca33fc17504c5196e0458862842b1a5c49d821511c606a231cc53d019e2342317c4270aee141c295847f041e014a295c5770be6397a250c259239e006224fc6a10dc5118648c8c91121e2d9c67d44118aca397a1fdc7710f5644841db82ef0efa05d455883fb0b76170403e80890896270c675853d080242044a680151a1d0fee0ba8ab1182210441fd807c882305d4208844b9b220222208c77115620e4c9638cd48817018c0ba877d0ee20bbc5018057001e1eac1db81fc87f7018c3b8839300c225d41ed800b07bb074466a400b8ee2225440c8eb912523244493886b07260d2c00582e505fa31e407043db9e5e2b0a1a5ceb91242222c3b887ab07821fdc1c9889508be2e843a985a104760d2a0fec9c30a7207f429d434b8ff20b9c0a84313841e399a0fec4bd0c0e062c592417591e205d20ebc5790bc24b944748e530d2e05920bac061150a2bec0308a2708b21b4c5344147993a189c2a640fd8d3a1a6c0738906814315742ad8639015d018603089f1014103560eb8111028d028605080610f92018c3be80d502ea03f403e850d0b8e07f41898a1501b62bc445b89271d710c4e0fe80fd00fa143403087d319ea05d40508313124e22dc435846103fe1b640b48a0a862701f42e380610f923ae403141fd80c21f4c67a80d50142291c51e86d9144103f603087d319ea0354050851d01f905d64f7806081fb022434c91b281ab01845a1806113de2bec06a80a101fa28f451086910da6292207ec07d01421df428e80610f920fec03185c70a1a32044938921116e211c5b38c9d186e171c2868a0f14163b5c768807316260efc15b40d58a3a220a050c45900c3035405080610e5a028406a87b300c301842e880a101aa03f4047807d0ee61e04376865a81fb01842e883871252324433284ef01aa02843e39155058d035605087c7014205d4047807d0ee601842e887670682035434980fd1866292a07ec51d01f903561a080a101aa05d41c3808f00fa143403085d10efa093c00787b1123a4a64225417592fe0282085c695134903562a080a1011e01f403091550f8e12bc5d7876715fa0c9c127800f0a3a243444b91730a1a17443808927125224ac45b882f19221fcc06a87e90a4a104430a86110816042c503803116264bac41640d58ee6174406a88a119a9035617187730a1a174428e8c8107260f6c3f5892712420d545028a0b01aa22dc44581fd03ee1044420852481431df428e83fb00c60184050807d02ea0d0417786130ba205843d587f7193a0c4c46f8667070a) (q (ReplayFast.packedGroup 6 0xdc1bf81d3207e01aa0bac045006e01ac0308175150a159c65e806322c60184542856700520114007818d177229248548085110905d601b806b01f601140078567197a2ef401481238682015a07dc061183d03465578a2d0d9a2ab2014c26300c21f240318045001e23c41de80d1005228fc176826300c21f240318089150a01f45b7856d0b0629f405e8a6880530344131806111e219fc0148df3141900a61318045001e1f240318029110a0e0c1de812106560f9c1698a03164e3192068c26300c223c406889ef14190346131806111e201140078a2701f628fc3e480630052221422c8a69077a0e0c19483e705aa0fa449888c105c625743ba81c9168629f45f7817d093a117c0fb80d1024610cc2c540fb96860bb4478826300c231241a08a7d0f9201140078063077a0224324807d0202235205ec437012902b60f586448147125c1ff84b30a7901160ba804501461a642d740a3808a05d401b80fb06820d1c05e89c301463a2c7f292468147011401b8175015a061407d8347068202f44e186790146005419281f102ca1a6c48240bd81f60d04022803700d606140568347014624040ba808f00c602f41db83c9003206640ae81cb09ca19e41c381df1176059434e8904833300dc0358901011e018c48a8e950b7617841c38198830b02b407d8341008a00dc035890102ea023c03180bd03ae1a5c348869508a605940c283b70792428400c8a4b1242252c74a41858d2a1a5c0b28241136a204a056c0fb204e0d1c1a08045006e05d42be860500ea2ffc0c286970d2238b40b289c3015a0f2448a4185830a1a7405189d6830b03ec1a0834702ea15f4022860500ea2ffc81380bd02ca3a2c1e48317103e033474a85351e9903ee0ba8b4902ea2ef40ba804517c6028c07d86970d221a540da876b229a0614297894c830b01140ba86970d2a059405180370a7a17a42f68fe51fee21f435b91c7042903ee022803700d60e1c4808175011e018c05e80fb0d3a1a6c0b28185076e0f2440f8e9503bf16ec0ccc46502ad06168c6824081f72414051c045006e01ac047806302ea02f4811834518d603ec1db8d910ed62ef402a8579030a08948508921014616ec7f28d632371028e07d83b702ea408c1a28045177a1dac2bc808f00c602f46358d9100aa061411290a111ba239c5af81f1006e01ac0518e9502ba05941b686951176000479581f514ea2aec16886af0d96118c6208aae830b0c6c00a825723e103ee6da8345008a05d405e8de31e2a0c7c1208165080a444c225801481f3065c1da4045849e0112053c1ef0ffe3492022c04504c5013634f9138808b01340c2806300fa05d40228d911562184c03e80012072237c2e08198808b013410d81850efa05d434f80fb0d42029c6b08045084613cc25b88690ca2115c07c837306ea09cc8b48f1081f30f2c1e481de808b029c0ba80fb0efa1a8434f821b030a0fec02288f90a6e07f407c84b909660f2c1e4865108ae077a022c77d030a03ec1fd80a71ac205d411686a10d3e013410d85670b02194422b8055008a14f40e589c3180a0de41e580190dd21b9415e404582ea16042b380790d3e12e42598531008a033412d83450ec60b0a12dcf09063e33d45d983710e821baa022c015008a30140efc71f09da0062053c17501f61df411686a10d3e0614031821b00fa1ddc053838703be0fec4cf840b0b02015412d853d0b76181c0c58197019a0dd408083b711aa1eac3e68a9084b705d434f80ed229a01ec784826f05be1fac12d440b82ea267c34f83450ec64584497829b035209bc1bc80c90a790fee0ba8b490afa0d1c8138b5c83bf05d407d877d045a1a7c0268185085a2d24811857d1b22409c0fe83cb07921c7c00c84ff08fa1d3c7d681df05c1029e0ba869f043606143be80a710d21afa116c04d01f605d434f877d030a018c03e87770dda1be46a6831512422d9c11680a71cca1afa116c69f00c60e1c35087ab02b20edc370837a81f701340ba8341169205d434f821b030a1a844ea92d30cf203ec32884571e0608b40228c6b0e3e122c15ec4fb09d908b65ea817386da0332026c6930efa061410d817502e601345584173884e2d242be9027015a38cc28286be809b018c03e86130b82061410d877702ea01344218345177a37b46198393124233545b390a107be0fea026c06300fa17040ba8d9104361ddc116856702e62ee42e98101057a24cc498882f178630cc5108a07009a28f215ecbb900c601f430981751b22086c2058dec845b018c03e86130b8205d46c8818504361ddc11683410d2e3c24080847b002a0c341d08f0310fa10a429e84b90f9a1e9c3d58713076e1d3c4d482bd04811f364998935108e324461589b6845b086c031807d0c2617040ba8d910eee1f346f68cd707f5086e348869900fa018c3bb81850fa60bb43be831512523244490892710d605d46c8822d04360e1c558888b16ce1f342e090650b820e4c0168031213e2aea18acd210f060e4c522421b82ea36442b381fd02ea2ef41e583c9062a086c40f47d38d3200020c2c7d317ce05d60c28353006e01ac030824f00c624ec4ac897b147e01ac0308a8510de257403e81751136002c54049598d32256249dcb43006e01ac127806312b224ec0308a2712ba061403e889b026e25ec51f83291d7224845b3888b0062) (ReplayFast.packedGroup 6 0x7c35b809b0ac2156c234845483332b3400d80a7031221f404b83cd063e0c9404e91d3059a0afc0dc874f0d6e12dc0cc850908ce15720dcc3051389066625b8d750a11063604b83cd064a1a5c0c282cd136a2c620c2c691046d029e007818910fa025c0a5837d079a0c7c192808f016a46c4117833d0686091c35b83b50812029c0c283130b2607f20c2c08f00fa1e744c287ef0f0a249c49088b7111614946ca85a0814f04c42ad8b190ac211a4394854280370f34047801b0ffe0dca00dc0a7079a023c0c082c91632006c48b89b48303090413c80750371029e1e6808f023e09c4053411fa10e007a053c097159a047c58c80a7023a1ca400c40a7811e0f340538f3f064e018c3b0890f10622a5c080808f00fa30ac558411f801e023c1e680a71e7e0c9c080807d016a18340e08131023e0cfc0ba8a991afe29346198927108e36320bac08f00fa02d43b0890f1062363452089af23f9007e1b9801f06f502d605a884b011e42ca0b3c6a10d3e057c66040fb801e18d205ac00f01f601f43b980b4827b03940664137801e3af4568412b98562a6a082c1c3037e16e491280cc81f703ec3b8808f030103ee00780b595a21a6456386930b5902565e780898d3e0592041c2730792446a027c00f15a208e450e8339153625f4047807d0a26020c55a8c7d19321d84643890f1232246c2e185bf0b7a20c45fd8c910fe618942a48c8d11ca19ac081843101122b1c61a843b00de13d462288ab115a22c42a6858710321ff4110825f03ce013c17280b481131c8c58e40838f961cc2035c0510686023c28385850c820354346868508fe064425e84a10c11018e0078aca80c3368c25e89071e5a41e47818fd08087020c01b807d008601143b08047865a4af2022c00f1566286c5268ad10656405a021c91112362f0c3f9870104d2494a01bca3b14ca47f42cd40298ec211b2007c00f12b20222007c089001e1f1c80e8ccb22aa04aa007c045001e010c014805700c600dc0358061008a003c3ba8043008e025451f8085077a22144988d871b66304204ac08900861a4459c4089806e022404a80fb1e4e00a40318043008a01ac8b9800f0eea011c50190230ace0e1c09b89511492281c51e8a4112be0ef40e98875086e24c449a850f0eb6145c5ab8bc310ee3244082838d07160d8c700813c826f01140eb800e81f700a404a804303910256044901d0f8e32f42b38cf50086011c6d48184811300dc035804700520114007875f0112226c03e80c708da32f401b806b00c2011c0148043147e022444d8045001e1d7c03e80c708da02540b387c70ae233d40ba4095808a003c01b806b010a23040448061197a15d42c486631b2a454a021c0470052011400782ed00860d3401b8d1b00d60254030808911362a1453487b100fa249c423894f14fa4b5c0ba40959d86010e02180fb05da00a4022800f006e236c5b78bf900d6018c4ff808900c204dc7c2404381f6010c04a8029008a003c0c68063033200dc5b7806b0b1a210c0008f86833300a4262418d91b603ea091c08f00f903ee257803700d600a4176804302ea0e1c04a8901008a018c8b791288087077c0218a87012b011400782ed0246022403e877b012a011c014818d006e01ac44d8061150a283407d838303a6236c66a861300c506361a082ed0246022404a8037005201ac44d8cb502cf00a40308045001e1ec44948c91008e28340e983870ccd048e02180370246318445a412386822ef4022800f00d61f1c0318029070e025402a88b510860d040918931178615543d885bb0d3e024c29e8655218210b2091c0451822003a04ac34d1b120d3468d809502461f0445c4123808a003c047807d05da011c014806b113601845428a690f62249c423894f02cd0256023806305da134403e8613005201140078d91006e01ac44d8f84808f011c0148095008a003c01b806b00c22a040c68123203a15440ba418d808e0d04014803700d60184540838703ee24cc0f5901d012a0664090812b031907ae02281eb001d07de0148037008a003c0238095145a21ac1a08a45127e2ab4348802900d601845408199012a28b419a886b008a003c02381210682291449f8aad247a0e0c17e80cf15ae02144988387031a07ae6088062808f02540cc81210052011400780471e02018c0f58a91006e01ac02b8061070e0bb454089b118222d24499885714dd07ae01481ea808f00a401b806b00c22a04023808f00fa1f1c2898bbb1521011e0148047012a0114007805719922ac2023c0950052011400780471e02015a0f5cbbd1502077e0308262812b0254014803700d6018447a8a80812b00a4022800f006e01ac030838715020d143b380950f8e210c0318a4503af30440428930812b00a4556803700d601845408387008a003c1c187751522075c55789690ece2d243e38a6f00c610dc1de8d1718223e1404a86ef0de224cc498867b108e21dc0bb90cd1869075e0148c42833300dc0cc41c9808a35720ccc029142601ac0308d9115010636022800f011e01f43bd8029030a2a445168a450a26369c2674185811e01f40148045001e061414c8a49142e074c01b806b0b822fb20c2c185131e28a20c2c045001e023c03e877b0c1e061421b818d140e00dc3ec806a831b023c03e81d30a1e098a0c2c60f008a003c3bd8a3d1416))))) (q (q (q (ReplayFast.packedGroup 6 0x264a072c95b0e5e183c643818c81b3003c05a8ab315a22a643378d7f01b2286c0e986a119aa024c19e8ce881b3003c5598349120e29dc1be8d35129d034e007808f00fa010c7f882db1579028e1cb83dc813b1bbc81c8b5511be080a021c00f016a2abc5628ac7152a170430791fd190e292450b8ff1001e2b141a4914880470394011809d0d32047c0d98693008501165578ac70b8248a2021c08f00fa010c06c889b23ee011455c9101124e2fd45388ca70f8a2852022c33d008a24443b086c90daa0ce436c4045913602d45e187b102722952021c0b523ee023c03e80f11222010c2e081551325010e6538043157228543e28a7080871b548fe8a070f8a28f2011c00f013a1a6408f81b30d26023c03e8ad1157a35fc0218c7f01ca298c069802301460112072c09d0e3a2c64041813081a7003c021809d14c631fc01184871c19010e007808f0366047c5688d7f0d262af404e869900fa010c53187b1124e22dc0698a7716362a2406cc6a1011e0cf434f811b13aa033418f830d037641d2069c00f15a235fc05185650d4222840d48fcf067a03465f2830c8147003c22d8ab314c61ec44948c91124e22dc4908ac512f22a2428687c51436185402d85251dce074c63c840f01b2034c097866d0c2222ac037854d0b0e098417481f90442079a021c71d0e1a003c38e80430e7a023c0d9811f15a235fc05a8b19011e01f4098812b04e63b641be86eb02961e1424088810b45027600786990086047c0d98693016a1c74047807d01ca027435081130f7e1834068827306e61bac1be869f09023b640a580c90146226c2d1886512523fc43c28ad081a3003c34c81b30d2605640078113011e1c74349811f0d321efc30680d10232240c05a8ff115a2298c0e08a1a8233003c08c8ff11499046600781190e02249c4358ff1157a45b45314119801e2b445328abf1b5a28da068c00f011e01f434981b3023e1a6408c80d10b822b445328abf146e36b452741599fe22aca08cc1b3023e023c44d85bb01ca010c35086930d3e26544ea85650e4214f2089c3d301cb1c7409887bf01ca1e7c021871d09c2136c375874f05222672072c71d02622c64098871d0f7e1a6408f81b30d26023c03e8561076e04547f8800f146a286c19a80e481e32f0c047807d22e61f9452d81131489010e34c81590dda047c0d98693011e01f402180f1031607248fb818b039206142e08927123a2fd465381188393003c05a8ad114c635fc50d866f03830e0c4e040f1801e023c03e86930366047c37681590086353405a812101e225e45598ad114c62b146bf8a990cde06141c18513207233544938921102226cc46081cd05d634ec6c681b9820e10ec2d4882881e347dc0c289271252211c5fa8c910ec21cfc1968ff101e21b240dc8a5c81e30c9c5578ab924b6170436a8c2b01e2042453981010ed106e63648a7112da37445568a4704f60d245414199942e06363648a148317003c4b78ab282ab1b2455741198d92285a021c04318fd03960078ab315a2298c80b8a1a8087003c38e81b3023e35340ac86a10d3e010c36f86ed0d261d0c0c6864d09da111c08d86b10ab603940668189031614f42ca8c6d008a29c434140e5801e03b407285948087023c08c864f02aa1efc06683b701da0394075889b0085063600780190dc21a4c38e83d32236100a0c2c92d1a42296a0accd4d0d421a7c370815923cd060653c86d5157d04ae09887b51a5d047e37b88890f86366c08f86f706d61c740478197075a0a6c14a83cf0d3e2f747f3411f8dee1f0c1b5871d21061e547598e4d0f7212cc7d9406180c23b8207dc0510b0a3a42077c12b1569029e007808f00fa2a64289866f016a2b446bf859e808b003c38e808f00fa29dc5598c7f0f8602d45688d7f008a2c647068a6315120e0c3c2850d124e22dc2928693029101160078c7f0f862b4405a879d12f2183409887b5090e0a9c4818a35149a47043c28cd50652011449381d1039a221446f886b1c021994278854d09ae0d7c43f8dc9078e0b5a04bc34300a2104a011c00f149a1f0c38e8ad1011e06cc6bf8ab31436008c0e9860d17d90116007808f016a2f0c042859b012e35fc3c24023801e023c03e87bf16321edc1db8a630f96011200fcacd00020c5200dc01b079a023c00f809900460c948e982c5046a0dcc1bd86a303120082011c01f013a006c1e6808f016a225c16282c904e23cfc58c83270c1a008c08d81150aa618ec200806308a2227450e8c871569008e00f808f013a0f3444b82c91632025c4da401f811e0f3400f802303e6047a011c241030208f200fc01f012e0f3418f833d064a08bc193801b011e01f405a802300020c544938bf50ec2018a011cabf01f62b1a00fc3cd064a023c01180a703de007c1bd81bd16321ce448940a78036008c04b8e990dda0f3418f8325011e01f43ce80b5048208dc6a3814b0e462f241b98b190e8a268c1be860d1e5204c4329833f060e3c0c0298fd90c961fbc44d8a870b42233c43288b712521e0c56c4023879a0c940f882370d361b040778b191fd2137462d874e8037006c1e683250046349458282c51a8e09e414883cd0d2a23b400c8729163213743a74023879a006c192802303de0b141b7824080470f341bd818900360c94566808f10fa029c0c68199030a04c40118d0b03d2) (q (ReplayFast.packedGroup 6 0xa462f2807c8517178c03e42858bc201f213dc49300f909e6321807c84e3125403e426d891e01f2134c77d016a3512131c77d016a1e12130c77d016a30ca12fc7770f4102762ea809c84b7144c40a4003800620ca12cc44d225100de05a8036818f170406342578eee225212ac50d1305093e3e183ce828f1ddc0a341a9816a06a211ec57f04b102363e8808c81b3036408c40b18aee02c210ec02b0439017e19f8c0a800b017c00242378eee327211ac33f07f900be017880a833f16140cf422d805e2012110c6c521b1086e19f83e4842b17f472742038922047a0fed25b011107e68ac846c83ef408403140d580a2161406a822f00a207e2088c32d022104f67f084eb027907c62d8807c83d316d403e41119b160c9c19c8a0703e204440fb8a3d00a207a40fcc2251056251a0fbc6cf14921b543488a4683e3362c11781e88223044419681e882230cb419c8a070222362c193822483df16e403e41eb84520c8a0f4d25b14961a4c88741e78046292a0efc911178621c20eec56f0d8a08ac09e41c98d9e28f2035d1cf0f9601aa086cb1d0d22101408641c189d23d4c16787368367158426d894108a904f608a83430641049e3bc87aa806b074c19c866b006a0fba087c10f0279003e0078126835b003c46841a9801e206a0c8c00f0cdd0636007884c80b3003c02c418b801e2d4a0c2c00f12c5052600781488303003c90a4175801e389a0b0c00f2381056600791da82a7003c8704141801e465209cc00f160104c60078e70825f003c1a8412b801e28d208fc00f1565046600789788227003c3ea4105801e2b42078c00f14ed03ae007859281cb003c54c40d3801e1652057c00f151102560078a4c8117003c50d4089801e2b1202ec00f1579013e115825480871a64057403d801e02d40118ab315a22a24021804f08da184c03e861f0c3a18342e8897900ba249c490892b116e2d843f9808914c62d4c1de8383007a02540a58bcf0b7216cc045848f1ee6078c03d816f01a6153c1538717055e006456283e7064e04740d640d397421af40a980b70a4d02560078a6306c60d943ad82eb05d20ad4292869300b2103c55e408b8b722e742d9848f1ee601ec075811b050900f60078ad114c60e0c011846d077a2acc309807d0c1a02d4526805721c2311c0a58a1b0b722e7401e869902361f148ee4089812a1a84371808916161b8c0448f7301f2022a04ac49f0d423dcc04485b9091e481c781808b979e03fc5ce8105003101760078ab3004611b4309807d0c1a010c5688a890ba225e405a87b10f0a166c1ca849f0d421a4c7b98abd24421f6c153809500322c8c0b18b110209013e0078a890ba2008c2368f850b36013c39387a70f561fdc1db805d0116023c2a7885911fa1c6406980690936099c072837d23824804481869300fa339c286809c81cb003c2e889790f0a335449389211252074c45b8c91143612a47f089030a4a28d4526821f0d79034e00787ab076e1fdc39380a312f20d7c1ca878519aa24a40e98c91143619947f084cd0da628d202ec00f1e5e1a64562404f801e2a242e880a312f224c449a8bc3192230cc3c0878518f219941ca84a710a21a9c1454043801e2acc5688a890ba2008c2368979016a2a64337850b01463e142cd804300fa01741ca804f09360d7c34c8ac50dfa023c49989310ede22dc5e187651e0d023e39387f70a99017628585d10f0a3354493892103a6073445b884716ce213c29385491ce61fdc15b404f801e17444bc91c1072a481c1db87ab161a24cc49a88b719223c1c254866508ba132403740438a161744011846d02c21c9c3d580430eda248446e8ca10f09010e007802308da05840f291328047003c3ce808f00fa1a4c0d9811f016a1a64011804311361fbc02780a712f22acc5688abd158a2a643378a8900ba324c051809d0812034c63340a78f3a1fbc047889b016a01f406c80a723ed03664b686c912e1029e135896f014e37443078d76814f47f464380b911be244433386650ec20f8c3c28927124209b445b888b102e41f42cf8c0909520fd460b405d801e1e743f7808f113602d403e897915662b4455e8ac5153219bc544809d0146324c53b80d320fa103c06c88e111be211c5e1888d0c421e2402e80a681b3003c4bc866518f213bc50d80b900a2230458a847881a722cc5b888b71062237c49386210cca1e24037404f801e100a021c69f001e008c34c811f03661a4c04780d300863fc45688d7f02321a8465483cd046e40ba021c0d3011e01f434981b3023e1a64011804301b2044c02780f101c9044e00780b515662b4433791c1143635fc4e040d9801e034c047807d0d2606cc08f86990046010c05a871d01b22acc5688a99238229346bf85130f0a249c4238811129e0b8c53b859b068601442bf841316310366069808f00fa1a4c0d9811f0d32008c02180ef121e20c406c89af01e22ad40c08c2b00a215fc080834303b903c604780f081df1d84364832d148d0366069808f00fa1a4c0d9811f0d32008c02180d90d4203a42bf8051011e01f429c853b0846181c1c08191064e050408080ef016a47f4040817481b302d40c091fd148229144a78a3c81a7023c03e86930366047c34c80230086034c06c8113069229c2089c08f00fa06cc08f869300461a6402180d301b2039402780f18d92) (ReplayFast.packedGroup 6 0x61c18790731c9a10343c780b30116085407283a30b360df4236833517d2047a19ac3bd0ef244bc61440b381ea02ca187c0f100ba0b1634c86cb01110b0603186f713121e6402e8d01245e1a6409586cd0111061e2908e4c82b3218c03d413384da0f1a08bc69f13aa0c42010d0730041041e10282c080930ce45054021820e01240998117042a0154193802123f617f403b844b0d6a0b14384901302b2266429e841f0236265c066910302d505c638f8fe682b30c24160830f0126101c261874911a504ce010810723f6012403b8bb5113d045e1938021020e47ec87980490bfa04cc08b8ff91086116c03b81e105de14748fd8239067228543648f0e822f17f4075811710c504ce09980eb0a71041e02485fd21e60c9c5c680f50a8e041c102853d083e47d406681b1027e09242244107809217f407a80b300420f440bf40bd866e28e2059c42312ad012601083271c9a151c186830b01ee01ec10691fa80430f941938049020200845c68547053e02cc61383208167008407a8547171a0a7c680817101ca0eac726838102420f94024810105de08e47868205067614f4439841f104602cc0668107033605ac0ac4021864e022c19a812b25860084726807b01ee0c32010c32701160cd409592c31a0202f418681330a7a14e41d184bf0b360084091900d030e03aa05ec08b066a04ac19383e5009204041908229068d008619a812b07ca11b41de80bd01ca008416240bd88da03c41f2804902020cd40958c1d011202f40ac43e587ca022c19a884302550126024849902560cd40458b8d01ea151c2bf829f1c9a34043fa4499864e01249618d01026603dc03d8215258634040998f0d022e0d1a099c30d0a7a108c7264049a0e6012208bc229022d0126193804901ca0084162812b026606d419a811501150b16164832720f2015422583a31c9a0b1429e899909e6107c08d81f1064208ac13c42c593960f1c16082c50125112e193830d04871e6403fc0f717690086193818701ee03d40458055066a04ac9618d0104860e8c44f89ab0616497424c8e8900fe0082121c18701ee090c0c380f501160cd4095832713960b041a3c0930d3e018a160c22905823c52187c533083e218c4cb822905830c8412881bf05820f5a0c3c327061e0c3414f83a31c9a0eac68081710a7214f4045841f066a04ac4cc89970236242c0b580cc809311b4193815911aa0edc1de859b07460dd4186830b030e0124121d25d00c505662a0832705920d1c07b80f501160cd4095815904860f1c031925d04da3932121c0f705920e8c919844b0f2e126403d84b5083e19c40f8415981ea0b24075815909e60f1c03e923304862d921a3c2c90a820c9c18683470a7214f41d18e4d09e612fc03e81f10f2606f433a8c25136a09dc03141af835e27ea254cfd5152d129e03d8d010a72064c3cc44a18bbe132c46b42a38f261e5c15181f105b62cac95c449f84f607c224cd0150125034635080d0892f171c46c44958d3e1a840b2414384d2175c0a144938d2a1a5c23244918046018a247c05109fa16146ac8d7b1a71123613d829b03e1121e13681f088fb057403e447b8a261ddc71d87f70c5a3bf44a989ac88f30a1447d44778876161a237c5bb1d8a0a42233c211067a437a22ac56f06e2158c74e86811ca615647d184550a021a1a232c16505b511763dd87e10e521e7a22cc56f0d02410c34444578c46467a14ac33f0b1d0a2e145829500f5114e23e84e91d211146280829b0d15112e1488b64835b06b48c544338f32272c29e442d98f2047a209c59f1baa199a205cca522d63832202c69700bd100e34b83dd08030b6c0f782cf057a1a5424c92c900f6136416f824487ff1a5c1ee80ff11e609e48eb81ef088e2dca1fed0030f2a0af480243fb86fa0e4c3cc810487df084435986b687a70b3c1e943e587a2243215cc7c30fba0ae466f43e396ce213c047410b8d22042a1eec69502c90f4e15e807a815b0de407f80ac879f1c9c5f7854e80ff0264056807e84f30ad413c801886b7040408a835a831b1a6c112811b03190d6e1ad80e4879b06f40b543c783e244b403e43b5937e33148c282da871b26fc25884f3227e0b6c9048d75031233ba1c5c57f17ed0e1e12089b505b50e061d18546839b07440e68476821b02541938329021a04aa170c74b0e5230943cf85aa849f10ec2078b06804b0d143e1824f004a0b82112c69d0d360cfc8fa822501f90dee54d8105161e2a2a15bc1d3056d00fe3e1803f0fb90dc63e7862f0a561c1c733436f8ec2025218ec50d1caa3baa07ec69101f902a634e8321063a3fbc0df86910d36339400c92e3061a0f2423780a90e124302054c33d0d321a442378fcd00f61c441d580a886db15ac3628f9b00310b2e79c82cb12050dae2bd808c86cb1b142b7425b8c46096a1a8c33d17f9000e17280028147175c051434d889a44c21a3c07923490d163e187b2853b1a5414e43418b2e181a18dc5970cad0c5e2cb8608862b165c30140218b2e0082183c597092d05ae2cb816a85db165c328407d8b6e01f216dc5b300f90b5e8a2807c82cb059403e415b82b601f216ac5e900f90b462f6807c859f17c403e415d82ba01f20b1c16300f90b262f5807c858b123403e42bd8bde01f215ac64700f90a9e31b807c853718cc03e42998c6201f214ac5e700f9))) (q (ReplayFast.packedGroup 6 0x3244487883116ce244443b8c070042078c28e877d059201d4021895f16a2035c3ab87591d061de437b8a5714ba1e642a4832f07220df408081c517460bf40e381d31eee033c1b48a0881af001403981110ec22444010890f16ce21dc164804300ea1eac040d1270d321b248b14043a2b61de4021407580e60d32021c60d0102456c16d83bd248500860b681e3004208542b2900500861bdc253826f16ea0134611402180e6008408f8005012a04640f180e50322010c13a877705da144c37b8075126624c449b88471cf222343f986990112035c07983fb011618946b28d3d077e113a06bcb090b7634043c785a104de052c1bc407580e62c2437b82750eee00143d586a1076e23fc6a49005074e1e3c2ff80d70f45010e0318021800a04445c0802103c2078c0d78215200a15940028bab076e01d447480f3008501d610a90050aca00141b981f30f4601d40d886a318262ffa0f0c1af00e6078c55686c920a22aba0d8cd5706ad06be0108777000a01cc08881e308b60bb43b08911121e2d9c19a841f049206bc0d880f300861bdc3cc9005074e035e211850503c2035c29e41af8ec2243c488835314962a5c15d87a510622d9c44687770a2634f40d7884f08be22640068efd12ea39a4227400d801a0fe42d342498eee2d9c20f82bb106225a45488a45046e144c69e8e6915621a642278aae8043078c00282c904ea03cc1248565034a008429c424980e6078c16480f304ea0014088851d0efa09243b08911121e246448d8c0716ce2fec64887f305820ad44a482c5076e1eac373832f258e0e3c0e240f38afe0e2c29c900501e60f32162c275059200141629005074e108c1c5853d03963cdc1c342c585920f340ae8374858309d40028a4a84eb0b2437b82750f310ad616480731d061eac1db8ab10dee23fc13ac08d200909060b289b50481092616480050c1a0b6c0ae83cd074a401421183f681c31dec07042098d3a08220f1c1e3061e078c53886992291085e55686d514dd082618c869b07920f2c08d90450ac1078e7df8062838b199c29184a083630b2468083a500e600140888b81066a0edc4744187858a03c2046c26d092a01f2039c06d00e6158c046407386d601ca0b8c5a5148d01ce03981710e062cea039c7d10bea15dc039417197d2018c0028be9008e05c42798187159e1d844878b670bf62fa41c041a39482188c4af41878bf617d4002807d1c1e2cec0c4870b075905c62fa853d0bea383c6518b3a82db2b040628ace826704cc1c0413f8d32018a099c93317ea2b6a075c193031214f4279807c81af1e641d39005039614cc70e8c0518a2122c00c83cb038902ce5c0838080ff0a643f681f080e7141c743868f031e383a021c5390396010c0c983a51e6e1e8a021d25d04ea01d43d140218396090a002d07300fe39342fe82c1000a3b8405983a907460084021833f0ec2243c5b3883101d601cc099833514f62a7455b894f01ad03ae01082c100fe39342fe80051dc2010c3b0890f10622d9c19f83a301d60d1c099c3b70206101c64b8a9d1822295a081cab7077a296a075c005067e2e34021807f1c9a17f477080b301ea061c1d583a3026614f4384838d048607c40d88f71136a2e5409f83230492269a039c6ff0bfa09b40f8807d136a06f438f8276808723dc002d073008643cc03f8e4d000a085422d849b07460df416080210ec224444878919041222345b388311922040c0398a67153a2adc1dc83bb0a26101c0e98c8d107e19aa021d0f300fe39340028215084617f41d1837d0582008429e83c704da1d84487816d16ce2b3c1de915b04b1001603f800501d6010c01090f305821d844878b6707461032021c3ab07461a8434f89d50236010c06640eb80fe0e8c72683a9000a05c42268021058243cc3b0854109360df48de80ea82e31c242fe826d0d421a7c0f8811b056a09e40b890e91c6103ae488890f1232246c43b8b6717f61fcc4a483e707d203ac82b8a1e81d71eac3d48bef03460abc1ce81d303a209fc5044005a1e601fc72685fd09360e8c1be82c1004203ac43181e302661d84487883116ce2444446820902060014039c777083e0ef403984d51a7a295a002ca6714f62a7455b83b90c1e23946158599086a0012104c90f12362d9c3f98103066a415c1f441338bfa05ac09985388207283c5048c89143d01ce1e083bf077a153c52b88a300e6040c12f416d92361fcc96383e882d705ac29c407f858205b44c3807f0d3234049178ff082db01fc37b879880ff41cc03f816d21e6085c1648d010676159429d841d0622082408d8b4d0ab6033422381bd06350cee10b8d01059205b48798989058200849178d710ec2243c5b3833b07a1107e71d87a70c262a4210bc16d13121e64188830d067a07b410b424380fa26fc16d416d858201fc4c480f702da085403d922f1ff23fc20b6c2c1004243cc4c48243059234049178d7102da1d844878b67083d05b6160898904863404917816d01261a6c7f8441f84b2457419a43cd976a1e620b5c3c7076a14da021c3cd02d6158404d80428677468c1db833a80ff01fc6808987058248bc0bf440d9562231456744078c1e184c54e43e5921e2d9c1e8c47304b101fe3cc86b100fd0e0654b91211ded0d1e4878b6706772b3c19acbab1dee2a4203fc07f0a790b0601080630582) (q (ReplayFast.packedGroup 6 0x1a642fd859b01ae0b8c1bf818f006a14346d3875d02562e5c08440358522035401a82990f3615ac5b982db219215820c7d0f3012a166c17183bd01ae022437b87d101ca05d428589331b4223040e8818e8197018c020c0410196068e34980e281ab0a4414c84590f35032e02081b10bf6035c0d1869321e6032c488890f1236301c43b8b670fe6063c11b81cf1a22189c2a7885501aa0ef40e581db85c60dfc7058c3e81ab14345b890f30fa2297451d8d9b1cd201cc06a41cfa2c6297c52487bd0f520abc92041b18d3201020d1c69302670014059ca830d321962020cacf0fa2010438180b30d2217ec879813303461d84702832d03fa06c40e441a3921e246c5b387f304b218340d183bd0b221c4c525928b0e99068e52f86cf14a6141c441856b0ade092c0ed40b385221e4a020c5fb0166010400290f3150e068c0e541b7952a06bc50b41a38a1a032c4888da114c105c628685c924cd03562dd8cff08de149413e840f043902ce2fd90f3008202cc065c76101de07f2059c7d10522243c5b382590c1a0a8a020c0050bf6032c05990f300822a1c0bf8d4b008e1d844888c0701aa29745238a1506fe30c206ac50d082a1d848af8910816743cc06585fb0166362c2548141224d02ce0598327008e0cb406a817081971f4414881cf0bf6032c22681b721e6362c1488e0f06fa068c88b912683471134525911703462972065c22f05221f443c980cb0a0e1cec3a386c70d362bb20dbd0f30fa2001452a8a3f077a0674608860d036d07463bb862308ae1ebc07887131105073e14c82a283973e7c523418f8fa20a446cd40cb8fa20a443cb8793176a063c228868b054e032a0e2c163054e0b6a0dbc291054506c602381af822a15bc1ae813c835b01444c641a59fc20f241b24009a58a084473f81930f1a259400441a38ec2067448881270b22301c43b826482db0014543412f86560ca4097416b808e07746c54153853215620a7c1d5191d00a605780e50a1600a209ac2650b2104266178108825f04ac084c1dd0115040e153801881af1de409a40738a1a1712021c5c91a3100d614c829103e100a64ed808a801b13840f440078696223c3cf84ff058d0016006869300c600140068007160633b43818d01053e399a003c073000a00345818ced0e062682002c00d00e6001438180350052109c3e78e67086616ec00390dd00ae0a5c52d8c87141100a601a80290086035c070cb5914f5035e0028111174a01cc0068b670d260f42021c00d000a04443b08dd7000a01cc01480350592003438187990086243c5b380d70c1a1a4c12c40d785b607c40c4922a808704443b08911121e21dc5b38043182201d652f86cf14a500d603a800d0e0600a400281110e1e00d421387cf1cce1a5434b87611222301c31c8d01000e1e3c149812f138a0de47789169064100d60068dd7001a1a4c86180e101ae184c3bb8005001a0444014807502061c0c5398761121e246448d8b6719221fcc39387a70fee381c38986930d2a0f6c2058a17039e00d41c78e1482071a4c3b0890f1062101c5618a97117e29d2074c2e511c5038601480730405035e03a800d0e06001408882c90f320df480284290a7a033c4b381f5127103260e48a4880eb00340028dec80531a44006c00d092200340118abb000a01cc0888029001a008c0f3844d15621d844888c0716a229840f3837f0dae0b8c091851d180e231c1c88c3f05fa146c28c81fb0ea616a440e80750ec2217c1bf891b0fe60ab203ac1d11a4d00a6800800c804307442e18108801b078c010800d158200142fc81f914a2299c1bf80730052244460382fd019e11b461f8ab700ea159429c80e1059101d600285f903f22944533837f00e600a44888c0705fa033c2368391187e246c3f989191922437411c8ab7153a0384715837f130214743be82c90a7215fc50f81d319ba0a040e282ad0772185c32d400d8042078c0398005001a025402e859b023e1de41de80750192184c3d58933126e21ac3f9893f1b0e04ac3e2808a8193078c03a8565000a003404a80210b360ef43bc805d059205ac29c80cf078e09ec064860d0f5624cc435893f101e04ac09e808a81930b240d2841d0aca14e40b582db0d42032203ac005001a0254010859b06fe0ef43bc82e300e6047c0f1819101ca015c6088ddb1262022c43b8153029636ac2bf82c902d601f416d827b0ca61e2c0db8ade801b001403981e30042003403a80e902061ddc088851d01ae24cc498893710d62fd443b87f3194e05b417183bd06fe30fc158924105fa0d84154814f259a205a0b6ca5d14121b247238a5e81af01cc0f18021001a01d407487770f563044893905101ad040e0888b8112bd03a6306861315d225ba03ac1e3001a159401082c902d601d43bc869914ba035e3648a5e80eb01d40f1800d0aca0b2429c802101ae24cc4358bf5000a044406781e30592069420e8021194e0dbc4068a5d14121b24074869d14bd03ce34c8a4881af09e430682c9034a10742b2853902d61eac1db913b0d321a842ab9069035901d60f1800d0592159429c800505b638240e5400d800a01cc088802103c6116c3b08911121e301c5b3883100ea1ddc0d18335083e2d4408182bb0f4a1ddc4468c11046e295c472851312a639a4006844f08f501d6002807302221d8448d87f31232) (ReplayFast.packedGroup 6 0x149c2928d9f1c52167c216840f016e131c24280df104222a202bc011000a0074057850d006a047c2de846d0c260e8c01c88b311ba149c21680cf18be022a00ec00f0d260074071800e803b0204008800f000a034c09a850d0eee184c2de801d077a009c4a280571262128c231888d0b3e0fd4263848515e613d200ec5bd0c2614343bb810b126624c449a88b7111a324400e85270a4a167c71486150cca0fd4453823a821716f4309850d0eee08dc5d587f70f4e042c1ef812509a6104a03cc5bd0c2614343bb890f08c22d9c03c40d38d2602ca040c011001e1bdc01a80050ec2243c5b3823701a61434040800f026b1a4c0c7410982aa2ab2069c90f16ce2444446877705de2a043098bab004e0edc52a8b65173616ec0a58c87185a1cb450640818c2616f43b68027021501e6085876c80ef338c3294011801e1a4c0078035000a01e408f846d015e0174069859b0ef20ef4008809505c608fc045807701020ca409586990112049c49981750f8a035e36580f08103034c2cd837f05c611b41de8779023e049c4998931126e22dc435881110ee1fcc06b8ee505f61444424407780f200d408f846d001e034c2cd83bd000a02bc0088095047e022c02e860d032238242b98186802301e400780d30b3611b437b8035000a1a6409a83270102056c03b849b057a09b4008810900fa09e47b890e9063d00461de8127126a324449980890ef202bc08f811901ca05d42858b0d10ea1bf417582e90876004445884f5115e19ac0e9819c810306440408e4d24121a84167869f00f648bc4d2413580f20174007869908da034c2cd83bd006a047c37b8005026a049c49b87f302b60af43cc837d05f2247c04581ab027606760938933108e02243bc80af023e046407281750a162c342a482eb05d206e20adc07908da003c34c80d30b3600d41de8127126a32444998847000a02bc08f86f71c9a48242dd82cf085a01ec045922f06b60cfc0da41358d32022437b80811c9a4824167807b245e04ce366812a810318340844079801e038c00780d30102003c069818f026601e40778911121e301c43b8b670e661de44ef83cf10aa076c887407982661ae40c7800f01a61bdc09a833706721b245178a15043601e415e826d035611d48e782770e3e06f403e41358d72034c37b8761121e2d9c399877918221644614860d0e26056c34f82cf057a01ec3648a930d42046c0d9913d1fe104ce099800f01a6067408887611222243c603887716ce1a645248a5f06fe1de409a8c10833b063c00780d30dee00d4002869914be1de40ce8327066e0ce45188a17043606ac30687ab08ea24cc3e291cf108e24f45ca8da483570af437b815a833b1de43b0890f12362d9c3f98c110b222fbc764860d212e04940ad82af057a1a841f681d3142e086c02f418f806a2ab401a800f02ab1a640aa415b82124822099c133001d034e24a80d3057a0232069cc05200a0dd41bc83cb04de006403d827b059e11f2065c37d01fd003e00780628083324430a401d8b9e0072007cacf01960104007803507ca1d84088833703ee0d9c51940cb959e0d4c020800f0e0605b428680d3019616f4561810b126622dc5fa85250ec21b4420481110e6a28ca085c5bd0c261ddc5d58257046e2e8404388df1222199c1ef8760810f14345b8808681a71a4400740578a1a2eac2de8caa8083003c01a8acf00821134530912102b60d343d580d30c1a042c02b415b94c21134499819d17ea292c3b0818f21e10106007815b0d2201020adc353006a2ac40028a87159e25d40078703152e1a4430c8ac3036204445258761161e2fac488890f1232246c21e843b086e301c5b3883119221fcc53a929f0356056c2a7845f146621540748df704ce087c2ce41b196ca16ec15e8c87052a28620c7c18f0e0639fc96287350f1e06c20d5c61b128606aa0adc7030d2e100c79483dd0ca6309427f84e30e9e01f416f83d28217003c38184010d22010434b86951c8a475c0d9815b05ae07043a782df19de01ec15e879880831a5c34a8e4502ca01042328279079241b2020c0410f1e0ffa069c00f0d2200d4002829d1c8a073c069860d04f209644998bf50ec20c9c8fd822b0641034e722829d0d2e1c0c2b0855b01a60024234810b0d6e0c1410983d30f31073e1d183fe83630ed41e3400f801e018a0c6cc0716e232cc06d86aa801f003c567414192322fec4888c0716e21b54400413b859609e2007cabb001e050436487610daa2b0c1938111036229d2043c88d0a4e08ec714400f9576243c5b38087006a08dc0078005150e2ac428685bd0d921db2043cabb010e3f6a05fc727118e133405f82b70cd5021e55d8087194e1b543b08327022208948fd81b11415021e007816d121e2d9c608808714c2082413c83c91cb1021e0078035121e20c45b38005152e0d3497c8dc7020210c436b8a33045e1114043400f95763f6c0e7860d001e06340888761121e2d9c2c8820914c1003e35c81cf0196187c30e860d006a00143d2818d02222a1c3b0891912362fec3f9812514960abc0079241143204ec530418d806a00140c641cfa1fa032a0d8c22f0151063634e818c831f404c84183d282130af424340d79b964baa06acbe112c1032e01a8ab08083400c1fe82cf12c900d600287d1008211b405780cb0dee1a4c879805d012a)))) (q (q (ReplayFast.packedGroup 6 0xbc02d82391c8e200450e406d800a2ad44be8761123232444888b71121e116c3ad8d9f00da391c50e86d7028101b60028027156a2b544188b6721322a6c7a487f7175a02fa033c0871709016e00280270ec2244488588c6805f001409b4025800a079c5278a45148e294479980010d9203ca006c02500ba02cc04480d7004a12440598025011202bc04a805d08da016c006802f0a161434072856b0532382402bc32b011500be19380af012a0014013880912420414366812b005e01b43538d66805f009c06780db011616140288d5b035e051421880e502020242006c0050a0e022405781050eb60b8c17282e705e60bd4178859b0d9a04ac00686f116f21024195808b0b0a06bc0cf91c4801b001401380890d9a04ac2368507020a046401780630dde1a9c097852901ca22cc45b86fd06562d9c49387df0116079475c87ab0b0a356c8e284950b761834006402f804e015c49387870bb600bc5bc405791d622dc35780570a4d016e0028027004a01740578095020a019c02d86f10732080417d886d10ce21ac58b8809124e1abc28f878680b7019c01280b300ba001401380890d9a04ac0578095020a016c0b080b501a61fe205ac0db035e022a02dc005004e04142368089023203940ba850b0dfa2024459805b0fcd019e0028027004a02cc044805d015e1b340958507012a041403386f10732080473a892711d621ac35783030812036c04585851a39019e0028027004a025417382e50eb602cc044805d015e1b3409581050232019c0178161016a06bc04580db0a5222f445b8b97124e0c0c3548782816b00140138119020a017405780670eb611b404480e50dfa0422033c02705ca1d6c03389f30bb6037405a80de8213001417382e50eb604ac236805d015e041408c802f021214a445b89270fce176475c4109800a03943ad846d0a0e02bc0828119019e036c045858500a2356c8e28343028a11fc2188441020210bc2a5849b108e1f9a071c0270736176c06e87f8816b009c1cd85db016a149a06fcb990fad034e2dd85c7053238e402540b5917a22dc5cb892706061ab43c34025804a0106059826a804b001401380410246008c0128abf0002125c00281e705c6006c52e404f80462b0a020c0b308ea0014020856b016602d40128ff10a0e2afc55c896d009e048419680511ab61d8423f844312222ec42178bc3010a02e452e808d0071013e0028027157e28548c780db12222dc4773804b0b7647f2020c005016602d40128ac11fe2141c22d8abf157225b402081210b0a0cb40288d5b238a1d8423f84e11af611044888bb11786021405c803903d2125452e4041a31e24444878831000a009c55f808514ba28545498b7117b60ccc28580db195a171c2dd8d15118e0b94173822d07e20fcc30684650d420102025c2990ad6141c34391ff05b5009605984750166009402586c90dae150409081b71461012e05a8025065a161428380b3006a3fc40288d5b238a11fc2298d7b088210bc5d88761097e1a1c48d874f0726071c3f98218806b001405991ea804b02d405980350ad602dc7f886c9142e036c66d891112322dc45fd8ee702a601e43408443088e040408d8019004a07b416e804b009d00d601380b70d92285c54a83330ec2142c4888b71178606345ed8e75006902de00291ea816b072c059c69900e6018a043c08514c102060138761121e20c45b3862d105901ce34c8a4b065a01ca03cc2990ab501ce01f8a4b004e000485e406d804e318a02bc5db005d0106023876112222f0c01f80011acd00fe0028acc807300140138abf00022baa01acd1f05ca0b9c0174027800a02d2012c333025100863bb841e803b09e4007c49f05b6058c00c4009947e142c52040078a1a353a002c007001e33b4581819700460024091800500da00fc18a82b91829001e00e800f000e008c55d4007804a00840048111000e1d8448788311222003c00481e716e2048c0b88b4f0a1a008c01f87dd0572183422688c705c648f4173923f14be16f4127834e804b00141358007801e1f0c1a2800702fd0086036800e8013002400ec02500c5004631f86410f3e40f2004c00f0046003c01f801d0042003c0088761064e1a5c00484f723f500269628e7f0012064c5da87c311861cd2010c005001e048c3ce87ef02da009c4888b710b7a149c48c8c9105de185454b89191922243c418860f185600844528fb6803b0044381801c804f003c008897315610046007802300210096011800e802343cc0078123000a1f743e1803f0c1a404c2dd8011155a321c50a833f0f2204b418a84b905c1007600787c319f20d2c012879e8023003c3e186d514ea001c7ed400f800a00d40078011003a015c05780270d260172013c50d08da1ddc04a811f0232020401c859b1b7e009a01cc5bd0eee184c1a98039126224d4020807880730d4c2de850d0eee184c11b87f70f5601e444288df070a199c332808f07c213340348073116600e41ef889080f32dc45898078810316f4286861319e222cc5b382370d961db202bc00f00ae068a03ccb710a1a14942078e691192021a02bc005003a00d4008800f0d2604440848761121e2d9c0138079016500760078693003a01740088005003a02bc286846d0eee00d408f85bd0c260bbc02b859b004e25144998931126a095445b888d1922) (q (ReplayFast.packedGroup 6 0xf04435884702e2394436e8d3c810703cc08c8389010505be2cd846d01e616ec2f98263030a1bec137892712421c4c38a87170dd604ec5b3888b09020b9c0c681048287141c0a183cb06aa080c29f841d0d42057c06641438a0e1bb438f86a10e9e0b7c14141318a0e01448e2823d1af64aca093c285024b071424a848d104d016e2b1868100b61b1435090d4811f158c142829902a615bc0f8804b16e5020e1718085077a221449881271daa04940be801700e20abc0ff820105b101a631481268017000c248800d000601742368101027e03cc0b0811f012a046428e80890d9a002c4998931126e21ac5e187f302de4884134806500d6132c354885d103a0bec18182ad05ce21e2005c0890d9a04ac079811f012a046428e80690322304408281290b360edc38980630d42020c03b85c1001501de0438495039e3a2c1ba807b032e003c03e827104f601da034c11f011207cc36686cb01e6058404a814300c6025408f81310b3604ac034860d0c26021c24a82db05a2353403d8e8b05be0edc3a68713024901a604a80f302b624ac3f989291922249c475811f0262166c078856503ca04ac0b0810503a2023c1db885b0f8a022c10181d3055a01a410082150d5e218433441438262166c07981190286018a098c0f3010a0ef4608888519ba04c20a1c1430c1a184c043849505b607bc168827b00f6060474541438dde1bc437681e503e64a7c094808f039a153c389835f00d6050c49584ef0fe61d42035c16f244209a41bb4027804e0f8a002c00500d5030601380c0843f009c18e421d800a0d0210dc005062d0866002837a807b001401e408f804e023a053c005014d028e01380a2813b009c04e4045800a011200dc005003500de002803681f3001407c4217804e09fa10ac027099908260138460835300140d44203800a270a0fec02707a907ee0138cd482af009c0ab4183804e060a0fcc0270a8907ce0138f2e83db009c31641e9800a3f420f2c0270e4d078e0138d1083c300145ec41db804e34120eac0271759062e002818a830b00140c241d1804e1fda0e7c005121107060028aee837b009c8fe4175804e05d20dcc02710e906de0138b2e836b009c4f941b3800a3bfa0d8c00522c906ae002914a834f009c15941a3800a44420cfc0052245067600290c0831f009c6e7418d804e169a0c3c02713ed05fe0138ea882f7009c3924171804e39e20b7c0271ce905b6013892282c7009c714415b804e2baa0aac0270df905160138bee8283009c1c2413b804e204209bc027185104d60138836825b00144be4129804e1e9a092c0270f51044e01385a08217009c2cf4109804e0d8a082c0270f550406002811281e7001408240ef800a293a06fc005143903760028a8a81b7001456340c5800a2b5205fc00514f102d60028a9a81670014305409f800a0eba048c005076501ce0028abe80db009c3c04065804e1e0a027c005146d00d60028a64804b1bc443d4003800a009c0018abf006a008c0008024806b00d45c24039850a07c201ac005000600e454980350cba2afc56080731572291c4b6800d0a3a1d84020c027178609846b384ad010a2234603890f12362fd45b388310fe611c404f8d051a22153c2a688a31196233441e86f300ca323c14685dd03aa0bfc12f403980062aec5c28005001a000c01a80731572291c55f808514ba01045384035800a000c55f8ac100e62ae4523896d001a147455680350c261704063800a806b00140138003157e42fc5568ac100e62ae4523896d006a423c07791fd1246028c488891b157617543308851051a301c3f98a5d191e0c0c350869f092a3fd406781a6806b2e145e18039000a2afc5e1808504c201b452e4003800a009c03980350006048c3648ac7155e1704011889c8007001401a8073001a14743648ac7155e29245648003170a00145638bc3010a09846b38a5f0b7617040278000810f0b54046406d892a16ec602801c809f007424a8c048007009c4b88aaf212e2a543b08911121e24645fa8c011786301c5b38c9102f6488473a87f708360d7c449804f0eb6145440381fb00060bec36a87e3082e0e143bf86ae809f009c4188b670c5a472a01ac073006a1b2402740358d9200d202dc71f010500d601a807315922e140138073149225c432e800d0a3a2f0c0428e751ace3ae452f8ac30dde16ec02d867b038a1254046816f05b601ec14d8b6d1d15016e0398a491586021452f800d005e2a540208474805f1d84017890e808300142b186810d861c7c00c8c05079209cc1b9804d0d3e35840c48079060e34c2017c02710622d9c28986231c76213c31687f70249009685f8922802f009c315400d800a005c006803d00c5005e0208111000a009c0068017157e42348fe8a46802f003400b85a50ec224445e18025042e17441304025800a1b5453c401f8d3200fa00bc111000a009c00f8a8b001a2a045418a3f12ba1d845438911121e2fd40118bc316ce2a3400b922104d20ddc3938471077e1a643ed854f106e2a1200fc005004e0034012801f157e42348fe401f804e0014006876112222f0c01781230046007a017c027001a1d844888bc3004a00bc05b8aeb00021b240628edf155d00be013800d0ec224445e18025005e1f4c575402f800a00343b0891917f624446038b71004a116c4be8ab500da) (ReplayFast.packedGroup 6 0x2a12019cb7104463b9a004c01700161974004803301e6025423680890b3602144988081077a02bc77b807101c900ce069803301b602fc01980ef006e0dfc1718009002e002c001837101ba3b1c03280df0c7a15ba019c037002e002c8b98075149207241de80030a0e0dc451f85c71dd645e4495871314961fcc37a803307cd01d625d8037802e002c01b807480e3158c3404065816a0ef47ea403590fa1a4c26f4009802e002c32e8003001203cc08c809508da02242cd82e3010a0e244428931013e02041de8c11046e16440578ef7093a05f482c83e7050e018c07280cf03ea05e4169807106be1bd405282a50b96097469b4009801200c400480c9030a002600b80350012049c0624009802e002c0018371006a001c22d80090b761a940328a51149228ec5208a3f0c4634547ea8b91161e0f0c1e280d582aa10ec20c406581c600d4005800306e2068201ac0031bae002c2b5800306e2002400b806501de036c01a80dd05c614340cf837f028a0fa41f38ec7038e0b4c06f86d1009e356c02884470886109400c821b032a06b411382071c21019600580090b76005c0328a4922ee249c3688bf51442329c0d78a0680cb12ec01bc00306e200da004c0090192002401881850013002c00186a506e203540048a5101de28ec8b9806480130354005800306e2005c32e80e30012049e05a819f1fa9038e07180c481ab002c00183710a0e005c2b5812714a203bc51d8a3f22e6171c1de8f8501aa07e2093c003001615ac1b88017024e05a409c80c482d3000c1b88037097605a201bc03514aa171c01b41278016049c56486d1035e28e2093c003001615ac1b88017024e0b8c0b491730d26087c543416985c60dc4283819f01ba0dfc286814524820fa416981c70d0e00fc37a871f0ced051609d8886824f297c36881af1445005e0018691002d03563068cc681a705140624065877a29040778951147e34543b0816d123606dc0c34017800603e40018dd7024e0194005800302de034c561803f0cba1a94543876107262444487891b16e22f0c6038b670fe603540da815b04c2078c00b84ad152e21440b481d503fa048439540d382de2b0c0b7803f02de034c861416994322144146816881a71d84005806502de2a1c4888bc301a646e20c6c95d14fa01043b040fb8a0e03ea0a2ca5101c712ec533408181e60214498888507120b8c08c80e310060ef42c8801707d2051438b872a80131d8448d87f3121e2d9c4888bc316e245cc0b6818d12a228fc5248a3b148200240c181e3077a02020c6c085031906868b981a112a228fc5248a3b148200241de8761036e05b4487891b16ce1fcc4ef8081815602020d0c65d097606368b990a314be255452b8a551a2a1d8401b815502da2444487891b17ea176c3f3828d0512301c5b387f303fa05a40d081e30e55061e3f98990828716ec047412782de292a047c29903e22dcc13892ee80cb050c005800306e20384005800300ca049c01f8a4b024e023c3b0891917f60a1428e865d0d4a06344a48186832f1b443678a24831b1a5c6704187952e2b0c020c04112210196005800306e2147432e86a5030e1d84488890f12362f0c43b8b670fe606344a880ef147629048b9917700ca076c1de8bf1095a06dc10b83e6831b00c44888c0716a2021452f804114ad061e005828500060a6422a41858ec2244404280748017000c348800a8303171c0de4171955e1b445164141950a1b44513400b801605040b0c03d00c505060058141018a2adc0e081bd14a105060a0816f15610506001800b0d4a05840a0803f02df1a4c00141418ec22464648890f16ce24445e18b7100061a942e88f330fd208241318141051e05bc524818703c6153442888170956322c292852d03a6493a0b7c91117863b7a0b0c76112361fcc4878b671222301c5e18a3f01ba257454281a902b609a40f9839303c607942ea854d10a2205c0fe828d03a63d020aecb710b8e30e405c400b8016050e00180f98d26018a076cbc11591002e00580030d262b0c3688a3281970b4403d405b94461b4452f400b800637b4005876112222f0c001805b018a2adc042826114ce16ec2e084930d2e1a540b2807d09c6194c3c581c3039e033202dc00300b6020e349803e80b7016c0058761121e24445e18003010a20e434990a115620edc75c85bb0b82124c34b86950481016e0058761121e2d9c48880030d2600fc3498bc3010a056c53086ed0f9e109c080831307ee04a40828713076e4bf41018d2301f23d1a005c1010006032c06480030202032c0058031817e036a005c0030976002c55b8a67037a16ec2e084930d2e1a5413c811b079241a2005c0030202032c3b08911178612ec41c86931562002c214842100621bb443e8d21010500c634b916102360b7c03d80ed06b1002e005876112222f0c01886ed02b500c63b0891917f625244878b671222223434b86950d6e07d4107805b0c26170401840cb884e1594208848910fa0c4c733807b09f2093426040bf8d9e02fa041c15d05a2090a02dc16500b60b4416a807a80b714f424980cf04f2032c4b3400b8ad20bda001c0030922002c001813e8017002c006800300ba022436580f10d9a018c0798161012a11b409585770106166c044811900b6049c07285130c4605bc098808b0286056c68b8927077e))) (q (q (ReplayFast.packedGroup 6 0x39fc962829d08ce064c115809105be00d2035c00108ea1f14032406180c200040228339143e28240638a1280c301840358071008301044938921108e2d9c94481a300ea2abc54283d9152901d636486bb106901ae030800100d60194038c693012d01ae00187c50596240c08a827907ae15840dd8b7303dd0186001800110860184032c3390331018600183490a8e2e340ce81e9041a03ac03d404580c2000a00fc29b0205003e001833d183a352c34d8055020e046a000c001003e003a016c5cd0b960d7c032802c807f000c4818f3904662f3407391028023000c117833d0151000600786910ec224445e18699000248c2007c00f0046004401f40258abe000a008c00f008a01ac0228071004a003c0918371002201d43688a5f150a077c3b04075940a289c51185c70cbe329a008c00f002201160018025008a019c10888431cfe06cc34a819d08561cd2022c071004a003c03a800f024601143b086d1122228b45118bc31e8901d6001821110864b1473f833d087206740c9831f00f61e7c16f872909fe0912038c057004901ae0088066808b003c0918b870089016e001833f171a151c07a820b03d23c2429e842123e9015e14e8002804b003c01180248023000c00887cb08b9009600080570d92009452f405794ba00961c1816c801f003c0418024801f01ac012800f1592299c1c1807900b62a32007c06b004a003c52f80750706015c542805b8b8e005a02bc00310860dc4033400f80d601c402b800f0ec1015e001802500d6015c52a805b0b8e021202bc00300e201ac012884314c2031c368819706e228b2007c3bd1222243c48d805717862d9c3f9892d0f62189c00789df015612b447740718d260092035c02505561b3c03b86d100e201ac01286931466000c3498211046a39fc96281b30d6e0df47b780170b76090a038c06b00e2299c0f0892480e30094038807500d6009434986d1012a025c0018405140a289c51685d11be1025e00182111cfe4b141b381b30d6e06740c98f6f0166090a04ac0030362288c042cbd3002d01ae001806b004a11e4421806680d700940358ac900f3000c4218bc080ef44ac53a406b80d601d652f9163155e0e0c330817f1f0901ae0018025108601ac038c761121e2d9c349834c80d70094009819680d31cd4001401380061eb40094067832e0282012c025001900e60018285007209c413689d51f810096012928880cb0bac2c34025804a1d84893896d14ba244448d805717861fcc880892d015612b442840258d9225c452f916307061d845f8816d121e246c02b802516ce1fcc0bd83e680af0ef40db4051800615dc45040478ad6054c03c84432271010602086c9211a4402020caaf254a48a2018c003041a08142f98158805f000c19e869f0d422754068811b06a203340c48090805b172c2e6835f029a214c0d3400f878a01a2006c0b700e5000e001800d005a043438d8062801b000c006802303ce0cb4031400d800600c404a8057006203e40188089005e000c0078095065204ac0068041006703c4365805c8063000c0238031005e292400780031b16014401981c880a300c40e540418af603ec11e85f7026100c61968002801f000c016809500ae00b407c802f005a022402e80d700ba00340c880e5023e11b404a811901e6000c22d857f065204ac8e7809703ae166c031803112622f0c13085bb0b82003a018c00303ca4a7c08281350d42153c22f83b707be01dc03585c10a26249c49089290276222c64880e9021619a42418214805f000c0178031025e0252018c02f02d6000a017c003005a025402b802d012a000c0b08e0d194a139c194813d025500b60888002801321f46a9807a8007000c01180630006008c01f800303ce008c00d8066800700243488002802f2e1c13140098006002407c400b8a0604a2004c0170016197400186a50012014401880c9005e1d840de89110b8e01940168a8c805f0384020802f1529010628e865d0d4a00b63b08919005a2fec7358041094900b61c98911121e246c5e18c0716ce1fcc060826102b600b411b81e3028e172c41e814f06bd014600480170016000c352845b06e2001c0288a5101de292451f8a410b8e188c68a8fd517222c3c1df83c101a901461b88051018a0604546405186e2001c028812d01b602d406e86231faa055410c83bf078210ec22f80e9031d01461b8808503020dc432e86a5031900ce283858501f6356c028834309d210945d3807b03b2123a004c075019201c400b809f00ea00cc004800b017e065c04c809b00061d844888bc3023a0f2c0ad831f064a1bb4114824712d6150c35b4071806601c400540a589560e544284075801601d40194081823a0f2c18f40758ad61a02019c075019201d40198081014329cc36d8a30810300cc03a8196806701d400b800b000600cc040809e806701d40048017001602fc0d280a10ec2244448c8bfb129200cc68940a1800602062b18e45014101d60018ded0016000c00b80750101027e06d808583022a12040c693007e1a4c04085c70a1a32bc50c40818d260dc45434075801615ac00183710012005c03a80db150a171c2868c811242222c08a835d00320f242ae83251c12110c1668231057e183433b811310fa052c08740758006002c0d786d10d2628ca032c971150a057454a40379a26) (ReplayFast.packedGroup 6 0x400280e5011211b46088f871f0a24cc37886ef0bb6211c0ba835f1b8e0bac1748476803f000401080170026022402e801b00221974006846d0a82011c02a801f004616ec145818b00920b7c38a871704a21a7c1ce822b132e066c1eb4023808e023a00fc00100060044044805d0026006c2cd800d008e11b40a18f848037000c00080af08da166c1c1821f0b8e143477582eb05d2062c7c289270e2a1c5c31488b71dde016200bc00100220224000805d000e035a009c00500060004008859b08da0ef41c1805d0026005c07286231b563bdc7c38f8505d224cc49886f10b7600844238877008200b42cc80f0802f00440108030802700042cd800d002202642368089050a004c01080408027000400980e50a3a197402e80f1002e183401c4017800600141de838318223e1c7c28933126212b4378867b108e21dc0bb8c350eb60422009c2850ac6012a008c001001a022402e803d02660004001859b08da047c08083bd0706004404581d3005e03940c881371f0e24d449b86ed19221fcc33583eb09de0b4c3aa40118002017404d80d6801b00040314009800200ca002c0010231000e079800180021a4400180050661000e00186910001000e00280031f7d001634c800080070044000c001003600340418003001a1a94002802323f60504004850d0b8e1a4c0768761195a005c488802b072e2dc45e180688013008c001800523f60034004869300020504006876112222dc45e1826306fa1a5400980050002033c7b7852d015a102401d400980020504033800d0b7617440b8800f003e002403980a107ba02b2004c507000a014c000807900d600243828425009e1a54161867508c9007e00280011ede007c02d80088047008c0018025006e171c286800d000a1a4c04a80cf03ee32b2012c00d013e0002011c00d0006008a004c00100d601840044023800a000404a86951ede0092009c0a100e6059402b91cc8007008c00680050002000c0338013084e0dc40b8809700f617042038c871431008e349800d801a01c41358065006a048c01185c7007d00d6032800d00e209ac94480350086412c0068065251201c413580351586010e002876112322fec4a4891117862dc4000800f0b8e02e43f88eeb1f42010c25586a70c0100d60028065001a1d8448c8bfb129224445e18b71251201c4135803502ae005c0368077051e1cfc68a8c6703061a9c428407780ca0034038826b1fe211d401a81010ec224445e1806d0dda00040108081192a1c7c694801880e3000400d807080cb00140324071a1123fc423a8001011a008435080b5020201dc038869f012501de00080790df214143a5871f0796059a012c0ab00c221f4349802480d32a1c2e38eeb1f4202943f84025813e01a45eb824280070094001893910fa01dc042407b80f614f2021c50d0085003e007806b092a02ec007401f81fe007c16d404b809601fa059c087092a01e41bc8f1f01650076043849500f203fc1bc801d04de032a058c021016102d62f98040814f0084350804d0d3e02c418f80a702e501ee16a82d1010a015c03d400387de000a059c117000502c60688002815739fc00140a99dc2000a053c9d5000502864e78002813f1fec001409b8692000a04cc3010005017e02f8002807700ec00140978f5a000a049c09300050256962800281234b7c001408da3b2000a042d0ed000501f66d1800280f33c0c001407781ee000a03ac0f5000501ce188800280e30c34001406b873e000a030c3a10005016e184800280af084c001404f8416000a024c20d00050096108800280430cf400140058002001400dc0230035003e1458124800b015c0028003067e0092002c04f001e0014003c235000500160078003000a0d2422d812100921f1413580d901721cfc46089312512001c19a80210c4607b44a982bb00ea10fa002c005009f01cc02480b6800b000c0028235001d01261128002807f1d845e28156800b0014007c003044a11d2002c00306921f1400891cf04d61cfc0029271108100160808005001d00d684686c90355003e1ec8ab0800b000424a800506ea0edc1e580190e3e13fc13d874b03de01f4376860d16fd0016001800106fa3c0c2828001092a1be4136808d0e9607bc2dd87130c1a19f2000c00f004600040fb8003053a000c0008005064e009607e8ff0800b00d40128005001d0096012803588ea0ec400140258006003c0128349165a029a007c003006a0004007803f044a47ea01fc0030022411c60e8b93037e20941128fa8801f000c01a8001064e003c8fd8dfb05962e4c5ca8115178e00fa007c011001d00d601a800123f60c9c4e38ff0806b000c01a8001064e0184035804f0d921b3c024850700b639fc3498211258a067421c90df032601ec18f822b05be09145c9873680d7000c01a823508ea0d9c0014061800600d400083011086019202dc3391429013e19c8a168083000c2bb88a1054208a410280b105be094a018c0030ac61a0415080310616024416f8253045208ac1104035800200d40208337009d01060008035017a01047fd805b066e28b41ec8a2680b700048fd805b1fe10106001800123f610147f840358006000401a80db0672037c364836700e500d6001810100c201ac01a804080d7000c000884308ea0d24032406180060404030806b006b)) (q (ReplayFast.packedGroup 4 0x38ec0058395072e24cc49886ef0996211c0ba888d1076058c0618151000e00a200ac0010006017400480e508da003c00980af0b8e022412d86bb1a79004e0008009001e0044044806300020174099800108da023400985f30d9603c4350805080270004001800501ca188c289811f013a17040aa80a300260efc38b929f196206e449a839500de3ec2009c0030a2605542e08623013a004c81c88c111be24c44a7861b042a25da009c003000a1bc4422835f004e2372007c0010022004c0318001001e00f2009c0010022004c059806280270044006808700f202c2004c0010112017409980010026004404480090ad600843408c9506d9004e0008003023e004c2e0846d0c26003401e8011002e005404581d30202013434f86a1012603340af871f03f6326c1be809108d5005e0008011001a029c01e4015802a000402f86a100c500560ee80010022004c006803d00ea02a403e8045097a01e410e86730109004e000801102c2000400e806280230004044805d02660004001808900ba004c00b801b015e00442cd800d003e0394011860d0056052402a80150b763e4a00ac021091a07c416d8271002a0094415801880570004283802b0b760a2c0c586fb05be31a2015c021091a07c416d8271002a3b34012c021037607ac16b40238006) (ReplayFast.packedGroup 1 0x409f80010922000403186930002022402e813300060014000801300ba0024072846d001e188c05785c7001a00f40448c9301e200441a9801516fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2450276 : (runProg 6 (evenMask 217) (s2450276,get4 s2450276 0) p2450276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h52 h53 h58 h59 h64 h91 h113 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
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
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u49 := (R u113 Z2488 113)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2450276 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z863,Z4013,Z863,Z863⟩,(R u113 (R u65 Z1676 65) 113),Z2376⟩,⟨⟨(R u7 Z287 7),Z3613,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1063 6),Z4115,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1852,Z2478⟩,⟨⟨Z474,Z3830,Z474,Z474⟩,(R Z1294 u58 58),(R u120 Z2045 120),Z2788⟩,⟨⟨(R u6 Z651 6),Z3937,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1483 32),Z2265,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3420,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z911,Z4032,Z911,Z911⟩,Z1727,Z2393⟩,⟨⟨Z315,Z3661,Z315,Z315⟩,⟨(R u70 Z1102 70),Z4133,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1915 6),(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨Z527,Z3873,Z527,Z527⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2124,(R u120 Z2836 120)⟩,⟨⟨(R u7 Z694 7),Z3957,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1513,Z2299,Z3226⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3477,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u52 Z967 52),Z4053,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1773,Z2418⟩,⟨⟨(R u1 Z383 1),Z3718,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1144 71),Z4152,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1951 70),(R u113 Z2633 113)⟩,⟨⟨Z575,Z3899,Z575,Z575⟩,(R u91 Z1405 91),Z2170,(R u120 Z2894 120)⟩,⟨⟨(R u71 Z730 71),Z3975,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1544 32),Z2332,Z3291⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3548,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1006,(R Z4085 u53 53),Z1006,Z1006⟩,(R u52 Z1805 52),Z2439⟩,⟨⟨Z443,Z3760,Z443,Z443⟩,(R Z1210 u96 96),(R u71 Z1997 71),(R u113 Z2733 113)⟩,⟨⟨Z619,Z3919,Z619,Z619⟩,Z1450,(R (R Z2222 u105 105) u123 123),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z791 u96 96),Z3995,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1595 32),Z2356,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3380,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z876,Z4018,Z876,Z876⟩,Z1693,Z2380⟩,⟨⟨(R u7 Z297 7),Z3619,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1073 6),Z4120,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1880,Z2484⟩,⟨⟨(R Z498 u27 27),Z3840,(R Z498 u27 27),(R Z498 u27 27)⟩,Z1312,Z2059,(R u120 Z2793 120)⟩,⟨⟨(R u70 Z667 70),Z3941,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1488,Z2269,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3427,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z926 91),Z4038,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1736,Z2398⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3670,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1113 7),Z4138,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1923 6),(R u52 Z2554 52)⟩,⟨⟨(R Z551 u44 44),Z3878,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u32 Z1386 32),(R (R Z2141 u44 44) u58 58),(R u120 Z2840 120)⟩,⟨⟨(R u7 Z701 7),Z3961,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1525,Z2304,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3501,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z980,Z4057,Z980,Z980⟩,Z1778,Z2422⟩,⟨⟨(R u65 Z399 65),Z3724,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),Z4157,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1965 7),(R u52 Z2649 52)⟩,⟨⟨Z579,Z3903,Z579,Z579⟩,Z1415,(R (R Z2193 u44 44) u59 59),(R u120 Z2905 120)⟩,⟨⟨(R u32 Z745 32),Z3979,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u91 Z1571 91),Z2336,Z3296⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3564,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1032,Z4102,Z1032,Z1032⟩,Z1827,(R Z2459 u64 64)⟩,⟨⟨Z451,Z3776,Z451,Z451⟩,(R u57 Z1234 57),(R u71 Z2003 71),(R u113 Z2745 113)⟩,⟨⟨(R Z628 u69 69),Z3923,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1454,Z2253,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u65 Z821 65),Z3999,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u32 Z1610 32) u64 64),Z2360,Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3386,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z886,Z4023,Z886,Z886⟩,Z1704,Z2384⟩,⟨⟨(R u71 Z303 71),Z3633,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1086 70),Z4124,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1889,(R u121 (R u113 Z2516 113) 121)⟩,⟨⟨(R u91 Z506 91),Z3859,(R u91 Z506 91),(R u91 Z506 91)⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2074 57),Z2804⟩,⟨⟨(R u70 Z674 70),Z3945,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1493 32),Z2273,Z3204⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3437,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z935 91),Z4042,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1746,Z2409⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3696,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1122 7),(R Z4142 u53 53),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1938 70),(R u113 Z2573 113)⟩,⟨⟨Z556,Z3882,Z556,Z556⟩,Z1390,Z2156,Z2847⟩,⟨⟨(R u71 Z714 71),Z3965,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1530 u96 96),(R (R Z2323 u105 105) u125 125),Z3245⟩⟩,⟨⟨⟨Z187,Z3512,Z187,Z187⟩,⟨Z998,Z4062,Z998,Z998⟩,Z1789,Z2429⟩,⟨⟨Z424,Z3739,Z424,Z424⟩,⟨Z1158,Z4165,Z1158,Z1158⟩,(R u7 Z1973 7),(R u52 Z2656 52)⟩,⟨⟨(R Z601 u5 5),Z3907,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1427 u96 96),Z2201,(R u120 Z2909 120)⟩,⟨⟨(R u32 Z755 32),Z3983,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1576,Z2341,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3570,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1041,Z4106,Z1041,Z1041⟩,Z1834,Z2464⟩,⟨⟨Z459,Z3787,Z459,Z459⟩,Z1270,Z2016,Z2771⟩,⟨⟨(R u6 Z635 6),Z3927,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1468,Z2257,(R u57 Z3106 57)⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z4003,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,Z1640,Z2365,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z895,(R Z4027 u53 53),Z895,Z895⟩,Z1716,Z2388⟩,⟨⟨(R u71 Z311 71),Z3645,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1095 70),Z4129,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1901 u69 69),(R u121 (R u113 Z2525 113) 121)⟩,⟨⟨Z513,Z3863,Z513,Z513⟩,(R u91 Z1356 91),(R u57 Z2081 57),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z682,Z3951,Z682,Z682⟩,Z1499,Z2280,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z88,Z3445,Z88,Z88⟩,⟨Z951,Z4047,Z951,Z951⟩,Z1757,Z2413⟩,⟨⟨(R u1 Z376 1),Z3712,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1129 7),Z4147,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1946 70),Z2594⟩,⟨⟨Z567,Z3895,Z567,Z567⟩,(R u32 Z1394 32),(R (R Z2166 u105 105) u122 122),(R u120 Z2887 120)⟩,⟨⟨(R u71 Z723 71),(R Z3969 u53 53),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1536 32),(R (R Z2328 u105 105) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3524,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1002 u116 116),Z4081,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1798,Z2433⟩,⟨⟨Z434,Z3756,Z434,Z434⟩,(R Z1186 u56 56),(R u71 Z1988 71),(R u52 Z2663 52)⟩,⟨⟨Z612,Z3915,Z612,Z612⟩,Z1438,(R (R Z2217 u105 105) u123 123),(R u57 Z2925 57)⟩,⟨⟨Z778,Z3991,Z778,Z778⟩,(R u32 Z1588 32),Z2346,Z3318⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3593,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1053 u69 69),Z4111,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1848 u116 116),Z2470⟩,⟨⟨Z468,Z3816,Z468,Z468⟩,Z1290,Z2038,(R u120 Z2782 120)⟩,⟨⟨(R u6 Z644 6),Z3933,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1479 u89 89) u125 125),Z2261,(R u57 Z3118 57)⟩,⟨⟨Z852,Z4009,Z852,Z852⟩,(R u1 Z1653 1),Z2369,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3375,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z868,Z4014,Z868,Z868⟩,(R u65 Z1679 65),Z2377⟩,⟨⟨(R u7 Z294 7),Z3614,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1065 6),Z4116,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1857,Z2480⟩,⟨⟨Z478,Z3833,Z478,Z478⟩,(R Z1295 u58 58),Z2048,(R u120 Z2790 120)⟩,⟨⟨(R u6 Z653 6),Z3938,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1485 32),Z2266,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3422,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z919 u27 27),Z4034,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1730,Z2394⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3663,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1103 70),Z4134,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1918 6),(R u113 Z2537 113)⟩,⟨⟨Z528,Z3874,Z528,Z528⟩,(R (R u91 Z1373 91) u123 123),Z2126,(R u120 Z2837 120)⟩,⟨⟨(R u7 Z695 7),Z3958,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1514,Z2300,Z3227⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3491,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z972,Z4054,Z972,Z972⟩,Z1774,Z2419⟩,⟨⟨(R u1 Z385 1),Z3719,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1146 71),(R Z4153 u53 53),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1952,(R u113 Z2636 113)⟩,⟨⟨Z576,Z3900,Z576,Z576⟩,(R u91 Z1409 91),Z2183,(R u120 Z2899 120)⟩,⟨⟨(R u71 Z732 71),Z3976,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1549,Z2333,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3550,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z1025 u5 5),Z4087,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u52 Z1811 52),Z2444⟩,⟨⟨Z446,Z3762,Z446,Z446⟩,(R u57 Z1223 57),(R u71 Z1999 71),(R u113 Z2738 113)⟩,⟨⟨Z622,Z3920,Z622,Z622⟩,Z1451,Z2250,Z3097⟩,⟨⟨Z792,Z3996,Z792,Z792⟩,(R u32 Z1599 32),Z2357,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3382,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z880,Z4020,Z880,Z880⟩,Z1695,Z2381⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3620,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1074 6),Z4121,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1881,Z2485⟩,⟨⟨(R Z500 u27 27),Z3841,(R Z500 u27 27),(R Z500 u27 27)⟩,(R (R Z1317 u89 89) u122 122),(R u57 Z2067 57),(R u120 Z2794 120)⟩,⟨⟨(R u70 Z668 70),Z3942,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1490,Z2270,Z3198⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3432,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z929 91),Z4039,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1741,Z2399⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3689,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1116 7),Z4139,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1924 6),(R u52 Z2557 52)⟩,⟨⟨(R Z552 u44 44),Z3879,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u32 Z1387 32),(R Z2142 u58 58),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z703 7),Z3962,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1526,Z2306,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨Z141,Z3503,Z141,Z141⟩,⟨Z988,(R Z4058 u53 53),Z988,Z988⟩,Z1780,Z2424⟩,⟨⟨(R u65 Z405 65),Z3733,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1153 71),(R Z4159 u53 53),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1967 7),(R u52 Z2650 52)⟩,⟨⟨Z580,Z3904,Z580,Z580⟩,Z1416,(R (R Z2194 u44 44) u59 59),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z746,Z3980,Z746,Z746⟩,(R u91 Z1572 91),Z2337,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3566,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1034,Z4103,Z1034,Z1034⟩,Z1829,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z453,Z3778,Z453,Z453⟩,(R u57 Z1235 57),(R u71 Z2004 71),(R Z2750 u125 125)⟩,⟨⟨(R Z630 u69 69),Z3924,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1456,Z2254,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u65 Z824 65),Z4000,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R u32 Z1611 32) u64 64),Z2361,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z889,Z4024,Z889,Z889⟩,Z1707,Z2385⟩,⟨⟨(R u71 Z308 71),Z3635,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1089 70),Z4125,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1892,(R u121 (R u113 Z2519 113) 121)⟩,⟨⟨Z507,Z3860,Z507,Z507⟩,(R Z1321 u122 122),(R u57 Z2076 57),Z2806⟩,⟨⟨(R u70 Z676 70),Z3946,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1494 32),Z2274,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3439,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z939 91),(R Z4043 u53 53),(R u91 Z939 91),(R u91 Z939 91)⟩,Z1748,Z2410⟩,⟨⟨Z368,Z3707,Z368,Z368⟩,⟨(R u7 Z1124 7),Z4144,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1940 70),(R u113 Z2577 113)⟩,⟨⟨Z557,Z3883,Z557,Z557⟩,Z1391,Z2158,Z2849⟩,⟨⟨(R u71 Z717 71),Z3966,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1531 u96 96),(R (R Z2325 u105 105) u125 125),Z3246⟩⟩,⟨⟨⟨Z188,Z3517,Z188,Z188⟩,⟨(R Z999 u116 116),Z4078,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1794,Z2430⟩,⟨⟨Z425,Z3742,Z425,Z425⟩,⟨Z1163,Z4166,Z1163,Z1163⟩,(R u7 Z1974 7),(R u52 Z2657 52)⟩,⟨⟨(R Z602 u5 5),Z3908,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1428,Z2203,(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u32 Z758 32),Z3984,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u91 Z1578 91),Z2342,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3581,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1045,Z4107,Z1045,Z1045⟩,Z1836,Z2466⟩,⟨⟨Z460,Z3789,Z460,Z460⟩,Z1271,Z2022,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R u6 Z638 6),Z3928,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1476 u89 89) u125 125),Z2258,(R u57 Z3111 57)⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z4004,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,(R u1 Z1644 1),Z2366,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3415,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z896,Z4029,Z896,Z896⟩,Z1718,Z2389⟩,⟨⟨(R u71 Z312 71),Z3651,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1097 70),Z4130,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1905,(R u121 (R u113 Z2528 113) 121)⟩,⟨⟨(R u91 Z516 91),Z3864,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u91 Z1365 91),(R u57 Z2083 57),(R u120 Z2833 120)⟩,⟨⟨Z686,Z3952,Z686,Z686⟩,Z1500,Z2283,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3446,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 Z958 52),Z4049,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1760,Z2414⟩,⟨⟨(R u1 Z377 1),Z3713,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1130 7),(R Z4148 u53 53),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1947 70),(R u52 Z2600 52)⟩,⟨⟨Z569,Z3896,Z569,Z569⟩,(R Z1399 u27 27),(R (R Z2167 u105 105) u122 122),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z726 71),(R Z3970 u53 53),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1537 32),Z2329,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3545,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1003 u116 116),Z4082,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1799,Z2434⟩,⟨⟨Z437,Z3757,Z437,Z437⟩,(R u120 Z1193 120),(R u71 Z1991 71),(R u52 Z2667 52)⟩,⟨⟨Z613,Z3916,Z613,Z613⟩,Z1440,(R (R Z2219 u105 105) u123 123),(R u57 Z2928 57)⟩,⟨⟨(R Z786 u96 96),Z3992,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1589 32),Z2348,Z3319⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3596,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1055 u69 69),Z4112,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1849 u116 116),Z2472⟩,⟨⟨Z469,Z3823,Z469,Z469⟩,(R Z1291 u58 58),(R u120 Z2040 120),(R u120 Z2783 120)⟩,⟨⟨(R u6 Z647 6),Z3934,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1480 u89 89) u125 125),Z2262,(R u57 Z3124 57)⟩,⟨⟨Z854,Z4010,Z854,Z854⟩,(R Z1661 u49 49),Z2371,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3376,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z873,Z4015,Z873,Z873⟩,(R u113 (R u65 Z1682 65) 113),Z2378⟩,⟨⟨(R u7 Z295 7),Z3615,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1067 6),Z4117,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1875 u5 5) u53 53),Z2482⟩,⟨⟨Z481,Z3835,Z481,Z481⟩,Z1306,(R u120 Z2049 120),(R u120 Z2791 120)⟩,⟨⟨(R u70 Z661 70),Z3939,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1486,Z2267,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3424,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z924 u27 27),Z4036,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1731,Z2395⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3665,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1105,(R Z4135 u53 53),Z1105,Z1105⟩,(R u6 Z1920 6),Z2541⟩,⟨⟨Z533,Z3875,Z533,Z533⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R Z2138 u44 44) u58 58),(R u120 Z2838 120)⟩,⟨⟨(R u7 Z697 7),Z3959,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1516,Z2301,Z3231⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3498,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z978,Z4055,Z978,Z978⟩,Z1775,Z2420⟩,⟨⟨(R u1 Z386 1),Z3721,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1148 71),Z4155,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1958,Z2639⟩,⟨⟨Z577,Z3901,Z577,Z577⟩,(R u91 Z1410 91),(R (R Z2191 u44 44) u59 59),(R u120 Z2900 120)⟩,⟨⟨Z735,Z3977,Z735,Z735⟩,Z1550,Z2334,Z3293⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3559,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4088,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R Z1821 u44 44),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z448,Z3763,Z448,Z448⟩,(R u57 Z1225 57),(R u71 Z2000 71),(R u113 Z2739 113)⟩,⟨⟨Z625,Z3921,Z625,Z625⟩,Z1452,Z2251,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u1 Z798 1),Z3997,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1601 32),Z2358,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3384,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z4021,Z882,Z882⟩,Z1698,Z2382⟩,⟨⟨(R u71 Z301 71),Z3623,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1076 6),Z4122,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1883,Z2486⟩,⟨⟨(R u91 Z503 91),Z3854,(R u91 Z503 91),(R u91 Z503 91)⟩,(R (R Z1318 u89 89) u122 122),(R u57 Z2070 57),Z2796⟩,⟨⟨(R u70 Z670 70),Z3943,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1491,Z2271,Z3199⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3433,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z931,Z4040,Z931,Z931⟩,Z1742,Z2401⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3690,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1118 7),Z4140,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1925 6),Z2560⟩,⟨⟨(R Z553 u44 44),Z3880,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u32 Z1388 32),(R (R Z2143 u44 44) u58 58),Z2843⟩,⟨⟨(R u7 Z704 7),Z3963,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1528 u96 96),Z2311,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z161,Z3508,Z161,Z161⟩,⟨Z989,Z4060,Z989,Z989⟩,Z1783,Z2425⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3735,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1155 71),(R Z4160 u53 53),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1968 7),(R u52 Z2651 52)⟩,⟨⟨Z590,Z3905,Z590,Z590⟩,Z1417,(R (R Z2195 u44 44) u59 59),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R u32 Z749 32),Z3981,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u91 Z1573 91),Z2339,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3568,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1035,Z4104,Z1035,Z1035⟩,Z1830,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z454,Z3780,Z454,Z454⟩,(R Z1237 u27 27),Z2005,Z2753⟩,⟨⟨(R Z631 u69 69),Z3925,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1457,Z2255,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z4001,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,(R (R u32 Z1612 32) u64 64),Z2362,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z892,Z4025,Z892,Z892⟩,Z1710,Z2386⟩,⟨⟨(R u71 Z309 71),Z3639,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1091 70),Z4126,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1895,(R u121 (R u113 Z2522 113) 121)⟩,⟨⟨(R u91 Z510 91),Z3861,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u91 Z1353 91),(R u57 Z2078 57),Z2823⟩,⟨⟨(R u70 Z677 70),Z3947,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1496 32),Z2275,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3441,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z942 91),Z4045,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1751,Z2411⟩,⟨⟨(R u1 Z370 1),Z3708,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1126 7),Z4145,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1941 70),Z2586⟩,⟨⟨Z560,Z3885,Z560,Z560⟩,(R u32 Z1392 32),Z2161,Z2850⟩,⟨⟨(R u71 Z720 71),Z3967,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1533 u96 96),(R Z2326 u125 125),Z3247⟩⟩,⟨⟨⟨Z189,Z3519,Z189,Z189⟩,⟨(R Z1000 u116 116),Z4079,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1795,Z2431⟩,⟨⟨Z431,Z3743,Z431,Z431⟩,⟨(R u32 Z1168 32),Z4167,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u7 Z1977 7),(R u52 Z2661 52)⟩,⟨⟨Z607,Z3911,Z607,Z607⟩,Z1431,Z2205,(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z761,Z3987,Z761,Z761⟩,(R u91 Z1579 91),Z2343,(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3589,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1048,(R Z4108 u53 53),Z1048,Z1048⟩,Z1838,Z2467⟩,⟨⟨Z463,Z3799,Z463,Z463⟩,Z1272,(R Z2034 u56 56),(R u120 Z2780 120)⟩,⟨⟨(R u6 Z641 6),(R Z3929 u53 53),(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1477 u89 89) u125 125),Z2259,(R u57 Z3112 57)⟩,⟨⟨Z845,(R Z4005 u53 53),Z845,Z845⟩,(R u1 Z1647 1),Z2367,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3417,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z4030,Z898,Z898⟩,Z1721,Z2390⟩,⟨⟨(R u71 Z313 71),Z3654,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1099 70),Z4131,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1909 6),(R u121 (R u113 Z2529 113) 121)⟩,⟨⟨(R u91 Z519 91),Z3866,(R u91 Z519 91),(R u91 Z519 91)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),Z2117,(R u120 Z2834 120)⟩,⟨⟨(R u7 Z688 7),Z3955,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1506,Z2289,Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3469,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u52 Z964 52),Z4051,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1763,Z2415⟩,⟨⟨(R u1 Z379 1),Z3715,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1139 71),Z4150,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1949 70),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z570,Z3897,Z570,Z570⟩,(R u91 Z1403 91),(R (R Z2168 u105 105) u122 122),(R u120 Z2889 120)⟩,⟨⟨(R u71 Z727 71),Z3973,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1538 32),Z2330,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3546,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1004,Z4083,Z1004,Z1004⟩,Z1800,Z2435⟩,⟨⟨Z440,Z3758,Z440,Z440⟩,(R u120 Z1196 120),(R u71 Z1993 71),(R (R u52 Z2673 52) u56 56)⟩,⟨⟨Z616,Z3917,Z616,Z616⟩,Z1442,(R (R Z2220 u105 105) u123 123),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩,⟨⟨(R Z789 u96 96),Z3993,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1590 32),Z2351,Z3320⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3598,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1057,Z4113,Z1057,Z1057⟩,(R Z1850 u116 116),Z2473⟩,⟨⟨Z472,Z3824,Z472,Z472⟩,(R Z1292 u58 58),Z2042,Z2784⟩,⟨⟨(R u6 Z648 6),Z3935,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1481,Z2263,Z3158⟩,⟨⟨Z856,Z4011,Z856,Z856⟩,(R u65 Z1670 65),Z2372,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3378,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z875,Z4016,Z875,Z875⟩,(R u113 (R u65 Z1685 65) 113),Z2379⟩,⟨⟨(R u7 Z296 7),Z3616,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1069 6),(R Z4118 u53 53),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1876 u5 5) u53 53),Z2483⟩,⟨⟨(R Z495 u27 27),Z3837,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1307,(R u120 Z2054 120),(R u120 Z2792 120)⟩,⟨⟨(R u70 Z664 70),Z3940,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1487,Z2268,(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z35,Z3425,Z35,Z35⟩,⟨Z925,Z4037,Z925,Z925⟩,Z1733,Z2396⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3666,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1110,Z4137,Z1110,Z1110⟩,(R u6 Z1921 6),(R u52 Z2553 52)⟩,⟨⟨(R Z550 u44 44),Z3876,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1375,(R (R Z2140 u44 44) u58 58),(R u120 Z2839 120)⟩,⟨⟨(R u7 Z700 7),Z3960,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1517,Z2302,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3500,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z979,Z4056,Z979,Z979⟩,Z1777,Z2421⟩,⟨⟨(R u65 Z396 65),Z3722,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),Z4156,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1962 7),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z578,Z3902,Z578,Z578⟩,(R u91 Z1411 91),(R Z2192 u44 44),(R u120 Z2901 120)⟩,⟨⟨Z739,Z3978,Z739,Z739⟩,(R Z1560 u27 27),Z2335,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3563,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4089,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1826,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z450,Z3775,Z450,Z450⟩,(R u57 Z1226 57),(R u71 Z2002 71),Z2742⟩,⟨⟨(R Z627 u69 69),Z3922,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1453,Z2252,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R Z814 u49 49),Z3998,(R Z814 u49 49),(R Z814 u49 49)⟩,(R (R u32 Z1609 32) u64 64),Z2359,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3385,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,Z4022,Z884,Z884⟩,Z1701,Z2383⟩,⟨⟨(R u71 Z302 71),Z3632,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1077 6),Z4123,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1886,Z2487⟩,⟨⟨Z504,Z3858,Z504,Z504⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2072 57),Z2797⟩,⟨⟨(R u70 Z673 70),Z3944,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1492 32),Z2272,Z3200⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3434,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z933 91),Z4041,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1744,Z2404⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3692,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1120 7),Z4141,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1935 70),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z554,Z3881,Z554,Z554⟩,Z1389,Z2154,Z2846⟩,⟨⟨(R u7 Z706 7),Z3964,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1529 u96 96),Z2317,(R Z3237 u59 59)⟩⟩,⟨⟨⟨Z164,Z3509,Z164,Z164⟩,⟨Z994,Z4061,Z994,Z994⟩,Z1786,Z2427⟩,⟨⟨Z421,Z3737,Z421,Z421⟩,⟨(R u71 Z1156 71),(R Z4161 u53 53),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1971 7),(R u52 Z2655 52)⟩,⟨⟨Z599,Z3906,Z599,Z599⟩,Z1421,(R Z2196 u59 59),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z752,Z3982,Z752,Z752⟩,Z1575,Z2340,Z3302⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3569,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1039,Z4105,Z1039,Z1039⟩,Z1832,Z2462⟩,⟨⟨Z457,Z3786,Z457,Z457⟩,Z1269,Z2011,Z2770⟩,⟨⟨Z633,Z3926,Z633,Z633⟩,Z1462,Z2256,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u65 Z830 65),Z4002,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R u32 Z1613 32) u64 64),Z2363,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,Z4026,Z894,Z894⟩,Z1715,Z2387⟩,⟨⟨(R u71 Z310 71),Z3641,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1093 70),(R Z4127 u53 53),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1900 u69 69),(R u121 (R u113 Z2523 113) 121)⟩,⟨⟨(R u91 Z512 91),Z3862,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u91 Z1354 91),(R u57 Z2080 57),Z2824⟩,⟨⟨(R u70 Z679 70),Z3948,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1497 32),Z2276,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3443,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z947,Z4046,Z947,Z947⟩,Z1754,Z2412⟩,⟨⟨(R u1 Z373 1),Z3710,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1127 7),Z4146,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1944 70),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z563,Z3886,Z563,Z563⟩,(R u32 Z1393 32),(R (R Z2164 u105 105) u122 122),Z2858⟩,⟨⟨(R u71 Z721 71),Z3968,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1534,(R (R Z2327 u105 105) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z190,Z3522,Z190,Z190⟩,⟨(R Z1001 u116 116),Z4080,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1796,Z2432⟩,⟨⟨Z433,Z3746,Z433,Z433⟩,(R u32 Z1174 32),(R u7 Z1978 7),(R u52 Z2662 52)⟩,⟨⟨Z610,Z3912,Z610,Z610⟩,Z1436,Z2214,(R u57 Z2924 57)⟩,⟨⟨Z772,Z3988,Z772,Z772⟩,(R Z1584 u96 96),Z2345,Z3317⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3591,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1051 u69 69),Z4110,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1846 u116 116),Z2469⟩,⟨⟨Z466,Z3811,Z466,Z466⟩,Z1275,(R Z2035 u56 56),(R u120 Z2781 120)⟩,⟨⟨(R u6 Z642 6),(R Z3930 u53 53),(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1478 u125 125),Z2260,(R u57 Z3117 57)⟩,⟨⟨Z847,(R Z4006 u53 53),Z847,Z847⟩,(R u1 Z1649 1),Z2368,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3418,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z902,Z4031,Z902,Z902⟩,Z1724,Z2392⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3656,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1100 70),Z4132,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1912 6),(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨Z522,Z3868,Z522,Z522⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),Z2122,(R u120 Z2835 120)⟩,⟨⟨(R u7 Z691 7),Z3956,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1512,Z2297,Z3225⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3472,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u52 Z966 52),Z4052,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1769,Z2416⟩,⟨⟨(R u1 Z382 1),Z3716,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1142 71),Z4151,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1950 70),(R u113 Z2632 113)⟩,⟨⟨Z574,Z3898,Z574,Z574⟩,(R u91 Z1404 91),(R Z2169 u122 122),(R u120 Z2893 120)⟩,⟨⟨(R u71 Z729 71),Z3974,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1543 32),Z2331,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3547,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1005,Z4084,Z1005,Z1005⟩,(R u52 Z1802 52),Z2437⟩,⟨⟨Z442,Z3759,Z442,Z442⟩,(R u120 Z1202 120),(R u71 Z1994 71),(R u113 Z2732 113)⟩,⟨⟨Z618,Z3918,Z618,Z618⟩,Z1445,(R Z2221 u123 123),Z3052⟩,⟨⟨(R Z790 u96 96),Z3994,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1593 32),Z2354,Z3321⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3610,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1060 6),Z4114,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1851 u116 116),Z2477⟩,⟨⟨Z473,Z3825,Z473,Z473⟩,(R Z1293 u58 58),(R u120 Z2043 120),Z2787⟩,⟨⟨(R u6 Z650 6),Z3936,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1482 32),Z2264,Z3178⟩,⟨⟨Z860,Z4012,Z860,Z860⟩,(R u65 Z1673 65),Z2374,Z3372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2450276 ok2450276)
