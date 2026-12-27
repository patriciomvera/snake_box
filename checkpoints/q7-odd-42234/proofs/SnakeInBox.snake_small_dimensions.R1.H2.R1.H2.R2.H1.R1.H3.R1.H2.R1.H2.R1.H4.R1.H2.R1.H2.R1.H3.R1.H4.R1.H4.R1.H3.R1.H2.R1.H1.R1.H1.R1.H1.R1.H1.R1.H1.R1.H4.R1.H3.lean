import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2475505 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 130307900350637) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 1835013) (lf 11476967587) (lf 11476967587)) (lf 103916399583387) (lf 1745043)) (node (node (lf 385055) (lf 132507192107217) (lf 385055) (lf 385055)) (node (lf 252224121671548936) (lf 13422362641) (lf 252224121671548936) (lf 252224121671548936)) (lf 12819341473) (lf 14832853147)) (node (node (lf 30238650343447) (lf 3227913) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243499) (lf 128654940913716) (lf 4228243499) (lf 4228243499)) (lf 113812943986883) (lf 140202699579551)) (node (node (lf 981886983818403986) (lf 3227973) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 34638307680279) (lf 131956025983066) (lf 34638307680279) (lf 34638307680279)) (lf 5167996997) (lf 136904835915977))) (node (node (node (lf 1089541) (lf 62129856929871) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 139271) (lf 125905424130211) (lf 125905424130211)) (lf 11658900734477227884572) (lf 14832803989)) (node (node (lf 270353) (lf 68726792364093) (lf 270353) (lf 270353)) (node (lf 8560118009301034123428) (lf 16107044881) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033746499) (lf 12839492372788973043740)) (node (node (lf 118209782145171) (lf 3195157) (lf 118209782145171) (lf 118209782145171)) (node (lf 1450033) (lf 138550679928886) (lf 1450033) (lf 1450033)) (lf 44535120437257) (lf 6913024067)) (node (node (lf 12684894365) (lf 3178845) (lf 12684894365) (lf 12684894365)) (node (lf 1515577) (lf 139653278580836) (lf 1515577) (lf 1515577)) (lf 14832738501) (lf 9150666052579047833768))) (node (node (node (lf 1368199) (lf 132507192090855) (lf 1368199) (lf 1368199)) (node (lf 30239724216359) (lf 14227767303) (lf 30239724216359) (lf 30239724216359)) (lf 139100905971869) (lf 999917878962077846)) (node (node (lf 1220755) (lf 69826371108926) (lf 1220755) (lf 1220755)) (node (lf 129205167055019) (lf 15033630744) (lf 129205167055019) (lf 129205167055019)) (lf 46734412161093) (lf 139103053717661)) (node (node (lf 101715094462613) (lf 3195173) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187603) (lf 119860189937736) (lf 3557187603) (lf 3557187603)) (lf 128107132035269) (lf 128108474179749)) (node (node (lf 10805829783) (lf 3285391) (lf 10805829783) (lf 10805829783)) (lf 136901614297269) (lf 14966989007) (lf 130307900137643))) (node (node (node (lf 368669) (lf 9372026984762366017710) (lf 368669) (lf 368669)) (node (lf 127005338427555) (lf 16643981319) (lf 127005338427555) (lf 127005338427555)) (lf 17114325179) (lf 136904298930329)) (node (node (lf 99516071190675) (lf 2072801) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686315) (lf 125355600674856) (lf 11879686315) (lf 11879686315)) (lf 7822338331541218279556) (lf 12913288357382577569822)) (node (node (lf 50029859659795) (lf 3178809) (lf 50029859659795) (lf 50029859659795)) (node (lf 270246767524986900) (lf 136353669906516) (lf 270246767524986900) (lf 270246767524986900)) (lf 58829979639883) (lf 131407277777063)) (node (node (lf 10805813401) (lf 11274616837) (lf 10805813401) (lf 10805813401)) (lf 136901614182553) (lf 132505178595533) (lf 68726792478765)))) (node (node (node (node (lf 548899) (lf 132507057823949) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 15435874309) (lf 29139809902627) (lf 29139809902627)) (lf 855787295844155546) (lf 1794243)) (node (node (lf 1302673) (lf 16175177937) (lf 1302673) (lf 1302673)) (node (lf 101716168335525) (lf 14362001425) (lf 101716168335525) (lf 101716168335525)) (lf 1564833) (lf 122610245001371)) (node (node (lf 47832447049751) (lf 3195149) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449600047) (lf 139650057355316) (lf 7449600047) (lf 7449600047)) (lf 127007486189767) (lf 9371954918371161129118)) (node (node (lf 6241361947) (lf 3227975) (lf 6241361947) (lf 6241361947)) (node (lf 279253966913945622) (lf 15302656100) (lf 279253966913945622) (lf 279253966913945622)) (lf 6241787981) (lf 132506789388489))) (node (node (node (lf 565253) (lf 62129856897071) (lf 565253) (lf 565253)) (node (lf 99517413531813) (lf 10200743943) (lf 99517413531813) (lf 99517413531813)) (lf 16980091067) (lf 1761367)) (node (node (lf 1319057) (lf 68726725247036) (lf 1319057) (lf 1319057)) (node (lf 8560118009301034107016) (lf 16912449553) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13356277955) (lf 123709890977997)) (node (node (lf 7896026202252887867526) (lf 3211543) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11216124826914795126800) (lf 117660227125306) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 43985364615176) (lf 106993846205060452603936802)) (node (node (lf 8117414157133615939732) (lf 3162463) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339772715033) (lf 138553901154406) (lf 31339772715033) (lf 31339772715033)) (lf 1695823) (lf 61030211084331))) (node (node (node (lf 79790579942186610048679940) (lf 132507192058063) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540137507) (lf 14630469639) (lf 56628540137507) (lf 56628540137507)) (lf 34638576148511) (lf 123709622509769)) (node (node (lf 1220629) (lf 140203773386943) (lf 1220629) (lf 1220629)) (node (lf 1053944579064430763) (lf 131951596797976) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 97926090784102505085681668) (lf 9298167940976811278492)) (node (node (lf 119307817394325) (lf 3211559) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959840803) (lf 128656283091016) (lf 3959840803) (lf 3959840803)) (lf 128107668971721) (lf 127558718357668)) (node (node (lf 14966579355) (lf 3187075) (lf 14966579355) (lf 14966579355)) (lf 101717107875993) (lf 16040714443) (lf 1071986469458493610))) (node (node (node (lf 1286289) (lf 1974385) (lf 1286289) (lf 1286289)) (node (lf 8486285992611741450374) (lf 17046683655) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 17114325167) (lf 9150562459341049888920)) (node (node (lf 99516339658901) (lf 1144052860462170336) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686309) (lf 136350717116456) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 123710025195679)) (node (node (lf 10404368998033204142098) (lf 3178813) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447589) (lf 15034138710) (lf 103916265447589) (lf 103916265447589)) (lf 12175328519692063703115) (lf 130857454854310)) (node (node (lf 8264866511433774596240) (lf 12214255621) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 34638710399019) (lf 123709085556937) (lf 68727060930637)))) (node (node (node (node (lf 1597573) (lf 9298240007368016167116) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 16107044869) (lf 55528357437477) (lf 55528357437477)) (lf 33539064504365) (lf 51132995510293)) (node (node (lf 1433735) (lf 16175145137) (lf 1433735) (lf 1433735)) (node (lf 128104984289447) (lf 1835025) (lf 128104984289447) (lf 128104984289447)) (lf 1515697) (lf 51133398294605)) (node (node (lf 87421443301523) (lf 3326221) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040468655) (lf 117659958689846) (lf 16040468655) (lf 16040468655)) (lf 127008023109831) (lf 15101304993)) (node (node (lf 4093878293) (lf 3244363) (lf 4093878293) (lf 4093878293)) (node (lf 105015777091751) (lf 16644833400) (lf 105015777091751) (lf 105015777091751)) (lf 7315628109) (lf 128108474212521))) (node (node (node (lf 1613957) (lf 61030076833871) (lf 1613957) (lf 1613957)) (node (lf 6641602578041397330052) (lf 12080021511) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100906021037) (lf 5839044630)) (node (node (lf 1543675923) (lf 16980353213) (lf 1543675923) (lf 1543675923)) (node (lf 10994736881380318609451) (lf 92369177608216) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1630403) (lf 139103053766861)) (node (node (lf 13745439023113) (lf 3195163) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030849705) (lf 126456320278586) (lf 132503030849705) (lf 132503030849705)) (lf 110514274869385) (lf 55531981545509)) (node (node (lf 6375612447) (lf 3342687) (lf 6375612447) (lf 6375612447)) (node (lf 66524279119913) (lf 138554169589866) (lf 66524279119913) (lf 66524279119913)) (lf 6375989323) (lf 61030076801067))) (node (node (node (lf 6198790635083801870468) (lf 140203773485287) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811120685952352403462) (lf 15301640199) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216672815) (lf 136903762043033)) (node (node (lf 29139004497941) (lf 17114800353) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009387) (lf 98967321215016) (lf 4094009387) (lf 4094009387)) (lf 117111478853827) (lf 52232909938767)) (node (node (lf 6789122479188201341064) (lf 3195179) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661834789) (lf 139651399532616) (lf 33538661834789) (lf 33538661834789)) (lf 7969930299079227113608) (lf 56631493189671)) (node (node (lf 8191210140627843104918) (lf 1089543) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12416622745) (lf 8781650092566125297862) (lf 62129722712165))) (node (node (node (lf 1679493) (lf 62129722499121) (lf 1679493) (lf 1679493)) (node (lf 1384489) (lf 11274616849) (lf 1384489) (lf 1384489)) (lf 140200551866551) (lf 52233044189211)) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906349229) (lf 102266661453876) (lf 15906349229) (lf 15906349229)) (lf 56630151028807) (lf 140202833862863)) (node (node (lf 120407060603027) (lf 3162431) (lf 120407060603027) (lf 120407060603027)) (node (lf 103366442524820) (lf 131955757547606) (lf 103366442524820) (lf 103366442524820)) (lf 129207314784459) (lf 130857387475110)) (node (node (lf 3422855203) (lf 13422362629) (lf 3422855203) (lf 3422855203)) (lf 34638576115739) (lf 8265082710607389065360) (lf 110016382146554406048989228)))) (node (node (node (node (lf 1335443) (lf 9298240007367613317292) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 16912449541) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570860061) (lf 50583239688212)) (node (node (lf 1695919) (lf 2039929) (lf 1695919) (lf 1695919)) (node (lf 128105521160357) (lf 15435874321) (lf 128105521160357) (lf 128105521160357)) (lf 1597507) (lf 68725718605853)) (node (node (lf 118208171548823) (lf 3260687) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226791) (lf 126456051843126) (lf 12819226791) (lf 12819226791)) (lf 1646665) (lf 7181475939)) (node (node (lf 10537361557) (lf 3211601) (lf 10537361557) (lf 10537361557)) (node (lf 104465954168982) (lf 128658162139236) (lf 104465954168982) (lf 104465954168982)) (lf 15906480331) (lf 136904835670185))) (node (node (node (lf 319495) (lf 69826438291535) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 12482723847) (lf 1368103) (lf 1368103)) (lf 16980091061) (lf 14967038151)) (node (node (lf 3422740499) (lf 8523726942) (lf 3422740499) (lf 3422740499)) (node (lf 129204227498147) (lf 109961363914776) (lf 129204227498147) (lf 129204227498147)) (lf 55530236715075) (lf 123709890928797)) (node (node (lf 252219172996694024) (lf 3211553) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 8855234388183685070992) (lf 138550948364346) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107668906183) (lf 55531914428452)) (node (node (lf 4228112407) (lf 3195245) (lf 4228112407) (lf 4228112407)) (node (lf 11511308765289750265880) (lf 139654083887216) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 7449862223) (lf 486447590205374506))) (node (node (node (lf 368657) (lf 140203773485231) (lf 368657) (lf 368657)) (node (lf 100617059377319) (lf 15704342535) (lf 100617059377319) (lf 100617059377319)) (lf 11732696719070832476190) (lf 119311307448473)) (node (node (lf 83417800140907063963435012) (lf 2089185) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7315267629) (lf 116559507521576) (lf 7315267629) (lf 7315267629)) (lf 117111747322053) (lf 69825364451359)) (node (node (lf 7969822190145161576584) (lf 3211569) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538930286613) (lf 125358553464916) (lf 33538930286613) (lf 33538930286613)) (lf 8560262142083443753096) (lf 56631426072614)) (node (node (lf 123705863954589) (lf 1089553) (lf 123705863954589) (lf 123705863954589)) (lf 136901614280857) (lf 12396576851988690042896) (lf 68726792478821))) (node (node (node (lf 918828892453732484) (lf 508967238280806448) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 31339370061861) (lf 12214255633) (lf 31339370061861) (lf 31339370061861)) (lf 140200551833759) (lf 51683154018330)) (node (node (lf 7822230220957885309060) (lf 3326211) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288719399) (lf 119858847760436) (lf 3288719399) (lf 3288719399)) (lf 98530627489893313900199942) (lf 122610245099679)) (node (node (lf 120409073901723) (lf 3309887) (lf 120409073901723) (lf 120409073901723)) (node (lf 1499191) (lf 15034171482) (lf 1499191) (lf 1499191)) (lf 981897982156300482) (lf 128108608659625)) (node (node (lf 6644097059) (lf 14362001413) (lf 6644097059) (lf 6644097059)) (lf 270248416591036442) (lf 8855446076609772716176) (lf 132507057873101))))) (node (node (node (node (node (lf 548869) (lf 139104127639757) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 1835141) (lf 11476983971) (lf 11476983971)) (lf 105015911211163) (lf 1794263)) (node (node (lf 647199) (lf 16175194345) (lf 647199) (lf 647199)) (node (lf 252227970163589128) (lf 13422960712) (lf 252227970163589128) (lf 252227970163589128)) (lf 1564861) (lf 121510733373595)) (node (node (lf 47830836387863) (lf 3293449) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449468971) (lf 131953475846196) (lf 7449468971) (lf 7449468971)) (lf 118210990497987) (lf 9371954918371161194702)) (node (node (lf 1286173) (lf 3342661) (lf 1286173) (lf 1286173)) (node (lf 30239992635415) (lf 136354072559706) (lf 30239992635415) (lf 30239992635415)) (lf 6241755211) (lf 136904835915945))) (node (node (node (lf 73733) (lf 62129856929839) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 1187847) (lf 99517413499043) (lf 99517413499043)) (lf 12685107381) (lf 121510599237829)) (node (node (lf 401425) (lf 8389492828) (lf 401425) (lf 401425)) (node (lf 8560081976655523119240) (lf 16107315312) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644359235) (lf 12839492372788972978204)) (node (node (lf 118209782210711) (lf 3227925) (lf 118209782210711) (lf 118209782210711)) (node (lf 62125695688745) (lf 139650191573046) (lf 62125695688745) (lf 62125695688745)) (lf 43985364631620) (lf 6913024035)) (node (node (lf 12684861589) (lf 3195229) (lf 12684861589) (lf 12684861589)) (node (lf 31339772813353) (lf 128658296356966) (lf 31339772813353) (lf 31339772813353)) (lf 15906480325) (lf 9150666052578913616040))) (node (node (node (lf 1630343) (lf 132507192090831) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 14228185172) (lf 56628003282983) (lf 56628003282983)) (lf 9298010295745849426076) (lf 123709622509781)) (node (node (lf 10403111059) (lf 17114718431) (lf 10403111059) (lf 10403111059)) (node (lf 129205167022243) (lf 125354526933016) (lf 129205167022243) (lf 129205167022243)) (lf 55530505183301) (lf 9298167940976811344076)) (node (node (lf 119307280507029) (lf 3227941) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959873587) (lf 15034024008) (lf 3959873587) (lf 3959873587)) (lf 114912455598217) (lf 129757943210180)) (node (node (lf 12819112095) (lf 3309935) (lf 12819112095) (lf 12819112095)) (lf 12416639145) (lf 16040730831) (lf 131407411765419))) (node (node (node (lf 630813) (lf 8855513644349823500462) (lf 630813) (lf 630813)) (node (lf 127005875298467) (lf 16644104312) (lf 127005875298467) (lf 127005875298467)) (lf 12819292335) (lf 136903761928345)) (node (node (lf 117108257235091) (lf 2040049) (lf 117108257235091) (lf 117108257235091)) (node (lf 11611234469) (lf 126455112319016) (lf 11611234469) (lf 11611234469)) (lf 8412670170696942895236) (lf 123710025195735)) (node (node (lf 50031738740763) (lf 3211577) (lf 50031738740763) (lf 50031738740763)) (node (lf 252230719546621972) (lf 138552693194836) (lf 252230719546621972) (lf 252230719546621972)) (lf 58829979607107) (lf 128108608413863)) (node (node (lf 123705863938201) (lf 11275378728) (lf 123705863938201) (lf 123705863938201)) (lf 9150418326558640242840) (lf 123709085573321) (lf 68727060930661)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507057823917) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 15436128358) (lf 55528088969251) (lf 55528088969251)) (lf 103366643761306) (lf 1794195)) (node (node (lf 1433745) (lf 16175177905) (lf 1433745) (lf 1433745)) (node (lf 92919941079177) (lf 14362484822) (lf 92919941079177) (lf 92919941079177)) (lf 1548473) (lf 14698504347)) (node (node (lf 84022336846697872777953286) (lf 3244301) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4058562945784431853606) (lf 102266795671606) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 127008023060679) (lf 9371954918370892693662)) (node (node (lf 2214830101) (lf 3342663) (lf 2214830101) (lf 2214830101)) (node (lf 252231819058266134) (lf 15436873830) (lf 252231819058266134) (lf 252231819058266134)) (lf 7315529805) (lf 132506789388457))) (node (node (node (lf 1122437) (lf 69826572574799) (lf 1122437) (lf 1122437)) (node (lf 125905692598437) (lf 10201653272) (lf 125905692598437) (lf 125905692598437)) (lf 103916399665325) (lf 52232641372183)) (node (node (lf 1450129) (lf 68726725247036) (lf 1450129) (lf 1450129)) (node (lf 1400875) (lf 16912621692) (lf 1400875) (lf 1400875)) (lf 13624713411) (lf 139103322218715)) (node (node (lf 7896026205551489900678) (lf 3227927) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11216124826914660876304) (lf 119859250413626) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 114912455614661) (lf 1876069)) (node (node (lf 1302559) (lf 3211615) (lf 1302559) (lf 1302559)) (node (lf 66524279136297) (lf 139653412798566) (lf 66524279136297) (lf 66524279136297)) (lf 5436465223) (lf 59930565173323))) (node (node (node (lf 79791760533807327459983364) (lf 132507192058031) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 14630838362) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705591) (lf 123709622509721)) (node (node (lf 29138736029715) (lf 140203706269886) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053944579064422562) (lf 136349643374616) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 97926681079912863791333380) (lf 9298154428528259072156)) (node (node (lf 101715094446217) (lf 3227943) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959840787) (lf 131954818023496) (lf 3959840787) (lf 3959840787)) (lf 128107132035209) (lf 129757741613220)) (node (node (lf 12819095703) (lf 3219847) (lf 12819095703) (lf 12819095703)) (lf 136901614297257) (lf 14966972615) (lf 129758144315562))) (node (node (node (lf 1679505) (lf 62129856946257) (lf 1679505) (lf 1679505)) (node (lf 8486322021408760414342) (lf 17046757502) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 17114325151) (lf 9150593986187708924056)) (node (node (lf 117108525703317) (lf 3162371) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685025453) (lf 138549740404776) (lf 12685025453) (lf 12685025453)) (lf 47833655337027) (lf 123710025162959)) (node (node (lf 102815008792731) (lf 3195197) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996881045) (lf 125358687682646) (lf 103915996881045) (lf 103915996881045)) (lf 120410416455883) (lf 1071984270166769830)) (node (node (lf 1335331) (lf 12214902838) (lf 1335331) (lf 1335331)) (lf 34638710399003) (lf 132505178579145) (lf 68727060930605)))) (node (node (node (node (lf 1204359) (lf 9298240007368016167084) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 16107217008) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504349) (lf 6174711876)) (node (node (lf 1695879) (lf 8892402629997261095088) (lf 1695879) (lf 1695879)) (node (lf 128105521160359) (lf 1835153) (lf 128105521160359) (lf 128105521160359)) (lf 1515681) (lf 68725718605909)) (node (node (lf 100615582834835) (lf 3162383) (lf 100615582834835) (lf 100615582834835)) (node (lf 11745452199) (lf 119858981978166) (lf 11745452199) (lf 11745452199)) (lf 7896134315035445444742) (lf 15101272225)) (node (node (lf 6241361941) (lf 3293515) (lf 6241361941) (lf 6241361941)) (node (lf 101717107859607) (lf 16913268860) (lf 101717107859607) (lf 101717107859607)) (lf 14027432139) (lf 136905372803273))) (node (node (node (lf 1105927) (lf 61030076833839) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 12080701492) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100906021021) (lf 51682885550102)) (node (node (lf 1812111379) (lf 139104060407996) (lf 1812111379) (lf 1812111379)) (node (lf 10994736881380184383522) (lf 98966247473176) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 1663171) (lf 139103053766813)) (node (node (lf 31337759301653) (lf 3244315) (lf 31337759301653) (lf 31337759301653)) (node (lf 11879686313) (lf 128655343566906) (lf 11879686313) (lf 11879686313)) (lf 119311039013063) (lf 59930162274341)) (node (node (lf 2080595991) (lf 3195235) (lf 2080595991) (lf 2080595991)) (node (lf 66524279119897) (lf 139653681234026) (lf 66524279119897) (lf 66524279119897)) (lf 7449731147) (lf 495455339820105802))) (node (node (node (lf 7379382255801213173892) (lf 131407411994831) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96218610196643) (lf 15301927012) (lf 96218610196643) (lf 96218610196643)) (lf 69823216672799) (lf 123709622493385)) (node (node (lf 46731190542357) (lf 2089209) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315234859) (lf 100066832859176) (lf 7315234859) (lf 7315234859)) (lf 125907571876035) (lf 69825364451415)) (node (node (lf 7969714099905612644488) (lf 3244331) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538661834773) (lf 117661971955796) (lf 33538661834773) (lf 33538661834773)) (lf 8560226109437932765320) (lf 61029808136231)) (node (node (lf 1318945) (lf 1106053) (lf 1318945) (lf 1318945)) (lf 16711622837) (lf 1712209) (lf 68727060930667))) (node (node (node (lf 1417373) (lf 62129789829200) (lf 1417373) (lf 1417373)) (node (lf 26940786663461) (lf 11275477032) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866543) (lf 51683221266506)) (node (node (lf 7822122132367603810436) (lf 3227907) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8707709976289488486564) (lf 109963242962996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687899719) (lf 140202833862815)) (node (node (lf 120409073885339) (lf 3211583) (lf 120409073885339) (lf 120409073885339)) (node (lf 101167217803412) (lf 136353804124246) (lf 101167217803412) (lf 101167217803412)) (lf 129206509461699) (lf 132506789404901)) (node (node (lf 6644080675) (lf 13422862408) (lf 6644080675) (lf 6644080675)) (lf 279256166205636650) (lf 8855378520966094717072) (lf 110016824881924623630434348)))) (node (node (node (node (lf 1597587) (lf 1957999) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 16912523388) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 68723570810925) (lf 50583239688212)) (node (node (lf 927837191354318982) (lf 16712016089) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104447385737) (lf 15436226662) (lf 128104447385737) (lf 128104447385737)) (lf 4765294659) (lf 68725718556749)) (node (node (lf 118209782161559) (lf 3293455) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040452263) (lf 128655075131446) (lf 16040452263) (lf 16040452263)) (lf 44535120453701) (lf 6778806339)) (node (node (lf 12684861595) (lf 3244369) (lf 12684861595) (lf 12684861595)) (node (lf 101167352037526) (lf 131956697071716) (lf 101167352037526) (lf 101167352037526)) (lf 14027432133) (lf 9150666052579048063176))) (node (node (node (lf 581639) (lf 69826438291503) (lf 581639) (lf 581639)) (node (lf 25841275035683) (lf 12483354682) (lf 25841275035683) (lf 25841275035683)) (lf 16980091053) (lf 14967038103)) (node (node (lf 225194276496244755) (lf 8523726910) (lf 225194276496244755) (lf 225194276496244755)) (node (lf 129205167038635) (lf 116558433779736) (lf 129205167038635) (lf 129205167038635)) (lf 46734412128323) (lf 139103322218701)) (node (node (lf 252219172996677640) (lf 3277089) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 3691421747) (lf 139650460008506) (lf 3691421747) (lf 3691421747)) (lf 119310502125705) (lf 59380406452260)) (node (node (lf 6375596055) (lf 3309933) (lf 6375596055) (lf 6375596055)) (node (lf 12416639157) (lf 138555109113976) (lf 12416639157) (lf 12416639157)) (lf 4058707078566841499718) (lf 495454789460115498))) (node (node (node (lf 630801) (lf 140203773452495) (lf 630801) (lf 630801)) (node (lf 127005338443943) (lf 15704580202) (lf 127005338443943) (lf 127005338443943)) (lf 12819325111) (lf 136903762026649)) (node (node (lf 83418980732527781374738436) (lf 2072825) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094009381) (lf 117659019165736) (lf 4094009381) (lf 4094009381)) (lf 125907840344261) (lf 69825364418639)) (node (node (lf 7969822190145161560200) (lf 3244337) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339638464533) (lf 126458065109076) (lf 31339638464533) (lf 31339638464533)) (lf 1663051) (lf 60480052314150)) (node (node (lf 10805829785) (lf 1187973) (lf 10805829785) (lf 10805829785)) (lf 12416524441) (lf 12396716465226540220432) (lf 59930565189709))) (node (node (node (lf 253969) (lf 62129789599792) (lf 253969) (lf 253969)) (node (lf 26940786647049) (lf 12215001142) (lf 26940786647049) (lf 26940786647049)) (lf 9371806279240076607646) (lf 14967087323)) (node (node (lf 1237015) (lf 3350935) (lf 1237015) (lf 1237015)) (node (lf 4228259887) (lf 15033860148) (lf 4228259887) (lf 4228259887)) (lf 98531217785703672605851654) (lf 140202699612367)) (node (node (lf 120409073868947) (lf 3350935) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638441930791) (lf 125358956118106) (lf 34638441930791) (lf 34638441930791)) (lf 1053955576194228418) (lf 136905372803303)) (node (node (lf 6644129827) (lf 14362386518) (lf 6644129827) (lf 6644129827)) (lf 279255615845777434) (lf 1761493) (lf 132507057873069))))) (node (node (node (node (node (lf 286739) (lf 139104127639725) (lf 286739) (lf 286739)) (node (lf 93469629776035) (lf 15301640197) (lf 93469629776035) (lf 93469629776035)) (lf 104466222637226) (lf 1761475)) (node (node (lf 647215) (lf 16175194289) (lf 647215) (lf 647215)) (node (lf 252227970163572744) (lf 14227767313) (lf 252227970163572744) (lf 252227970163572744)) (lf 1564857) (lf 14967070923)) (node (node (lf 47832447000599) (lf 3326217) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243495) (lf 136351522422836) (lf 4228243495) (lf 4228243495)) (lf 127007083520195) (lf 8265145767599913156766)) (node (node (lf 1946378261) (lf 3162439) (lf 1946378261) (lf 1946378261)) (node (lf 34638307581975) (lf 138553095848026) (lf 34638307581975) (lf 34638307581975)) (lf 7315497035) (lf 128108608430249))) (node (node (node (lf 172037) (lf 69826572574823) (lf 172037) (lf 172037)) (node (lf 125905692565667) (lf 1105937) (lf 125905692565667) (lf 125905692565667)) (lf 12685107373) (lf 121510330671253)) (node (node (lf 663569) (lf 8389492796) (lf 663569) (lf 663569)) (node (lf 8560118005452542083208) (lf 16643981329) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644392003) (lf 12839492372788570325020)) (node (node (lf 6715326495144419672198) (lf 3277077) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62125695672361) (lf 109963645616186) (lf 62125695672361) (lf 62125695672361)) (lf 40136872591368) (lf 7181459523)) (node (node (lf 14832345237) (lf 3277149) (lf 14832345237) (lf 14832345237)) (node (lf 31339772813337) (lf 131956831289446) (lf 31339772813337) (lf 31339772813337)) (lf 15906611405) (lf 1925227))) (node (node (node (lf 1122313) (lf 132507192090799) (lf 1122313) (lf 1122313)) (node (lf 56628540153895) (lf 14362001415) (lf 56628540153895) (lf 56628540153895)) (lf 1564735) (lf 136903762043093)) (node (node (lf 1237139) (lf 17114718399) (lf 1237139) (lf 1237139)) (node (lf 837765199746654370) (lf 126454038577176) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042054213) (lf 8265136760400524181660)) (node (node (lf 119307817394327) (lf 3309861) (lf 119307817394327) (lf 119307817394327)) (node (lf 3691405347) (lf 125357748158536) (lf 3691405347) (lf 3691405347)) (lf 128107668906181) (lf 129757943210148)) (node (node (lf 10671579287) (lf 3342703) (lf 10671579287) (lf 10671579287)) (lf 12416639129) (lf 13893198023) (lf 130857723322570))) (node (node (node (lf 630829) (lf 9372026984762365821102) (lf 630829) (lf 630829)) (node (lf 127005875364007) (lf 16912449543) (lf 127005875364007) (lf 127005875364007)) (lf 12819292319) (lf 9150593986187843240136)) (node (node (lf 99516339626131) (lf 2040033) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992683) (lf 128654135607336) (lf 12684992683) (lf 12684992683)) (lf 8412670172895966150788) (lf 123710025195727)) (node (node (lf 50031738707987) (lf 3227961) (lf 50031738707987) (lf 50031738707987)) (node (lf 270245118056103956) (lf 139652204838996) (lf 270245118056103956) (lf 270245118056103956)) (lf 12175256455500821782594) (lf 131407143297191)) (node (node (lf 15100813469) (lf 12080021509) (lf 15100813469) (lf 15100813469)) (lf 1531963) (lf 132505178595529) (lf 62129722662989)))) (node (node (node (node (lf 1204357) (lf 139104127590605) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 15704342533) (lf 55528894275619) (lf 55528894275619)) (lf 104466155389082) (lf 981902380739608722)) (node (node (lf 1695889) (lf 132507057660081) (lf 1695889) (lf 1695889)) (node (lf 128104447402149) (lf 14630469649) (lf 128104447402149) (lf 128104447402149)) (lf 1548465) (lf 999920078253801626)) (node (node (lf 84023517438318590189256710) (lf 3260685) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702699) (lf 109963377180726) (lf 11879702699) (lf 11879702699)) (lf 127007486173379) (lf 9371950412022486253726)) (node (node (lf 4093911069) (lf 3162443) (lf 4093911069) (lf 4093911069)) (node (lf 279253966913847318) (lf 15705309290) (lf 279253966913847318) (lf 279253966913847318)) (lf 6241755205) (lf 136904835899593))) (node (node (node (lf 1220741) (lf 69826572574767) (lf 1220741) (lf 1220741)) (node (lf 125906229469349) (lf 11274616839) (lf 125906229469349) (lf 125906229469349)) (lf 103916399665309) (lf 6308945990)) (node (node (lf 1712273) (lf 16980484317) (lf 1712273) (lf 1712273)) (node (lf 10994520702001000833058) (lf 17046683665) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1614019) (lf 123709890977949)) (node (node (lf 7896026205551422750854) (lf 3277079) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11879702701) (lf 15033909306) (lf 11879702701) (lf 11879702701)) (lf 119310502125765) (lf 59930162520133)) (node (node (lf 2214846487) (lf 3277151) (lf 2214846487) (lf 2214846487)) (node (lf 66524279136281) (lf 131957099724906) (lf 66524279136281) (lf 66524279136281)) (lf 6376005711) (lf 59930565173291))) (node (node (node (lf 79791760605864921497911300) (lf 140203907735759) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88858040197222780681601030) (lf 1835015) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216705583) (lf 136903762043081)) (node (node (lf 46730922074131) (lf 17114833121) (lf 46730922074131) (lf 46730922074131)) (node (lf 1417261) (lf 138548666662936) (lf 1417261) (lf 1417261)) (lf 97926681115943859833552900) (lf 9298167940976408625308)) (node (node (lf 119307280490633) (lf 3309863) (lf 119307280490633) (lf 119307280490633)) (node (lf 1482805) (lf 136352864600136) (lf 1482805) (lf 1482805)) (lf 128107668906121) (lf 1062977070777794724)) (node (node (lf 14966579351) (lf 57349) (lf 14966579351) (lf 14966579351)) (lf 136901614297241) (lf 16040714439) (lf 130857655943338))) (node (node (node (lf 1286277) (lf 62129856946225) (lf 1286277) (lf 1286277)) (node (lf 8486322024707362447494) (lf 10200743953) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 105015911309487) (lf 1794139)) (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (node (lf 12684992677) (lf 139649252048936) (lf 12684992677) (lf 12684992677)) (lf 56629748359235) (lf 140202833862871)) (node (node (lf 120407194837147) (lf 3277117) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163456660) (lf 126458199326806) (lf 846777897163456660) (lf 846777897163456660)) (lf 129206509478091) (lf 127558852591782)) (node (node (lf 2617548835) (lf 12482723845) (lf 2617548835) (lf 2617548835)) (lf 33539064487979) (lf 132506252353741) (lf 68726792429645)))) (node (node (node (node (lf 1335431) (lf 8855504637150434525356) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 16643981317) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860085) (lf 6174711828)) (node (node (lf 1433759) (lf 811059) (lf 1433759) (lf 1433759)) (node (lf 128104447402121) (lf 15301640209) (lf 128104447402121) (lf 128104447402121)) (lf 1450145) (lf 51133398294557)) (node (node (lf 118207768879251) (lf 3211535) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226795) (lf 15033876534) (lf 12819226795) (lf 12819226795)) (lf 8486466154191170060422) (lf 8302034753247350751392)) (node (node (lf 6241624093) (lf 3342667) (lf 6241624093) (lf 6241624093)) (node (lf 105015642742935) (lf 17047486590) (lf 105015642742935) (lf 105015642742935)) (lf 13758980293) (lf 136905372803241))) (node (node (node (lf 73735) (lf 69826438324303) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 12214255623) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12685058221) (lf 51682885550102)) (node (node (lf 3422724115) (lf 2089087) (lf 3422724115) (lf 3422724115)) (node (lf 102816082665643) (lf 100065759117336) (lf 102816082665643) (lf 102816082665643)) (lf 1613893) (lf 123709890928845)) (node (node (lf 252219172996694036) (lf 3277083) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 132503030833321) (lf 131953878499386) (lf 132503030833321) (lf 132503030833321)) (lf 128107132035271) (lf 59380406698052)) (node (node (lf 4228112411) (lf 3228003) (lf 4228112411) (lf 4228112411)) (node (lf 66524279021593) (lf 136355548954736) (lf 66524279021593) (lf 66524279021593)) (lf 6375989319) (lf 495455339820105770))) (node (node (node (lf 7379454313395251101828) (lf 131407411994799) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100616656707747) (lf 15435874311) (lf 100616656707747) (lf 100616656707747)) (lf 11732412989545260630046) (lf 123709622493337)) (node (node (lf 46732801155093) (lf 17114734817) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703013) (lf 102265856147496) (lf 3288703013) (lf 3288703013)) (lf 125907840311491) (lf 52232909938719)) (node (node (lf 7969822190145161576596) (lf 3309867) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 29140480991253) (lf 119860995244116) (lf 29140480991253) (lf 29140480991253)) (lf 8560262138234951729288) (lf 60480052543558)) (node (node (lf 1297054836638056464) (lf 139269) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 101716973658265) (lf 62127843434569) (lf 62129722712141))) (node (node (node (lf 1679517) (lf 62129789829168) (lf 1679517) (lf 1679517)) (node (lf 22542605918217) (lf 12080021521) (lf 22542605918217) (lf 22542605918217)) (lf 140200551866527) (lf 51683221266458)) (node (node (lf 7822230218758660702340) (lf 3260675) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1433647) (lf 116560312827956) (lf 1433647) (lf 1433647)) (lf 56630687883331) (lf 122610245099727)) (node (node (lf 102815008776339) (lf 3244351) (lf 102815008776339) (lf 102815008776339)) (node (lf 103366241058964) (lf 138552827412566) (lf 103366241058964) (lf 103366241058964)) (lf 129207314800843) (lf 136904835916005)) (node (node (lf 2886000675) (lf 14227767301) (lf 2886000675) (lf 2886000675)) (lf 279256166205636634) (lf 8855446076609906966672) (lf 132507057873125)))) (node (node (node (node (lf 1597603) (lf 62129856929895) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 17046683653) (lf 95119098552483) (lf 95119098552483)) (lf 68723570810909) (lf 14564368581)) (node (node (lf 1187857) (lf 136904768684216) (lf 1187857) (lf 1187857)) (node (lf 128104984289417) (lf 15704342545) (lf 128104984289417) (lf 128104984289417)) (lf 5033730115) (lf 68725718556701)) (node (node (lf 100615985488019) (lf 3326223) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040583343) (lf 131953610063926) (lf 16040583343) (lf 16040583343)) (lf 40136939708425) (lf 6778806307)) (node (node (lf 14832345243) (lf 3293521) (lf 14832345243) (lf 14832345243)) (node (lf 855785096552431766) (lf 136354743648356) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832771277) (lf 9150666052579048063144))) (node (node (node (lf 1122439) (lf 110620845065368920025317422) (lf 1122439) (lf 1122439)) (node (lf 30239321546787) (lf 13422362631) (lf 30239321546787) (lf 30239321546787)) (lf 16980091037) (lf 14430036119)) (node (node (lf 10134659219) (lf 8523595838) (lf 10134659219) (lf 10134659219)) (node (lf 102816082649251) (lf 117657945423896) (lf 102816082649251) (lf 102816082649251)) (lf 55530505150531) (lf 139103322218653)) (node (node (lf 88520954929301) (lf 3326241) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959857203) (lf 116561655005256) (lf 3959857203) (lf 3959857203)) (lf 128106595147913) (lf 130307766132933)) (node (node (lf 6375858207) (lf 3342701) (lf 6375858207) (lf 6375858207)) (node (lf 101717107974313) (lf 139654620758136) (lf 101717107974313) (lf 101717107974313)) (lf 14027448523) (lf 131407546245323))) (node (node (node (lf 237573) (lf 140203773452463) (lf 237573) (lf 237573)) (node (lf 127005875314855) (lf 16107044871) (lf 127005875314855) (lf 127005875314855)) (lf 12819325103) (lf 136904298930377)) (node (node (lf 83418980840616371454885892) (lf 16980517089) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7315234853) (lf 119858042454056) (lf 7315234853) (lf 7315234853)) (lf 125908377215173) (lf 69825364418591)) (node (node (lf 1269787) (lf 3309873) (lf 1269787) (lf 1269787)) (node (lf 33538661720085) (lf 128657088397396) (lf 33538661720085) (lf 33538661720085)) (lf 58829979623499) (lf 495452590436827174)) (node (node (lf 123705863954585) (lf 10200743941) (lf 123705863954585) (lf 123705863954585)) (lf 16711622825) (lf 114912858317001) (lf 59930565189677))) (node (node (node (lf 385041) (lf 62129655382064) (lf 385041) (lf 385041)) (node (lf 2066251531580122365960) (lf 12482723857) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 12819341497) (lf 122610379350171)) (node (node (lf 30238247673875) (lf 3178761) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449485359) (lf 125356405981236) (lf 7449485359) (lf 7449485359)) (lf 98531217821735768226848774) (lf 140202699612319)) (node (node (lf 837756402579759250) (lf 3178821) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638441930775) (lf 126458467762266) (lf 34638441930775) (lf 34638441930775)) (lf 1053962173398221003) (lf 132506789404873)) (node (node (lf 3615787041520735256611) (lf 14630469637) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 105016045559979) (lf 1794261) (lf 139104127639781))))) (node (node (node (node (node (lf 548883) (lf 139104396091621) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 15301910628) (lf 1351717) (lf 1351717)) (lf 104466222637210) (lf 1761427)) (node (node (lf 9961593105864873607174) (lf 16175177961) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 97318121824421) (lf 14228267092) (lf 97318121824421) (lf 97318121824421)) (lf 1564849) (lf 14967070875)) (node (node (lf 47832446984211) (lf 3178765) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449468967) (lf 138550545711156) (lf 7449468967) (lf 7449468967)) (lf 118211393167559) (lf 9371954918371161194654)) (node (node (lf 4093878299) (lf 3211591) (lf 4093878299) (lf 4093878299)) (node (lf 279253966913945638) (lf 139652607492186) (lf 279253966913945638) (lf 279253966913945638)) (lf 5436448837) (lf 136905372803301))) (node (node (node (lf 303109) (lf 62129856897103) (lf 303109) (lf 303109)) (node (lf 125906229436579) (lf 1187975) (lf 125906229436579) (lf 125906229436579)) (lf 12685107357) (lf 990910679573102740)) (node (node (lf 1187977) (lf 8389361724) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034123400) (lf 16644186232) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 441393450110713923) (lf 123709890978005)) (node (node (lf 7895918115861830975622) (lf 3162391) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11215841098488869093392) (lf 116560715481146) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 43985364631560) (lf 7181459491)) (node (node (lf 14832607389) (lf 3342685) (lf 14832607389) (lf 14832607389)) (node (lf 66524279136309) (lf 136354877866086) (lf 66524279136309) (lf 66524279136309)) (lf 8707854109071898132676) (lf 61030211084387))) (node (node (node (lf 40134926082057) (lf 140203907735783) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003266595) (lf 14362402902) (lf 56628003266595) (lf 56628003266595)) (lf 34638576148527) (lf 119311441764505)) (node (node (lf 1269907) (lf 17114587327) (lf 1269907) (lf 1269907)) (node (lf 1053937981860438178) (lf 128653061865496) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042086981) (lf 9298167940976811344028)) (node (node (lf 88520954912905) (lf 3162407) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691405331) (lf 126457259802696) (lf 3691405331) (lf 3691405331)) (lf 128106595131529) (lf 1062977070777794724)) (node (node (lf 12819095707) (lf 3252619) (lf 12819095707) (lf 12819095707)) (lf 16711622839) (lf 14966972619) (lf 130857723322538))) (node (node (node (lf 9887797121271134814212) (lf 9372026984762097385646) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6715398561535624495238) (lf 16912539772) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 17114325175) (lf 9150593986187843240088)) (node (node (lf 117110136283283) (lf 1974497) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218155) (lf 131952670539816) (lf 15906218155) (lf 15906218155)) (lf 8412670172896167501956) (lf 140202833862875)) (node (node (lf 10404224882845128286226) (lf 3309881) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 270246767524872212) (lf 119861129461846) (lf 270246767524872212) (lf 270246767524872212)) (lf 12175328513094859710530) (lf 130857454854342)) (node (node (lf 15100813465) (lf 12080685108) (lf 15100813465) (lf 15100813465)) (lf 34638710399027) (lf 132506252353743) (lf 62129722662957)))) (node (node (node (node (lf 1335429) (lf 139104127590573) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 15704563818) (lf 29140078370853) (lf 29140078370853)) (lf 1548349) (lf 1744981)) (node (node (lf 1302663) (lf 16175145169) (lf 1302663) (lf 1302663)) (node (lf 97318121824393) (lf 14630920282) (lf 97318121824393) (lf 97318121824393)) (lf 1548449) (lf 1810525)) (node (node (lf 84023517546408279781031942) (lf 3293453) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879702695) (lf 116560447045686) (lf 11879702695) (lf 11879702695)) (lf 127008023044291) (lf 15101321425)) (node (node (lf 6241394717) (lf 3195211) (lf 6241394717) (lf 6241394717)) (node (lf 279253416822489110) (lf 16107962480) (lf 279253416822489110) (lf 279253416822489110)) (lf 7315497029) (lf 136904835899561))) (node (node (node (lf 1351813) (lf 69826438324327) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 11275395112) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021045) (lf 6308945942)) (node (node (lf 1204243) (lf 16980484285) (lf 1204243) (lf 1204243)) (node (lf 10994736874783114616866) (lf 17046839422) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13624729795) (lf 139103053766869)) (node (node (lf 1253401) (lf 3162395) (lf 1253401) (lf 1253401)) (node (lf 11879702697) (lf 125356808634426) (lf 11879702697) (lf 11879702697)) (lf 128106595147973) (lf 59930162520101)) (node (node (lf 4228128799) (lf 3318163) (lf 4228128799) (lf 4228128799)) (node (lf 31339638497305) (lf 136355146301546) (lf 31339638497305) (lf 31339638497305)) (lf 7449747535) (lf 61030076801099))) (node (node (node (lf 110512261243017) (lf 140203907735727) (lf 110512261243017) (lf 110512261243017)) (node (lf 88859811084653856798556166) (lf 1835143) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705567) (lf 119311441666201)) (node (node (lf 46732801122323) (lf 2089213) (lf 46732801122323) (lf 46732801122323)) (node (lf 3020251173) (lf 139648178307096) (lf 3020251173) (lf 3020251173)) (lf 112713432342723) (lf 1826911)) (node (node (lf 119309428007061) (lf 3162411) (lf 119309428007061) (lf 119309428007061)) (node (lf 33538930286643) (lf 138551887888456) (lf 33538930286643) (lf 33538930286643)) (lf 8560262142083443769540) (lf 1892455)) (node (node (lf 14966841503) (lf 1105925) (lf 14966841503) (lf 14966841503)) (lf 12416622761) (lf 16040845519) (lf 1941613))) (node (node (node (lf 1417349) (lf 62129856716849) (lf 1417349) (lf 1417349)) (node (lf 8486322024707295297670) (lf 10201735192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 105015911309471) (lf 52233044189259)) (node (node (lf 117110136348821) (lf 3195139) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906218149) (lf 100067638165556) (lf 15906218149) (lf 15906218149)) (lf 47834058006599) (lf 123710025162911)) (node (node (lf 102814874558611) (lf 3309885) (lf 102814874558611) (lf 102814874558611)) (node (lf 103366442524836) (lf 128657222615126) (lf 103366442524836) (lf 103366442524836)) (lf 129206375243971) (lf 1071984270166769830)) (node (node (lf 2885984291) (lf 12483338298) (lf 2885984291) (lf 2885984291)) (lf 34638576115755) (lf 132506252353737) (lf 68726792429613)))) (node (node (node (node (lf 1597575) (lf 9298240007368015970476) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 16644087928) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570860077) (lf 5704810516)) (node (node (lf 1695903) (lf 802866) (lf 1695903) (lf 1695903)) (node (lf 128104984289445) (lf 15302008932) (lf 128104984289445) (lf 128104984289445)) (lf 855787295642878112) (lf 68725718605901)) (node (node (lf 100615985504407) (lf 3244303) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452267) (lf 125356540198966) (lf 16040452267) (lf 16040452267)) (lf 8486466157489704943750) (lf 6913040483)) (node (node (lf 10805813403) (lf 3178833) (lf 10805813403) (lf 10805813403)) (node (lf 104465954168998) (lf 126459138850916) (lf 104465954168998) (lf 104465954168998)) (lf 14832738507) (lf 132506789159081))) (node (node (node (lf 188423) (lf 69826438324271) (lf 188423) (lf 188423)) (node (lf 8412526040113757855876) (lf 12214919222) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12685058205) (lf 14564384919)) (node (node (lf 1812127763) (lf 69826438225983) (lf 1812127763) (lf 1812127763)) (node (lf 102815948431523) (lf 102264782405656) (lf 102815948431523) (lf 102815948431523)) (lf 46734143692867) (lf 139103322218709)) (node (node (lf 252215324504653832) (lf 3178785) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 16174686377) (lf 136351925076026) (lf 16174686377) (lf 16174686377)) (lf 114912455614601) (lf 59380406698020)) (node (node (lf 6375596059) (lf 3342691) (lf 6375596059) (lf 6375596059)) (node (lf 11511025036863824265240) (lf 138554572243056) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 7449731143) (lf 495455339819909162))) (node (node (node (lf 237585) (lf 140203773485263) (lf 237585) (lf 237585)) (node (lf 127004935774371) (lf 15436144742) (lf 127004935774371) (lf 127004935774371)) (lf 11732696719070832541726) (lf 136903762026697)) (node (node (lf 46732801187861) (lf 2089201) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094042157) (lf 109962437656616) (lf 4094042157) (lf 4094042157)) (lf 125908377182403) (lf 69825364451407)) (node (node (lf 7969822186296669536392) (lf 3178801) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538930286629) (lf 15034122324) (lf 33538930286629) (lf 33538930286629)) (lf 8560262142083443769480) (lf 60480052543526)) (node (node (lf 10805829789) (lf 1187845) (lf 10805829789) (lf 10805829789)) (lf 136901614280873) (lf 62127843418185) (lf 62129722712109))) (node (node (node (lf 1679533) (lf 508967238280806448) (lf 1679533) (lf 1679533)) (node (lf 26940786663433) (lf 12080783412) (lf 26940786663433) (lf 26940786663433)) (lf 140200551833775) (lf 50583642390554)) (node (node (lf 7822230220957683957892) (lf 3293443) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719403) (lf 117659824472116) (lf 3288719403) (lf 3288719403)) (lf 56630687948871) (lf 140202699612375)) (node (node (lf 120407194820755) (lf 3277119) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163456660) (lf 139652339056726) (lf 846777897163456660) (lf 846777897163456660)) (lf 129207314768067) (lf 128108608659657)) (node (node (lf 3422871587) (lf 14228168788) (lf 3422871587) (lf 3422871587)) (lf 279256166205571098) (lf 8855446076609906933904) (lf 139104396091627)))) (node (node (node (node (lf 873787397950718084) (lf 69826572574827) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 17046741118) (lf 99517145063587) (lf 99517145063587)) (lf 11658617006051033448476) (lf 14564368533)) (node (node (lf 139273) (lf 2072701) (lf 139273) (lf 139273)) (node (lf 6789194545579406164104) (lf 15704662122) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644342851) (lf 12839352759550854397980)) (node (node (lf 118208171532435) (lf 3178773) (lf 118208171532435) (lf 118208171532435)) (node (lf 8781505959783715651750) (lf 136351656640566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120453641) (lf 7181492323)) (node (node (lf 10805813397) (lf 3342673) (lf 10805813397) (lf 10805813397)) (node (lf 104465886920854) (lf 138553766936676) (lf 104465886920854) (lf 104465886920854)) (lf 15906513101) (lf 9150634525732254580904))) (node (node (node (lf 1237127) (lf 110621361574202983892762670) (lf 1237127) (lf 1237127)) (node (lf 56627600613411) (lf 13422878792) (lf 56627600613411) (lf 56627600613411)) (lf 139100905971885) (lf 122609976533143)) (node (node (lf 10403094675) (lf 69826371108926) (lf 10403094675) (lf 10403094675)) (node (lf 129204361715875) (lf 119856968712216) (lf 129204361715875) (lf 129204361715875)) (lf 55531042021443) (lf 139103053717709)) (node (node (lf 84122774184073) (lf 3178789) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557187619) (lf 117661166649416) (lf 3557187619) (lf 3557187619)) (lf 119311039013061) (lf 130307766132901)) (node (node (lf 10805829787) (lf 3162479) (lf 10805829787) (lf 10805829787)) (node (lf 101717107974297) (lf 139654889193596) (lf 101717107974297) (lf 101717107974297)) (lf 14027448519) (lf 131407546245291))) (node (node (node (lf 630789) (lf 9372026984762366017742) (lf 630789) (lf 630789)) (node (lf 100617059360931) (lf 16107233392) (lf 100617059360931) (lf 100617059360931)) (lf 12819325087) (lf 123709622395033)) (node (node (lf 86321931657363) (lf 2072817) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315365933) (lf 15033761832) (lf 7315365933) (lf 7315365933)) (lf 125908377247941) (lf 12913148743045081579550)) (node (node (lf 50031738724379) (lf 3326257) (lf 50031738724379) (lf 50031738724379)) (node (lf 270246767524986916) (lf 131955623329876) (lf 270246767524986916) (lf 270246767524986916)) (lf 50033081278531) (lf 131407277777095)) (node (node (lf 15100813471) (lf 10201636888) (lf 15100813471) (lf 15100813471)) (lf 16711622809) (lf 123709085573325) (lf 68726792478797))) (node (node (node (lf 647185) (lf 16175194349) (lf 647185) (lf 647185)) (node (lf 252227970163589156) (lf 12483436602) (lf 252227970163589156) (lf 252227970163589156)) (lf 12819341489) (lf 14832853195)) (node (node (lf 47830433718291) (lf 3211529) (lf 47830433718291) (lf 47830433718291)) (node (lf 3154468903) (lf 126455917625396) (lf 3154468903) (lf 3154468903)) (lf 98531217821735768159698950) (lf 140202699579599)) (node (node (lf 981871590655615122) (lf 3195205) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638307680295) (lf 128657491050586) (lf 34638307680295) (lf 34638307680295)) (lf 1679437) (lf 132506789404841)) (node (node (lf 11208532131) (lf 14630821978) (lf 11208532131) (lf 11208532131)) (lf 105016045559963) (lf 1745091) (lf 130307900350669))))))
set_option maxRecDepth 524288 in
private def p2475505 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x34c5f24d398686225a69bc8a5081e0dba69ac81b0ecd34ce38c87d10e6923be4e588ee97df2fbc0434d31881e125a697c1050c6134b6082838a9a570cec1c44d298682225a693c7bb0f6a16142b24d2581a20d82691c0d50c2d348648380669a3f1f4c4514d1d854e097453d4d1b81aa185268cc4c50e692f465e889089a2f239c5514d1591762fa6222840491db23b45f44d1389e618b2688c0d506c1343e043883d123626bc4e1498d93922632686c4ab0b2a1392685c1ff07260dca684c3c304ba0a9a633c43d18cd341e2cf859b0e85341630185fb0d95340e1e1839699db14446764d018b42138267fc64d0cba2da267ec5a109c933ee1d78cf9808e04ea5fbc6b317ed33de1ed81e702b133ce21c837099df14243b34ce381da19540aa4ce1843e320e12982a4987709541cd4bc3997233841d08cc100ba277407d8cef00ba27746718cc10bf627e467083a101f62f0c4f283a713d233cc4f88c3b190533d640d88ba99e733846608bc319e627925e1c3a100ba27744e78021178533ce1d389e9074201744ee80fb009e0564244839899e31bac283864099df27841d583b113d2279463980ed09060dc2676c8490ecd33866768ce113ca31e44f480fb189632d44f64ced99c2279463c89e900ba0f144ee4ceb8f9e1d0a674c2390ee1339e131839a99cb13743134ce199c201744ee8c7d13ea338e32a8a00987700a40118c3a99c3338402e89dd01f631f44fa80ed02aa123c1b84ce180ba0f444ee4cdf84721da266ec2390735332e328889c9983332c50a4c53845a0a9202ec0fb19962854629810513d201741da83b313c227946398445198131c6043845518db24644e0897698d308e43ad4bf1845a1e2c3a2405d98a604144f4810301f6017450e8467004e008c1cc839f078608e4638496b939625aa13ecbf11345017601280230276017463689e480bb01744ea80270046273463983bb088a0e6c45e88bb04721b6c0ea893711da244c634808714120bf412e827c994f1c7c62dc4f30ea9314e07d8ccb142a314c62d89e9076631b662589ed196a116c1e1839f13c208e46364c5b999628541d98c7898a7332c50a8c5313d203ec4f28c7307760e6c65383b513c20974504848318aa316a653cc5313d203ec4f28c7308ce2874222805d13aa00940118001139a22f409d81bb021e075449389c9126d31be2d68ca698d331a4222839f073208e41de8c6e935327244d44c5398a627e266dca1911c2280266cc40519af0b0c5e44c5398a6287446c8a0099ab0cbc24b4ca988460dba629c023004a332c50a83ad0276040402e89d5139a28040ea88e7126e28444768913195222ec45c845118a6021a654c9d5139a32a2669c3cf066e125a48ec9b111f7021c47d891c99a310541fa4ccf888a22f2666c8391171332e4728a0099930f0444e4cc7901201e2629c6d718a5331626e87429983330450e8cc388ce31ca660cc6504ba282445d88251422239c5004cbf904a32f638b875499771c5c3ac4cb998fa27d265bc717104a1d5a65ac45b073132ce12e8768996311c42034caf8a161d9a656c83b117532ae18c809a995320ac4168086994f16bc45c475d905e1d72497c9c9125d329645e85b91175328e37f809a9943021c0b489151263272c4984c9f8852101a64ec7e31859326e2458406993318b42db88b8992f20ac45c4c958da622f2649c6e50aea1a3213ec27d13c132462178406991f1c7c3ab4c8d87820e62645c80f00f1322636788b8990f07fc642c48306dd320e5048c8184ba0e6a63fc255179131f601480250c2d31ee3ba889c98f3009c0128c7786760d8a63ac46117b531ce1dd839898e30a044f04c6f93c231b60138023050131a64ea89cd117a22ec2dc8c6898d7206c3b44c699076021a633c43b00f131961de839a98c7281462a8a0898c3209445d4c5f879e31762118c5898b731645024c558e2e315262cc22d06dd315e3f18a0498ab00a4013873898a7180c4fe4c5189e21d52627c7170e7131364e3894a98970cf4624c027004a0d8a623c4dd0ab1311627b862d0b721d52621c50b0ed931060138023050930fe48b8989938e262261ec71f112d30ee279852498731b4427b862c986f13a43aa4c3587820e6a619c33d082a0d7a618c721112d30be2628738985b1c5c39b4c2b8fd21fac0334c29886a01e2613c7490e8a168c4058078984b1d243a285a309c1305e2e68c16984721742e6809a98430b0c3e64c1f8e321f443da4c1d84ae1e0c3b64c1b90821f3260cc7190fb21eca60bc31d0135305638c87ba982708e41024c11857a1032607c81d1715303625a8612981704240838bd498132b0406a8afa980f032430a4c05840e1d2a601c4750e02232a600c0c906c52ffe082838897fb13143094bfb848a0e1a5f1c00b042a2f8a5fcc60b0c12007a5fbc6b100f12fd63e387cd05e2166403c4bf390b2215c04d4bf1939624e25f7c91517db019c478c8f112112fae40e875697d323ac0054be78aee1f2a5f2c00b17c7019c47589c9120d2f8648989c9132d2f7e274862c97bb2014401807897b7108c2034bd9889622ea5ebc4c516852f56124824b17a7002c04388ef139624525e8c8f1179f24540434bcd89561f125e5c3c902b12f263028607003d2f1e12b876c978b09743b64bc38bfe1804076801f043e0dca5e0c22d0e91) (ReplayFast.packedGroup 6 0x21a737cb590e2e209465b82391cd20c8443a87e31cdb2d8c735c8e116ad39a65ac8a870542081c39b87e316c6399e21488e11cc1398e5ac8a43150e235c4678b5f16c61f8c6018e62994702541374c0386420cbc43a881b1806328c4654e5196b21c5c3cb8b5f1c962d944128e51196d399616184049ca32d9463f8e51161d398e4678b6311b22a1c7218e61880e392424b4e5f902a39767238b569cb7209438b851904e239343f287e7196e32fc11c824b09d20a7c1038739096a126c26485511302174c4e3887b12b60c9a600c0bf080d20565a98c0110293966412887510f61fac6378087122a272c72bc909128230ac10c80d106c5394e103835e98031e4463f8b0f18ba2bd419d80fb18022aec1d2838b047238dc5218e529803317457a87910c9e013c44e8b61074e0cec1c58239054e0a9424a82071802056a729cdc9024a38f60e284069c6f103c2468e54902b31fc5878b591c7a2d847258b650e2e03ec5218a8713ee205455d83ad1ca62d7c19b879711ce38dc0e981c1091e07a409c812500e6067c022801906e208d41544e378f2e0cdc63f8b0f1c6e125c40d840f08461d5c45d8af504720dfc72ac35f040e0a82729cb6518fe2c3c38b8825196e394645d8e4f86fe225a40acb590e2e2d4c52189f70c9e013c08a881516be0cdc3cb82a9054e081c0ff801f0a06155425a8738902b2d647258b531c9e2d8c2148115009e193c08c8a4313ee10142038bc90c060b0c101820102fe0a9440a81e102b5393e5b28825009e1f8c726c7170e6e21d43ab8207064208e414f4e4b91b22d5a71ece3d16a539260df819703d1391e02781e70cbe0562722c875040e0c8414f4e43881e2292720c7e3114938fe7108b609c7b1e646be4e358846109c07b4c7f9c6a2d4c1e18397148627dc63f4e359c6a2d941e1839704ba2d6c11c8cb501f638f459e84f31c2e1b3c465881b0eb538f671a8b6507860e5c12e8b5b04aa08e465a80fb14862a1c4fb8bf3038a04746588c9f003e103c213842516c6235c452807916be1f3c3f184cf16b238ee3c8874297e7290c5438e3b1196206c5f987570e3e2d7271dc6cf0c5d38d61e183971c6a09745ad88251c7338cc5af4e37950e27dc24b88df081e109c2128b63114a01e43e785eb112538d61e1839704aa290c4fb88b917f31b4c5fc8b549c67239c5ab4e3189b61d0a717c23901f60e72716c40d080a066c5fa4e2b87420e9c57a8e298846125a713c7cf10f9331e3e787c690271d5c3ad88950c560e2a405c80b198d20464088077102520560d288b3110e2052712c9c91309388e39b873b0e361322710c8e516ad387e12e83969c3b0d0c22583f49c37098c1cf481580ea01cc40a4e198a121db270bc4f30c6538562298e138dba22f2708c5130b7e173444946c1862e0b1a35ec6c10d7e01e235dc6bb0d7a01e2707c5ab0c5938362458483072d382e3e988729c130dcc1b781a301e5381e23281170731309661280310e9138162628b409c0708843a24cab808232aa700c33d06762c2a2bdc68d096615ea6ffc7170e322e8a6fec9c9122537ee255857a9bef11844654dc1953637dc5558a9707e21a3c54986a7150e184c2628a8311461f8c551877d1b8126fe4e489be9bf313a46f74df787e237d63558a929be7021c0858919138224b26f8c33d06bd37be07d86309bdb11c41cf4deb898a148a6f4c33b17fd379e3ec88a29b4702b405384e909e6368a6f2c7171b39378e20788a89bc317f45434ddf8c56149a6eec71f105e35da6e9cdd31515376e44c88e89bb3035430d4dd78e2e37563f18d189ba7180c1f84dd187b6125a6e7cd5b1535373624b8dcb888a22ea6e4c0c3080d371e10983629b8b1a3c6cb4dc382a629ba6e0c0ad01561f3c3ec889310822a7a6dfc2570ed1356e412875487e3356c034806b0d9617ec1f84dbd808e0a026c3c445072d34c63ba876887e301a40358d5b0d920fc446c8aae8f5f239455343f19516356c5478aab0da61a3c698848b1516356c5558a8f0d1e367c36987af0cea22f40ae844507e2361a623c0ad014e311a6ddc777198936e61168db78ef21d226dac7d11ab1183600c801d0c1936ce3bc87429b630e143ad4daf922e021a6d6c1051b5713cc3184da98ee61d0a6d3c0fb02a1369622284969a3b0ed468e8a729b4715445414da18d1e228a6cfc7cf114536763f187349b3710544534d99881e229a6cbc7e31145365638b8d449a6302ac05488bd114e11146984d9381da056a6c8c3c71139363e40e871f0ea9363619d835e9b17084c6164d899b0a1f126c3c40714fd361640d88b89b07209445c4d818f9e1cd261fc4f9187e021a6bfc50b0f0219342ab4d7d8c9a22726bdc0d506c535e638b8d77848a1d5a6bac11b1ae70f140ac47af8ce6225c45c855b0f5e206c3e28a9e9ae3046c0ac4d6f82b229ba6b6c213189d35ae06480d506e229da6b4c1591acf03ec3174d65820a18ba6b1c81f117135860338565131a241a68ec0ab014e0e841d68d1c9abf098c3b84d5d84c61db26adc8e11525356638c87369aaf20bc3aa4d55820a0d0c1c44d5389e61d626a8c82f0ead353e26187349a9b0d2c44b4d4b88720dd26a4c5fb1515351e3ec88a49a8b09143ac4d438192185a6a0c43906dd1f6e38c87db098e1cd269fc0c906e534f61a388969a77288c4eb809d019a)) (q (ReplayFast.packedGroup 6 0x39a662e8af49cbf21d4452841b064d261619d810513093976190887a9caf1e3c44e4e518fc621ca477c71716b11dbe477800a825331fc5878129079e2bd419d83db15760e8428c8271150a290472e8b590f223944082838b07120c147258b6508a61dbc45c8b570db6239c470808716be2d8c4898e7913921fac3f489571cbe0c9c43d476f8472206c3b74e5182520f741ed8abb18fe2c3c1e78af50922122c1d08e5d16b21e445a98e6904e239445ad8e4b1c7214647358b6516c2300c19d8a8513ea29045b18e5911760bec73c87eb1cae0c9c4e589589cf32d8c4398e79114539f63ad8e7781f613a43204e518f22290c4fb850b1ca1395e3f58e569cd3206c7258b651cee2d7c734881b14862a1c4fb882f16ba1fd43e382bb11260b042f585e500f2026c73dc16b080d397609483a118fe2c3c1e78af506760f6c55d85191cba39f4082838b071239fc7258b5711ce238473d8b5e9d030c9c478c06711e2256273fc239020a206c73f8b650edf22dc31984e90ea61dba73fc8cb0d9e359273ece7d1c7126064e389809cfb2d4c72e8c7f161e14647258b651cee39ac73dcb630fc621cc6cb8e798b12397a73bc81b104a39a66578b5a9cc30bec17c83869cbb1e145ad812918fe2c3c1e78af50676391a72ac2c10809391e38b88969297081c73149178dba22dc043838d0712245c1a289c71296093a4bfc9cb12fd300640d88b7180138f605f819901ed300631984e90ed52fce1008234902b013c0a847478fc6390a094c12918fe2c3c3a3851904e22a144fa8a41102a0c8419b832f092a12345af8c0116b21e4462e8af5067638845b083a71c962d945f98abb020a2d5c1c588e104722d8c72c8b5b0ed2206c43a887b0fd2397a5f9cc5d15ea31fc5878b61074e391c5f94e378b5e21f25f9cb0f15ea0cec3c88a43150e27dc027815101920d8c10382a51c6a09bc5f9801b09a6141407b85530ece01d42e185f49c6b080c2024c01902a0cdc5af832118fe2c3c3a38519150a29047258b6516ae23845b187e31b2e21f443a8e150b1231bc2ec882d17c12fce600801e930b0e941c5481598fe2c3c3a389850f22317457a833b17e6103c2478e3706761e4444e8663157604141d28815067639525f9cc7f161e261462e8af506761e440948747092e074c71a8b61074e2fcc15382390716041472e8aba9c6b0cec3c8889d0cc62aec08283a5071608e4153804502711dbe3b78b5a930b31fc587874716b238d44c2840f084610a42478af516c60cec71e8e3796c238ac1af8e37040e08e4154838b009e39360828aba9c7b2d644718e4116bd26165ac8e35025231fc5878747092e074c71e8b6117e60aa415382071c962d9471c823903a614641388a8513ea290465b8e5d157604141d681390716013444a88fd0e7218bc31889c90db6126c4c284fa9c7b2d6471a8a8711ca39a47304e358f2e2d7c71a840f085239045b14e3598fe2c3c3a3879916c21e5c5af878516b6125c0e98bf31c9639345b24bf3808a013c55d8105075a04e22a6c04f0ab104a663f87470c52290c094848d17e504a663f8b0f0a9a317457a833b0f2203ec3a38629148604a45b083a7071608e41538e37009e125c0e0812a8253290c314889d0cc60314094454d8a9a123452187470c5231fc5f9cdc91c7a04b22a6cb590a9a1d1c3148bf31cf238e45218c7f0e8e18a473d8b6313ee21a43f188e91cee013c32f81e702b6125c05e8e349cf710a424b8dc9038204b273ccb5918fe290c47188db16be2d8c3f18e691cef04ac0e08e6f9c86125a734c6631139399e171840497e72d642a680fb18fe2c3c3a386291486234c46b88cf16c22d7c5b187e317e62d6c7338737040e0a841548239009e2aec09483ad01860e2c5ed833b15e9399e38c862f16ba1b3c651c85111952fce63f87470c522d6446b8b5f119e2d8c3f1854d14861d3c38b8bf3009e04a40958e690032328a2a6c7470c521e143cb8b5b16be1534246829d1c9a399c5b24e4d904a2d5c4708e4d0fc62d8a733cc7f1486233c6e48b63025a1f8c0e68e4d1036232a2a6c54d1cb7392c5b2454d8f2e2d7c3c28b5b18fe1d1c3148a43104a2d5c4708b631cb61f8c09581cd0382365c726868f0a96153438a4e5b8f2e2d7c3c28b5b18fe2c3c54289f5009e197c72d4bf38e2e1cdc10380fb1c9a0a7c40d8239119607345f94747948627dc5a9874716b6142c3c28e51978e2f2240ac23907151d1e5a988150e8e394272cc3a7104a300c19d88bb08a6114472c4c0384921c8c3ab474798fe2c3c28c874706420cdc5af8c0316ca209443a887b0b16397e5b28a85148222e445d8c6f0bb206f42288be098070cdc5af848d14862a1c4fb88cf18062d8c3e98cd916b91d1e3c88c5d15ea31fc587833b1afa2d841d38e5f150e27dc7378e6716be239c730840f084e10941af880b00f2081c26d87469ccf35f45438e6716ca20944348a8713ee2d8c474864911721b3c739840f084e123c21288a700f21a3c73ac5e90e2939ce24b81df03ca101c301860702fd39be3c88d7d16c231fc5878c5d15ea0e9c19d8a8713ee233c46c8b631cc2103c213842506be01e410384db114a398e3e7874698db209c414808718da116272fc64f009e055c0ac80c9092a0d8c10382a89ca3397c5a98e511cc62d947378e389ce320bc45c4be197c2) (ReplayFast.packedGroup 6 0x263e4e589a292e3272c4c74951939625424a0c9cb128124864e58920929f27244b849479392253a493c9c9128d246e4e489268e5326cc3944919936e1ca2488c9b50e51021e48d8086921b246404340679222019a485c90b00cd23e64868066801723e400548f791ee002a47ac8f5001523ce479800a98db20946364c0b806e302a5eac03917a938460218e1091d7009c4754e8f903a329a3aec71f0eb938663bb8e189d1b0f147034c79874e31e2611c0431845043601b810c8653028c194432b81460caa0eac0a103a9036e01280da81bb009406e432781460c9a10dc0270435085e01382168433009c10c410f806e043a085c0370215093e01c824e849b00e412642518072094227cc03b09f113fe01d84fe89fb00ec27e44fb807613ea265c0290995132601484c88bb302942ec404b8046012a024c0230091176e05285da809b008c02640d9804a0362745c78d1af92fce1718bf29c930f4c6544d018062340267ec03119f917de05685f68a2f010c28b45138086144a28ac0430a29138e01884e280ab00f402a45f9815a17e22f8c0ad0be117d605685f48be702b42f940f1805a03c207ac02d01e903ce01680f281ef00b407b433981560ce2028c03d00a1014e01e805283d302a40f44c178086305a092c03f0249049e01f8126825700fc095426d808209b2133c04104cd04b601f812c89c300c427040f9805a03e211bc02f046d09ae020826a84df01041374269808209a2272c03109c9139e01884e6846b00bc11a4233805e08ca118c02f046138f60548e489bf700b471e4d0d8b2a37ea49fc0311a1923ae38b87210e46002c10c88eb139224fa734c04f02b1392e2ee855098bb14443b84bc98aea1f1208fce33023e12147108b611cd211845b2845b161e11145e4877918ba392c57a833b1176206c743c76917f308e41c34bc996be047c2308b65088a2d5c45d811f08c22d945ac88e116c61f8c40d881f16ba39a408f846116ca23845b18a43150e117422f809b088a228c45e868f0d9e2f242e285110f9a2d4c20186d31d0d2f2652189f70ee2095c5e48bf916a52f2652189f717913a262ba88530f893a1e3468b549cd338cc7344e838aea1742734ce6916b539ce15d87ca9cd3047c2308b6516be20946e54e5f88a222ea72dc04f02b539663df87449c970e841d38e689c731b4c5aa4dfd84561d1263fc7ff0f8a16543a14c2b8ff21fec03c4bd18576101248bc193114d24566fe8086922715b43e2490985ce0b1a08fc11f1c71241e16e835e899b149c294849b099923c620e88a682530c241838386823f31fc5878e2116c204a459e8271150a27d4520811f07420f6c1e78abb15ea0cec72d890716a604141c4845108a62d5c4708b631026242445c88f10db62f44615490988a209c45428a41104a20ac48b49079cb604a459e811f07b62aec63f8b0f079e2bd419d848b074209c454289f514822d5c4708b631cb222ec228845311e21fac4098c2b120e24244e489cb1226256404383270baa21ea409c0d1083a0d8208fcc7f161e38845b08271150a27d45208e4b16ca047c5a9881316ae23845b18e15117622e422886db010e245448989cb139224244ab8e830fc630ac5ac8c5d15ea38ae19d83a7121f107466c88a6902731fc5878e2116c204a459e811f16a6392c5b28813150a27d45208a8713ee206c416882b103e2d745ab88e116c638540438915139624244d1890f06420ccc71587cf0fc630ac3e28b590306317403c8af50b2a0cec1d3841d1ca61d32715ca8513ea229443e88a3032a175c34f80670da60b6c20d862d15ea146c62e873b16b1243e542882b148220b463f8b0f1c422d8470a8087122a272c484882513ea243c0f384971c56103c21188a5114e2bd4615833b19b3064c1b0490f84e22a1452089171575047e7368e2116c231fc5878271148627dc08f87d30fc62d745ac8c5d15ea0cec1d38cd90fc6290c54289f513ee103c48781eb1791047e4098e4b16ca21a4710889f11d2047c72f832110e939ae10084049cbf390c739411f94862a1c4fb881b104a2d6c3b387690a22143c12d82570136007c37781df02ea047c0e84813902639b272cc81f1cd62d72487c7eb114e0d7c1b08219032625144878c2a91e322944398e5f083a106c2eb88f099af019c487c9af121d204e4348e211c96227c4748b6516c231fc5878129167a09c454289f51482335c5a98e151cb222ec45c84510db6021c48989c912ae3a0c3f18b5918ba1de457a8b5b06760e9c2798c311026302c3184e83914a21d416b83269cb338541388a851482206c416882510562d6c0438779122a2d644e587e313462294451840f032a245c55d81e7092e0c84148887d0ee2175c274869f1b931b4c3164917820a0eb448b862e99af38847258b65113e21a44748cd71d060c8424a848d053a37243bc8b590fc621d26e4ce2116c221a463f8b0f025209c454289f5148227dc5ad879b0e56317457a8e591576192c67b815b1b9221ec45c80f70ba61b3c742c1a50e293a0e7108e4b16ca227c43488e919ae2d8463f8b0f04e22a144fa8e73081e108c2478af51c560cec45288a706be0d843f187eb03262d64615877912162d6c4e38c031286086266bca4313ee206c40f8b5d19b2290c54389f7084e335c5fa4e7f8f9e1d2a73cc7d3114939ae52189f719b1))) (q (q (ReplayFast.packedGroup 6 0x3c5c7dfc8131f7b1a7c47c89a49f7710545488a01067a366c4528cd91f73164434f89a71e66019a7dbc01513713ed600a8a2698f331e44f44fb3816218ba7d8c20f06c93ebe3d682ae9f5b0094011805d026d3eae08d81569f5314a45404fa78bfa2d82319c03b006e18ca7d2cdf11e2e3e8e1048be49f433c5c5f64f9f816e18ba7cec33d1e2e0d8447c80b3126a05a27cdc9151b361a6c34e8f171a413e6619e8415114a0fcc45d87cf0f520aac40d87c717191ec63d882ae9f2f035c30a4c998db632627cac5b70c593e4e36d8ccc9f230ec419e84151b3622947998df11ebe0d842c88209019e348448588f3112e24bc4a3872502d23e3e15783f89f1b180c5b944bb922a12ec5e74f8b9606209457f4f899602207c5814f87898a14927c2c77d195d12ee69084bb0edd3e0e4b88bce9f031c7438d876e9eff20bc5c64f7d8c2a163430b4f7b971e207c5c64f7984060b1277bc44f1ded3dde3018ada9eeb23ec6d7898b1256042c06784fb1ee7131430b4f71813e028c1424f6f85fa0c1c13f4f6d893e225a181c30307f53dae0678614897712ec3094ef5871204a477a810c9ed3184c25a874a9ecf131439d4f659736207c5cc4f638e322dba7b0c2b90f8d3d7e19e84131ebb035c1b04f5b802e004c0204f59808e0a0a7abc5fd16c53d563da85850f753d4e4988951055e0fe405981689ea31fd47944f4f90021d2a7a6c0470a513ca63b987449b17084c38b8d8b10763ca27a5c2131be13d26109873a9e8f2edc4128ba899430c0c6504f458e423d0e3918bd29e071b6436b8f210e4e1dbc7a18bce82c7184c33a8673117a22e40b185810b663c0a7a1c44d106e22ea7a0c3b115222804526833d0426225c79983630e361c7406b80cf11da348479fc6911de13cf642087669e77207c5ec4f398eea1e1c79bcb8b104a2e3a79ac4b50c2d3cce1d88f17867a3c5a798c82517b13cbe100874a9e5b046c0aa4f2b8b662fba794c739179e163c5f64f278fe6019c4de4f25893613fa791ca9914aa2fba790c725112d3c7e121823f17a53c76103874c9e371d243a182ef04613c6608d83989e2f1044107835e9e2b0a1414181ed04a13c4e4c68d209e23112c1c44f0f8b9a144a786c7750ecd3c2e1918bee9e1316fc2f84f07864621ea782c44f1e0711345f74f0182ca2f9277fc0b70cf12a3e5478017002600544da4efd8996002c4c149919322159a77cc4a30b56185430980cf0a36161c77c4efb867a225a777ceef02cd3be6265897d1c4a23b439184fa9def11346f94ef5925636ba779c4fb0016262a778c4c70c253bbe4988bce9ddb3bb41d583b115dd3bb656883a715a53bae5ca8b790da62da2774c343070d3b9e37f8701002d3b962e085cb0aad3b8e1618e2c9dc32dbc5b88b6d103a1ed276fc0ef1dbb10dc1b84edb9db62b4c1da8ab49db70eb41d58ab09db32c6c3ec8b169daf07240bf4ed5876a011c1424ed3901601e4768c4df0e953b3e18b831b04093b3613087709d970b0c61587c69d9330ac3e24ec78132171c3e68a4705893b163be87669d87172c28b4d518e3e354275cceb91d832ecc3ec8ba09d7f3ac458e8d6316353af65d98bb917563aee40e87b29d732ecc7598ba09d6f37fc75ac7d90e693ace38c87349d3b3a745d687d917353ac622588bc9d5f2e845768bab1b2a2c8a756c5cf10ce3aae04a870a8e0f00bc01683728e071c1c04b87029d53024c047870a9d4f220c44387c49d4b07340934ea389b21542750c1cd0259303e6078b8c9d3f029c02a4e9d8fa61f8c5cc4e9b957e04145894e979d2e2cb274cc12107313a5e452841515f53a5607681549d27366c45187e315f93a463b487710a721e8a64fc07502f92fce02180410ee129ae3e28a471031299e3e38a638e96290e1008a4294bf084c6194a5b86e60dc4176823294af195c529c7811139293e32b8a4b8f1a2272523c7c505ce1f32521c2e3046128fe5e684df0af21f1251dc2111859007e509801e946f27ec51f4a3393ee28ea517c9eb146d286e50d8a329457280c5174a27942e28aa512ca1f144d27fe5078a24939f27cc4e749cb93ce272a4e4c9df1391271e50589c69383281c4e049b993c626e24dbc9ef136d26d64ff89b493b7116c64f409b93b6026a4d9c9db136526be4ec89ae807b00ac01e403393a200ca4bdc02112f5274e0178bf280ab00ac02a405180560142029c02b00a5012e04f804a8093027c024404d813e0132025c0350095012601a8048809b00d4026409b93a6026a00bc0170135005600a809a8027004c04d401f94be007a51fca47003d28ee521801e946f28dc00f4a3394ce007a517ca4f003d28ae531801e944f29ac00f4a2594b6007a4e7ca3f003d272e519801e939328ac00f49c794ae007a4e0ca53003d26e6517801e936f28ec00f49b59496007a4d9ca27003d26be512801e8123024400f408f811e007a021c043003d0106020801e807b00f400f40338066007a4bdc9cf003d024e049801e807f00fc00f406792f6019a005c97b0015257e4bd895e927b25ec49e490592f62412043c9af010d23de4d788f6933b26bc4ce4993935e264a481c9af120524364e0890c91f3270447c48f5938223d2488c9c7122123ce4e388f292cb271c4b24943938e250a495c9c71255248e4e389229203271c480472993961ca24d1c9cb1371) (ReplayFast.packedGroup 6 0xd74067828102d207e47f446a187620cf43508b750bf63fec5b18b9f01aa371a350c3b11a4a28645548a650dba1b4c47d8bcf134e3e8482d858d1a461a8282bc44508962c8482b8acd078a416478c8b74a0b33ccc1d88a19155229943698b851fe23d5a7f9c87b081e0c8424b4ff18da61b6c19e8f5f1fe23dac7f950579e660ec450c8aa914ca349482b8ff120b62dd42fd9058a0b71b4c5c28d1b1ead416668d8b62a0af1b5c36d8fbb1709415645e88b910361134225844f088a146419e88e114ca2aa45dd8bb716420ec4412882b17523f746d78901189a4154566804b03ce197c1e28f150642125c2078f4b06c22e7c064877702aa1da43b3811304c6141450d5055876228645548a65067a3e8482a8b9f0eee1d9c274862d1ff62dd282ac2130fca0d8c39b80cb1f01414e13b8528a0a3331c43e504f905a22ea826c419114d412e3f59049864a21f2823c417208b1fac452421b9282011c76a80fd0a4a086c25c876ea0870bf41838282a0830b744525033a0662bd281fc789198940f6226844f11f63c144e28417107a40ee3f088a4a0732bdc81bc60315f140d6391823f0ead40ce2fe8af8a06325fc5f682111c4540b68168afaa05f2404485502d82c62e52815c727112d409639288f2a01713ac3164ff78162043279cc2fb0505058e0b188e302c6236c5c98b8f1fee22ec40f8b8d1036105445287cf0fc62e243e38f3920153ebe0fd8faea01f3c0c45e4ff782c6236c5c78b93204a2d5c8078415152228045268d9b114a1a4c34d869d0fd62de47fb8f04a01f058c46d8b93082a2d5c5268a011522366c452869b0d3a403a814c4ef0c59409e3318a4a9f3b335c4aa8415067a3e72812cf0302c6236c2258b15078e2e3c5c9844b162a105445c90251582196c44e8f391c822e22812cadf117220945c58a571686206c1d7804714be2e2479c8f0d0ed213a41318f1b096a1492811cf7715b940865ef8766a03f0c9c43e501d8e8a1d2c3c684e0a0370ebc688500f8fd6325c7824f9d98663e748075019864a1fac43a5017804a009c1b25015814621ea809c4a50acd4046155881b105a0abc4aa8cd70f8e2a72807c3f904120aba806c3df14a53f4e3c08cae94a7198c5294fcf894613ea7d0c3af1a4a3e827d8c5bf0be9104619e84111f613eee3018b7482c7058c5c84f998fea1d0a0b1c163149a28045488adf07623f3c3368fbb16ae3e64227844d1f213f3e7e78fd29f77183c1d8866d1f75402e52187448b771dcc40387448abf2fb46908bcf11da20ac2af85baa0072ebc38c8b9c82c7058c5c98f03200540262eb87d510e5401e0238cfb0272032c08750039522293419e8eb1117a22e4227844d1036237c5c78d63105620947ee8daf1716262480185fb16d23bde77b8896a00b19d42c186789def113c2268daf13123f74316862f09d2128c77b876709f6001428c87290e561e8a801cadf067a17ec5c883b1140229345b4862d0c5e225c2518ff909f608240fc8dbca003159c33c4fff808e14927fec2650ee13fe607f876f112e128c3164fe3833202fc0784f758bfa2e0a7a0c5fd15b93c962938f250a51104e19e84129e0717f4181c5fb1dd5058e19e8a4d172628045488a0315262b7c5c88b5707620c0c75888bd1172113c22688df171e358c4158825171a3f747998f5f17da15fc633816301aa0d8c109861517121a3c66c41639522280456f8f3307623d7c5f68a4d067a3c0c3018b790d22058a781ca91149a36bc4958b690c5a18bc44b84a302163dd4002872886072b7c1d88b57067a0c0c06a8fe31e660d841b1840f04262e2446f8b8f0c2a1a3c5488a01149a33644598b8d0f9e207c45d88730b5a3fc2181cb5715be2a445008a4d067a3fe45bc86d70db23d045c48fe31e663c0c348867117da3f745e7830311753fee3bb8cae9e072b7c1d88a911402293419e8f6b112e184c78184b5171a1ff43a58207148637c43e587c70ab6206c33b83eb11753fe656f83b116ae2a445008a4d067a19b47f18f331ff21a3c7fd88bb194a328420788df171e207c5c68cd91712084c1b180cf0c22225c39d871d0e3616445f24ca1867a0d841fa83f3019e06dc6504ffb9522280452688df171e3fdc7f8cfdd1fe216245f64ff98cda2b7c5ab8a911402293419e8fe31e663dac46f8b8f1ff222ec652882d1ff61b747fa4ffb89762f3c498816907f607ec44b4ff98cda2a445008a4d1fe63fde36d8ff58c062da27f9c44d0896113c7ee8ef7097636bc4868bed001226244d686df0c62225c3098723098213ea66cc7fd1165104e2098cd89fe322dc7ee88730b222fb27f7c4e90a4d3fb62748feb8a4e2a027f4c2af07f53f9e10483629fcb1ff43a54d25867a104c6924fe387623d7a7f0c8df14253f7e20b88a505a60fca783c82d1e0d3f76227844d179d3f6e3f78a3a9e230d0c78845f18b2617c27ecca770026005c00a89ca9faf16dc77b4fd58b9a219a7e9cb79082a0cf46cd8fd187ea19c445e4fcf882a37c4104833d06c23c5c7a58b79089a113c5488a01149a0f9474b8d9b0b221a645f68cd7179e25544dd86d71f8a3e947908c970fe13f365ad882516bd3f2e0d980b702d13f2602381389f8f06e40d781389f3b06d47ce4fc581660fe444b83011f5d3f0e19e84151b3622942c88f171f7a06241fa4fc1867a10546cd88a50b22)) (q (ReplayFast.packedGroup 6 0x1a7434d8f2c90db1ca44368f4a93771ca44dd886d954a298450a8f1710da0ebc565864b0caa2dcc5b086db1f893c5e226844f154a298436b86d3122a2dcc49b86490c96190c5a68acb20de2d82436caa514c2285420a833d10da3f1436d8f1690db2a9450a8b610caa3f04565405588221ca455386cf10da0e841d783a315962c7c7c686d316e6416478c811b00aa119423186070c0a1904513850700293e3620887291706180c5b986dd0db62e0c5528a61142a10546cd88a5208e1fa47d3869d1e5b2fb4839486d90da3cb47a5c415067a366c33883f49e5b104439489bb954a298450a8fc3082a0cf41fa905d194a06dc7cd486d88221ca45528a61142a366c823886d17061b5c51f486d954a298450a8fa71ea61b6c7c64729882a0cf41d88d9b114a411c80b835f20ba104c3e787e90fa6082439483f3202222ea394c413067a105480b88b7202a34847ce89470ce23e3a208c415067a2ed452e8a1115420ec47a58f331b362294209859119ae26ec3f884110abf0fcc3d488ba8823366c20a88a50b220ec4209844f089a3c1436b8f911f710946834902d082221b445e8251154a298450a855f075e2b2c32a90748abf09442af8c97154a29843948fdc8abf105419e8b610abe3c5e80d8b730c962b2a394caa5142a105432a8acb1f4218ce3f488a484a310541d88f4b1866081c45288bd1d6222e46b1905d0f9e113c4128633152a0944394861d0e9521b620a8bb514ba284455083b11e963ccc6cd88a5117a22e420985911e0a335c41a89bb0fe11046834902d1e5a104445e8445089621b41d083b1075e2dcc58f8f19159521b6226844b089e22e46b188250c662a2412885fb0e5118ce41588251e2e0cf4624844d089610546cd88a508261fa4436890b1e0a313481e4411a05a41a4796863307620ebc56581e7117a18cc1d88aa514c22854208907596c23f5e45c882b1f8b366c8238f538d3a1a6c78244118c660ec41d78acb154a298450a83a10bfa2e0c45c882b082203246b38154882310446cd8a3f8d2e1a647824633947e22f42afc6331ea6157c394ca850d26366a2afcc3304123c5c52f88b910563f744a888251ac61134227833d082a0d8462488971b36229439484a308261a5c4358fc50abd3d4e226844b089e18cc45c8d631fae2094128cc3304123c5c83b82511ea625227ebc8b91056358c226844f1866082478b8fdd1ea70cf420a83611b36104c7a94a3f8bfa22f4226844b1866082478b833d082a0d8430788b91ac620944158a3f1fae41d44a4825120ee18cc7ee5077813e028c14150759242254415783f902ca057c06d4fd79866082478b833d082a0d847eb84131b3528fe45c882b1ac630cc1048f17067a10541b0862910263f5c19e88131056209440d844d089e10541b080c91e2e312452f8d9b114a1a3c34b87cf10da189c79186010bfe00c45f98a3f14a22a547824a3f9e2e1134227833d18923c8c097844b088a28fc7d08f05129240f601a8f14947f2a7453c8a3f1c36025c0934fd7889a113c5248a8d1ea63f72796cbb51fae2dc42fd8b5f0762105419e83612036032456481e71e5a3ac458e4f2d878a3cb27ebc3b11542297420a833d207a2d7c1b0901b0c5e3ecc31688bd1d623f5c45c503d917a0ec420a8f4b17362a845088a5d067a0d8406485fd170240f45a584dd0c4e1a3c6cd503d9b3618b445c81930d2e13cc277903ca0e72f3c7ee904ea0e33fe45e7506f81aa0ebc7af81d519f541b648e86dea0d712bc2e28512a0d307ec833c8e5205941961098db4a0c722e46b18825174507ee0fd8aeb11c240b2830c9970bb1417e01a803914a2084c1405015814a405282ec44d209d322e4068c8aa0b73dc41098a94a0b30ebc1d18acb1fe62c7a82bc1ad03a941562608522a00f1ff401780310e953fe67c088968d6f00b401889f70d6e189a7f9c1e70c9635d27f8c03b006e18c27f4c8fd00953df62ec8ef780ce267a350c4c70fca3d220fdd02d0d4207ea6efc90d179e26b436f8bed1ae31304348861283f73a7c19e88e114ca2aa45dd8bb7169e0ec478b8d711bbe2b340f381fb16ea192c6ba8b2108960e247748bd9047a32940dd8307103e021c77a8955016e3fa20fdc3b11e2e2edc5a78a191552299419e86dd0db61b4c5c28ef71176318440f882d121a2f3c49a85fd16c63d7c44b8bed0bae130430985230c2e164427580cf1e921ca40b481fb07f53bde3698b85159a079c3678a191552299419e8445089622dc7f88b2116c60f1432a86a702b61c5406485d31fe60d826efc3b11e2e28645548a65008e34946ef8b751eae3bdc45d882d0bf62d8c06a8cfb0362243449d81d49eaf31bc2da85269bbf34940238f170dba1b6c77b88bb105a24345e7893b1f4207542eb8ddf02713bde45b8f050bae21cc2c78f4c9ae32d3c5db8bbb14322aa45328e9f067a22f475888b91ac6113c2268b2110362094415890d179e24b449d8f57159a079c1e28ef716ea192c6b84ef797522aa45328ef69eaf0ec419e80471a4a075409c90071ff2082444b81f905011a8681690550d9e23845dd8bb70762415c65288bb1036207c412882d17521a84566865f1eae2dd428587710c8208e408d8ee916413d5e50c8aa914ca146436e86d31b5e2e14480804b1eae2f3c4a889311e660ec419e8f5f1942225c5f68f7d067a) (ReplayFast.packedGroup 6 0x1240f3864b0a5205444fd8c6f01f638547e28bcea1af398c4f983a704e20cec0158011001e003401786430caa27ec4e48105225e0e2c1c48a1304720cdc151877f138e1c5c2798e17116e1d527e8ce6313e61a3c008800f001a44b44e490d714260cdc8938a071fa244c606a8f72a24f0e9c19d806f0056003c017878b224e1fd415187cf047222941c3840f088a101418982c6a1af0cec1d390ed10261a3c4ec89d1004241147c789f70d3634445f688a1216620ac86b504588364112897c33b074e43b440989d913a200843f1907b216620ac0948bcf122a2fb44ab912b8b12407a876c45321c304041c450b393b2274401088b9117621cc0de84510baa175c5f74e638022003c006912b003e280c8708e630f0a1e448594e63806200ac008800f001a00bc2ac85550ba613a48768a370a16271c8378825140e398c43950eda1da18c2896c3db1f3943b607d810521da277a870c3a706760044007800d0cbe192432989c913f627dc688869b0d3a106c870512b874e0cec0158011001e003401783370f2e42f415183db047227241c58105146e28ac018802b0bde19242ac510da23e4434894c8e7140544360188011001e0034017910d003d449e018802f0f161d32892c8e11435448e06a89d90042346c30b81950b1a448621088f912d93286650911e83f70044007800d139607ec50f511f8022003c0068a1b223b238450146b7801a00440078a330caa1ada88cc8db143543f61ef8f9c994327bc88589eb140632844f390fd21f2285a87ec9eb221632844f38a1f21fa112c1a189d913a222ec7588ca507120e1c09481bb010e255488c511b8d36228a88cc34308963f7c0168011001e0034017837306ea0f3c20789b9114a0fcc11e855f055d328650f911919413f467c78a3299431054225834313b2274401088a51b363f7c45d8eb1194a3f44209859119423ef27cec02d00563e7288cc02d00560e841d283a713be285c3308f9ca22f17f4519447d86e611f41ba5115893a1592240c02d0056120423e8150a227042431748ab8f9e22aa888c8f912da107a887c02d005e0dcc2458374a21b365c4518e7f140d442e46c8a02a2131d543ad87211815441e27989f2a1f300b401790f8a20b123414f510388c244062148404a1ff00b40178d4aa1fb0e841d390fb8e0e279a87cc3d306e543de4698a16a1eb108c20250f386220ce2878ce6110f543be41586db117d43b6016802b03ce197c0a950eb8b0e162430950e9832a439e0c88614a1cb1b6c64b50e3826e415c09d50e193b200840828d6507123f148398630a1bf0c842e9887ca1bb236450f50db882a229286cc25908c60e72850c031005e428286bc129179d435622881291175434e2ba809aa1a30b043e350c3a186228a867c3a10022003c00683cf07b6272c4e480d506c6433644b90cb8e62185a864cf490426431e3088362a18b21047c250c3912e1cb430950c18da626d285ec02b005e42f285fc2130e6d42f619b82a8a16b1d9c3b6884b04cd1a8610989d913a2008435090b5185d42ee38d871d11d91dee008800f001a1dec3ca89c7217335b44dc50b7904a21d27d5c02d00563eaa858d0b1003d42d638d871d17c942ce50390b1a0de271a857c871050942b62aa8fb10ab142ae3c08512a153234c50f50a786122fba852c7e3003d428e26384bf17c942863e787e30e96281a84fc02d0056076c08b8150a13b08546ac4ef3912e18c43178341067e126c2da8ef2a13720043ff8078a1330914390838b020e23ca84bc3d9212b03b41b85093896216fc28b509189ea13dc5e9508f887e110403c508d8952145a845c40705ca1032844c2ff03ea0ab2843c22d0e8940c62ec90311331421639b9083912a0d7a840c471080941fe11688010ffe0dbc1b981a300f141f65498015002628aa5f1c20d17c541ee20d90798fde229283bc71d067e225a837c717104a41bc3aa507587820e5a839c03b20e941be41288b90b6a41cc01d88bb20de06f438b87e3202a21cc48a89970e6a16d42c385d8a0eb2fb48085073904a1c5c3f188730a361cd2837c305196d41a644b8389070e1c8407e810117a941663498614a07b0f4465450238dfe406e42d88caa02f071409250118b6a3f5e0de8bce9f8b0e24182838a9f8713ac3184fc184ba0f2c1524fb981960d041b04c299dbe30a27d4c791009e15525f5c71f17d53e9e39f87410b4d3e8600a8017007d3e760f3815a9f371b5c6664f9190821da27c7c02d0062189a6d4c4df1b513e36052809f1f513d2e36b88b89e831044436c8e720591046816906900aa2b9c208886d117a28b44f08a71082a0cf46cd90470d361a745f683f520ba32940db8bce937707bc16782ae90db2784538886d117910464728ae91376112c569844515ce28b44f08a7108220e841d98ab11e322b6c36d86d315ba17f47e28ad89e5b13ec3184411882228b44f08a711b363f1434986db2045104651689e114e210546cd88a5208e1fa4209841093772b9c4dd8a2d14e227847eb4f1783e608624ddcad915ce366c82388b9145a2784538882b147e3d0202ad02d11ca0152436c415067a366c45290471e960fd43f481891f791ca606a813688233ef436b8f0484a3146c30b4055a0d240b412884110e5228545308aa500aa21b44dd83af1596192c32a8b7316c21b7436d8d9b208e)))) (q (q (q (ReplayFast.packedGroup 6 0x118c23289ef02fa026c46d8a1b082a366c6a3868f0d2627fc5018c9313693f06007800d00220e842408a170e0e272c7e089b9075e277c87e8a029f8327ac2408a17074200c45038011001e003470f8fc1138e455c00f906f2231455e1d090bca2ab00ac01782a5047200c450389eb0022003c006801f196e45627e0c031140e0044006800f1b6e271c38b83a10f3227cc2628c2f0e0e272c1adc35b0c2d36de4f5802b005e1e0c7e04481940612043a3c8e7142512060188a07074227ac0168011001e003401791551416120470f89b907621d1a240c3a113d600b4008800f001a00bc222846708c6119450f809b1176206c6db839504ba26e41d883b513ce277c240836c9b6f27ac1cd877101f613a42888db6a2ab22640188a070c1e0e840168011001e00340178da713920ecc3a3c9e721fe0db43a38a1a9b4f27ac0158ff31f3a197c6d3511d8e421c8c479510f90ae1bec465510783aa43e60d781b1117943de44188caa1bf035482c50a1878a401e08d8cb484a30f14093403184a2285c46d803080e30c641344031801e00340088251142e43e44e589eb00de00c4038802f200e287c85091570f1e1dd44dc8055136e0f1c22d839704d2026418d83130e96205c3e6840d0d1615e2803d0f704a30044007800d223a09426dbc63113f5094650d8251006200bc335c74b07271f3c45242518cd6282c01780310e920044007800d0ee61d2c4f58899005a103c1ba89cb21be27fc8038a1b082a26dc22d8405080e1efc1c988cb04a223a21c9c06d001a1a1c76b42518022003c0068251137236dc4f5866b141600bc01887490ee6007c3bb89f3005a103c1ba89cb0e96437c4ff9007143610544db845b080e10143df806f05820ce420e88d9143e0e4c87dc3c503ce125a1c9c9eb001e004400689b708b6103c1bc89d913a2272402390fb092e0e4c1cf823905060a04191835d19f604dc87181ad126e253c48a845519490e4e4f5800d072607143b8863d024d43ee0e98493027203ec65a50df80de01c43d2911d102d4376134839e8cd719ac50990a1806200bc73fc74b110e1d22335d10b0022003c00682511372443c4e58869006200bc50f882500aa42843358e7f10e54286008800f001a09444dc8031005e0c8c73f88749b6f0e841d890fa8cd727ac1bc89d913a222ec63788b9037a31c2128c0310022003c006802f1b6e271c8ae801f22ae1e444f982510bf627ec279874b0f9e27ac1e1802b005e456c14f82390eb64374501425193d6003c008800d0786457400f8db7138e455c3c8889913ee42846d3825102360e64222846718c2287a128c899002200340078db7138e45544e5915d003e455c3c889f7214227cc4e4866b01aa09426d3c9f3005a00ac4fd86690cca13cc0f38da70c614286007800d002236dc4e3915d003e27ac1e1802d005642844ef8fab02ae27ec07d90df220e18c2850c011001e00348ae801f2142280a8afc1df0e2945764f583c30f1642f2850c00f002200348aa89cb1b6e271c06a89eb0786437c4f9915704a3437412890a1224909464f583c3005600bc8ad829f047221cc128875aa1bb209486e515b93d60c8414888751a0620948acc467143d455e018802f0e91437e018802b005e1e443a682a90ab21f3c86f515593d600b40179153877a0dca8a8cd2911e536de018802f1b6d453e2d585daa29b12dc5f2514b885e0dd28a4c4bf0c25451e34988a6a28b242c8a1c943043145062da8754a27f0c4c3e3513d858211cc206513b82120e227d1c20f1f4540a636d9028a273207c45d51378f06227289ac8bd194a41b2899c76f202144be03680711f1e17f436449eb93d63f467e88a16930b09144c250fd8cc243f27e8c8e514053a8630189b48f2b1e5485e4ca181aa0e9419d8dc693d73284016802f13d6279c21183749cc7207c60f49eb994227ac8858a1f0022003c0068e6313723a84503911d1fa2286a893c835122942ce63785d89fa30e9c19d89d913a200c4008800f00420034017910d1fa2282c3a487770ee61d2c4f9801f0f9e411445188a5083a42cc4158129179e2fb434b869b222e26d27e8c3a7067627640188011001e0084006802f048a0e1c6a8845113fe1d2c3e787f51146229400f841d0836209443988b90eb616248394ea19d42447a35bc21313a200847a4873706c6127c38e88ed0196033c35b89de9d43084c1d3833b07ca2764010907b06c60d7c20e90d71a4224bc8868fd10196059c750510d88a60e240dd88bca1af1fb47a490c18b1a228a7e8cfd12181433e0598166a183365c8948a129fa3277c1d3821306760d7c20e840f06c641ec4ec89d1005a00ac008800f0042003445090bf21923d2438c871d0e3628cc2c689ff11da2fb405883891f8a11145e78405080e280c2d482c103ce195404d81c502a5398e7318a029d430cec4e88021112e41dc38d88ed01fa032c05d4e63a21a442c50f911f13d63284008800f001a3f4473186430caa27ec4e485fd21823592731c9eb2216287c88f910d19423f448678a071cc61a3c44c8011001e00344fb8693136a3a8430186689d4332840378031005a00ac007800d005e0f6c0f3864b02a204b475081cb012a05e4206868d058e1f043a550cf874e398c4f98271067627644e8802d0056008483d90d713ee1a6c34e84c5219e2fb489888ff13be) (ReplayFast.packedGroup 6 0xac4f58031140e0f0c4dc8213005a282c4ec89d10042297c4db845b0fe61cdc38e871b21ae2f923f9c00d0022003c0188a0714be26dc20787cf11421f8c3ec8a1313fe101c202884102ba0b043e2855b0cee26d40bc90d28137103c008800f001a00ac4f58031140e0f0c4dc8213005a282c4ec8021112a0cf439b8739136e163c22d911f11421f8c3ec841d142627fc20384051a4221040ae82c10d6e12e424e89cf0cee3b144da850902f2026a3a3c031140e00ac24089eb0022003c00680d5078626e4109836306ce225419e87370c2a0b7c45091228a3b040c36a862e86db1a64453402d8062281c38b874f005627ac0368011001e00341dd83c3139626e485f836d146e1d1c3f989b5005a26dc22d89ef02fe276c2038a1b081e229c349851c93df27ac007809502464372016c02d143d278e36c88bc9347048c1cf47f3801a0044007836d0c0628da1b6c031140e0044007800d005627ac38b83bb13960f0c4dc90bf06da287c3a3c031140e0044007800d119e286c46b90a486db00c45038011001e003401589eb0776272c1e289c913b227440108747117a22e4184836d136a42a483b862d020603fc848436d8022003c006802b13d60eec1e289c9078612047c9874706da040c31747478022003c006802b13d60eec24083c3078a272436d86d30dba26d41b6c031140e0044007800d0e2e272c4dc90bf042627ac1bc89d913a200b43a3836d0eae22ec3cac24318e10db6412836c8e8f0044007800d05be0d9c06a911686db27644e8883b179e268c4178031140e084c627858f0042362c3f9806f883a03441b3402d916a0044007800d1e82272a015c02b2216287a015c031140e447c0378011001e0034016802b0f2e1e14858402fa0de007a016c011001e00344dc8031140e44a400f911f0fc601bc28c848113b200b4010802f1b2e2294207819506da272c83d90d7217e3d2403388950e36260c86484c88e0f278c134402b8062281c4f5802b0022003c006802f054a42f412e8239003e32dc4e3451d8bf628ca037ca030f2a0044007800d0a3a01bc3a38da714164494007800d002200c450384810e0e272c4f989ef141f0cf461990db13ef1cbc44b49f3806227ac22d8e1f11ce1e8a3a3c79513ee00c450389f3098a0044007800d0c2e00b401789c901aa279c87f836d1436103c45287e30e8d278e18d913e93231a4c30947958bf61e5450186551f391e56008800f001a14744fd806f006227ac3ca89e301f63a941ca8a0f1322287a507c8cb11ae1d843cd4991a15226424f1c011001e00344f58399088a119c50f8c95132317f44da451d80de27cc2408011001e0034472851d1466226c50b479593d600343bdc39707361a8623281268a3b003c00680110e0e272c28e89b90062281c2628011001e00343bd86471e92007c06b80cf0fce1a82323c2131b8e2254617406f80de3f4228ec011001e00343ca406f93e600c450389eb00560044007800d005e01bc4f182a504b2097485e8239138e007c65b8cbb0e2e455450f84f30eae0e6451b881b0246026c37f88ca80df00b4017806f06e6279a037c9f300de12040188a070022003c00682130972264426284c314661474616873714161c647d589ff20f6191c3fb8a1a8a3b00c45038213069a0044007800d0f9e147450787d911be286a436c82f117514760068011001e00c450389f3098a28cc13889eb0c8e271c4368397047232ec28e828090db27ac22d846710da27ba323c9f313d600444208f3d0ed208e413f82810642011c708864713bd3eae0188a0713d627644e88011001e008400688950e3a1c5c38c835f06c6282c4ff81911e7a348427488ed019602c44ef8631146e191e3238faa932300c450382130022003c0068f490e72313c3e78719141627fc4208f3d0ed213a411c852304fe174c190889280df09c42408031140e0044007800d003e43f451987071396084c832806f0fca1f8c3f385fd132212e625c871b0e7126460068011001e26d450d89cb13a2008488c909f06c60d9c1a0833f030e065433a867711e616c44c8509f93d601b4008800f001a06440688df113be26dc84f817f13b54466006800f0022272c44c89d90042348447c896d0d6e07ec1af46b793a200841a0833f11d907ee006800f0022286c21088cf03f501be008800f001a00c4503801f090243f451987071396084c13889d900421cec61687370972130c50588950e3a0d7c1b1819100de286c35b8d2105ae3e3e142852110f91ade0188a0704261cdc44a86b7140501be0c8840f001e003400887071396007c0188a0713d627644e8806f0042105483d8d97136e3484347845b196a23b47c78397019609944ef8339028a125a87ec031140e00b4008800f001a00bc26290fd1e92279c87f836d1c86286a87ec031140e1314008800f001a1f8c3f38a1b21fe272c30b80cf01ae1a8266ec0fb19b942a6369862e9f8331bc2ed4db790361f1a388c8fd009112061d08011001e00342408a330e22289c38389cb0762278c1d989df14061954896471187420044007800d0e0e272c38889c9075e278c3cacdb70f2a271c00f8031140e0044007800d11b6234c50d906f143d1c46016802b0cb6056c7c78711142f236c89744818902285c8548fc1001e003400883a10902285c38389cb0062281c4f5806d08b6)) (q (ReplayFast.packedGroup 6 0x2a6c62380fb199e18a4046806b152e37048bc8a9f150e22e440d87670bfe144a54fc0fb144602a4053809d13ae131431686130c2e13a427580c903263ecc0a98a6f020a04c453d85290b121db411c825d14e61fcc140406b9b462a6c03591791172206c81043f18a261d9a035c06b1556311c51180ad015602744eb868f1146229c3e782df07e222f445c81b910360c244498aa3105635bc3f48bcf150e43a45f643f180d62aac623868f11461f3c1f8862b15261a9c5439177136712d43a1406b81160224046806b0ffa201c54f8aa31ac61b4c8bc8df5151d01ae1058da31536311c07d8629011602240468743096a01ac7ec89b3150e135c289808b011202342fe8a8f0da634d445c49b38152029c30b80c901aa370a035c745040e1d0c25a80fb199e2a0c05480a700d6421c1138a7313662a1c2708617095203240a98a6f008e0a0411c876c9367135c4d94ccf8152029c68e4c47988e2a1c6678da322f545f60ad8159017a04b28bdc08b0112023431790a922f22a3c549868f1b821aac3098aab096a33ac4514ccf999e311c5434ccf9b462a6c667877315461de4539820b1506288c04e808b0112275c046862f215218c44ef86dd22f22a3c549868f0d56184c55584c10a36229c45182df21d22fb47838bce988f311c6b7c3f10d4e2a4a667cda31b82311e8bc862e8417368c6238dc122f218bc6d18a9b188e45ec3c28a730152029c07d820b17bf0e841da8d6e841703ec54d878514e637048bc8a97015a02a4053820b14de054c66784b517be1542667c0c9011602240468617150e03b47ec821322e1082e07d8a9b0efa2a8c3c28a731b8245e454b8519015a029c0358105020603fc53d8ccf0aa245f4272862d09322a6c511809d13ae22e445e881b10561dc411c820a999f1d8c667839ea2fb134429788b910361dc413189b38c0226ca8bdcda3188e37048bc80ad014e2f7c2ab5179815a02a436787151525311e6d18a9b015a029c3bb8c470aae156454384e9096a45de05680a90c5a1b3c54991758e2a45be34786129a3b0e840ac8d1d14dd368e05680a71b4645bc6898a830c5a13a42ab87891b062a8a6d1ca930112022c04686d3151e02a436780ad0e2a1a9c54386ab15561a3c36d86dd144602744eb8613096a368c30a88a3114e06442c782df17da2f3c41d91738eb60c1445d516f952e45bc54951718e7222541b1508d8aae42342ac516f91c2239c555906f154545b6043894d049938a605580a91c5145ae22d916903322f6a8b4c3bb06e143263bc90c8a2cf10f45ee5165885e10128b1c7d10f65082e27d898713161dbc47d820b05f609fa8b0cb0b167637745994071873601c41cc515d803603ca8adc2c30f9544fe1b9836f034644fa8acc36f22af10ac2168078a2ab0dcc1b787450e92068c2d1913f85e201e2897c8fb138944b61608405063a1f1a827c2fb209d44a645188a70fd210646905123863a11ec04b8864a23f1f4468c51198c16182451751178b4a069c03c510b832e05fa777c6790ce606d40c48eeea1ff096c3b44d4f8fda353a87ec415083611544a78d20a1bb14143b650d394f600540098017145d3c2e439901910ea40242ea8f0aa1931dfc40c50bd8052009c39d50b18ed21d9c28282630085427e69e834511e5426e03389bd0fe133a62258bd9070e206c674509381ce03bc0bf4ea5818a3a92847ca6f002a005c00989c8a0ff1564849855481eb030407a4fe1903a2c027ebc5451a013f461b980c11c1130a624d862c801b00346144fab801a423a7d0c00d1f41322e0068c8a9f3b003484d4f5b801a41fa799c00d1eb53b4e0068ed29d9700347654ee3801a3b8a048c00d01213aa60068ea89d930034764408f801a023a01fc00d007d024e0068092808300340204043801a010a5f9c00d17e51af600686bc9017003440546bb801a1aea716c00d1c5930ae0068c2a9c1300347044c67801a319a5fbc00d17ed309e0068c2680f3003403c4bf5801a2fd25eec00d17b93bce0d3819d0811384636988b89b4f1c6444b4d8b8b2a15e25f1c19b02f9287e40d8770942f0b8c16249fb801a27ea509c8e11455282e0ce817e940f0e9c6c64a038b5a3f5a4fdc81b104a2fcc4e349f383ea093a4f7c4c7097e2f8a4f5c8410ed5279e62284f50ad315a425349df8c6216d431749d9820618bc0d8813493a3385448a47f38422082c5f247478786116c70f46b7801a010401f833b067a28bc6f689b68903083419f836280db0f0c1ce4031820a04d2015c0d50c8d00860918398801b27ac015800d078a277a008c85521a100364f5802b001a0eec4f3400f808e3d348a78524801b0044007800d0e8e28cc0108031140e08544f5802b09020044007800d078e0f0c51389b91e6626dc036907b143501b64f5845b00da00342fe89db02fe07141cf823904fe0c947f041fb838a049a04dc6d31ac500b63bf8cb280430034008800f0062281c4f5802d141600ac24089d913a200841e189b90426026c1b3835f01a2225439b87390b1e348435b84b9139e447c6a387e313fe284c420877d1f0a1da44fd82391de604c4140409b89020044007800d005627ac0188a07078626e4109809b06c60344065802b13d60f1c1e1834d0fe6225c006800f0022286c0188a0713a2008438e871b11ee25bc46f81fa8fe71204008800f001a) (ReplayFast.packedGroup 6 0x1c5c3ab45b38fb21c646a38737081e02b6103836e815707fc119409d8fce3482046c82d10f5022e32a8d9280d71b4c689406980d22a1c0358d4881131a6434b8bec80d723645578069150e022c044808d00d61b4c2fe8a8e80d701a454388d9155e2394553806b0caa29bc4738aa311c22aac511809d011602244eb808d117222f464b882d01562a3c8bb8d65122a021c4bc8455208e28fc89440ab80d23782054c01902f901a679588d9155e16cc0568661154e192c54588e11556197c5418c99230e183c511809d011602244eb808d01561a744738aa31b862a5c53d8a771a42246c6fa8a7f08b6374c7ec8915105a413c45d887b060a01a431884f30a3e2a6c70f8a73014f0ec41414069825e02a4053806901f6042c0a880af01ed3cae2d980ad0cc22a9c46c8aaf0c962a2c8bf8e29917a06e43174df593ae02745f68a231e0a417445e86dd179d29de822904714ee29fc6e9c45b1c512a5e64c8a23013a275c70a90a7179e2fb482287eb208e29dc4528a7f081e0b5c16d887d1ece2a5c62f837114e6032430b852107560a126e1ca23013a022c04489d7011a0f141e88a7b1fb238548538d17a08a2fba055c8d9155e16cc056864b1516370c36d86dd1a2e236455785b3230e23845558a23015602744eb88a3114e0b7c20790e91a422454853905d14f629fc22d90fa9b87238455585b3015a192c54588d9155e461c511809d13ae239c55190e51146229c45c88bd0c5e0b7c874882d03722fba056d18711b22abc2d988e1155602b405480a70116022404688e511ce2a9c551806b1516374c7f987151b8629ec3678a8f0d261854064815b14460274045808913ae02341d083d11fb20cec88688a7208a19cc45c8df5083a3caa8c3c8e115561a6c45188e115561fa468b51858d3a229a8c1c69b0982184a8c0c15b02b202f407b517f91b22abc2d9808b0112023436e86d91516374c547864b1b851ebe33988a30ab61f3c3e245b38b661eba8bdc5d910f9429e4168e5e9a7703541b345b3913223845558d3b0d361a742d98a6f0c52183c511809d13ae239c46c8aa3155e01ac64c86690a32429c4169177179e24545f689970fd642cc452917985ae21f28bbc1030dba18ba853c8e1155622e436e90a7215f1fac45282d710e9429e511809d13ae019c5f6899f179e42cc827887aa0430f0c70f4f958b723e526e7c22706e934ee68b85b314de18a44708aab0c1e02744eb86150c26346c45388a301a612d42c78a7705be1f3c3f18067152e260c3a58743040e08b453988d9155e34ec28c8dcf09e62a6c3ba8aa70cd201aa6e7c0470c62149c09990ae9a772a5c54184cb0eee127c24d8dce8b6716cc3d74ceb896a33aa2d9ca6f0b662a5c46c8aaf11c22aac8108a831a761f8c68b502191c22aac6e98a8b01160224046864911ce370c5518a8f1ff31f8c45f4d3b898a34647b988a511461cec38d871d0d360b6c69d45b394de374c54588e11556288c05680a9013a022c04489d7011a3fe432487150d9e1bb43718aaf151e1a4c30a80d30c26451c45186750ce622e445e85810b653fe6537917922ee408454190a715160224045808d1ff1429e4708aab0d26185406a8a770c26451c45184b5098212dc16f874b1a76081c1168a73008e0a040fc81f7112d16ce16f81b50b66429a8bcc40f15162384555808b011202348a38ff8a0431f3c8108a8aa2ef29bc1d083b3076a29dc62c8a72a0432384555808b0112023445186931ff3180c5474f158b5a16e44394bc58ef22f126e1c0ad01521c54371806b1515368e3e887369adf0dcc05e8e089ad70e7c14983989a3b05ec2054ccf8fb21cda623c6971145245e20e891706cd2f7e3498d1e917f1a4c451423b9c6a099a105c68f0c2901ae1058a8300d6402c8bc8d6b1ff101ae0358c4701f6368c54d8d1d0ef229cc5ef8dc30ee62a8c1058a83144602a4053809d011602244eb808d20420324058815314de040c0238d6b192e22fc6268ccf11e63f6411d80d101aa245478a8a87064a35bc3138d21096a175c7a648bfa04222fc6b5cc4701f6029c05480c902a629bc6e18a7b0116022404686d322f22a3c549868f1ade1aac5438aab1a36229c53b840f077635aa810d02100d6311c07d8da3153634743bc8a7317be370c3b98aa30e56288c045808913ae02346b188bf199e3f647f388f3122202e444b4ccf999e29ea11dc32304760a0a7f3c33f1fcd22fe62380fb1b462a6c0358d1d0ef229cc45f8bdf8152029c5ef48bf84162a0c6d18a9b00d634743b98aa3192e370c3bc8a73188e288c04e91770206011c6d7882d064622fc1828282a2ef29ec07d80a9014e35cc5374dc39b462a6c0358d1d0ee62a8c3bc8a73188e03ec1058a83144602a4053809d13ae0414084810714de05640a980c91b8645dc8058c971bea2f4a8bbcc4701f6029c054810514de054c0649021a2f23fe63478d6f0c2a2a1a6e1c3ab1b8537d6228882d117d370e0458089011a0d141e88fe71fb13706228882d064609041854d1d9b462a6c54b8dc122f2082c5418c47117a22e4184881b0372288c04e808b0112275c04690290c5a2f3c6d784e909d6370c53d8d1d0ee23f6412e907714e623cc1d8821301620d041b14dc39446275c69ac10707023fe268ecda31b8245e46238ccf917a111454fc0fb18e501ae1058a831b46))) (q (q (ReplayFast.packedGroup 6 0x27e46a388a5114e2dbc3e787ef0fda1a643e38d211036210445d88b916da06f436b8a7e9dc317ec3fb8ee122062dd2770c7f70bf623745b887e3114a103c230840491bb23545b447f78bf618042ff8a370bfa2d9c15582bd05862dbc38c88dd16ee47ec5ba8d470fb2379c3da87b90d321a5c5b4856111aa2dbc3ec8719151229144fc8b711dc2208c39b82db1a4224540d5801508c21fda8fdc5fb11ba233c5bb48dd8bf618042ff8a3705862dbc91f881f16e247ec5ba88dd16d147ee40d85fb0c0217fc51b820305862dbc4178b6d0ee2207c5b887690efa144c04b8b3f0efe2b6c41a85fd04022a2452289f90c1e333c6a391fb0426103c45e8af7088a101c849d09306e948fe45a85fb0c0217fc51b82c316de1c641558c1f0f6a22e45b887d91e0623745ba501b90b6232c2e587708fef1bc480d437f8bf61fdc58883a706fe2bda3fbc3a10bf618042ff8a370fee2bdc1d88adb04aa48f23fbc3a10bf618042ff8a370fee48f622d83968fef0e840ff8ca886ff0e841d68abd084642520fdc5fb0c0217fc51b82c30c3e1fdc0fd865516d107ee38b88970cc222ec11c837f088a2c4420681fb073d1fde38b881b104a1f1c5b887cf0fee2dd439b8207112e2294207835106ea2bda91dc4f30da62d02687c8bb194a343a91cc2b70809459e1d083731dd901a60349166a22f01a488b513f80d244fa8acc06922b145560349154801b01a40064fab80d23eaa645c06919153e760348f9c9eb701a47ad4ed380d23b4a765c0691d953b8e0348ee29d9301a4764401580d20052009c0690025005e03480168d7b01a435e480b80d2202a35dc0690d7538b60348e2c985701a46154c6780d2319a5fbc06917ed308e0348c22984f01a4613405180d20142029c06900a5305e0348c1680f301a403c4bf580d22fd25eec06917b948de16f91109417102c20281c7141548d63be8849246714243b55231970a32545df522f80d23ccc0098017002a010c3b5522d8bfe1804915c373043e00fa667c719199d48a61768234a44f066c0bf522587923c627dac069002e3ed2911c0690d7a205a910c069045a421c3a485a3227d487e6a288950715487658a8245171504963038124a2af01a48ab521b81d20f441b8521980d21e042a9854f0cc6014290bc06917ba1f1a7dbc069002e3eda8dfc06907361db48df8768a42b0c6c133521380d21ad435c8078a4231f2c3e283170589483e03480150026005c4db520d862a0b122bec099058215f2905c5c5095e15e2904c01d0ae60b1a621c7851885481e090839ea40b088476752038036049a900c85d119547360e291cca3ff222438a51fd8ee61da28fdc7191a8e1f646f388370e6e353c0ca82db11f22fb44d28bcf0db21a7a8fcc7770ed147de0b9840aa3eb239c58151f391ce2bea8f8c82f160146ee3cb91baa3df0eb457751d7839e475a8f6c2450492085a8f5d089128e3482867c6770ce606dc86745f18b7a17c28f4c44b06860e3a8f3c111011d47968168af0a3c741bc58151e184b2340a8efc2ab0f69477612b82a4a3b709943b451d985da101231ac6dd117a06e431a51d78dca3f6275ac7191d694756578834315dd474e597821315a9474603986cca39f2cd43f18b2ea39b030c0be4fa180d2004c7d04fe196063f8457f453796ae1a4c5bc45318a6214dc2d351cb8b7a164c2fa51c984b20e5a8e3c069002a005c0098a1aa38b145c8e1c5550aae166c27251c18f9e1f1474e51bf8396305a8dec04f055146ee02782a6a13b0c6c799c0691e653b9e03487011dce005400990d3008200fc1cf421b80ba086a674c34319d13d061a68f4080ab09c402a4d1187663442208c8b50821058e1a681629d6f1e9475b4de9874a37a2430c7dd2139217e034819900f11b1e42f809910c11b0e36180750d8d086e01b821aa0630294818509f912a427a87ec41d21f93d061388f4080ab22d402a47f3804e1fca4f7c02713dd424601d909088230d342084163916a058a78fc0391e3d3c8e5048f22a2c71c648b14da9901236a2763c5cf1d8d355e38f8d56a23f1c6488f4a03814a280a808c03b202146e64288770a1b30f0c86c4faf85a63eba7bcc3131ef1285e1008a16a02f030c80b51b78aaa16fc2ac51b580d200540098017138d33be67791b0a367030c0fd51b180d2004c00b801517e546be574825d174d32ae0348caa9e67005479951ad879a409a8d5c745040e35ea8d4c3bb08ce0e5a8d3c2390776372c1cb51a5868630f28d1c44b1dd146860648370a33f00641138e08a33b103c503519b81960d8a046d04f011912ce2598578a33311c41cb519782360efc1cd40f1803203c28cac2070501464e7048d6f003201c28c8c1ff0e91463e5f68a02a31b10541b0518b81aa0e941b0518981da461e1ea8372a2ff08b4897c3cf06dd41e61f0889c9e570b6c16b827e98d708e46354df58e2e34626f0cf6704f614a26e9c2010465370e21788b2986f30dc2a84d4985861f1a64bc255072d2abe00c80f695570f5432c80ed1cb5257e4af8326954f00640ff8e0895470cec1c54a9b88ce408254bc1010271249e127892712ae0c9a549c71d03da1cda545d12f107d2a1e2338d02950710a44594a7f922a29ee41d88bb060a198253bc2d706bd29ce20b907894df0b6c5f74a2387a242524ebc7170e6901a60348a928cc3) (ReplayFast.packedGroup 6 0x95410252f3a5ca2e3a975c4b508c224fc00e84e309ca15148ad859b0d1a4b7c20186c70ec2081410392eb25e3122438a52ef976e2ec46da8b9ea5db0dbc1ba83d501e54bae9728bad17364ba638c8738a5cf2edc5d88d33173d4b965c48d3317194b8e3a0801d09c216542cd868d0ba2100c28a92e18ec6081296fc5fd09ca138c2cd852f0ba14b7637481c30e2914fe29f92db8b36138296cc2d71f7941a62c48fbc9e8b41a444b84511e894b5e16f8bee805f00bc4e052d580f24b4e2b88ec8a5a31f1c3fc8c2b22ae47da967c1cb038a1032966c1c5018604b2965cba90d262df2221c07500ee110a964c44708922f3a963c22d079e0dda962c415167520ce12188330ead4b0e37786eb251b005494652c18fc61cda95fc3370efe0a9a95ec843108a3e8295dc0792492493a95cc21f23b94ade12b929aa56b1d9c3b8877904cd4ace3bc92b184423092675c87319d6148a957c22906ed4ab646c8b149e031de43b4415f82be3c0294ac93f0aa53b9e94a86ff118e230c77389a384ca0e7c4d1863f1d994a5630392ad11964a5470d860500820e7a956c47708f2231493b91b10c0a024a955c3950ee14aa608d92a7878a0e72952c4151cf14a861e492a0a5470cbc14f523390b648ca950c479253f045c1ce5295824649724d1c9a3073e481c92e9295007d268e23c89a2a53b42743b6529b8ef21db294cc7711092212c00a5297824611941cf52798a2211942319278a52b143c3b84c8187863202949c45b080d4a4612e83c30efe4a3e8df9020a51b004c00b8a24a507098c6ae87710b9e4a3470d81cd1f424a0c76782270f454a362e781cf063a0052945c4191d014a262328cab0776118c7d0839aa4f3005493c5287819a1fca942c85510a63e82941c84910963e82940c943121549fe09184791c361814303808ea4fb15dc90851dfa3be101293dc3bd1c3d49e628785110026010a93bc263002a216c62e5275802e004c00a8a36a4e70ef4640514f8a4a453c294527190ae232a937c075033e49b62f98714a4d73824079926980e608ca933c3b5008e04da6dec3b51b7949963b4826519dd498e1748338a4c3089c1b9525f84ca11dc1cb525d90b621747d0525b9d3e19940ab47139d3e055c0a887130cc9496623888caa4af2c9c5878b5b0e8e2b6292ac3db03ce0552929c30f0671449e41b9126a0ab43ac82a5251878a32d2927c0e906e1493632f919702363c647468cf11955492e3498676a49310dc21a8078a48f15c403c52458f9a291c7bc52438c12182c4e3443188622f42905c77b04aa01028fec47724012f961fd83f706920d2c20c841717c9440e11087489e1f087c1b74ed78bf607ec769cb7311ca2da2768c7691e1e1db26c6c4df0fef089c3a541fb8bf607ec3fb8b70947f0fb43da47f791ce2da20fdc5fb1b1a2ddc3fb8b7503f62ca42fe8b67151229144fc8089a0ba022451f8e7f90563d2a51fc44f208e28fc48a91288113417482388bd194a1b6448a8bcf011244a26c6c5fb2205237615f80148fef17ec4708b688c43080c16480991d9e179e3b887690eee144a21fc26304aa1e821bfc37f087e1104768437f86ea482c3108c8b116507ee2fd85fd16ce2a2452289f903f62dac3fb88dd16ee179c207837f088a0ff445d8ca5117a237c40d86d916ea229445387cf0b221a643e38b6f0fc220dc5f7437f8bf607ec5b587f711ba2ddc2f3840f0c0217fc51b8a8913f20dfc0c1843303362dd420688a5114e0b0c10087cf0b222dbc3a28f290fc21e2c5b68bed15b620bc6a88d5710da22e4121901086ff17ec0fd8b6b0fee23742f3840f0bfa0dfc30085ff146e3b4c20688df02fe3b5c5ba81c5037e229c3478b691cfe081c0ff8227073e2bdc6c68b109cff309c4478e7e8bcf17ec5bb86010bfe28dc2fe85e723fa1014769c201056e3b4a8fec4451176206c8fe92418816071c0bf45e78bf62ddc2f38445117a239c781523f88ba00528fec2c304062dbc43691fc8bcf17ec30085ff146e10142038e35057a0b0c100819d02d6065c5b7801516d2179c2e7923e8bcf179c73f523f8d9e172c45c8771105e2db273fc7150c3a39fa8fed1fd16d9482e077837491bb17ec46e87f78bf6440c3fb51ff884e109403c51fb867630f2881c8d916d129fe3bb8cee941710cc21880788fef17ec5b885fd16ce2ddc3fb8b6f1ac6207c78188bb14fe0aac5058d1f0fa619bc3db4ee18aba2fba768c07919163b4253fc4450bf610142078e79141723845ba47f78bf62ddc2fe8b6716e207ec5b5837f0c0217fc51b8a89148a27e416187f7088a22ec65288bd1036209441686d918421f1c5b689150f9e3e743fe87ff03062dd490588a511461dc434b823904ae34847958ada8fef28dc1618405081a38b4207819b02fe3e7404b8095038a456c4338d8b1c361d2c5888207044e281c57b41fb8bf61cac3fb8ee103f62dc4505840f085239045ba4a0b8bf62dc42fe8b770c02102c20281c7088a05fc45d88bd00ea01cc40d881f1e062dbc3e388e1103107ee2fd8ee116ee17f45b387f7151229144fc860111be2dd453f840f1416102c20281c7088a05fc88588bb194a22f403a818310361b3c78186d903f62dbc38c87d91bce20dc34b866f122a1ee41688d2083f717ec30085ff146e17f461087c7241647fc443876703f62db253fca89148a)) (q (ReplayFast.packedGroup 6 0x483a9d7c77927621b9481693af16714ec643291b0a75f4e7440d93a50dca46c29d5c8c7266e4ea41fe937f27561b3c3c487730c12182c9218a371a26273a9d6c3bb19094eae3678463088a1b8c37a928d002e004c90791c72512272c20a938b0f16058a9d4d37f118e1d041fe86090c164e844db8a271466286c020803f1396105419e839b1a220f144e4538fa71e2ce29d3cb33103e2cd27c4cf8916114e968168b2ca747165425584e0a7434cac1dd859506e64cf4346539f966e2ef42088b04a73b22ec9cdcb3b27332ecc5dc92a516114cde46383fd0bfa11a4233937f266d4e5e5c78b8b171a2c549988adea72b49241ba53378c12182c9b3911926f200f401f89b706864cdc9c9c6e720f94cde3a084b50d1a4cf40be80750336065c27083750a8a15043bb81530e2a4cda9c8cb39177e4e3e2088b06a71b2ca42088af6a717229445e93869f5b3eb44ee538996661f4c59a538797661f4c5dc53859652359455b53838c124e063058a2aa6ff025c6869344a6f74dec9becafb08222cb29bdd02d1675312e62589ec918f17f446353799a1a12ac04951d3a3a62bc29bbcb33165e34cc59a51f1a3e22bfa9bacb23074e2c229b9c3bb14b54dc6297936ea31b2cd48c68b02a6df12a4289536d8186049a9b5d02d16662cbc59c8ad515e24da63ec92f6a6cb2ec44178ba8993f0f541b848c7918e2a0c64f53618026007a64fc3fd096a327c305860913fe2704699801e993f12d4305860909c6286c4ff89c10efa3ada463c93f268a0ff49b09365127e4d149b38c9f118d4d9623d86090c1600fc0209364a6cf18243058092993f005c0098c9f09c937565d08b6517662d445df8bb90e3237529b2c48507354d8e45e9342a6c30ff49ad535f840e0a7a99ec0bf26794d760619017267a056a9adc6090c1602429acce9d11494d5e8378bb489cf15042cd84e6a6a314bc25484e2a68f088c17943fd8bfa0ff29a1cba1176634cc5dc52dd9d3a4d1c5cf43fd87fa007496e93430e824d449ab801502f2073c3468d0d0ae20b0c27087c70eee1e24433535786324d5615e8204a6a311cc23a8014a6874b741fe893f2686073c91f534797621f445db53438d1a05e491f52df972e21b45cc52dd87fa4d1c2a0854525be1d043bb8789268634349a5801525ba11149a88b9526a73cdc45d5351a69611ac00a534f95622fec55a534d966e2c9c6888ab6a6970c7418a87c6a6932bb45de8b0907622bb45d58bfb16454b7e1fe93470a5e007425a84e5127e4d1403a9343002a0c743e293491d9a081c2228dff0e724b7a975d2eb17794b7e96f8ba0a69300640be88c7918e1a329a3c01d09c613843a0859526874d0c9a2c1cf038e1a329a1c01519560c54102534182c62ce456a8b2f26222cca981d303205a2cec99fcb2f166241bc59a533d833205f2993c7870f1e40b4987cb2516522cc45998e8f16694c069808b02a60740b459c4d5396ee2eac6a98b5087fb17f41fe4cd1867a3342980caff15ee2c047478af287fb0ff404c8097003a111425a930f0e824c0c2ad856b0aea16f42e384e10a8a151c3bb87910f124c0430188d9264d4cee19e8c3ca64f233c993533982ae05640cf80f6a64f119c136932726654cde44b93351812185a99acb5d0e3e2d6a993c20505560b241728485091245f41b79326a6672edc5d88aeb16422ea4998c81d265f1c7c6bb5327a6322e345c5871f0fa61ee298fd21d15bd4c665af8b031a462b22981d30f0e820ff404b801d00324c7c98c901d00ea05f4981868ca64b2d746a88b5aa6330ff4987809701324c7c23d9325088a4c6499386e50b9e1f1497f532d98ce22ca995d24926530eec1b75323803a138421f9322a64f025c00e80190d1a05f403a819b032e13842a285410e2a22cc47453258e82026400e8e890eee098c2709323840a01dc1645319812e0ff498f930f003a0064222878909c201d40be9318a6432d246898b6ea63f4c3c3a083fd0132025c00e80190df64c6c0be807500e6138429785410eee1e442e8885705920814233826ca61f0ff404c8097127e006400e84e500ea05f498d847b09c614bc222930f0d1a1b942e787c51abe4bfa98ec48311654c6e37d868ca61f24fc222930f26331a3436786e525f50ff62fe83fca62737fc989531797322dac5cb8b45262b13cc6ab53138e723adc580821315c94c463ec90bea5d72ebc4368ba6a5c73ae45df52df9bfe22ec39c8d6d973220bc5cb43fda5d60ff46b6930325d60ff43c4860311064b8a6b6c7890df6213430192e287fb4bac00e84b509ca24fc271807500ee456c3be8797261e4b7c34383fd046e0804211840a87fb1b3c04c8019088a0ff4459930d1ad90ff61fe820508b609b296fc01d25d624fc44192dea61f1bec42692de9adb37fc6b688bd15da2e8476090bf16114c361ba903d01e54c2e5a7930b176d35b65cf8ba915d635b4583530b96ea2ec47478ba8a6132dc43169307974a13cc5a54dff9bfe2e6438f8b96a60b2efc5d88d5117514bae2fe846125d64c0e37286cf088a4bee45e8b94a5d74bac230844525f6151429785410eee4bf42ba9301a5e24bfe5c78b95181e22ea97ed15b0d8e174297dc6030e82118400e84e125c616548ad868d0d8e100c3b08204a5f32eb45738b9b16064bde38c90bea5d717f425a893f22b64bac37292f2a5eb) (q (ReplayFast.packedGroup 6 0x50b63e283170f9550ae1d383b3156950a65978bd9162d509ea128825163a3ac459a542596623ac458c402f8026471c8da8015005e4a32a11c2530409508600991c7236a00544e08de5003d507e5b18b071a462b32749ce9317121cd48e788a107f1507610e8204a83702544334e93a8363a4c6cb8b2ea8372cd46cd8b02a8331f8c86d540f99463a2437e88c323721f1c18991b0a5cb4e448168b2f23a6473c39d46e79d6a12d42fe860b19fa139427184e7127e4d4403a854525ca1e146ff9415282e1b3c373940ea82f1a3438a81bf02f9505696e940aa5cb182c3ce92e50d9e4bcc37386e90dca4ec49ad8ecd1b0a4d0a972d2dd0d1a05f40df871517123acc9728baca6db09641cb839f07924db29fad3f51665504e114836ea8232c5c8378b1ca81f4d0ca06d3cf1171502e39a8b88a81317246865407a05a4dda75aceb50bfa24fc753540596762efc5849403882a0fe2a00c44b17f54fde46e87c6a6d70ae43e55325838a05dc1cf8203011d475699e83749c0338048ea4eb581f212d446b85fd0c06182c67e84e509c6139c49f85450efa1e5c46f8eb4a5c70e7c1cb83bf1d493ad603a93f70d9e3ad497188e726494d061cc8397007e097c7d053258d9e3aa49b5934107320e5c11c8d0b1a864c929fbc68d02fa47340df871525c64dac63993f6a7ff0f440ac53fd88962c3a75aceb51bfe2cec69c8b22a7f709941cf53419bfe4d0445c83bb23e14fd62258b1a9d6b4fd475a88bca7df2ce42258b209d6b4fbc2258eb4a7ef37fc9fb53f996722eec5908b75159a0d0c2258edb17fd4fde8b0937b1a724fba9facb3917522ec459093f3905e2f6275aceb5165d4fbe9f78b16a7e30d0c2258e1d17b23c448868fdf194a1064094803717dd3ad675a8b32a7df2c6c76c8eb2a7db47346b553eb84262c1a9efc6af19f903e630480f8a79f4f3c412881f17454f6e5d28b4b16e2329c5d653cf974a20bc5d6534987a60dc21fec6e50ba103e61fe85a101f24d243a093dea6930ff42d085fd09c903e630480f8a3032c5c1d38afc9ec73d8c5b54e8396462c2419d934881f317f407c46238df6215c74140f987fa188c07c85a1096a33f468087410a8e1ddc3c8878927b64fac356807923024d2c15d934f8f8e1f2c2ba8866a3031aac356868f088a4fb422d93e526663bb49ea88a7279e12149a781e723014d3e30d835301aa4d3c56253ed890a45629f5c60b0cfe4fac9a5915b0f8a024c43353eb888a4bfa9f4c2b727b94f9e0e58fa0a7cb2ebc5748ba7176a4cc458f53e196361f4c58e53db88c203e29bfc2bb0cfe1f2a07cc60927b603e49bf934b0e820ff42d084b50bfa19fc68087c50f961ddc3c8878910ce4d9c9d782b900f21ab49f04fd7a71a2dda311c6231fad4f8e01e829ea7c31a3c99593c4a7bf17f480e53dd8c2628ca9edc0f907fa19fc46287c4a7b30eac5fd40f987fa19ec07c53d78d5a01e29c9c091272503e630480f8a79f2d749e78b64a7ab2c0c68f8b00a7a70dd41b783bf01e511f623e924901e64f461e8836ea79f21b45ad53cd834a069c1ba40f98bfa03e29d7c097275d4f2e5948105156d4f0e92492c681f34dfc3a083fd0b421a3c25a8d011fae40742a3852f0a821ddc3c88789278603e43558c67090a0dbc9e2d02d1ae7184c59340f98b42111407c84851ae63f86924836e9ae74b147f040f98b424f140d286cd265603dc07c80bd03ce35ca9e4c20501214f16363846308ca19fc9e253c7964e2d942088af4a78b11f42e8920f1fb2104494653c38d1e119c25a93c18c264efe5ae8b5f16b62b649988b0ea77b0efc1b953b5a69611ea9bfc5fd26fd4ece9248370a75f026423d537f91920ff2978c61316b123263048cfc8deb184c5b143fd8bfa23241fe8445276a4bc430586f509a64dfa37ad2f1039e1bd49a593b507fa11149d187c50b9e005c9d752f1a76a1bd4464934b25e20ff422286090c164ecc9d68093144a4e8c3bb8789236a318400f53bb8d0a1f129dcd15706e923262fe88c8a76b118497848c9a5e21bd41fe8445127e4d1430593b3276a1f1446485cf002e4dfa9dbc7930f02219a9dac31d179a02429d9c68d08061f2a9d7c01326fd4bc62fe92f0836706cc5f752f18dea4d2c1fe92f11d8e073c00980170d9e11149d49393802e4e4a978c6f526960ff430493990a8a15049d6860b25e14eb6305808ea5e3024c978907ca7334e8c9cc84e0a6af2e745de8bbb26ae2e9a9d5cb17075a2b0a9ccc07724214dfe51286cf1179231e51789ff003e26e499889c68deb0ff446386f526b64dfc222846108b64e629d4c8bd14494e66305860926ce28944ff8043117621b440d92b523694c763b993b08deb4c742fe86f4a7172cdc5d78bbb176a4a94582533797662d445dc8bab1d1e2dda006c3bb001a0dba37ad33726fe0ff437a935b08f54dee5d88b211752377457552c5a58a38042088b33187a2cc2962caf115de2c048d28afea3af2cec9cc8bbea2c32cc48b08ad49fc32cec591834326911bd6231933726fe231c3a08fe10f0e1dd43c7878d27464b1437a8c8523ae4c9a642c3c719091bd637186f525124dea962c775078e1e343a0868d267a0dcc30188e5264d3f86231933726fe231c3a0844527521b3c9d693ab275e3f845d88bbf1ac62eda7f0d38b273a3f8445e92c4a3af1b948eb928d0822) (ReplayFast.packedGroup 6 0x4f3ca218bd9261d1c4e0e693f08527025c68680950e8212d499187130ef21e4427080770b360b241498b950c064bfca21844b16590a4e37481df28aa1a340ae8177038a023c30182050cd20a4c148829502a2125c064840f266e510c30b8e1d164d4fc60e2868c8e274c8c04b8d0d0e8212d4a2c84e10b361c4c47453a787a24fe47d693f08e2706ac37494550d1a05740e286030cd21c4c5d78bbb176a4e7c1e8836f1e17103c73c47139f1a51743898e01278e4e44776938d288250dc7f88f0b1f1210449d34f0ba8022ccc5928ad5166a1f4c785471387a21c4c1b780c9081e185c5938e1d161d51765b291d70c2e0f440648712a8b315142a0945511d14eeea1388b8a64702543a093bb0f224c8a9ddc0950e824eec991d32327594eee3a085450a82136ca2a932b27494e666b18b34826717f40994c9397562d44a238b7682671b9c099878927463a9a099c6210dce03e4649813327761ddc3bc8e890bfa4e62a00c41128014e6625a93a309c24e6475a87c50f964dac2bf859b103643cc15588e90c0606aca2a86e903be19a4346849702ba0f4470093c7272250dc30b8fd7004a3fc4a028f8d1932516456a8b3516163704a2dd01917dd5166a2c83f8a77718849dd942ea8b31054a00cbd915dd4eee31093bb11d10cb619682f2a7930d0c1d59400a77715042a294550dce137409986210e82182c9e493bb0aea1b94a1a868ca793182c4e38a25136e007c7989118a77723749e441338c4204cc9dd942ea8af00fc020806ca77704cc07c85fd264b3a249d193991d6a1f2c70d9325039a1a327d9c3bd06dd04ce64986210dce1d043c884db26564e449d2879109b61d0499584dd278e1ddc2a085470a8a03e425a945528b21b3c37186e51fae184c30b94370d3600940648fb31fe218b431780fb27760e840998157073a423c12f8706a7774eec59d8b09082a515a9ddc6cf1172206c9dd54598a821514a2a84db0e8203e4301871503ca125403c82f30572182c0498250a8af2ab459d8bab16122bb427a8fa499271884373945719261ddc3bc88e91d1217f420784b52746138475a87cb00ea166c374945505561a34301866902ba473424587130192185c5938b0f06860fe2649c621192650be2fe9392a7e32cb49f88b14a7274e8c27093990f8a1f2ca168075003250bc04b88669927188437385450a825174a2a87410c162f8c6499392a8af1b9c07c94570eee516c92483bb0b2a0e5c3b087c4a8af188437380f928ae5164a2ec79109b649249d2545781f2515ca2cc7a128b2516e22185fd09c1516692484350b2a1f2c90882031a05515e30185450a82515407c9456a7274f2446e82e527254f263e3909d2792219aa2bc60b17c6324c128d34104a25122a2ac6e922bd514e1f981b502d118864678620a8a32db46b28ac4a8930e7c799943d00813a4e46594090d190b6643d82d910e5188637380f91d261bf4a228621194617f430588cb011e2364a24544f87f20fd418082aea89302543738741096a51243c884db28a20814a27826ca8a31f0c15c868d02da01e2a27d32b1d1a513657d8b572897348c56054498dce1d0407c84b50f424e8c3e5868d05564c940ae8b932892380457d94031659512697180c90c2e2d5aa23c4f30eb5188637e8095012e1d042fe86030c16232c04788630eee1d84270820500ee1882a22c6fd01f243da749c5fd1d25510e5868b1d16322c6c7478b10a88331244f2543f8522125aa1dc8c328613a4e46c8e92a86b05f403a819709c215142a087149d271b9c07c8e93221e41f442c93f726b53a4e301860b0e8212d4a1a86cf0df64dc446b8e93002a3b3c766943b0f222da431780fb272e50f612f839ea8772a4417a81eb0f4250ec1298b690c2e2a1c63e862f0c5a3ecc58a810921222e2aa1dcb5b16a6344c59e54358c161d0425a88cb21ee5024346933d02fa01d4039819b032e13849ca87770f2243cc24b93df10c60b249b38205047209b41e2931928672e345f58b8aa7bf3b3c9ad539381220b1275ad3a3273250b400a4e938df64e4a373ceb50dce4f7c2fe860b1166139427184e7127e103c03a85450a8e50d404b8095011e3bdc74987c50f96080ca1988670872122c2478e0d0f0a03dc0ad8e01205a4d345785439a502085aa1bc6170326184a749c6e727be182c2fe84e7127e139403a84e30a8a50d477b85470c063ad425a88cf116610e4245848f01ee056c7498785241637fc7008896a86b17f4272807700ea24fc30586e727be50d43e287cb285e4842a1ac6e711c21b9c2fe893f27be182c272807502fa1a3436784e30a8a22cc3018eb5096a50cc21c848b091e3a4c07b8e5b24164b92a19c8cf0dcd50c68d88ecd17e5501e0839090a70b2c8c6b28acea6ef4e145855363817a00fa972d34326c64b942259376a5cb2c5c58d8d3316393a4e4598439280d1b9e75a80f9096a1b9c2fe860b19fa139427184e7127e01d403b857f0a8a151c3e287cb285a4844101942f1d263bde37494169d27025c50b82ab0c1617f477b879d10ce1bf4346815d037e07149928e9301ee03cc1e781589d27054c9718e01283e3a4c5c4871717154b8e1e783729def206c28c860310a21e149728ef725c64c943464ef7972a50a445d8b8f27de40543f18d97217a21cc39d88a52166065416d8ef6a85f05f446e85cf0d19)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1044dc803312f626bc00f8a1b10360aac9fc9437145e32646e08e1528b54fc6463800d09c603e4a1087970c16139403b807527e243daa1ac01504be4d52a17c7391711508646384e500ea00346e1860b096a1e74a0b821f0c1643daa0bc09101264ffe0479420a7f34d041cf83bf25894fc6119820121e94f1653d8beea74f05e4374868ca727185c5ac48c7801a1d0472488c6a637100415e8e9326364e4a9bcd35b058d231e3a0800d0c16231c3bb9378a6e3180c3a0937127414d569aa8014a74350c49ef93b0a7271bf400a48c78e82003430588c70f124de6270807521ed4cfe00a82bd261b1a1c2064c1191aa304287bc42326193046a22800d01f24e0c87b86fb0d0e304483e48c7801a03e430588c718be1e82993d15b01264c0e3e2942d10cd4b7e30b8b5e918f1d043c884db22ae4ee4202840702e6217c9e982bb056e231a0bbc595127e455c3a08405080e4ee40bd885f05760adc9bc400d801a236c0bb52c58e26049a755c0991d553bde0488093011e00ba756d06f165d05de2fe81768dcf09941cb417791361b9c00684e30f261e643c081771dee4c0a0bbc00d1136138c3c087990f26151c2a284e519fa1b9c07c8ef7096a01dc49f817707a63ab4962836f040e08cc10087cb25ce4cfc6ff8739162e112c96f52c5881e4b1496e88a526f54b161e9942d0f96180c3058a17264e3822756cba1177e2eac6f28bb882ef0f4c49f84b5191a41d438980ab274205dc1b78ead081e1f149ac92e69def2394006489b8bfa226a6b9cba9176e3cc45904d01904a1d6a44dc00d0f1a1dd43c387410dce03e480e8d012726166c03a878d2746340477b878d27461e3c74f87750f0e1d041e98d7306e6180c30580f3258a226c993c3d3091e45f43898158a58b3a349d088e50d9e2e5483193089def1e1c3ba86c70f1a1e3c301860b264e14541fe92c51136505c77b93a6a58b4b149f853a7a68251241e68ea49ae7182c31046e791a60032310c37506de0f64079400d8dce1d0400686210d5e34043bb87910f124e9c35586af0d1e12d49e286af0b421a3c25a8d72a74f233c310c00d0c421b9c3bb93a6a7db347c4ff4621801a1b9c3108789274f17f4680525b97b22c7a310c621001a1b9c92d8d010d4e23a292dc5a10d1e1d0425a84dd0f22496c6b9cd7326564e54064861b16ca2d6c5af8f31161d496e30993c69d6b2d0c5b48b8b194e2e32310c00d0dce23642fe85a10e8212d4366868f1ae61bd46cd93cd15f500363738621001a22cc75a877924b610e49d2534d8c062ca275ac6211d6a1b9c00688b301f217f49d393a309c201d446f93250c064f3c3d092ff11721b3c9f6868ca64b180c99b525b91c2003275ad3f91d121b9c3bc8621001a22cc9d3840f01f223849968439087610f4245859509be48449928eb5205a0064700871315e203dc301925b26994fe63738621001a22cc9d393f90f1650ba9fcc8b3274e237c3d053e59e3e1d629d3c4db18cd4c8e0828f10a3272ccc57293c9163526b65d78ae9174e377458f41779e32464a006c5fd00190506417871f1aae354445c803b060a16d40de890d135a25dc36f845518b62b5c7a08af282670e5c0a0839e801b1884373800d0ee61e240bb81332746138403a9323172a4e64367817d8d1a182c0be539991722e344178b8aa647239c006516796762ecc5d5933b161104ae7998fa1073900360bb81330c421b9c006860302550b2e40f81d38fa621d2095c5fd0256074c3bc932283a704ac270857f27461d0425a939903a60b2c9d28f8d1d7e1b3c346815d267a0dcc8b393a6a7332cdc5d78bbd176a3cec58f42cb8e8212d40e982cb0d9e3afe75f939916650b2e09593a30d1a182ca1a41d3977e2d949c391d7114a185c20780c906e904ae30187770f220a4c9f284db0e824b1492481d327a204aa0e9c4db0eee1e4414992c524921d049cb8293258a151c2a281d303ce4ffa0e9c293258a4f3c2a085451db622e4367871522c22f640e98493163a2c6458d8b11156a0ddc6c7862b019204d2149cbb917662eac576933116450036301862102ee04cc37380f9052600343bc85fd05954e6e56487d3158d4a0e5998d5116610b2e99b93cf0a2a1b1c9d184e100ea0b2c8e68c890d190b2e2cd93a321b201b479983fd11d1003609986210dce03e43a0817705260b2c26f800d23ae343496c93910c1e12d43368f8d250627b44f08f4113c94b6659a841116054a0e3e98e791a3e207c43a8873032a162496c4d0d9666104458040c3818600fa165c7a105964e941dd8c7327420dcc38585cb25064d8a165c4e10b3601d49d187a10596473434686e526e24ec413293df0ee10b2e03b93fb18e64ec419c84430dca43ec1cc866909261c52149c62102ee04cc373874109ba1ddc3c884db0d8e4cac9c8939b279e22e436793a50a8214bc2a280f905261a3438a85d1286a065c249848f092a004c0618079073a0c4c17942938a82151468680990b8e1c540f281e70926123c24a807905e60b2c00c8203024e0e720bbc1330c421b9c3a080f905261e243b9878b0bfa05da9f8cbab15da2c8c1228d5397662eac38f8d5282ef025c686809509c201dc16493f104da081404781770d1a1b3c3748b9522c23ac445c9425105e2c6a9f8c71311ce31cc9d242938266188437380f90bfa0a4a991d33725ff) (ReplayFast.packedGroup 6 0x47fc20446f58dea2e3c68f8b8c8cf719ec0064dc1856e1032006c60900190ad68ff82b500f134b682782d7231d345e1e1943f1a05304619b83c3092d2f8e5f191d4911f223c38a48c787562c3a3c9cb0f1a5a2aea310caf504262b62196c10515450ad615a832c87fb281c517429984aa0e5c14c820485cb05e420641778b96173c3b8400d801a05dc25a85fd0c160b941fe88c709c624fc3cc862122b6272c4e090b92485188617288db096a17f417288c709c61e4c60892e70c160ff477b92dd02ee139403b8799046e4d4449f84e7001a03e431081791c86101a310ce430c41304646982e4918f17f417283fd0c16180c00680f90f1e1e349d188c722b61f1402089cf007e490c51b89b910360e7c279911913a309143ad48c785ca236c17285fd0e8240742cd860307fa1e3428a93a30f0e003407c840111a6180c472930b171a231c0bc84070d1a103c4e848c78c42103c301930b17162e5446389d18d9e39e498448c7a5fa4d5411c8d508c43101c71a868725fa4d52200c60b0c06231a1fec7750f02138a172c00d150617f4172893f07fa3a9c172840107fa17f40bb84e30f2e12d44738dff171250bc989853fa7d62baa1fec4010bfa0b949a8893f09ce182c00680f9096a1e7429f8ef7264e1b1c97993a707fa00bc31082bd04a60a5c18f453f8bfa24fc30584b50a7e456ca16862327fd14fe25a8dff25ba2364a054401801a2a0c17285fd09ca01dc0bb84e30f0a08dc3be85450afe4d4449f84e70c16003407c84b50a7e10048ad89cb1382286c00f89b90fc63d22200c60b25ba4be42a39445274210045748b9d160a41945d74401a5e64b7497c8401123b2e7c5758b0725ee2ec2200c5a90bfa19b437283fd0e2a100440d8761092610140f3839705563b6c43980a51d25151e0488093011e4ec229fc2e502ee17f4272807709c61e1411b9351127e182c00680f9281e23646088a2a85cb182c30185fd01f212d4172854509c219942bf91090ee61de42a3853f1466010401f803312f626bc50d8a3717e6007c4dc839f10364464a1b90191a4223645128c99214e274229fd1090a8e1de43b9800d0bfa0b942a293a30c0619949d384e10afe01dc334853f0e82182c0bb80f9096a07ac8ad8c1126e2026437283390802101415590fb0b52180c2fe8f8d123a2ec45ae8b0114b228345b78b1b175a2b945d994371c2a370468b491d8c063e342d485fd0cda24748128a6516c62dd437a8bbf164250dc45d8e1508a21a8c4c78bce923b16a4301866d10360ff4274891d16e2207c5bb491d9f1a3fc4318862d03764b7c5dc86e11046247296fcf8d103e449c5a589971f82148a812cf8d204a27e46b08b70a04b3e347f88cb91ac22d7c5818bb925be2c7445d80cf067638542288897204a36ba970cbb7103e2efa884c5fd05ca15149d186030c1605dc07c84b525c2272c02089cf007e25ec4d79243146e13cc1cf9119067630f42918d131b5627fc2d687c510364422970c00d0e820b942a285fd0a7e4e8c3018665274e239c2fe93a328c20032172c60b0bfa05dc25a82e50ef21ddc74f84e100ea03dc9708a33139600fc0488093011e185ca10907ca5c305dc17285470bfa1ddc270859b0afe4e8c3bc87730e82182c00680f9096a19b48ad8c1111d24e9c9b885a90dca1c5420081e70926101471a839705564b845b08b051a462b2a970cedb283e3e34749cfad1d262d745808d23158d3a4e98c8d611f12207c5b28d23159d358673c8d1f0fa6065443a87b50f6e0b5c3928d6088033a4c34685d108024b82749c7610b9e0814200868c98233a4c6088e3520364d52608d31b081a0814343876111950b963a0860b0bfa05dc25a82e509c201d407b8c1128c600f4a2f546391ce17f49d1800d274e13842cd94618c0614543d086210dca236497e4c118c1628ac30185fd05ca4e8c006915b28123044a1acb9517162e344178eb4a8132e345b48b8f17163a3c5a1533f8c42231e4e788c72485151e541800c85cb17f43058741001a03e425a852f0a821e4426d878905ca4cfc2a38d4314650b963058a2b28122e54172915b272e50d43679398a86b1a3497e817928690b963458407081a0b942138078a8135024342868722b6101c98d840ca81337dca04868d02e601e491cc4252471151e2a3860b02ee12d499f945f9466272c01f8617284303544e481e702a54cfe26d800d01f2508437286e9267d50862a0800d01f21c5424781e52841517615b8078a8135024a2dc68b28b30b0c2064e67a2ae399c9dc41778bfa05daa24c4231445508691c8078a7d304149334177801a03e425a81770d1e168467e91570e821014203837502f64fa442f541786ea053c1b753f1977e2ea45ba8bb1262a2d3a463c01f146e3a3c4ff4621802a094c9aa4177801a03e43058dc3096a231c27284e300ea05dc3c98781282e108c20282010c413a4e0bc86fd1d2505de46384e3001a370c9f8877d02ee50844745445812e02540bc8865081a080c3b85421918e138c9f8877d001a370c0bb84e500ea4d4407c860b096a503c96e8b8921ee4fe6103873a82ef231c9f884e500ee01d400680f90c1605dc211840527f2024416353f988461014305820121ed05de00680f902ee4e9c30184e30f0a1df4272857f26a2182c6e184b51d12503c8ad801124ea28943e287cb1466)) (q (ReplayFast.packedGroup 6 0x29545048ba316321f7c1a1910d17b2449c6904141834e1e2c3c4916702820b9e5748b051e822cda0a0c66d05320de41738a751602050457f42e785320de4336847d05ce3d04538814115c911f65928b31166620bc653934c8533458414c8b0115fe2bbc6ee8ad085330a64173cf4115c50a668c9882f17b23d045694251a3fe4a4a0d3c3fd034e3e7440087ff264e05cc8ff92f304a21b3c30586090816101c161930884a31a343e0840a834f069c99383fd0e7e094440b80750c1617f487b4251884601dc03982e7080634742fe847c834f0ff414c93270f22069c22d8403102e16942cc86030f9e0f9485c860b08b61a340bc860904a24d9c14982391c6a103c452930485270e7c1cb83c52589069e3e7829320aa100c40b857f0bfa4ccc3368603034e2e9c5d78b0523f62c7a0d3d3cf1dda22e499288a5034e103c0ca8cb90db61014155867d14ea2c0c6b08b008cfb106c33e8a9d14b22e8c5728b1b1216300c6bb833b213119f63db87b5094a1c7c2b28a991e25100e21282e708090a6699383fd0f421a24301845b26f24cdc40b85990b4a167c33e84030c120a6420050b98cfa4e82344d3270d121b3c85c940d177d42e61f2867d25ed1a2699387a10d8e0ff439f8689102e16642d2859f0c161a340bc86090c0614542e8933e8d130ff421282e70d12101422292ea8d1317f43448ba917622c1c8fd8b208d130ff417393270f9e0f9497b87a1023e109468e82cd04e24f3c301944311761114980923906764f3c45d845308a2229445193010d12065434d83a7202a21d4a208e808807182c34681790c12100c9b690b8a6f30b9c1789378a7432efc97bd2f716114de6301840520aa4cda9b8d3cf11754c9e44383fca64b228c9bd531b8d02103298ccb4f09e62dd2989c79126494bf622d84049a2b11bc236801487fb0ff4006874b1a2a08ac97e4d1587fa00343a58d15044a4bf65fb8a829a2b1d2c68a8a4304620bb44598d1d0d5646763048a2a9a2b370c1178bf68a5f08c41768a4308090ff629783fd262634548ce92fca627456c1618ebd0ae215d43e3822500f2219c0b9934b28b147ae3058a26a33b0ff4297800d233a1d2c11391eaa61311149d451eb8c12182c9219327003e15c4345882522ae372c203519d87fa14bc006874b0c12182c99385750d16467416194590f8e4d2c433519d8c12182c993868b0aea081c4e58091007e271c00f8867104a1f1c45d8a43088a35ac203919d22313af68ad82c3040a15d43e3831b10cd0ff629783fd177e0f9497b8b09001a1d2c1168aed17662eac5dc881d0e3e4e1c50e8aad1a3e39e475e87b520321d5c0ca858323d54bf630492f98c16289297bcbb317562ee440e871f270e28745568d1f1cf2411475e87b5032a160c66b895521122faa1fec3fd001a1d2c29793cf1b96089c11693cf0c12182c92189b913fe00fc020871f073e35dc88c43fd8a5e4f3c6e583fc8cfb1b3ca0643fd8cfa00341fe874b044234563058609144d0ff633e8d151de6081c1109379081a10140bd840f0c12272ca2b83fca5e74a9c4744eab9762363c5db4d158cfa0034464c22b0e951a265508a1116962e945d6801f163a1c7c6a88d57093234f42788bd48cfb14bc82a87a1001a23243a58a4305ca1d2c52190551a2a08c420684050cfa1a248ff85a70b8217a400a86031d55477e20791dea1a30aac20248c98a5e415400688c902f21d2c521840ca0ab4f3c6e548c99de614bc68a8a43080a10340cd8079046207fc52187a10d8e232400a848d063d232600688c89a2b290c9e782ed1a293bce006874a9d07123c38a48c98bba15ac2d392fd254e13a45c58d57171914be006878b11923bcc8e890d1251a41548e890d1251a05e474194590a5d3a0e222846f1d0514be3a58a430a5e08c296fc3d1257541563a5822723b13ed60098fb49de723243c4878b001a3bcc3a5822f044e180c82a91d98c124eb282ad0d104d2474443491b5002e3e840099275135e26e44e7803309e63e4c2fe863523b228cc40d883b20aa41f43e292d511f64a9c345842d133e3f042938047211e078c07481a89de7232486891d10f160034779874aa3b322ec3ad8445048a0e7c5174ef394861f1c40d88bb088a0b948ec46cd9de61b328ecca43002a4762868c84521a14a9e35493d6a3b3476411851d18aea210c3e2503b88b64a9a80ec8b9105e4c826e0c41b207523263c488e70c0650d20fec209067e08fc0fe489b80ee474237ac40708160c541634141828221b233dc64b03ce223a297c2ed081100362fe852f0019150696e88a28a5f17f407c877725bd0ad63098b5a801b232400640f9801a16842fe80f90c12139207cc0f90c12226a0d3cadb16da2dbc9978b1081f303e400681a717ee1a0484541a7856a4bcc2fe800d0b4203e425a852f0a82069c36645418d5a407403c452f8d1e236437a42b5801a168407c82b500f2069e0b981a7080d0ad6979867b001a03e497b852f0a82407436382b50cfe174215ac0f9001a4bdc26980730bfa1d042d0868f096a182c15a92f902f2370404752f9802a4f7297bc5fd25bf00342d092dea5e717f400685a10f124b7e30484e0a3ab2b641228b0ea213323c3ad84f3169142e636385150ba24a3400a91b524ea4f3c4e78ca713fd409638b8c5aa03b39cc341908a9d4f010c01f86409d27) (ReplayFast.packedGroup 6 0x1a745ae4d61a79e2a845088ae7174a2eb481a8d570c062dc46b0909087ef18ac0d3814107ee1e4472943f7834e2ce431582e702822b545988b35104a1f0433688bb117235ac1fb8d738e7e1ffc99543f78c121d2c11383f69ad72cc44128a7d25062ccc121871f0fa6355c68f87b320223c54250858312e21592315c2e7034e05043e08d6b0a321e446b9862a9e8f1cfc3ff913e9b6f03a41bb4d739b6e35cc7a394270b7222dc7a98b1d104a2c627a9c81b06863f7c78987cf1f3a228c0c185fd1ea620944168ae316b60eac34d910d1e453d4e57393d917493c4e3a587c7044e3c4a7a3cbd9117622e45698a3513d229e458e8b19089a406481a8f47114a228c4398f15083216247824f4796322c7453c89e9146a1f3c3f486090e9608bc1139211145e15c405780790306242c83988f31e731c843aa462b96622cd456a8b0b0cfa20946bb88950c5536de9e7937b1b624f3ca06937117b22c6c51a89e914f22c7458c93e10e3e39e478a8e2e9b632cc456a8b33265e2c2a6b5c2e7034e05043e087a11a06354e116874b079e3d6a681c60325fd30fe16b907285cf069c0a082e71a061e449c88c3f0bfa180c9e384111462279453a939125b24e346db844d089e326482389151ea644a261fc79125b21f045988825117222ec0de8c3e84bf1c1c6a9825f269d30fe96c8b31104a2b5457888bb14fa28e44f68519187e0de4301938d1f2617f49e38d6b0f9e229445188750d360c8c87e4d6b8e96290c3e387cb0aea219c17a8c70987f4b647008eed0c5610447c594008c5728e453e8b3115aa2c2c4128d77048a429c88688b90e420e2c3ad862b0b6a30fa681c1a702820b9c3d08db11ca636dc22286090c1635ac01f843f1a0536de45d8db7067a3e2a729c271164a2cd4598882514fa28e41bc88bb117206f43018b2909e6316c36d875b0e460c148b64db182821e8413882e7034e38046d886031b6e112c51a8a79163a2c645868b111b06209436d88c09b6f22ec7c58f470abf105486d87cf0abd36c60d38141164a2cc459a8b0b104a22ec9a6840189e636c46d542e7834e050417387911b6e180c3c887c126024c2c86d87cf0c121d2c11084009a2f065c68b4c05a1b630cc3e78c049b6f2c945988b3516663a3c9a6479595e60e9c58643e795ea0e9c58742e7a79e4b649c88d0d05320de4173841115fe4e449ce8c3d07ce39e2173cd0d25b21f4c9e789ed14fa2cc456a8af10e3e21cc45c939d037a39e468f88330b1243f20a0c1a70f8205043fa82e70f2a1d2c1178227242215dc97c4795977e1e2c5de87f50f822bb45848b3b082a0cf43a583b11ca50b9e0a087f5034e1f04173874b045e089c908857723d61f0417381410fea1d2c11781a7044e1e2c3ca822f0fea089c6db88bb10361f1c789d35b142d36de3fa92110aee4744222860b1373023c04883bb02551e56908857707ee446492193c90c1626e21fbc60b136d0b9e0d3878b07ee0b9a194c8fb133e0ca22afc3f311760aac6db43f7834e05043fa87890f161f041fb41b1837606c21fbc6030f2a157c1fb8ae31e822bfa1fbc3790cda0fdc5168a7115d62b5c5688adb082a366c19e8f931182206c3e382ab14ce0fe445b8fdd0312385c4988fca918313cc45d8c5b0eb61134227872322d90fde1fb88c09aa7080c3834a67882a0cf41f948c1917611142278f4114ea27945798af709e6316c7c98dab0eb61c8407d82391e3e0e7407f83c515651e5651c8a7d164a2cc456a8b2911820de41fb8f9309e636ac45d88b90eb606ec3ca48c19f2613cc57883b114fa28e44f68e0116162fec8868d4508a236bc3d4c72321311a261d883b51565176e1218f388abf0fdc23ecbd915a63d0457743f79036299a0d8c1b102710ca629285270b0e176a0d9c6dd118105060a081a70f121e2c434847d155a28745348bab177a2cec5df8bb315da2d442af86031aa62ddc1218ca710621a2419488a7114a16443f087a907ee06240d98daa86532ddc279840f082e10641dd836f040e08bc19486310376344a194ca69143a2ab45e7808717da25742bf832925763b54567468996ee090c11c8b3b14d2287455684450d12229c45285910fc236ac07d81b9073a2f3c1d083bf17da2b3c0c9818f19f1157e5d58bb3234a2c8a23ec78908fa180c9f8447d8282069c3c4878b0abe11f45d38baf169a20bc3018ca716e538be20b841907d23d54782447d8f121e2c23e8ae315ca2b5c4178ca71eed11f63c4886908fa26b64738b8a88fb11f4395866d135a2a7452c8a0d1692180c5b784f31f26407436e8f13114e22942c88e2f107622dc47d899f134e26f47e087f10a4601847ef869f112a0d2c25b93e49c5f2d241dd8e2e9e272d245068a59153a103c20b841907760dbc103822f1c5e20ec0438bcf12ba2fb4194857f1daa4aec5634e2f917644246d584451c5d26b6336882f0e3e355c6a8886d106622e401d85b5089e180c4d68ca709ea27c45408f12935b113c544906c8d130f9c61e455f8abe26b233ecad507562c2a2afd1610d1241545d18b190686112c33e855f114919f65d18b1917b2295454c83430d120eac886912708963f7c50484190cfa3484992869b0bfa2d6a82ad1931bba355c6a8886d13d229e458684f109da113c789cf1f1ac30d2c61e47c18e7a03e2344cae315ca4fcc569467d9532))) (q (q (ReplayFast.packedGroup 6 0x4a0e1619380a4b701d496a50998bda4262215c42b066a0aec11482f2a48f516c8ad5243907213dc3aa40098012477a91cc23923d70eec1cb51df91ce2e42884c2b9268d3eee8ff91849f6f11148c240098bfa26b446f80088f3f004c7db40098282360488c88e71522239c0048b568533333478288bc8013442445c881b0532002403a92d2801305043cf85192212239c38b8c551f8222e441d8839117a02e414c8fbb117a111438b8fc118aa40747ed800915f6464c8ebcb2d234b3c14826c69d2099464e8ab9185880e10140b990b8a213237c88489aca2cf3dbc45d82fb060a09fa8a8c7f9001a426215acb5b098e1a6c15a5109a21244664738adea213239c7ad91091725445607d8134a2132a445ab8fdb203a43dc38b8fc118aa19b47bb8ca51b623fd287bc24310761982860c5910e6942e615d8078a1331fe42b890558d52169a80ec7ed2182275a7e0c03b00721d62004c7171ad63f6c62a82131ba61ce45f6890b097e261c00491509eef1c5c6b58a7b18aa22dc0de86610eaa00e42da8db120d93d6e0a08d809eab163c3094f538ae2169a789cb5914a22a545028db10d364bc476ec58f1145374e20e91849b03239c5c440f9896a360407c43fd85c6374a05cc62f112e06e405c862d0702021c84889790692115214cc29907f9394e6528db10c062dba6d8c6dd179e2fb46b9c69d21d2229a004c009047e13e43ac4d6b898e1fb439a4299853226b260ac8f912da22e445e88351e0a107a4bfc5b122290a6614c8141105e25fc60a88b911be29c44f08aeb1ac3333c75b8de71a8e355c53d886d05b616340ca9072982b37fc46f886d1aae31544178661048a22e46b081bd0b6a09141218039010e25e422a8c15112d358653c8aa9077616ca60ac34b07de3c7c2508c1492ff237c0a08ae10f3e19b42fe851914a22a54502882f1bfe22e46ab8833206a21b42da9011037a25fc44b8d61212241b26b0cb59173e001c05a861527261a6c265429991be0a6268bcd570b6a354443087db10da06f41829073010e3d7c4bc845507db0cec44b429982820a645328aa917522e7c5d88aeb26ca2c1c45c8661048609141f68d568533050414c44c993061322681cd4711930d4444b43ed90da16d40de8f4118e10a661fe8dff05322b8c57f9311172d0a6641782991bfe180c46487d9199e351c20787b50556225c1a883ed25fa2bc2464c82f140a2a545708afd16d6225c45c834119321b746a88d5709ea3c7a14cc29911922b8c57f9369172d23266ff882f1b962324649cae11aee2c5a464cd470fb2477a1fec8e717190b9e9448398834f2cc44178b328283069c0a0825f91c22e520d3c7c10282069c3fe874b04be0b9c110822b24222fdc2b8932c85cf1f040a081a70ffa1d2c12f88e1274a10e41178bf719b1069e1738141034e0eec21c836f0e7e08bc5fb88b2834f0b9c0d38141119223849e79371281a111436783fd0f9e322c45688af1926156c5c687b30e3e2e2a649cd170d190ff63e083fd11663834146874a9193097c0a088e127490b9e0a087c105ce23241168c93101a0f3c89f4c93845a1d2a464c1a704be050447093cf119236c2513c3a11b6e3b6a464d3cf0cd72f6458a447d887222ca219cb3517b22c72173c1a704be0b9c3c88d0287fb23245fb42e7a79e11f46d8425f82820ff4645843302e6069c3fe9371088a101a0d3c8df02831f040a0825f177e2ee41738a27034e08b41de8fb30cd6103c73c8bb2834f097c513879105ce2efc0d38b3b02822ee45d58a69143a2ab458491d7067a180c82390db1b361f3c3f483c31926206c41488270f8e0aaca028a67036a06245f74c9396a22eac5bb8c9319ba36aa513c2e704be069c0a08bab144e35841dd87c11e8e18243a5822725f135865768bbf16762ee45de8a69143a2ab4584833d076210541b085fd278e035c06788a50fd230c47d24a27977e2cec315cbb917562ecc9c3881d1cf21c7c3da83ed18790b9e0a0825f177e069c59d87c105ce4c4c6a98bbd16124dd460242e7834e097c59d8b23068605045de8bbf17722eac5348a1d155a2bb41d58bfb0892111c82382e7104e245489485fd16ca0fde34e869b1a410b9e5d5824507562cec1a1838b17f6111c2248a1d155a300c3ad8603280e2dda12fc7c105ce0fdc315825f077a19aa12fc25f0c562e9c3e081411776069c59b8bb5104a0fdc582860316e62a945308a1511763e4c7ee90db0f9e1fac3f4874b17da08841158183248e4842315c2e7034e097c59b814108222c141dd825f0282069c59b8411160a0fdc3e08f470c121d2c11782272422289c2b8807901ca3b721fbc14104be2eec0d38b370c062dcc5da8baf174e1c7c4128aa514c2285445d8f931c5e39e2173c25f174e05045da8825034e496c59b425f85ce18ac0a087c104be0ef41fb866b845a3d6c3a543f7845a3ecc20787910f82180c335930a84bf0fdc173862b034e050412f87a0939b044c01f425f939a1f0412f8d7310363c4a12fc8bb088a0eec7a3825f072d27369e79371089a113c4e68a1915522ea45758bb10c0640d438f8d5716ea353484849cda81a113c22693cf0a32358480a89cd0fa62e8c3018d6a939b411c80a88a5114621cc78a84190b1242cc4cb8999122a27345f64d6ba08e113c22687e90fa629645068b6f1f26245478285fd2252) (ReplayFast.packedGroup 6 0xf3c36e8b592132209445d8445152a281458b9429020a300c8538423080e18c4848815d068e033405d42b5879e17f40f3865f009e2d640ad8159019203ec30b8631096a13a445d85511e4e11142f482912492125a05cc00902821e6c3ce80b91b62180c6b48aff17522e943f18a09153219b445188a520f6436c45c9063117a103c0ca8b31103620b441584451dc63d6c56282b50c1e3ef42bf91849eb70f6c0f3865f009e056c0ac860926c535a60a080090f3a02e43cd8ba9174a1f8c6d8860316da228c45288b9117a0654416882b1ad22b142fe82b596da282452a8a99056a18bc0dc80ff1e462f3c7c085ae9ad30f3c0f3865f009e35a26d8cba9174a1464138866d0c062db436e86db0fc6282452a8a99114622940ca8f5b105a24544ab89a11b62183c34f8065225536c65b686db1532295436e8a090fc6228c4528f5b105a24544cb8b5b056a36c48a8c5d922f13d6e0ca887510e622ec16b904f0b12463a05cc00901723d6c6c18bb69eef094c9514f5b801202e45db88251552299450c871702821e741388cbf196e16d47ad49a780ce269c3514f5b8c06394c36e84f51eb63dda84cc6090c16482a793c65f1e4d3dde45d8897060a07dc8b64f5b9a7a2f52793c3cf03ce013c0ad855101d2174c2f4887b00f20c8447f40b98bfa00247938a7b117a3334301906f14ba284455087170172394a793c0091d3241bc550866d203a29ec7938f5a9a570e9c6954f5b8e2e22ec2d78f769e4f41bc52e8a1115421c5c41c86031ca616bc6d84eb7858608120d0c19f03420dc274ccb5f20de2d8a729cb7120de2dd26fac3c308b60e72004c0091b03239c5ca49e78e2e225c1a4834b1ad61a74690898d182a23b475b89e69a9b35344764d618ff24b1260ac4bf112e0d2c1a488ec946f0c5420349c7802e41f24dfc01901e523fe1e78229053d230647f92d48013237c00445ed8786157e64b8e9928ad0a66596833d15f500260a080090f2e157c14c860327e24c5c6ff85ed153229545048b4717461f6439b8d4f0b5e379c6a38195119230522f6c5ed199a23042798e1701f631542158d57197622f48058c0b047211140368b1a918339c45b745ed9ce22d222d7c7ef0e6e0b6c45242998bfa0a62215c0a5013e2a24279852685331e942af814100121e5c434842b0b5e17b446087a50b5e1c5c14c8b391df62c1a14cc7a5053233344df8a41150a27d45938af5067a105480e8d9b14e622f47ee8f0512a2064c0c48365041a513a4dfc717199a13146178027203a34647c68fc1117a1fbc4e391a515e10a664f88a3d15022c9459e8af3203a29cc6e982988b5f2a645048b47172e2d6c5d48aff20f6374c45c88bd0612460c69089bf107a16dc2d78dea8bdb1e5c2f688c1968a344c3018b6a8bdb1e5c2f68b43023e1c5c2628c2f138e2bea2f6c5ed118222f24e3c897135b0d5430b48c1888a3eea215c42b111f239c5c9442b828236044d6842b0abe1c5c4478ccd11ce31547e08a9116ae22f480e87171a321fbc8eb488f80121e5c4738b428bdb17b48a8442b801210ac2af88b9117a206c222925b2325157e2af91de88571fec215455f8bfa157c0a080090f2e19b44478a9514a22e5c6b68b45173235446ab8ca710da0c142da81bd20d9223e2af81411bfe00243cb88c114322aa45d48bb1169e2d8c6fa8d511aae21b426287db0fba223a460c8c1138e1f6485e8d19150235845a349c79ad619b454e8a59141a2e8c5a48a7b185e346416e8f771ca523065ad8b5d150a27d46b0488f860a50dc839488784524bb2441c8ff133201248a7455f910e157a33dd0db1659157e2fe9283028219ec5978b9f00121e5c5a28b9714a22a547ad800d0d9e09c45ac888315fa0cf420a8d9b1a221a3c5c48ac3213201e40f1888f0c962dac36d855f116e112c46048838cf64a0c7ad91870d9e00240a08b89001a426495380791106182c4e048838f2e087c97881d9111e180c51b467b9eb6003400487970bfa19ec6fa8b9316c62d3c5d48717185e0b745548a190f4a21a484c92d300f216440c18f268cf74a0c7ad918700121e5c13888830cf62cb430589c6939341ec69049c78cda2e2c5ab8a9124fa0cf483d8f770abd19ee8c3800d21324a9c03c860b03061b3c97c867b25e2076444786030cd2271c19e88970abe1c5c2258e8d1631271e57f8af315ea29d44f28a3125ee2bda33dc6cf1466272c4e789c7098a19ec69189c8a5f319b45938af113da28e453e8b31136e41ec80e8a7b25e234847bb81ab194a2452441cf5b25060024441860b0f2e0d348c3827124f944be10f912ea5e347449788014a4fb2e2c5a18a0116ae2a445158717203a13140f58d19185e1fbc10b8945286e335a8c3c01d24f9220e30586cf254e1824006909900f21e5c30189c71106474410f879727ee07644478a378cd203a48c349c79466271c01989cf135e25ec51b92f7898a1c5c80e8a7b0db61ce44eb82dd1b614bc642293f69eb74bc47ad52f3965a366c57d52f1a506239c004860925e64bdc30592f0a5ef0ae47b0881b165a2f6458a825528394bce3048009066a182c515843504394bc64e589b7138e4bae19e8e46843b087415c82f2a5ab012429452d3969e2ff45b15283910e4a0a6facba9169e37d45b152c58ae2456a941c8e70c124a0c3e387cb10361a2c45d84450819)) (q (ReplayFast.packedGroup 6 0x454a7a9c47711950a4e14988cf0011345e2c690c0979308a47d94863877e049a311c097012a218a17fcf9d0f7a1ab417f451590ae2f2217fc16d0d190a4e00488d9144a0a4c28a8b9310362e3c5968b8b171a39e438f8c3d0fa628fa149c5151036188c5d482ff1a2e1e4457585fd206a002442b8859238e06ac59c8aa914321f04512860316ea0a4c5908343075609145fd838b0eb6111ca0346238bfa0bfc68b87910a2a002442c88570f82289430189c70526188c3a58a1717ce182c04782271dda3d4a149c4790c12182c7468517011e199c0288551239617d43ff859d0e9607fc1494d1785fe14545c987c10012215c42c8a250f42182483e86230e9608849d646238f9e3e743de88a302da1a3c34645f984563d3a28acb930012289485282ff0a2a1e449cb8009214a17e4465846b08d2271a2fcc5750f9a1f1415587cf0bf2111446545f991461a3c5968b150d1a0d0c0ae83fa8a2b145451286032811145617f87c10012289428a86090f42232c2358469090e121468b8cab002a004c39f93e28a2b02642ba91d70f9a1f1416287ff003a17e431186030a293aee38f8ebaa4fb29f488851d78aea291a852c4671195391e1a18e469f8315d453542ff8012236417f4db18386072c0ac42ff9726289417f881b0cda2e2c5968b8f1712405438b8c550fc632747e090db1b62275a4f3c013002a42944e042ff85fe00244f391d71195496e1e793b293cf289417f89e6a41f0f3c1b8520b9a722c724f3c79d0012279c46551d788d211ac8e351878666125a4f3c46908d6121c2428017002646d47998015138200f400f871726be4b0217fc00911b217f4512918725ba37fc3ce80090cda180ca0a802923ae482c4f391a5114622945c78b2d17122da458a8b8b0b1a105c0ca84151b6a2fac17f91ed150a4a02905c3c3192e4d9a8ebcdff282a00a496e866d08ce12144f391a5114622945968b8916d2105c20a82ff0b662bd28d2cb391a722c828c3c097144a002442b8575230e29ac8c9c0750b4a05f28c3c5750012215c3e2513396c6346c583512b964e47547748b0e9efb3f6420a920e9ea72cb46028afa9a2f4d2c52fc7c7142e1d2a512c8d70011279e5998d391635272e1d88a5e92bf005400b89c087071d641c188968a9311cc771809085ff3fc45c48b8b165a2a444f34141822a00fa004c00913962e5205cc2bb0a922f9c5124009828202e4004821d91c22e22004c009017223845c840699aca2dca004c00901f202e2004c14100121e743cd8519225608743e78069279e0bfc4e5895f171d2416482898292bf4f3c138895e9397238405c495f93960184031887510e632fc65b82f90b5617644af899e85ff1c5c17f4069828200243cd8519017244ac10e87cf17ba060c60989cb001202e48958069043a1f3c609871713ae17f43e78ac90e6e08541d98a5d14222a845ee8183113e2d7c8d284c713de0f9466b8fb912de10824e5c82518aa30b44eb901510e632fc10a85871395304e4708afa939716ac7be421d817200240068f53043a23845c793cf171a1f448b188730ab6174c2d3932c85ff2c0c58087d10e6e081c304860b183e32dc4e582ab182508760048f53028237fc034912b01721e7434786af0d622fdc3558b8b279e08748d28afb05fe2d7499d8b26843b4f3c505821d023e345c17fcc55202a3f0465f8cb71a362b1c3e88d33183e39c44368f6b152612fc17f91329a2f2a845088a5d15922eb41d98d17117108765818b011b6a081c199821c9ea700340a080090f36464c8eb8571230e3d4a8ebc0b923264cb28d2cb031df62cd28c9c069225602e434786af0d5639165ab8d1d95f6346c5604c3795e20ecc55b4549857634722a2c313040609ba034c0b911c201a45c5421d85e60aac60f40f991c22e2a034c06923260504004879d0f3602e447083db009e32dc11c821d0fa22e32034d193028200243ce879b017223841ed804f225601a42a48545196e08e410e87cf01f2319c3588f5281f332dc11c871701f222ca10ec8251c8a30b207cc3db17ee2014199821d053e274c5f38a2b15f6347477d8b2c80d30504004879b017201a48c9814100121e743cd804f01f21f3c61b40f981f222cc05c40f9a3260504004879d0f3602e447083db009e44ac3588bf7100a0ccc65b80f90472472c2fa829f0b86274c3e45193801245e405c518f8bfa2d7a034cc6700d21ac42b8800d0b4e461e2ee9302a2f323845c742eb85da0bac14f4c37904a21cc2e980f98e2e209407c8c36a2db2f74459512b81720504004879d21670f3c21c836f043e18243058a129eb722cc64f80e917b93c4e2229164817302e40a0800917422ee45df8bab0e2e1e747898b090fc63c9e4648c9c9e272ee45d08bbf0fc62eac38b83cf2582081c69b4db1914a228c16d81950b1a36c47de48c9919222926d8c8a511460b6c34e9111182a348205cc009017223a215ad06f171d02e6004814101722e6c5cb8825117202e40a080090f3a1e6c3018b6b173e2e5c5cd88250a320ad457e8db1158617f482286db152a28145ac8f131ba6346c827869b10f62fb44cc90b29b632e7c4128b6b07b6197c02781e702b6056405e85fd15fa411436d86cf01ee3c4c356904f0e2a35a62e9887a856b02e40a080090f3a1e6c3018b6b172e2e6c41282b50bfa2e5c5cd8b6b1586) (ReplayFast.packedGroup 6 0x14ec15354bb8eda42743b354b98b9217143b354b78c16182497c93f6a96b1da42e6876ca7071a342bd859527054af695e8c2b0f91375e5dc8dd7174152ce4728ebca963527456654af8e3e1ed2a56c2c11c5952aea53840ca953007478d54a78c160af4a52c6090121528e5978b3116762cd48378b38a94307940d4549f85763e743e55441a8822db28c5c33b231552765628ac920de2b0aa4dc74905de1d0aa4ccb2328222c62797cf2f0819525e5dc87e31741478e57f8b09160e478c57e549581aa0d92a49c07500e6206252cca0d14b22a745f75491940a294454a8beea91f169440b548d993a2e82a45cb0716420cec5838b21159a52261d28d7aa90f0cc4a42c259054d520e5d48b9f0e2e30ba51bca37081552065b18acd160e2e7c575802b169d51fe3ec8b00a8fb048c7d0547b914a51e65c687d9171151de06a813aa8e7019ca32c98309954b162ab85550b3617d28fbc3e1199547265c48b8f1686447c5c6519d88da47228c2c2ed046d30ee08d8c3a9f6f51947394ebd91c6234c75e8f0b91b60ad275ec8e311a6226484c8ebd1c92089c11784231e161bd40bd919c9e17108c8fb94789d7b238c5c58ebd15f62e3c5c691fb162a236c5c98b8d1132426422d83c7072e182c3048a2b1e1638d275ec8d3113242648fb91ff1d7a2eac7db93529d7b226484c91f723fe461475e8899213251cc22292c516122c8c57683a386760e8c5fd52c5888a4d4a8fbd2c528ed3af644c909928f60b0c11092c523ee3af2a3dc899213251dc8ff9479a30a117c22e9367138d51de3ff857126ce4c0a962c7ff258947de7ce91ff23ed51d61ef9026a8e7116c1e386090c1632d41cb803f1c6a491c968c4271f393586161947325a2210c00a8179081635848ab5473908a0b049684e999d322d6aa38c8091c6151be03a8073102d4bc65ad92f116bd51b61138eb6a8d701cc1178c2687af1e3c1eb5469a2ae45641b8822f01d201e2a33c74b001a1d12a32c6830811518e61484fa9bdb3ccc7d08ded21a5422e84582c69e7313d479c404b91fa3484025820f050924160268905099551860838aa2a27b1f3c3e98b8d0a9214544e3847528bd15262a4817b2279517e0bc91d9a8b2476283cc6630f3241e22a4c859058215242bb87cca8b730849b3545191364d1aa22c4e90a9d510e45e88b9088a206c77154419ca62daaa08d4111641501e08494069d333a645b25099a1322e42a1fc3cf244150be3c89220a83b08bc96f50999716234ca0e9098a8530d0c58a54279f963872a10c22d1add507647186cf172a360c5c749cf8026005c00a89cea837167c2fa54158d1e229aa07c333045646f299dc7e7042a30b2894d04722511dee301877a934711dc4d1521b886e486a8b5c869267510b6216916aa06342f48184ef980763be2711d0bd1c453d0645a8f40a5ef0eec97b527d93da49f29aec1c526b900be00b802e934721744d1526f834a49ba90fc245243d01561a68054848f1c8c12349e7802e279a17fc6e905fd289e5138eec9373024c4dc4e6780ee399a959c01d256520ce38f8832a49b0efc926454990b2152247fc33311fd4cee3a7933a83fb1c8c0fe5403867a500aa05c62903f5488e2d292229fcf0ec47f3497f8b0225fa961c3bb19e5482637692c2a21702649044ea5837e442a6c5c63b1d4912ae2558d8aa22f0bc488b51bd87b646f2a04c7fd0e89091e41482470ead50064138bcea3a31fd48e853ff8166513a84cc8db21314ea63fe874327521d129fecdff112d4fde3048c24a7e3514458c53eb845e1d129f2c4c5164939367268b52a133180c84c53e3a35a08b49cec2a9054a0cbc137509991ca42629c1c5990e854266149939d21320f4c8d69382a7bb36643e053d7845a3eca8d6c22722a942669ce93d711ca234c84c91ad274a0a4c3058609184a0884515509991ca2cb49eb88d311ca0f1c84c902ca7af23945968b8b11c6234c5ca8b151e622e3a3aec4f50eb90f5e1eb9220a76703841b853ad844e30929d4d3a3274f50b450b87caa7430f84813539d91ca4e72015c3af00554e7646988e3056b2e4c5c48b8b056a2e5274cce9916b1382617680788ef7182c304877b25f23822079c0bf033203ca3e0cc0706e10a4e14988db0f814e4e2fd8b6ca70323945c553098c062db23e0c7c126122e2a3e0c29311a61f0297fc399022e04aa3e0c7c105264bfc3c7937b91ca4e929bcd2d917714db618c826ea6c32edc4128bbea6bf2e6c4128ba0a69f025ca0d534da2662b329a3c5a510314cfea148ba0a6774f3c40e8bb2a64f09a483a52f196ba4bc459e47c18f82234c1495313802a4d82978ce8f16a51f0630187c105264bfc3c692f126254c962de85930be54c4e472940894bf08e45f547c1a5fe4bc414987c114be0f4c7a34a5f8e9608bc11392110aea4d6c4338a5ea6234d8c52d530b898a2d42984c8e505254bfe14988e525fd3ab67568b3aa5ff4bfc5c9495f8026257a97fc29325fe4c164698b94a603060c03c4d3f840e34fa97fd2f125fd3ab67568b34a5ff0ad45c452f983fe010297bd28926814bc64718292a5ab4ff45934d6d9ada2e820bec09700ea1aa42b5817ca5a70e8c58252a3820a0ea41c5528384560bca149c2932506002233fcbf70cfe20149b5528391b22e42407c80f044a1d2a860cba5175a4cec581507d845a)))) (q (q (q (ReplayFast.packedGroup 6 0x2e7237ecb5717ae2e222a4d1ed070d11ce7fa88d70d0e152434388cf10c611cc3148b8b29ae206c5c9926b0dfa2cd2935cb8d147f1c7c3e98c3d1cf228fc596520b8686430a868ca7d17dd4306596884f9712391c58a454990b2535a239c68708e6152442788ca8a93233c431854908e6303e5c58b93171e44f45c68c0f218252bc20790d0a1832e4c5c7913d11492506613822b00f1218e3439450842f250410b46fd975a2e9438f80950132482c8608f5308ee4274305839710c60e7a37dd1cb25291a1e37e86fb0d0e271a8d2c013002a4fb237bc0371be51a1e37b8b690d0e5294a7285490bfa469484c86cf11ae233c2a48b8b140229345488b93165a2e3c316862f09ea03eca1e8cc321b249ac74b92f315f62b7c3f488a10d3a0ec47d254a58dee2da43438549234a0bd43678b8b14022a4458a8b2d06864c32a03c8d7171d4c3644b87230c5a501c31751a58dee46945b4526b815e5292779c7fd1de650228d2c68710b21b3c31684e91d9a4d6a343c8d30dee2da446b868708d21b3ca728b8f0c5e18b45488c7d29c543fe9058b348d0f1bdc5b486871721247625f87f3199d1a1ea72868721fe217446b86fd0df61b3c3178ff10c5a2a4407d84e9261a52ec46784690eee4b7448e935921d22e3c5c68b2d24d62e2248ed4cb123a31cc8d250ffa9ca233c46b85fd0d9e43faa72c5fd16ad1a1e2348686a1ff2e345488ff10c5e18b42748c7d10ba0bd45c791c916862e4c87f8d1f230613bc73c8ffd0ee22b7c34e8b1504720eac0848f2b17dd43fe3bc90fea4d71c646da8d330fb6225c25f834b06861fcc9358ad2a9c703ec5c5943309ee13d411c8c0b073e2c52986c785261952ae5c68b8915f6419456f46878d0e52aaa70cb8b1686344c5b451c9a3922d5aa6fc61516ad53762f28892944b1df4512503f901640faa1ec4772879521e1e4804f290d536e53a905b14e1536657587e315cd32f65cf8cbd17510cb65ba8acd160e2c841d9832ca9af11a446551038f22440aa6acacd21b62ada8f7d42b23de2acaa69c7772935188e31181c7119539a61ed8e68a9a30b8424b54cf960e281c59054cd895e3b0aa65cbb10e322e7aa64cb01160639e45834f4f845e3d3aa63cb69204a2e22a62c3bf07310cd619a8229055153061128744a97f03b41bb54b787aa488239ecb9f160e42fc57542f388d646c2144c333092e0a24179400d8e7a0032a28c469240143fe42e90fe9ba3076c6e853fb975e2e743ec8bbaa763096c780530d84b61daa947c4af0ecd49ae23b93faa45f215487f43cb84ba0f2c94751d9a4d6296a855c7cf0e864b727dbc8550f99151e23a85469d53234c11b4a5387b2294a37cc473240117de42d850d0ecd08de47182368a8f02548454237846e151c0bc81cf23b208dc2a381cf02f21be404a94b32116025404b8865003a3edc855922e8a8f08dca5985470c12182c30188e51d523924385454791b608dca59930d0eea182430586030d0e151ca5b81770dca080c2fb840aa61b08dca5994bd27621b34a28930ca97b172c2e78766a96f005415e840d0d9a0c743c085131d99422e845840c861f0c441878768a8a30c4c18b8768846f239411b53f796ee2c245918de9159d4edea5e8b5e8f271e4c5a9531b85761fec3e34fb7803a006404a845f10ca3eda91fcccf298d39ae5a5881f1691282e7b28ba08ecb14ac38a423791c608da15bc765112508de15b8237088a52cc50588db1c9239ac3ba8781263539aea598e490132025ca5a81ff247e4c6c7358ceea63737545c79139171948fea5993f714fe39ae40d88bb172939262ba885318412fce2e485c51abd282e9b382b7846e0adc22f923e856f52cc15b86090c16180c04793b691371824305823a8d9b52ec6558c170ed1138e18e8864846f238c11b423b8082010c3b642378c0652cc46d860b046e08ec2718a0b0bee1a0420345318a124862271c09911361dd4a5a84e3291e1d143a181ff0b420b1c36644e390a63b8c786850d17e508ee11b94b311b6226c3059451291e08ec271801d0a621e0428985f71f6e101418b88648a6352cc9178865062e4c6a271d45129660ade30586090a8d08ee3ba87450e86529c25485a1008647fc7354237a966182c46d8237298a18242a3853104761a340b982b70f021424a5a8c1d25f238d4724840f171a51ec5cf8bb715d6419458342b791b6204427185f71c6a101415b80790b4e170c2df87708bef2e4c207947a847702642e494b90ad617146af878323fe08ec3b845318c12182ca598775296a4be471a94b70e92136c8ff423791b6182ca59860928a2151ca5f88110bee1e04a53922f0eca219418893df062e52ac202868b084647fc2128531046e38261ee82a68bef236ca2894bf1022182430585f70a263822a5fd4b30c12182ca28854711b61dd49178865062e10142078b8f171a39e45c954518c1652cca2f94c1276f1824a59935b00862fcc94e93b7297d282e7448a0b28a1531e7b38b48a98b182c42986091dc6024aa61c017002a010c94e54a78eda1d9c18d88649c1352cc2a384e31f6e2194a5594a727be05cc34584050b4e3822a60cee310aa005294ed29d286152fe289943110aa271aa5ec81f16b93dee7bd8b94a45f1da4130820305ca48ba7dbc7712862080c1724a0b8d62282c5fb86b317ba0aec7db453b913a) (ReplayFast.packedGroup 6 0x12bc03c8cd30bd216742cf8713080e4e9c4598b930a6e1502641cc9f028a0f6c0278c831cb6540c6708fa10a0e1404a7d8019022609bc24a82a699c30514a818c9f07b6013c19791bd054e087c12c863d29ed320e64f814507b6013c07680e101d204f46419363072a155428085031f4204b419794849907007410f91ad19060054a7d850723850e569b184cf249201e41998394993f05141ed804f0f0a544c64f8fa10a12540c2ab80e10b8632cc657812c993f1e141ed804f2572051408881cb03b6023c72d850501d2155c2aa859b09cb49248c38078828b0f6c027865f0cb233843c292b909ca025c0a2840f0872543a272c04f07b633843c29513193e050c32786590cbe198c7d0850924664924272950906ed13963c295131f42142486e8d09025a006c67984e50aa61794474523399c21e1402792332a09544e12d832f054d543e088808f0c1254420a2c14319c21e141ed804f257205141bb8cab1f4204440e5808f092e1414a84c2870ed9541628493c38bba154a919cce10f0a0f6c02792b92a09437686e93c2993f33843c2814307b6327ca848376a1bb136c6dc4c9f99c21e141ed804f2572196432f8207045a327c207843924660cbc14390dca46700343c282a704b648cc23581cd11ae328ca8792eea46749746774c9f8286327a86ed2331f42044486e808e99c30f6c0a1837119c2003432c865f081e10e4a88cb932a1f14dc453550d971622943308b9eaa1312348de4ce1809e0f6c0a1950b0cbe3384a84837708720ad2a85d07d0f224f8aa84c3db0cbe050c670822d19e60ad2670c14507b6013c19b8797237646f40ff839519c24922a83c3db19e5338611681430cbe0f6c0278cf3056a1e5c2f58ce1043e154ca82c4cf018b031401f439599560a9c24b839504dd32ae04c8095065e0a9c6558496aa070f6c0278e5b0aae15540f0859b2a034924957807899c30f6c0279501022a141c2818119007e33847d0550187b6013ca8082a7237a07fca7b8e8d022609647d0850129f553de1378099012a53daa80c4e901f65402a75cdb529d5540619b83db19e652dca7fc63129fb51045bb54fb807e04b4a7cc21f04aa0a92a7bc51729eb006c09654f39b2e2ee2a78c1cb08f553be08894ed83b62052a72ce1f04ba46faa71c3b30682466a681cccf0e32340aa6ac7770e8553161e98ede924f0dc48ac80ef05de01e20f6c1ed05f20b5449349ef93de185aa2fc775296a179aa28cb0b21b62bba462c8c3118a07428ebd1d7262745e45db51d78d9e00348eb88e1262506be96f8ace835b06bc0d68388a6272efc6b18bb0a6171b3c6b152f3801a2e528ebc00d0d9e2e546b18b8ca2370f54a17510f9d7e2eca860cb6526162e82431c86316c115362f1854ca10f005c9894fc1a1d63b9c4394f5390b23d4a773c58f0b22184a48ec779210d1f6e3e987db123a3aca006c8d9001927fe00b8013002a27fa44dd1ad1135383e2ec8872947f0c8c48a4a279e2a383c43946878fd2446a28ac22728cd00364698603001911ce5b18b5f1b2e2d62179c7730ecd0a4e1bc8ee6801b2e4400682f3221e119c343800d147e233c1798857221e121c2428a27052615d42398fc123ae14543e687cf241a46b474b4fc1947e289c86044738d0e0a4c2398857221e11142ba8ba916722c841a193d915d6475c3e68a171ef20a82513c687001a28fc46782f30aea215c04b85fd08e6328c74488d7088a475c3e687cf232612142418489142e3de49068fc100f21da48fc8f010032289c3328e9f025a3d1c0ac8e01162a2da45ff94d515650bce2fe88cf147e11cc179846716ae2e4c4e394c525e63a5c14c8afb114234447468ac085e72da42fe800d147e233c5c9868708e60bcc5ab8b8b11ae28045268a91165a2c544e38b8f068606ac44b87210e460fdc1c7882928a10fde82383f722510e3e1a18c031e725144476824b088e041c1c750c1a1822e2a89dc82929c50bce651885105e5303e1018266947f1184006945f08e6443c4e3400d9722233c006913b181e2e2c34388d708ce232c40d8b93171a28fc5c752959bfe1d5c5c5513b801a303c6f64df7a37a07fc1374deda52a2e32607d407119e00342308869181d003646b8b8f001a1a1c852885b29e211cc6f684670bfa2e344e394c50fa63a5a6f6c37929de37b2006c8d7171e5394a78800d227637da952c779296d44ee5008a4d15222da45968b15171a0d0c6d38b8922760e841d5938315bd44ee3e98343112e229439287270832105c68f869b1e5e112489d4df791ae37da8d2cb11074e2bda6fbcb2d171a2bec9528b8e801b53c434384731bee216c006842329da271a006c46111ae0034a79513d963a0e9c5814da1802e4692006c4730d0e271c5c78179227a368400654f3962a2e345c48afb0e320fb2a78c8cf172553be233817929da422c1318e0ca7071de49104f2f921634844799451020e3f122bdc16907f100369c1868d0af600342cc8f2f211553161dd94c50ef553b60bc8475080d53ae6ff90fea9d30b8c16354e7845a0f541b7529597161c7c94a54e384961982950cbc504ba535c9508c22a9af097478054c5822e5312a52c7d7064a21d2a28c91511da041c4ef53ed8686369a94acb2d1a722c52935c03b006e47b63188a449feb13146178617040e03248a54bd784ae52d2431cb4d098a)) (q (ReplayFast.packedGroup 6 0x484496e8879171d0c563cc822900f200bc1ed804f0f0a4ae423f950701c2284c28284cf0aa508a60178785110d00be3cc81150c9e196432f866302220f6c027802f0872237c2578791062a540403c80e1029208a447f8aab09ca3ecc9b6431587b633cc23e843907b6052423d832f21b2125c18c831d062a1174234829f1dd6081c90b850088f703845558a13029211f421c83db09ce09bc23d88cf0e061bd4654829f0302121c0e846f588fa233c775809710ce081c14b849708be14045ee85398ade1f12280d10f29d62e5c9af933e88f70384555814900ee10e41ed817f282e0a5c24b80c90872233c23d811f0dea082c7ad44e7a7a60a3463244af805e1e6408a8659009e12bc19980792a0e03845558a1308fe133c2588552895f00bc1ed8cf30f3246f41148079043e0f6c02782a7005e10e408a80e102924be46558705066911fe21c859d0b3e22ca19ac4cf002e14049e1402f822a196432f83db009e00bc27483352a1612bc19b847f23750cd608a802f0a5a14e427486590cbe198c1ed804f01c2052419a8bc109ce087c1b580430a02005c38282a7066e338400688e88e0b0a1c382826e89cf197c1ed804f054a11fe11c8b8b19762e22017d11b022a314c07087990e1600bc04c86590cbe198c08883db009e11fc27382a7025646f40ff8cc3059223a2629c7990e1600bc04c81150cb2197c331811107b6013ca85881508fe139c095848918e51e6608883db01d2078440a470b87b650bc088804f07b6076c0a88095022a196432f866308fe139c8de812b06d61c162328dd089cf0cdc257cce1001a0ad2095c3db009e37dc153402f822a196432f866307b6013c01780e10026542ca80832f025611fe3cb84e682570a9c84e812b0bd6224c2d185528257182c670402f809e0f6c38281150cc612bc095800d08fa0b2419a8f3318a600ba19ac111009e0f6c0a8832f19560dac8de412b822a196432f90dd009e0f6c38281150cb2197c08882c919c208b49f191bd21b24f4c23f812a85930f6c0278335059201e2257c04f07b61c1408a86590cbe0524a859501095e33843cb82c8895f198c006847d05924d6c01742c987b6013c19b85eb2376154c2678040822b04441ed804f02ae33dc2578e6901da03840ed811505921c2c382879919063ddc7258ebd08fa327a7bbcc830e16044473481db009e0f6c0ab80ed0f0a4a94a8980172385392e86e8c9fa11a1554962859b066a01e2641c111009e0f6c0ab80e11cd2076c38587050962010a3ccc6410a063a9a385cc83022a013c1ed811102ae038407680c9095e33dc3cc800d1d7a11f43858c9f066601e42ee8559096a136c9ce4c9f990604440278cf707b6055c0768ebd08fa0a9c8de81ff26cd320e257804f0f0a14242ab85dd00f2221e114833323791e6608a8111009e0f6c0ab80e101da33dc86e870b296e3382385c3db009e0cdc2f282a7237a155c0ff850100810b2608a8111009e0f6c0ab80ed19ee0b2477287910f2e1e143cc84e788fa3382164c04f07b6044473481db0e0a33dc16484e68e0b087c7bb801489cf013c1ed811102ae038467b8a2a859318140a2c705001a1c2a08ac1150222013c1ed815701c203b42578aab0962284a08ac04f07b604440ab80e101da12bc5558a13087233dc08a888700f1045626785550aa21e5c2ee941b0b3a22ca088c145022217ec08a84af05922aac302803e85930b24088811507b6139a35dc119023604541ed8605007e087c7bb903d08f5139e30284831e1e00fa257c3db01d20e560f08e5a8593044408c8115028a0f6c02782c90c0a00fc10f8f771f42141c2a885dd1fc10b2608881190236045464f83db009e0b2409e81e1072a3e84a8084cf007e087c7bb4395813248ac00e84cf04de23fc03c42c9822217ec1ca8791127e4d442738799193e04643cb814507b6013c72d80e909ca01dc2679363043e3ddc7d082c911d21bac64142c991b21bfc93885d1207a0dbc96e82c91036103c10282392a19044664f83950f2e1e440a283db009e044408b8113095e1aec06480e9027a392c91692ed246612d446c939d8c2e3a62976c5e30bd23e8423184e4a467013c1ed8145072a044408984af0d7603a409e8e4b245a1e5c3c88c9f01f6154427492329c9710e455593d326c608a414b8079092e133c94485011c9548b62578c9f072a1e6423e90dd8f2e1e4467046bb822212bc64f83950f3211f43cb8791028a0f6c72d92c303ce3382257c3db095d04461ed8111095f03b49164111993e0e543cc847d0f2e1e440a283db009e04448be81e7027a33cc670447d801a0022088c3950f221e5c64f814501f60f6c02780970222072c0ed8e5b019203a4272807708fa13a429a8517095e43748e586bb24672364a7f51cb84162d5a86ec1cb039a1c543898ce10872125c14b92ec88fb072c27287970f2243749b184cf0aa217a42ce859f0b261c4c23e8ce0a1bb072c27281cd0f221e5c00e8aab190643742a891cb0b3a1c4c67050dd9556007449f8cfd0e2643748e2c40f2a21437610f92ec99c32e3c5c98b890a6e365a641c5e90aa233f438a4aab843e10e49764395993e05141ed804f1906025c08c811703b64f8c5558395003a47121cac14507b6320c0ed8e5b01d22aac08c8c9f022e013c9f18097211a07140e59363072a4e742aa822906d6) (ReplayFast.packedGroup 6 0x25ec0198a6f075609146058be1112a0cec1a18347068a35dc7ec89b710765124847803d11e636bc2298101071900f65378be100121e7c12288950eb213d401e4be1a4563ed4004879f138e4a3453783ab002e005400989af12f600cc44b93d908a22f8401e4c0b999a20e42da875a97c344343d48f931b5d29be00b8013002a28bc004879f138e4a347d08f3325ee3f6490386b79e8226da11dc017002600541a189b70d6e3f64006823b0846424a509c017002a004c50949c791b2271a0afc15f289d27ee12283ab0eae22541c5838703721c843ad903508020414083909111da3fa42ed49eb8cee161445149e793421644690869f05ba34ea151c6d31dde18b42508566801300244e3423b802e005400986b706863f6463a89b6807b17ec93a40099efa002493a803d139e005c00a801313ce46d415189fb04761de44e08c89002e00540098ea70c86180c51988e1151e13144c891c693cf0a8c004927524563ed441288b50e9e21a41388017002a004c4d7897b1b0622ec36784451d4e515c325864321a6423c51983ad18062f644db88e1238e3bdc837868718be3f6419d88131af641148a2403d802a005c0098043007a3e8479986490c821b3c9048c43236a279c6c1801e93cf17bc3cb8556859730e468984f31b561b54605400980120a8e46c928c8013005400b8013224a002428c88b5002a005c00980431e66227c15182cb0f0a1dac40d88b90dba1b6c4f388e710c9279e00b80150026270402189af00663ccc4f5801f13ce365c43988750b1217648278be08597239c77b42a380120a8c5378d351f2646d2151c791002a005c009804313fe443c36989b50bfa28cc1518321066e0b2c00f4d35801229bc8da8d35151e1b4c6c18f7d91ce421a69ad1b50f22146445a8017002a004c4d7897b0bfa28cc1518321066e0ccc00f8867104a1a1c43d8c7f10ea176403c87eb1332060c5f64a6f80121e449024009802a005c00980431e66273c0048d3511c2471c91686dd0db64a6c00a80170026010c01e8f33138229bc95f89eb079e27fc6818fd894df09c47d08017002a004c4f388a514de28bc93987471ef929be4f388a5002e005400989c1003e365c0ca89af0066429c5e78915131e255c537869f00ca175c80f4a6f93ce229400b80150026270400f8d97032a460c53749eb8efe27aa537c017002a004c4e089af12f600cc00f89e7214e22945378f66a45b004c00a8017008622e46d6c81b286134d63698015002e004c02189af12f600cc7998c99192a22e485484450372206c18494570ed62f3c86987791a6a2702004c9cf236a00240358a8e8013273c8da922b116a005c00a8013007a3ccc004922d210e0cdc15383c307b6434c6d6908ea45b3e4c27989af12f600cc4128d831b563ce445d86dd18161114a2b8a2e8547005c00a8013007a3ccc15382a307420f3c1e183db040e3f64869908f067635ea915c8e5138d48563698d82a40f116c1cf52058026530a8ecc4670739446e07581e302a53a8e2f48ea2a21f3ccc73888b9236a206c3b550dd8eee1daa86ccea124e93f8600b801325ed3f4e2798cbe9e87192428586409817041c605875b0eb220a47a14e758d6a39d27d9c0d30c293dde20791469db3498c24b4ec18a1635fc7e985c3294d392e7868e31a42a1db26fbc0510ab126f65e2850f04ba1de4a5a94d7240e08ec70d920528f91fc62d08375279a189436241af876a06ba3d5c61516c911ee546800d15590f2e8a388a30c260b7c0c8858f1a4223e40338925130626f43d587f101b20d4c1e5847b112d1fc600380b52186132a3d5c6130b1e131425b87f10796036405a80b3112e1eac92543cb8c26163c7b583cb11d9338600380b3249619d464fc5b10acd0fc694794b907e1320e52d80bd23b131962e3828898a71824305823b04ae3b425e0c01d1da12a1e5ab86fd0c2528ae76c8b2091ff3b045df488996f62e143ec8b7e910f416440ac6170f332d3c2628b9e89e3091427888270eb51c2e12c8a868e0b228c4538585030e48da381cb35165e32fc59846fba82601e204ec7e501391bd608d93388a7b2c8c5d5824515451406117807889cf097462144cf89da13c45e944af8a6e2e4a23fc53d1d3d11ee85d87250fe10f2e83b833f20561fc218ac66d0c190b263c183ca856f282c99f4289839a0512143c8fb131618bc3168df3000e13ea11ac61716c908a66598bc508ca305a0a4c50509a6154a08ac079191638c2088c04f07b6544c0178337257e46f479981db022201cc17782e305da0a246d881cb0cb2054406080f68223013c017833707b64afc8de8257022201e411a811525f2141426985531112535208ac3db01be53ba088c07500ee17ac11a84db10160adc2a9402f87b6013c0888799005e1e14a8992b9045201e408a8337257e46f40a48f3303b6054407082c90a0a4be20a4c5eb2a0a21242d18892822b04441ed811501c2205424783db276604563cc822900f200bc1ed804f0f0a4ae408a865f050e05242828a2a850f133c51541498f3208a403c802f07b6013c3c292b92a26045432f811114560cd4a76811502921e641148079009e00bc3c285530b3e174c32c865f1b721bec18a83db2a26198c19a87670eda206c23d836b050e125c23588e888f7045418a865f045200bc1ed804f0f0a4ae48de8ca90642))) (q (q (ReplayFast.packedGroup 6 0x423c0a1860518a612c4775876d04b6242400f8c9082871efc05e80e901c22aac04786050f7e10e446d80bd079e233c47080e9191603845558143011e423c017860906de3bac14b84971d4a101c648429184b60a446e8800882870384047908f079e12241b7802f079e0a6c0a181590c0a19920a1c3cf0286072c35d917ca11f49cc93d8f91023611149b3908ea1272ef45b990a91705423e77592faa10f1da4a5a8864a0772b3c1d68b2299234b9475f90c0817b02f43038439079e0dbc10f86a18c0a023a05ecc9124e649ec96180bd0d41324646787bf11c210e41e790b306e203cc648501f8c163b16304808e99233bac76288bd088a32449bb844b16293fa658e8fe1875a2b227eccfd910ea10ca7ecc87517713b165678b231aca2dda3dfc3cf0c021efc21c8ec506dd3ed640f8bb49efb2dec5bf8db517011efe04985a30c0236e41e78f7d0122095c10f9189040a3e8440887bf0ed21e1402991049f431dfc19b82a09f234a2493d4f7d879e3cce1b8836f01ce3b1610f80918bfe023e047809081270f3c76f92490df50246049809100113a865228a8913f22dd45bb8b2916e202245b34dad914648c45ba4da190821fe44498d798b261f12621c1e70cbe39a260bc25d0efe3e425f0cb650d262e1a55ccb610d262e0a547c84b10920022519c6d3170906ce7ee81b3179d28be53a8e15146216a48e88b03214e24542ba89e510a617f457a83f728b62bc250dc5091d8900ae55e8adb167e2d4c0158b6a942722e45de49ff85c20ce24e7cba5163a35e457349c796520d0c58849c1877e3c624dec34310e621d42ea8e61259243845e749b983fe099a4dac76f135f126c30b497ba9ae26f412e8bc5182e072c1cd495f806e00e45518a348f3f22e418488bc8d6f1e44662463396463844588447988f2002211dc4c51571010e1e08370806712b43a1401f885e49048b240179dca4b12009ced109621db2004c015002e004c35b823b12be00f48da80170c664a34009801500864a743bb89cf2862206c4da801f001a2a3c79991b913fe00243cf89af12f600cc7d087d31b4221cc45281950d2616242ea8a332032074c2fd8bed064649d45e786d50c5e04240818a2f211e0f148ec423b8c664a3400a8013002e26d400f800d151e010c01e91b51e6646e44ff80090f3e3e8438c87d120ca1cdc7ec82071426471c6f386931466225c661823b21a526d631988d7251918ce50991c7116a00243cf8633136a27fc9b4895f007a46d400a80170026010c98e929c936f1a6c3ef88a2936b18cc4db922b1f6a284c8e3803d236a005c00a8013135e25ec0198fa11e66286c45d88b9037a310c8d884511082007c82289b51b5a07ec5e78a331ba61a1c5f649b59426471c31980150026005c01e91b52362210400f90451e66286c45d8fa1136e310c22888b9037a11144d780331c221b6c4da8bcf1f7626bc4bd857f0bfa2fb46e98a328c672f8450991c7138e206c45c80131fb2005400b84451372434c2298451136e0f9445a803d236a00243cf89af12f600cc4e0884117b6007c80c8dad179e25ac750841f0c662fb2750c017002a004c0c1817f0bfa35cc5194dad802e005400986db0dae43624e0c0131fb2005400b89b907ca00f48da80090f3e010c4d7897b13fe219485a87730efa27044e78d471bce333c38c8d4f032a084488849b780121e7c00b8015002626dc5f084451e82112c7ec89b9145d2f8600b8013002a00f48da80431b5a22ea537c36306be064416f91209437206c4e3c013002e005401e91b5008650c24bac047065100f60098017002a00f435bca13143500f64e3928d00121e7c9158fb5002e0054009803d136e1adc9e48fe1145d00f64ba8015002e004c01e8a3324563ed4004879f138e4a344d7897b006629bc45d88bd194a20ec5f083ab048a4f641c68895068e0d1484f83830376126c84888fb0c2626c469ac6930dbd29be00a801700263e847998c43138e4a3453788b91076005400b8013135e25ec69a862f07024c3269ad22b1f6a00243cf8a6f002e0054009824507560f944ba803d24ea34d4004879f138e4a3400a8017002634f41228759117220ec66689af12f600cc44b909f09423bbc7504d35946625ec01988950e461c841c588f3016241647504a6f92ea005400b8013007a28cc9158fb500121e7c4e3928d135e25ec01988b7037a40d45378be1075609146bb89fb1816225439088fb071623cc4d880b120b21b7a5f0c017002a004c7d08f33188529be9158fb500121e7c4e3928d206a11144ba8981002a005c009803d146625ec0198fa11e6643dc12184510eae28bc39089b9207623cc7ec908f0d12033c7b585db0c2e1a6c02384ca92eb005400b8013007a28cc9158fb500121e7c4e3928d135e25ec0198fa11e662f847ec83b11ba61adc1f28a6f1a6a22e40de89750486114417d8a2f04fe40ec107908f12163bde34d8d1a92eb25d46d784551d4f09146054d35938e4a3400a801700262f8435b8a6f135e00cc7d08f33107220ec6d784531887481c51746b79fb200243cf8017002a004c35b4be194de271c94680090f3e005c00a8013135e00cc22289b921a609142288453181636ba537c9c7251a005c00a8013135e00cc45d88bd194a20ec6d786dd0db2436201ed22b1f6a00243cf89c7251a005c00a8013135e) (ReplayFast.packedGroup 6 0x1ffc3e786030cba0bfc3e682ab142e3de43b280970b521b94346815d10be065c5f187710ed23c0453f84e90b7e11fc9c893c726f21c547eb926b0cd218c407d8bc3114a1a1c316815103760f147009451280a429c5178411083643423b2c01d0bcd0bfe80f885305fe005232ec2bf1f6d182e3058ec50cba4adc7ce816d0bfa52cc3ba868b2456214c92294b48cbb20049538f9d0bfa180ca59877526b61a342ba87bd07e234c478693390cba07fc00a874903b21d929adc6e90dca1a14915d22b11ba3eda99cc01d04c2517a968c5fd1d514ade7ce8173203e4b44882522d83ce197c38a521f8012214c6774cf18c9233c200fc1a50d7a1abc07382e3003d47de95b92b49a8b0eac4fd921f1a8a042444a87a91f2a04a46d7515f8f7e2472665c3df19950f2e1e58614900b089c35046bf8bfe1afc35e880526d60ae48ec857887b33a7c8af83d90cb6364c0e086010bf604b27bfc0ed27793c6632d889c9c1307fc1354c878236465c78c8c8700e1110622083709bab23945c74c1d886e125a5ebc50b1aba1a823c1cb8b1efe2e52322c645245914ee547876a846f17f411b43e18cb60f8489b42378a7652cc8fb94b30a76403447188e52966003446d82370f062f5c6ea47838f0609743048ed097af2c547bd8bd9165914ee471860b0c1252cc3c1800d011e2f5c12b8c1d0ed221941888e0907ba14ea704c00d29661e0c5eb82570ed2219418880531c11489e7bd8bd88a1f143c3b346f5863209b2303c6f526ce19442fd86030c0e1814350936d0e9e236c1ef88d311ca238c66582b515f64d6c74f902d26824ce45968119244e0b0c004826d040a1cfc8ec46f5a6ce1a841e686f518763a7a37ac6510bf6181c1e686f4a6db4d9c2fd860311b60f7c47188e5095e2e4c6658b8f17161dd46cb8b88a6cf23942fd8b5715f62b0406a860311b612bc30a535b8f1e4ac2913c2bd08ba10349138404a6a352c45675341962a47ec5c653278d4223748e8485790ae2164004531d8c0e181431c870128751f465c48b8d0fa22e3a97dcb0325f62bf298ac5c70f893b868cf86a08ac315847704c939ada324a898d1311561381e7038008a5ab4b545b2402b80562bda08ecae515ae4c5456d403f823a00fa986c42f2296102c05f8199003d4bee579911f15e9264e2d882ad12aa264c04386d912fd4be63c494709de7229c33a840f02ba102231bc48d112510fe57287d915c1044e56f8ad107423bb41d988e115d6239c46c8aed08222b547798ab103ce0b84207842523fe109c7469251072e044c97c817f254e0e5c11c8f1915b6226497d85df0dca17f438a901f0c12197c0ff843f04c63094571863715c14bee3049340a5f31034101831304d2422c1c98dac85c3125c97b82e108094bde19c830d08093bce233845b15da104456a41f78e46225c0fb8758847708ec55d47f18ffa3f9477987f09c6338c43b34db787aa36da092c3a917f5005e00b92c50c82025c0924d7f8c9a1e346bf850b1ff6170c96252ed803a4eb2972c74309aa01e2019c1130066023a96dc0e9077e0dc23f8c7f111654a967268630a53f039404746f38a564b6a378c6f10de54a760798370a51f03ec85452758a020dba8fbc78323ed1bce37980088b97172c0e68008a4830ef48df927aa4670f2494f461d84421d2430e922d87ba227206ec139027602c406e50b1a96a1db4768936f2951211600e801925f21d843a248439086211400445cd8032357485885cd10c9120606a87e70c2e03541d984810e66538c1b381952145481e38b871d049d12f63b784bd17d9481636181a8a3b31f1c2e487ca98bb214c62e51d18c0a180c8e3c7c70f9a16642bc46a18c0e1a828dac48507a6122c1ef8fe3080d46c61e18cb4a2bf196c1ec80ed02ad453632d83df113945165a58b4f168a41bc5a3512597fa2e6a890c7010011332619d94888c6f41bc9838cba83d30f048d6822d03d201c46648637024d07a61e08071012a072c99341a1834207a2887d0590c26460c06980cd22994416161840aa20720ec22688baa1c32c547588b2c807b11ac234803ca1b318042ff808f21a7137488150b58dde457a767c2611d9e1da2787c1c10e2938163a28743045e137c03c4dd1959e207c56342678012099c0bb4dada50a1f14008856d001120563bb881495570bbc1194815a97a52ea219c43317711aee4518bbe852f2ff45ab4295914a2e4a146c041081e1efc01780bd02863e741464291a17a2812146c7cf051a229440a428d8f9e0a340648393169e2e7c7b3820725c50a364528b6280830f3c90780e100823c3c047404189620f3c0208853051a0dba020d20f01c203243df802f017a050c7ce83cf0f9e0a5c3b387710f06096c12b829500820a440048db10c12111422f846b11d2192c40a86bb15562a1452089f516be2d540448b269557205430b8dad0d2638145bd4815902a2d8a14bd20f0f7e02f40a18f9d0f9e206c428885500120f3c1b781db01c200bc1e78207043e023c3048297092e11145558dd0852f0a5ca8450b388be1012847c85310aa0022146c767051a1dc2752c45f001137465a78b9f1ece2d8a648c6d316e92aae45d86bb970e0a6e5b290c11321050e03a8073086e03a49638818817b02f446f81431006201496f4143879e10e41b888e1119e02f401787bf01d203846458aab011e)) (q (ReplayFast.packedGroup 6 0x161e2f185070a9d0bfe52585fb0ffa2e4c3fe87f505fe2eec5258ba911b219743fa87fd26c22efc00a8f9d03ca2d8c5db8b851552299450c81830f9e111461f8acd1b061b6436b887310ea0c848278bcf0b0e2fb419282d505ae2bac6728b07076634ea672c3cf1839161e34885870c2530fe22287f50ffa4d845df80151f3a07945b18629176e2e145548a651432060c3e7864b187e2d3c6c186cf0db21b5c43988750ba60c8482787151bbe445c16a82d721f6125c1e894ce987f1ff45df84451f3a07943fa87ff187e4fbc629d1ff0cf530fe3258d7502364934928804f2721292e3fe8b75002a2e145d48c3f0fea292c5db4c3f8ffa2e4a5f1c3c51c0d2f2e04c8095028a3d4a525d21514951ae607586b919c9292e46c8bbe8c3b013c5e544938daa444a17fc7fd11ca2e4c3e787fd002a0bfc2494601a9162d8a17fc0e50f1e18042ff861d011d065e1ee8e5681cb1fd43ff8f9d11a60bfc072880111ca4e941e3845b04a247fc0cb92f7092d28be77588b889272394249489b8192416242fc8d30ecb23945ca467b9cca1a8217fc8e505fd0e8e45f8b6485ff0bfc3fe80e50cf62c1c5d48b2107462baa33dc8d30ffa0bfc00a87cf172a403c249c4af11450f5e52584930916239490242ff8fea3e7447288d3002a060c3fe87cf17262e5456f8dd516f229345008a9117162c54228845311461a5c17f8bed1f362f3a17fc325216d081600e851683d311c47714125844e0812072c8d301c90246300809081cb03943ff91570ffa00544008f9d0fea1f3ca6283d306e2217c4728407088a12bc9a986ba81cb3e74a6287fd002a20047ce87ff0f9e0f5c1e98f47227e492496f88e506e212bc07281e911462efc59c8ba915d62b349f78b21068604920ecd2cb16b5005600a867b03b219ec17f87538eea0f4c44d467b8fea005400687fd11d119765df936111750bfe3fe8015256e1f3c17f460b87ba44da27bcd9b16110bfe5968afb21b62e4a0a7c00d002a4adc9d282ff029e1ff400a88010ffe432457d860b09ee2eea305c015256e1f3c33d452ba45e487a27bc60320f2314a17fc00d002a1ff43fa8dda829f00343fe87f5002a376c0a741d98bfa3af20a7c5fd002a4adc84c40158bfa182c00a847d0ffa1fd495b88010ffe1f3c0a781d9176e2ed459a82ff21b62c0a17fc3a105fe488457342ff876a4b7c56441d98c06182c00680150ffa4adc0ec8bbb14c22ef459b8b61174e2dcc6c1905d09ed07660a786030c16003400a847d0ffa4adc7ce818310021ffc0ec8b3116b62ea45d58b6d14122a6452a8c990a55076633687cf05fe49ac0ec42ff8742003459d8bbf21b62c240d7922115d907661d081830f9e209417f8aa916722d8c5ba8f931b06076436e898f10e621d445d905d17b243ac190844503ca23ec3518c1d133e18548998b070bb2033c6f98daa85ff20940c187cf114a0bfc4f68a7d164e1a1c6c1887310ea34b445d42ff8f9e228c412904705fe11fe2c4887285ff20940c187cf197240545f681d990e6417445c8a031175053e301800d002a1ff43fa92b70cda3e740c187cf029e00e417f81d908fe2dd44fc8b7715122db4594882511723c5434390471e0a22ea0eccb2716c62d944fa8a8503b22d6a23fc7cf0fea1ff47ce8183001a4adc00a8603029e00e417f866d08fd13de5528a15001a2ef436e86db122a0fda23fcc7d08fe2cec5df847b17561a1c82383f717da26a44cc84f71e2a1b840dd86311b56197227bc62d1a2613dc32ec7531c1d11fe63e8039193211fc5988ba9153214ae82e8687208e3c8c7828e1288ff326463e8039104a31846c190151f8221cc43a81bd060a24546d789971a4231342ec8325080213cc0fb824c85ff284417f414f8c06003400a87fd0fea4adc7ce81830f9e053c5088a5d05ff2a845db8bb916be2e9459a88a51146105c34d8d2122062dc464c8f051c2624520b8c171011d053e00a814f16b600543fe8ba9256e2cc47ce81830d0e411c5048a9914aa00345d5905d05fe20ac224cf231e0a22f436e930885ff282454c8a55001a2eac45c88bb1e0a180c36d8b6c829f1ff400692b70cda3e740c187cf029e2c9c5b18b6513ea2a140ecc82510e6228c8239068829f00343fe92b71f3a060c3e7814f13da29f459c8b3b104a22e4452868710ea1d6c45d82d7209e41ca0a7c7cf0fea1ff47ce81830cda003495b814f10021ffc0ec82ff21b6112458442ff904a0bfc45d444987764b7c3bd42ff801a1f3c3fa87fd0cda07647ce818305fd111e8d6929f06e10bfe2268825117221cc0528687208e1d6c63e907283b32efc5328aa926c221cc45c8f150eb622ec82e844f20da245487584f320c1053e0a781d9177e2c849f78ee883b30764534847b143a2c8c1a183870892111c1fb8915104e21cc2d5875a83b320947ec88b90146413c34390470eb622ec5ec89e920e5053e4f68a7d16722cec41288b91fb2413c45286870eb630fc45d4015a03e0bfc2ba87bd029e180c00a82610ec9053e17f87bd0aea17f480f801d0c16200495392b7001a3e743ff87fd0fea1f3c0b681d90dd2180c2f3823904ae07fc9298263029e30943a487670a5614b438a414f8eee17cc38a866925be4e449cf8e011dda2294207945103520e1c0a78da485ff17f480f80190ffa1fd4006860b10024a9c95b8f9d0306) (q (ReplayFast.packedGroup 6 0x31ec2998e4b0a0a14b490c94d48a671e341e99155045e239463d804329aa14c4299941b10a63c32021c78d07a646b426d84d3249201e494f804287af1e349fe900d07ae0f1c5eb88e5178e32d49e691b30ffe09421ebd00d11b61e3400b90671dba4f343068f9d1e36392c269852d02de31ec8da83d6a7fb1e3407293cc9d831e3476053fb96fe1a4c5ae4515802a145480f53e78bd24f8e26d85589c7338e45a953d382de101a9e6c7450e86290c26d84d30b914db67328090a6232a9c6414c8587a611946429203262132161e9839b00e207fc6425311824e4c429a0cd9b1db948663ff8f9d249230d694f934887830f0461a80c0a32302441618bf5220917263e387cb0b9215e2236c40508de11b4004470d813202543864e0fa6822e2a1eed47507b9293e762874887bb293c1ee805126d92f4e08180ff17a514c61e392190a6214148df86e7072e0e6470780089e333c648fc46f9813202540a286f89e3313748c88090879b0f3478c4549916a15229e2ccb523664a4a9e1c4e91b914ef65c0881f16fd4ece469854991ca3dea224d16b175502b6006928b2946365c82387e30a920a4445290db2932103c20c91e327662eac415905d077611242c680ad0e7511260068bab14aa2a6422453b3993a4d861039328a5174d845d44549868604a41bc800d0cda365c82387e30522229486d84190a922a6452a8bab284a3c44415910d1e462f3c8368d17020e3e022a4c34320de3274413871714d22ab468b8bed12164b244a18548a277528ca4c933f086640545ec8a1d177e2eac6cb90470fc61c5c89d8d1710ea22946bb928a8e073abc5ec8702a75b2c549138b94a73b1dd43a1537790821f1a820c81f22c50bae20d9041210509668df8009230e09641754e9587a23a52275c0db000a4ffa098c4eb093e3f0c0988524a6df1b4436a8daea6db13743c686570ab215542df90d0a6d74b4476e4cdda4ce33746de536784723172731cbb71cc62ec29adca4b10cd4d4e4149400a6732c4c3498b0ea4d30c749f340c194b63f44060926922b9443e349910ea6132afc06a8b54a06f17ec5818afd0fc62bd445f9036a5ef3b7445a906682af03844e68156a5631a3c38a475986864ff2183c759060e1d52947c3bf21294a260718156a4a70f0c61dcc3b0d41448637f9120a43f1a644784e9da43e3a72915c45f02f2101a910c1870ce9487e47394789f9304147e44a9f888a2a7c85452059c361a828a0cd5f0d41286e4248a1aa27f036c7f3502b8efa2f5a7d0c465246535b602992be87971a4c1e54bc7a05a3b72515c8e71d3923fe1a2902a9113087c7d047d9978e1a82243c7e10fb2524221fd2dd074244fc910843f2282487c9fd83ab145635b424389c118e60e5c90280fb04c6235c47f90a9203e2222243d221087e487c9fd83ab145645046b6928925ba44fc7468a8f07421f3c47384830912121c84a925324561df4a6e522ba4563a7c332815b01921bf430b5253a44244fc8a0843f243e4fec1d58a2b1ada38be8cb82630d4135b68a09221087e487c9fd83ab145644fc1d08c8725ba235c91092051bfe45041a688ff251e48ac65c926b193238a495888a121d2184c929858f17322a545cb8d6d246e38bc43652b1a5624b72947d221240a487c9fd88ff074244fc8a0843f075628ac7bf9095086a02ac2fe839b251e2222958c8e728f5494e3ec87ef153a38145d14e298dba38a2902cb6f0fb22daa8a0d221087e4b748a09204a4572d743ec8b58a2830ec48a05221911e4b728dfc46308ca002289fd1bf227e10fc1da93fb243f238c96e5205a8fe2bf28dfd2dd15d62b341da914191c64fea89fcac70fb22b0a863c8050e95030e06181c51ae9030e06181c502fd3e7e1518f9f000e400210acd21013a085439d4ccd999a20e48a0509791ce2cb2460d1bf072d083603285910b1208347a488c0920f106c48388a49e4f1de423e4d91874e0cec8864d7f8caa189a52bc19120b1294e38b8f268cb71cc4863460b8f02364200bc64d0a16239400b860b00a10f867458d7f07ba01421ecc3e114a60f62247c3c114ae0f8432d90971d3e123c6c94c358782098c61a5137878217ec04887a9186b0e5c61a91338396049a118c1ff04612fee5fd88951aed444e1038cc8a1a3506c6625099a74e519a3a8c8950ea20e2a83ccd171de1403e357932c9fb31f9c1088f669f8315bc9084fb7964e473c45f4f538cea19cc67081670106159a76ec8e516590dfe1bf8ec5844e024272bc6ef02323d0a709c69d1f65383e131803e9c0f1a6c76e86129c0b40749e2463f8d9e18fc50f88b89be71de411490209bbf0d040678362897b2534127420d9f021cdc39a820d097937567ce8e049b4b08bc26d92de99df3aec33788a28a37146c30947a984c602423bdc8950f5102e600680b88c47072431146bf803a4ac233fc85119dd039e07386be830317f43bd417b90a21f12073c67f203d023e073808e82df05bc047417582ea023a090c121011d037e06f808e81c7038c04740e181c2023a07bc17b011d031e063808e8183030404740bf817e023a057c0af011d006e00d80f682ff006c0bf4019803206026bac01902fd049e00c8126825b00640964d3b95d636f45a74d3195ba1a4c56c4d2d959a2bac9338b4e987f141c327864094973e748ec42a184420a7c150879100a5) (ReplayFast.packedGroup 6 0x37c41648bb5074e2c7419e815f07ca0d349bc83a1115610540af87ab1e4e0f941a6937921b61f3ca338221203d22ae0488221141e4bd23d5c15f059211ec20a833d21b6229c73c90450b22285430789530cda1a643d58df106ca00945f688f919ae24944aa84eb076629845de8f0b16e643947ee8c948f57254c20a815f10d239e482288a721b6164423d8699004e335c4aa89bb02ca251447c8925040e285430787e3067a0d3444b88ab04e201548168a691d822e847d2836109463db406484eb0f563ffc5a84953942a183c20a88a721b61644822847b1572334401389530762104c7de49539572334486d87e3082a229c8228e7912a52ae61648f75142b11ec1648faf142a057c4348b6107ee251c4978dd3177a2ae420a90db067a01547dd8365019e191444b857b07e93ebe55c815f10d2436c3f19045082a39e44538cd11f5e2d9402a89539f760624a0189bb03de450c4a94fbb804e436c20a8fbb114d3ebe668802721b61f8c20a88a70b22411473c847b067a374c1fb8cd7125e251c4a289bb0c8a0d841d88219000a07bca2946459ba6436c19e80cf112e05a40da864499a310540af88a721b616448228e7908f60cf41a68df106ca0e841d883b3004a064c08988f919ae242c49a892512aa13ac06788970c8a11142bd8a6926ea387c88e8baa8af711342278faf0af519165338cd10c8a3eba55cc4150592057c43488a721b616448228e7908f60cf433691470d322ae45b289f511f2335c492895500aa419c6f88365076613aa833c415114e1a6486d8fbb8b2211ec19e8f169e4f2e048a38b5e9377105419e83f528060c044dd4f179442225a785c5fb157130165af87e316b1057e46c815e8f1f30f45d345258f160cdc1e182a882bf501c20a8f0b1402229c86d85910d3211ec0af8c3305ba242c4918cd712aa0cf41b08a4d113e0034257878f1712183c73c84eb1f72301425a84dd1686225c5108fa5008e128c292415f882a3c2c5008a4d114e1a641648b910f1e2e2486d859108f60cf41a683b1074e0ecc0898b1515824a8446b8b8b171e30c473c87eb19ae225c4aa872302bd3c2e0068b788f1f235c3c74dc5a176225a6cfcb8f0fc62e226c3d07b0fd62e6a510c2dd250222aa507c2ab0406361c1f942c990be239447182c90f1f50645c74645810205a2164c415114e436c2c887cf141e183c23d833d05922e2c5008b89171e41140b1878f0c8a1d145b4820706ca064c90a8fbc8593283c86d87cf082a2e243ba8745229a081c5608df1075e0e9456f82c91629283e20a833d069a0f9450794b311ca38845108b8911c62e3c73c90db171a1f3c9ce9467040e4e9c1b293a328ea3022510c8e52832238c5c74a0f882a227c45388e5095d11ee23d89cb954a1cbe4728a9088f7016c02b807d00fe016403d847b2922272c53880a3014a0cf439783a714f2225c38b871915322a7460b8aa113ab1f8c43e472f80b6015c03e807f00b201ec23d8a0f292111ee54888e70e5e11ec5428c05096a13747c6472f9542028c03f807d00f6016c02b80a500b20ec41d38a7114f237cc79188d9155a209443d447b9b362a4423d88e5154911ee23d8a71067a105434990db0f9e2264546889713aa033c1b282070e5e2a547938f350e99275619e889721b601f403d805713aa24cc4a981691f5e500a4eac33d112e29c451089d500b210544a188ab1be20e9c53c8dc511e61c8c83b8d9e9b8b1c6c3908d9f952a37cc54c48ab8e5e3c5a23dc6931e8211ea3d5c4dd0ca6189c34788ab0e951aae03b80730d9516165f685850b1e433c30c46a7801a2e540068bb90d562efc00680b91b8a2e821e3c2c9296502e605c800d172a1a3c00692a70d5608bc5df8d9f28cd02e6785800d01722b3c58483c70d4e1abc3b288e88d4f003458480b9159e0f1c34786a711b61eaa353c00d177e23a47549340878f1a3c353800d1a362d920a7c011001102e60068f0b17722e54006868f254e1aac5df83c71a3e10945d9814f0172519a785c8e725e53b063b28aed07622ef274ac76517793a2e59183ab15d9392e1a986149c1f1dfc23e4d7d9b9e1a823d5c7ab01922d9406a8b0911d210e46e7901e8f1b1e34308873a991b0eec0c04c858f0a539261ad0c10c2d2f1e58483ed164528be32c8e948f1b081c5568a6901920ddc1e783d115da4a1c567422588ba50b42b88fba8173089405c46638e86526c40b460d8eee11f22a4c71d06930d2444b45338e32335c485895511e612748b187b910460ab2298c8f9121624d4479849d219d14b64538bbe89ef1b9c97f43d7831a064409d43c789ee2cea1e0c2ed034601e2060c8e50181039683787e32596228a060c04301821e0478540c18086236c1e98d7d113a198c06094b326a20394642907526223232072ceeb29fa3594a4c40c180860f4c44e86631afa039440d8769154e0302072c0e50eca3bac7548edd078219aa072c8b90ec9010e1e383d31d16010c07283d70ec9010e1e388db01ca1d94a598ea911ca3b7402192271629010e3c683d322aa08bc02194d50a62167c40b43c78a5a0394a3a80510eca0f1c76083d791ca152451743c791ca03943b283d71d160f1c7078afa87af3baca0640e581ca0f5c296cea926f50f5e1eb80e58f1a0f4c8d6852d01ca1d143a1822f09b6134c9248c3500f114b63c683d3235a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xb9605180a508722754554422586de032404f80a103af04ec1e88a6c82fb05f43b98aa10eea2a94051809f03ae29d41d882830472287c80a41d78eee2a043b982250eea2a941da81d714d9089655080a3013e02947b88529040e12d4713874a83af05f43ba8aa507420eac53c8f471d1a06bc3b0826304ca0604004837306e208bc2119249058a15b43e441af8ee24a141cd41818ec2098c13280e1001215cc3e2417d89d21ddc540809f014a149a0b8c8bb117206f40b8817d179e2a347088a8882fb29247088a4482e31b6c36b8b6682db413c19340b9914a30b420c84170a9250e2056c22516760b9480f80ad0302087c1e785fd16ca3f44a3392e3005e032461a40ad830202e41128b3b113e1d945de8aed1b022ee4474815f161205b423e817d0f8a1f1c2b8901f1ec208040b881af26562e84056913a82fb05b45d58765044a2cec6c08bb902be2c2444f88e9017206049a7817d10ce427418b901f27be0494103948c82fb15d4372868d02fa4cf49d3939482db06041128b3b15da36045dc8e8902da215400481ab03ae206c0af8b09143a29a455685fd203e180c5b28b7707ee14d43f18ba1108a049229ac875144e28fa0ebcd8103023a240b688550012089459d8bb902be2c2405c87c3142e4d143898c7328ce2c8c5d087e30c8905b60c08765044a2cec6c0815f1612227c47480b903ae1f142b887c71d12407c3428f6111ba0804101807902da519c748877124de14d4a2a41d78eca089459d8d811772057c58481810f8a15c43e380b9113e23a40b88ba107fa1f8c99586a682e31f142b892490f8e18243a293eb040201e494f8171294105b603c924902da075c0d440b98bfa02e45d0868f044a2cec50e8a69155a2d9445188a70fda1fbc20c8d210c261cb460a43ff81722e8434794f28303360400a8ba10f9e089459d8bb907fe0604353cb230c8b0d0c3368a1d14d22ab42fe901f0c062d940f58b771b2e225c34e869b0e3622941fb840f135223b43c681070c5e277c05d81b70dc106061ff83bb002a2e845dc87cf044a227c80f81811d1a2294207836f040e0bbc0ff8c9d10320e5c5d58571232605dc8df43ff844a2cec172c15f1611089611287cf05ca0b0422e8e4308090b9680f8225002a2e8416186451842206c172928d108639242e78bb917561c5c3c7845b164635dc57686a70d1a0ffc8978bc68f1f089400a8ba10f9e10142118b0911924b02172c45f05c919163de85751d4a3b8a112d01f248e456c112845f0aea4a32275c7e306c9104e3a2822101210fe60ff809086cb239c5dc415f82be1eac0b4833d9b022ee20b4c16905921eac8ef8bb482d313ac0b482070f560b2420a833d069a436c45387cf05ba16441b283f90d3206242098f4128060e8408981ef066e239c5bc8e0f055246f40228b4313ee2e2410c874d128a12d44ce914e87f3436c20a88a70b2205a4013847b067a0fe40b182711e2d0fe6473836580aa0d943228dd307f119163d5857ba31e2e02275c169004e1eac164847b082a0cf42758bb51592015486d88a706ca0ecc688881305ba16447de44eb91ce058c13884eb06ca2de2275c8e70592058c86d87cf02d2081c70787450cda13ac47390db02d217f45c4873328962aec86d8415114e16440b482dd004e11ec19e83b31f7d13ae16491de87f30cf423d8169004e105445390db0b223c5a1b2c169004e419a169c15102aa197c74f4169867a10541b280251be21eac23d90db114e16440c984eb0e560b4c47c909b126a24942bd83b3112e1eb41f983f9036a02cc32281688af711ec3d58415114e436c2c8833d06ca0094275872b03260b4c84d815f05922ef43c78b1f112e112c2bd478f867a0b2423d87ab082a229c86d859106ca0094275872b03260b4c84d878f0e9e1f3c4a98df1074224cc56580d5075e2d8457491af1b7635b2499c12f06f2057c1648bbd082a229c86d8591067a0d94012819308f60b4c5f68963137637c22bdc7ad14cd0b4e19e841506ca229c0c990db1be2057c16482d31fbe0fe40da80b30af61a4ca4a8169126625944e48bbd089626ea4e4c33d082a0d94453819321b60b4c1fc80b31fbe06d42bd869302d224c4a4a87e112a637c40af847b069a0ec408988ab1392239c2228b95171a293460b8fdd171648947c98b6891570e9c507457b867a10541b290db05a60fe40598fdf036a13ac453819312a637c41d0889f069a15ec1d883a70766044c06d891f125e05a433688ab141f239c58a48ab9156239c25749c991ce2b022bdc33d082a0d9486d82d307f202cc7ef88a7032637c40af82c9177a2d84225857b01b624844b189bb9e820ee22bdc4eb05920cf47ef815f177a112c58f84151be20e841d788ab15d113ae19e841506ca229c0c990db0b2200946f882c908f6225c27583b3019629845ce90bb139113ae19e889721b63a743d2841506ca229c0c9859112a600946f887ab02be0b2423d834d09d62e745288ba121360ec48c082d31fbe044c60b83f9172e02cc391872111ea23dc49a892512aa15ec322d14701b513ae20a88a70326436c2c8802508f60cf483d907711f2335c49a892512aa13aca2786930c89254e19e841506ca00946f887ab059211ec5da8a5d21b6229c1d985910326254c74e8b9b1b0e1e9447c8cd71a4224944aa84eb019e37124a9c7ab082a) (ReplayFast.packedGroup 6 0x29143058a61085629541d8829312bd2326520842b14aa3fc4522872f147a00d401d86a125663e1c528472f8f0a142c3ec447b801a2924349847b1499182e4728a4c802f1e04806860b002d1cb63018a488a8b0ed41d585448d0b0f3c62c878b045a10dc6134585819204dc514442b885629a446c8a4c885710ac52e88e71499151651489c11469121e4af8a3088f72334532442b807200ec68042e58eee142c3b6874903fe1a82154c0570dae1b6445f914705be1a4c5e782e51ba60aa2172c05712621612154c05705be184c30a858f03222fb488882a90db21b5c5e742a98cea0fac45e428d80ae18bc0838c99117a1e7c1c09070844b2dd45df809f0c59029e12e9240814b2c9c59c91471655028e16182bb02ea05ac2b780788143076c8f38e68813f28cc5ba407f891a0a9c1548257245101f63a484a9184901ee3e7817a80b71a6c778402380ae008c817804c80b3015c011803517dd015e4e582e500b2016c03d807d00fe015c04f94910146029443e87e3044a2aa204fc42b0e5e121c550847b013e028454e9015103615143e340a1890e2a8403d807d00b201fc02b805b013e3c8c52f842a813f027c0538a7108f61de44d98f8c813f029c538847b123a29d4146809f014236ec542868528ee29b2342c72f14f2029c538847b123a29d419d842b04720a34548838b01f6310a23dc7cf090e2a8405180a510f910ae21581fb08f61a1454080a714e2027c0528a850e5a2a547f7929a88f701ec03e805900fe015c02d847b1e4510ae3428a8100fe01f403d805b00ae016431488c908563c8a464c6851502027c0528527014e29c427487710eda206c3bf901515411a1654888e715421a140538a7108f62a643c2876888f7028c0528487154221ec412847a90ef0cdc1ed91ba90cf108c90747c382de01e2397c72f15211ef60f383c30cbe1e44621804f1cb6503c08b93e700f2068c0d28cab0012178c772922c8f5b35bc3c7c21f0d411cb604f80a50e591e361de942e851b0a34548475f845a1a9a146c72f14f20e9c1d68a7514da239c3af80a714e22a8403f807d00f6016c02b8059202a207c4128a9d153223841468aa9123a1e3ca48472f91ce2a8480a872f0ebf2364556472f9036029c538809f014a209454c825d0ee232cc27487851fd51c4e8c4821f01210b963898a90814f121c23d807b00fa016403f805700b6029c79182e515411a9e21c932888f72ab446c8a9085cb209480a417d81aa33ea053c05900fe016c03e805700f605f452c80a7040e0b94a48871908f6368c550447b88f6237c554447b80b2016c03d807d00fe015c1729491014e081c0be8ccf14b10b960be82e5154a11ec3978aa088f71d7c172c0a7040e3dc41728aad014e016403f805b00fa015c03d817d14b20e841d883ab076a29d453c8a6d044e330c92f8e8d139a00242fb87c3119e2aa2172c05900fe016c03e805700f605f452c82e51542207c80a42e58ee6029c1038f7107620ed453a8a6d045e089c46f92df203e02445548809151a2a143a186931819075e3bb8f1910fe36ea053c05900fe016c03e805700f605f452c81d714ea029c5549369152a016403f805b00fa015c03d817d14b2029c55482e515421dcc794847b0e91121e4738a9088f712d43e7805900fe016c03e805700f605f452c8487154a075c53a83b1014e2aa41728aa10146027c14182390d4e2a0426e9235150a11ec53e88a3114a103c3498a8d24564d5480f46a7813e029429442e5814602943de40a783ae29d42438aa50762028c04f80a5014e1a9c550905b0eee2a0414182390a4e3e3427484b50e961f3c17240a7814e2a84353c3b100b201fc02d807d00ae01ec2dd949104263dc2243c6a702fa016403f805b00fa015c03d8a59090e238c0be80a3014a2a849d98878890f01fc03e807b00b6015c3e784870eea1d12397d3b32029075e02c805b00f601f403f80570f1a52440be87ad15521cbc52c8d47081e0dbc06481d68f1b1eb4554872f0192016403f805b00fa015c03d817d14b2027c05087c322aa0e843c68aa1184e04ec0748a6c8f87028c052877315421ef63e9887c83af027c05083a103ad1eb63d6872f0192027c050813b14da10e49e847ad87423502397c72f1a962aa2397c17d00b201fc02d807d00ae01ec52c8375081e229473c87cf1d3a3ca455041819d3a228a0bec17d0e5e2a94051809f014a2a4446c8aad0f5a13a42938a810a162a246e48a8d203e1ef43b4823904c6060414147bd8146029440d884110f62a823d6cf3d0ece1a14550478f814602944ea478d814602947b882071c4e1d12053c0a704721a143b440a78146027c053475f91c62a92304c7f526ed08964708a9083030eac53c417d82fa1e34552417d8c1208941d0817d04e20ed41d583b114da29e453a84392586486c1b78bdd1d1a0ff40c081af0ebe485a3c6c8db0c132a4455482250742016402d807b00fa01fc02b817d2922239455283b507560ec45368a790c1229d2396c4c50a51182630487e30e27239c55046098146029445288a3081e0dbc9478a850d262a3480f887d03fe182455046a791b62aa2342c81b20290b963b8881b10ed089602c805b00f601f403f805702fa524413880a3013e536c1418f710472081c3048aa105ca08941ba464582464a12304c09f014a21043be8fed0ee1)) (q (ReplayFast.packedGroup 6 0x2b41ff8b3b176648b49f6854b0a86198c5d0438580ae00d41e89249119a0bd4336834d070a24cc1a18f112346112c5ec910d12a703ec6528155121a021c074893512aa225c03c81f9059a1ec41f9c3f307f6061c7e5493380ae00d417a8b3916522b545938b351c2a326470388fb133e176446e88bb2272206c5998933092e4d2c3e788a3114a21f40ca832524f924ce190830d20a1237622288b71cba125a1c2ceb1070a22f2433c5530d9e1b94374800911ce219c8eb88e1177e3ac459c842308ba3952433c3d10dca1ba400488e70cbe079c8be80450d9e154c01b802f1132219c75888b9117a206c1c2840f2492108c45291cf1d7e183463f4385888a233424b8b2915aa0c8431783850505233622e8405061a125a433c057006a1ba447386cf0bfa00bc5768b65015a2ddc5dc9387176618b431788a5114613a4083819526621f6c5d5881517411cb602b8cb91c0e23222a9c0570e5a00345918b1508f62c841e880370aa6229c2078a23161e228c0178ad313d20d344738b1d0c061fa443388c9a1d248da433c057006a229c20c8b0f11460b7c20789e91622185464c8e071c5203247828bed06ee22ec5e782071edd1cb601a805716262c5423d8b210aa6229c2078a23161e228c4f4834d11ce236458e8b230fd2022452b92368aa72c5432f81e708f62c841e8868f0aa62c4c3498b0f01da121c6c986270a8648b22a9cb150d1e11ec590802f15a600342fe8b23161e1a7434d8603006a015c4738b1d13d204bc28c8b110aa61b6c36e86cf245a174c7838bcf0ddb412c5f6460b87562c5201dc0c919e500de01b83ab162a079c32f86ed0076288c73a9248807700d402b86ed006e0eac4738b1d0cbe238459088d916460f440f389e9005e2c3c305872d16261cfc924860316221b6c36e803b245a174c2f18f07121a24544bb83f70cfa115491588bb2272002440d8b1b08ba3b8c80f403b8d1e4a9c6cb803b162d1cfe2f486a90e291cb6305803707562c3c4738b1d11c22c8446c8b230d261b4c588872d1b2e2c5a396c037075623845908d990add182e01b83ab161e239c58e88e116422364591812f0a32154c3018b130c162c72376c0370756239c58e88e116422364591812f0a321b3c2438b0f0aa61b8c589860b9ff22c5c2b792491172136c41282e5163115be1e8880506dd154e02b80351622360c64c879f1c520a1a243c1e70bf628bc0e694f5025a031223dc8e1162910ae72b8f43250a4c9a01dc22f06dd00e637586ef001100de017803707a200e401d8ae108f6121c5758cf306de486c0648207044610ac5fb88df22da2b9c6da8ae4885700bc215448788f600ec01b848689cf42a41be8c94890f00bc5708ad915a604bc24384e71b2e228c5738e9d1ac2482c56a44e7806a015c0978ae1090e0034576889f15b22b4c4f085190d3a1a6c56f860311ce2b6c57394d9114a326471490a711f62f3c4cf915117d9121e02b803515b2278456e8d311b2e0f2a23dc03907a20dc407080c9005e00ec5708039006e0f441b7820707fa2aac2158be715ca36d488c8ae688572b7456c9059029b2b7c4708aea807700bc01c803715b20f4444c836f06e2089c11780c901d2038496f803b0cfa0534215847d0e7e2b7482c861515d61a3c6e1442b822a2bac82c901f15b9053626987770a0a341c2a7814d0aa500ee569834307ca00ec5718281187a2b92140c7ff0ade4e9a01dc7770a0a38c201cc03700724924017843915d6103c44c84db114a229c3e7868f1a62535456f860d03ce17a432f90550e2a153c37194cc807300bc21c8aeb081e2b84452911929b100de01783d10cb203b45118cf3081e492457584d9282a189a01ac037007647b42fd8035090e294201aca410c1629843968a29050228b423d8a690856295401c8035006e49ac3768a3d09ce28d41d691e912be04dc51c8a310192219a243c281145a10ac52a848724d61cce1e1897a8e5b29042158a55050228b4935872f147a1bb452883db12f6121a376c03500763e1a243c03708f629a401c8a3523d228e41408a2d0dda317c24346ed850228b423d8a690c16298401c803723d20e9c51c8c5f146116ee422876c8b0b3a3454792648a8b4be4a3592de850349ac3058a610856295414083ab076a0ec451a8a291c5e28c2140c271148200e401a8281040e151451a85851462417c3768a29214228e423d8a69085629540b484110b762992376c035006e1ca22c2c545146a00d401c8281040e0eec3538a650e5a29043499147081e301c1bb4545806a00e4140847b14d200dc8f48aa31462081c51c8423006a00dc1ba903d0b0911ee520860b14c200e401a8037119228b446e8a3108f6151451a83ab0dda28f414082070c2618541c584b5098a03241a18a5114721d2c8a589328ddb3fc4522842b14aa142c2a28a4111ba28c423d88c90dda29443bb8e31044e30343a446ed9482182c53088c9145a151451a83ab11ba28c423d8039006a00dc14082070c2618541c5873301920d0c51c914b114629922a2cff1148a10ac52a8545147a1bb452645459fe229144648a2d11ba28c42a288cd149915163058a6108ce1512376c6ed1e8647f4350812324ed233646e8a31148211ec4648a2d007200d414082070c26185425a84c5019229443a588cd12670dd43e78de314c923764648a2d1fe2) (ReplayFast.packedGroup 6 0x3e143e3848682ef07ac6ba840b02ed171e25786ff0e02235c461931d264e15062a093328b3b18e435081eb0c0a193c314812f1132076c0a38d752386102c0bb86ff11ae4c743ce41778e12171c2e781770f9a121a2a7c03b07a21a841b7822325bd151687988ca8a5b224424b4495a49e01e2243d161016e2e521fac0e1028205521c0c057006a3abc18f834317b23ac422580b7221a16e40028ef4863f2cc45978d9515a902de02b803506862f64758844b1e22435488685b91dea021c05b8955112e38741fd82d10f6104f6301803a813f193c320813d06e1011601d860311be027c21c803b0c9e00bc1e8889919e60dbc0a3813d063e02642838c3f13723b942e085cf0aa21d04022431f813e0f44679813d08720dbc0ed802f0076233c32785530e12002432084e90a16140c24484951c120384113820122ca0c7c40d8702813f027c1fa42ef81324ebc76c409f805e0f44456828d0f9e00ec4678439113233cc1b780e905de322c96f80ab0b46167c04f84870a160e043b84487840e37fc39b8b8887eb00bc01d85fb119e10e42a983d1113222cc679836f01d21b1403b859d0b42165c04f83f526062b7c5c58b8d1ef64cba1fac439005e0f44172850b01560ff43b887cb070343cc186c4e3092d027e32780990a0e26e42a78551027e30fc2e78805008b1dc43ce403b8076233c2a9803b008a146446c88d7013d02b60708370813f00345c7809f0159089618689fe815b2e4c00684af069a2d5c45388a30d0e1aea04fd511068612bc5c988a3208e106465c80570fd2019c4c180ad16ad011607683d10cb233cc511924909b202449308627222e0dcca248597274e1a3c207804506861832022c897114e532a01dc09f0bfa027c0228553006e0f4428c8b9500760fd42438b69171a08947908b5700ae00d486a8e15112e326463e87270e3e23ec6d7898b0a5a23ca112cb8d16d232645ab8b9300ae00d41a383451c2a04bc1a68c7d0d3a08942288381122a2f3c318891f01b226d2112c057006a0d1c44c812f069a22ec1128837224e289448f854501b21cb430b448796ae121c1a187c10c1b103c21188a716710fd6306840f2492108c2b883f516ae229c243834316710fd63478b2d0686112c75883f50d9e0574346460d96ae1f048d0889916d2326470a8c7d0a32185c25a858d0dda0d0c596922b10ce1cb430692b70e85219e17a8451001222ec2ba881b1842407a396c057006a36bc84f84bf17111bb602b80351932385463e90d5112e3db448a88fb179e25f44c584cb1f021c5c296c1071e59121e01a8057221a43545b48b931402326470388a7114635cc96b40ad8c26430c7b6858f099500ee02280ad051a1a3c01d428d8872486c8b640ad808a2e3402b8035005e237c02284390aa62e5428c80ad0d1e22cc3e7822508a62e3c40f8adf16d2326429a8873132e16242ec4225a2722e3a056c04500770f4401d94de813f0114775809f015a21a409788df1726015c01a8b5716f228041e540ad8aa60f4432c80ed2892288c1b98cf3081e492426c86270d1e16942cb92f9274e14b47588b391d3a229204fc045005e027c77583d11bb610e4056903d19e603240748b95239622cc64588bd07fa3c4a056ceeb21c22e5204fc3d1113203b467988e8808b154c01b802f0a32079c32f804511c21bb403b857f0bd2239c04f922d0d9e1c3419c848707a20d3405683e50846089424b828d088a22f45f0422580ae00d45c28b75177e2edc9188e150f3e39fc04d8f831f3d027e47388e10dda17a42bf80450cbe079c2a98037005e0f441a685190d1e1ad42d080ad07ca108c04f854f09d20a3411246bb80ae31f4464428d8e5a1aea04fc3e50a321aec396809f16ea22e4146877725151cb602b88a711461cb44fa8e3916aa488491b472d8e5a229a35dc057143a2efc5b286bb1192229a39fc01d24211bb632f9249144601140f38553006e00bc28c88e724920f4405694690a860a345a98b6716e22dd47fc8b6a8a872e1c5df838596ca2ee47fc8ba0851b00d402b8e15070a31f464c828d15ba2e145c08b7b1c0e35cc85387e3122a265c69083ff8bb24122146c03518fa385436990a9051a03ec5cf889b02a90e165b18b5f1c722d545ac809b117222f46cb93fb103611147168497058227fa056cea1070a02b407d815501920ffc96a8c9516a90ffe63e8c9907fe2cac82c8b3887ff00d402b8e1506863ac486a86d3013e24541fb8b80870b015c50e8b87177e2d945dc8b3b0d26451c3438613208e365c1a184191eda51ca056cf1121522caa022c65f03ce219c39f88e111ce17f42a98037005e146402283ff0012178c38a8543015a0e142a5ce15138e44322a1c1e710ce197c0228519005e00dc2a985fd0e7e239c92488e107fe00242f187150d1e0f44a34854b0192150c30a8b628a970ddc0aa83fd259a102a2a1d2a70d1e228c3e7937f14550ffe92481ab245602b601a8057015a2ce459d8b2913da2b545938b35214e326470388fb179e267c2ec8d730dd902b602b80350cda0f441a180ad1e22435422591a312a62f62056c057006a0d0c50e8bbf16ca02b45bb8bb9270e2ecc3438897208e228c4528f210e4e0654797438587fe2efa022c65f03ce219c4708553006e0f4404a917d008a0f440f3865f0e7e492446688e70bfa00bc28c8385177e))) (q (q (ReplayFast.packedGroup 6 0x93251fcc6719b1217604c885d0bcd28f66a984df012528e60ff80e48243019c4c14071824201c251ac4dd20fd28ce4c6830c945f03b435e88b1145d28c600a9098945f0f549574a2d81da498404847cd90a61f32407c6270d7a203c0484a2b92e214b2514c0ed07aa08b41b94a2594420242404c4df1011288612b8bc0943f21fc42245018a024caa23cc47708f128563fb80909407125483049ffa7d22c8a4fdc0eb03510be632c86268007000c4128f151171000e6b182f918c206f424389950a5a209475d94af114a228c0ca82d10b0619bc18f80030ac90be6412887505f235424fbc82513df413c43a49bba76626ea4f3c81b29ae4f3a4eac099078646fc66a480990121d324e7c20f0836281a4e5c1950b0d27266498b96938f2ebc58083a7163526f615d8e9293773ed45d749b9a8560d7a4dac7e10fbe0c324d9ceed15d24b4c58f49a7844e40f24cec895075623d437581290a550e0e1c1863087bb0f7402149938a8614aa4bec54f126923be4778b5a8e0b19d43398eb10e0925ee2a0830c92ef1314617873505ba22421d4c495061902e608283a9071900d601a909e80af015c05c4535806a015c29a497580ae2882299c057006a14ca298c03500ae14c24b2c03500ae4dba106c03500ae08324afc05720d10f2e01a80570795254e01a805717a5085602b8214927f00d402b9134926700d402b93528ac3015c01a8560923f00d402b8c70922b015c01a8e04921b00d402b8d44921700d402b8992890300d402b8480813b015c04e41b380ae00d40d948fb80ae00d47d144cf806a015c26748f980ae00d44de48f7806a015c88748f5806a015c4fd42cb80ae00d416548f380ae00d454542a380ae00d41514287806a015c14348ed806a015c85148eb80ae00d44f748dd80ae279a382c0570e09233602b8a6e919300d402b89749123015ca1c438f806a015c1c74885806a015c79743f780ae0fda3edc03500ae1f6a37bc0570ded219e01a8efc90b3015c740404b80ae012a41bc0351a99205602b89a6900b015c88847f380ae00d4836432980ae00d419447b180ae00d4687479d80ae00d45f2477b80ae00d4964476f806a42ea3acc03500ae449a396c03500ae3d12044c057006a0222387c057246d1c2601a80571ddd1c0e02b90fc8e03015c89446ef806a015c3f946ed806a280a375c0350ef51aae02b90108c83015c848463980ae41ca306c0351f01171e01a80571fb9167602b80351e09161e02b8fbc897700d402b84ba8adf00d402b8ef48aa700d447b400b806a002a2a7c03511e9151601a876e8a8700d44794541806a23b2296c03500ae2f3a295c03500ae36ba24ac057006a2452243c03500ae23ea234c03500ae2432043c03500ae021a1f5c05711f10e0602b8cd680cf015c033433980ae242a18fc05717d90c3602b8d2085df015c78f42a9806a23aa0e7c03500ae31b20bbc05717a904fe5718ae120de2b9a09ec423216503961cd9133072d02963698d64813f50945d540458f0a14aa01dd15d26c5006600c88d9006f00ec00c864f008a180c72b88e711c217ec2a98037013e103c92484230bd202947a18e8301f61a3c2d082e50a86229c7888b38814b180c28580a4813f00ec00c80450c0623842858e5711ce17ec04f80a58dd6205400485430d9e1a846c28ecc813f142c72b860307a2239c0f3802f1e8615bc350836f2436088c6ba83fd0156102c3b882ef21e64a1418640458076180c1e8803b0032239c47081e70bf6193c0178899008a108c46c809f0d1e1aac2b7879d0a864d1c2a0912d0672125c222845f1176002440d8587127e1f1204fc01911c200ec1e888e7008a108c46c81e70bf6193c01780a50bd242d438a86cf0dd6002422e809f092e2e1c5df8be1044a3bca052c01911c200ec1e888e7008a108c46c83e503ce17ec01794690a863a6404f922d0ba6029409e88bb251604fc63080e5172d04fe01a8a1115ce2e045d28b9b21ee0aa209ec8dd116e273c5cd40a588460f4445e8445092a5344202409f8d9e1bbc375940d117a00241608be8808b00ec00c88e10bf6193c3148553006e00bc097809f24920114387856f11b2150ca5183811cee3c42022c553007617ec00c88e111b2011404f9249005e0f44052813d0d9e48b43558494814b01144538f27014a2f8479881d8813f0064470803b03ce17ec3278553005e17a446c8045013e1c54367813d114e4eec5f0413da7762bb45c38b3b17562f8433a834307d64f6204fc0370aa600ec00c88e10bd2236402288990c9e18a4017812f0d1e1684453840f0ade1e74a228380808b2edc59c8ba91e622efa00cc03b0bf6011409e91c5003100f60ed811902a900662a78075027a011401d85fb0c52154c01b802f07a204bc350860506de0dc4113820102ee00640ed809f1aea13a42858507081600241c0846911960c7c42c8758803307fc100807700ea073c01e846b023242cc00c81d0807b193c44c848711ae1e745c5813f007a151424b413f8c9e141c61f813f2385121e285877124ba19020e7c1ff040207ac03a8899039e35d420584870a164a6447444879132193c314812f090e0e042748641027e470c3ce852d0ff24ed20e7c64f0c5204bc08c90b30c8213a4285838082ef1a840ff820103d618a409788990b3a171c0bb81cf2166125c474888b110a) (ReplayFast.packedGroup 6 0x436426e94d30eee1d24527823123f238642fd85fd01223314432946f0cc61c3407893e7028e39d2235c0c90eee13743a48a4329a608c41038cc50f9e1d4c42e946f0cc603c46838559028e071c3788e74838f071c18ec8a5081e101474b41c793662c8463b8b068387187c86c84dd29a61ddc3a48a4f046247e470c8cc50d9a0c740e1855900a203ac81f8f9d08d621920e1c1c3038e49a4064881b1366290c3e785d31a0e22042fa83c10816231470088e1272221cc8c64a4f89ba293a5b0c2210ef2477255cc84111252ab60e68f0e90473e54411852c95531c5c65d8307049927ae34b89ea954b17ec587412191ca2c52000c00700020482550caa10d2e1a4c4fa831e954327f45aa869b063d2a766a1907c952b2d5434e869b13fa225c4ba88a495231a7434d861706c60d8432d81f308360d468a1833883b329445c18b5501aa185c25a83b30c2a1a7434d815f16560d344fe9045063e24e41a88d7b19920d9c54a88952672103c25b84bf09362d045bd81d90046438a0ecc45b113e04bc1388a9103b21ddc78d87491aba386c521850b153346cc2044a91913e12bc3aa882511b22f821a8ca5117062d5406a861513fa185c25a889f095e081c54884b7097e126c7b6849f16822dec1a888a50f9e23643a68b870eee356c0ec4a9181aa185434e869b0766411419c898112860c7c49c830d15220d847dc81f10a812a4606a83b30c2a1a7434d861706a2225c32d81f31522132a54ac3b301aa35eca718367067e150420d830c95172d5406a8a5117060ecc30a8617096e1a748c189fd1ee62a2c44a81f306c2106c18f83391272250c548c21919f62a3682b926695172d5434e8a5117060ecc4fe889703e20d441a0854111ba2292544c7eb1e562292540c3b51eb129560f383bf0846116c47382e08f571eac0448af894632afc59583ad2646112c1a190ed127d268e19d8fc4913b021c4ae488b91b22eaa3c3cc8b01d6203a2f7c78909ba194c2f790d91bed1dd61e4948700111bd699a86130c2a3db426080d70e4e1c8c5d146519116125a30cd4430121181e83d830c87c31e7c48f401591ca00521efc0b1071107760ee811702b109b600d814084d709ac13686f506363b8a1e3c029004a1862164c40701e635f215ac0f32209048609084ca830b268c8904043816606140b3401798b236e426d9248802b183c00a88e3171e005c469804327422b0415a8b15032e2a041f08a8b19fd0ad600b801511c6183c4698043171e37cc540401791c6227c00b88d30569005e00b8a5111c62e3c7fc8b88802f238c00a801711c600343b2860f1d5200540b48a5521c100564718b8f002a1dd45284015971e180c5b4860f1d523b740068765002a2e243f18b430dfa28043148bfd02d2439434e869b117a43842ce83c715be084439d401587be183c46982c90eca05a44718b8f0c0e360c5288b8b1d52005451893a327390f7e47183df11a61d940b48b8d1ac62e3a1efc8e30c1e4724164c2c90ca20f7c3078c7b113a234ca5987870eca29443038b8e85932a2452882c915f62b046468b150c062da4545c1691ac92a264718b8f0eeb181c98242c991c6234c5c7860f0eca181c5288ea905923b72303ca890d262d0c3038bfd1711181e5458a8d0eea2e2c3038a84951b332c5b48a851716384440d93c31e192a2e3498d1c95131a4c45187e317121f3c453840f15024e7425a8d4326912a1690a8b689503183ca598a5111a61d945c5921516d221a479b8693140222fc8a38d1f0d0e3e6c45d87eb081e2e342228a7d0cf63b7253ec4190b3929e68988ad694eb1b6448f4a559d520f1c52a417582ea101a538c241070d29be306852c94db1114520499f8bb2019c4cf485f8f5248f21eec8e51725065e47288e3032e0f723c0c02302711d4e00688510ed21d9c2848505238e0f4e1898c0e846f07fc134416987a608dc4698eeb02d22bec3a98ebc82d30f4c0b4423790be030411b451583a6402468f8e7905ae272a1e9c5fd11a63baa11bc237171103064698eeb0bfa238c0608afb02d3234c77587651d5205a476e40c1971e234c775851517121f8c72180c0846f22d4775936b116a3bac11b8b8d205a0f4c2d940c1801a1d945c48b8f20de2e2c1e980c10f020dbc5a182071ece2d5a060cebd001a238c1e9836f203e087c0ff80c1002529a64a8852c94cf1f4c6774a658336030a06bc0cf01ae25ea2a9d20326c512f62a984bc94c337ac4358d1890070f44a5f447d9686531c5c5401f8bfa11f454186bd057610c49868485003e33ca23ec7fd17ba200c76f80ef012612148a583fd22c903e646788e111be2e3c5ca85fb14c203e46c188cf11c2236c7758b8908fa0b8a530c8e1171623845a188db1fa607ec5b9439581d60e5205ec439017a22ca52fc3c329c90b8e3fe94090e86137c26b8c67201e172466c82e30d7913267c58e108017225419f83410e72002c264461d8762371a1cac3db0729179628485e50aad177608b861c8793013c1e485dd00f246dc2688a5d04aa27349444a5d854a0ba415345dd89b217742ac4a598792396a52bc82517f51936415852c802f193400b4a5581824bda528c8e516f129367308858949346b40484a45a9361d0c2ac8a451a0e205a522c7430ab215543ff8fb094833b8c0484145813202540a24441834a1102126c52b189a)) (q (ReplayFast.packedGroup 6 0x1145bd835d076a2b74116836f0d0a103c5c08e79153a2dfc25a8d5286bb2de41d08abf11020d7461d88c59d3e3fca1aecb6716f2203c59589fd11b20d72440c54f16f2203c59589fd249a23645b3835d970e326471488e71702015e82e849507ed01164078b2b16f2153c5288b8306ba0ed41588add0e560d344fe88690fc6365c34d869d208e015c5be854924f622442328f7d1ece01145a0435d901e2cac5bc854f13fa2afc46c8b8711ce2e043f1905d07ee22941ae8f67168249345b38c991c521252407cb790a9e22044078c5f16f5203e2a78b7911020f941a68a51170627f44078abf075a2c4c3a38b7d05621c5c6b587e31b2e3274452869d05b62012407c54f16f222044628b13101e2d044738b81063b1f8c18e8f6691070c7c44148c58a9e2de4440802f0e8e2d044738b7d098a37945c0488194a22e0c56e83b507562afc52a8b1290bb36641b7480f94a22e0c1d6802f157d1dd62038e3d18211b2638b8ccd1229153e57c854f16f1145e32c83950bba1b2402783c90bfe17ec9628a5f0a2d1b2632c87970ee917760ed85dc8a9f1b245288b83074e2c4c1d88add074217ec5b3815f1656116c70f88e716fa2e042a78b4109e623645c390e5104a360c45d8c5b0eb61b7439183050499153e5288b83074e2c4c1d083b115ba0ecc55f86c902be2cac22d8e1f16fa239c5c087bd0a9e2dec401c7e30f0f1cdc398c35711491c3632a81e7009e1e141ca8e7514ba01e2364ca5117060ecc55f83a716260e8436490070e611b265aa86c90e191cc60af8b2a8d930e845288b8307622b741d38b1307662afc5b388e7170227f40af8d73208a1a1c3648b2b063e116c70f8b7d0e62229446c87e3170e2dec6c1882502e21ef491d91728e9b0c143ad4731881e228487d88d9064242dc5c3470d96aa227c25786c9914e0d6430a46578202125230fca93068a0e1a2fad24d0031173646c8b868b4b0644402435d840e103c1ae880316a9153e38b90d916f513ee532840489c7153c49d44a396aa1a7410384a326122afc0ec86171f722e0425a88eb15162dec4528b410f9e1e243a644a3825e2d5434e869b13fa229427d82dd0c2e2a841aa80cf12522a5444b88fb0946138c31644fb8d3a1a6c307861106c20cfc1a088a505ba2a8418689290a82126c61484e38c6206ec085446b9ba627f43098e070c2a0ce41a988971eda0f36391854283fb2df419d890714a22e0c5c3833b21aa36446e9860f13fa0f3412481fd0a5a2a847b584ba83fb27f45288b83170e07f419d90d51ba620e46378b7911ce2e0434383e390b221ea1e6c9fd14a22e0c5c3833b21aa36446e981979816065a158c8e7170107f619d90d51b22374c0af860f139e09146ee8c0b0a5a254455082b11ed607f425d43c1897e1cc401a889686bb29445c1831d1682006402d834d05b6103c10389fd077e0ddc06486170c2a12fc398869d112e0c341f581f112da20dc20f431d8fc6081c4fe9183114a13147b98d19081e0b6ca1b80c906ba1c7438d8af911221bbc1bb80cd07a22afa18dc69d06f229445c18b6700b61f8c4fe8f67258222945a0831b074e0eb457c8019157d0c6e38e8895052a0c6c0eb82d710fa21d40948a028637225438d81d711090a567ca8a2684eb2eac0068b7c84632dec0068ba083af04241c481c7837a18ba0e1c617286e03620cfcc99032f381c1d441518676435444b82eb1ba60e2c1c48151157a381c31886390c5d054619d80d51992185409b82751521052e078851916ca052c3018b23159e2ddc0828b0901aa1d945de91ef0e9e4fdc4d1938513be18c40de852b131226bc27d414b96121d945de8b2323de052c0a88b77270a238477541518eee0cec7fd850b0eda08e418d838b01f62e549048f42829703c45b28b09159e03545b28bbf17c218520a3c3db01be0542078c4dd29a61ddc3a48cc521b2293c2fe8231148647e407881d7028e203c31392132446169436488510295051e0eb814721b21374a6987770e92293c11891f90eda290c2fd85fd040e33143e786570cb2067c0cb8b1f16e62b2c46781052125065e329877709ba1d2486c8a4f29a608c43b681470cb213a40cb8b14833f195c4d986590ca613a447492ad18460a54207819717762c1461990b3166d065e0fd8631020a2b020a5c7cf0d1e484c88b819d205a102c4518b38828f436426e94d30eee1d24527823123f2331443f80f10eee436426e94d30e92293c1188e19148617ec0488cc50f9e051c028814b0ca646fc1cf8127012a065c3fe88cf0b99065e18e8b9282971374a698777101e189c9098a44828f03c486c84dd29a61ddc3a48a4f046247e466283cd0cb2203c31392132446214447440f1a1b21374a6987770e92293c11891f91c32331430f814b028e03c407581331f3a11e427140f18eee331486c84dd29a61d24527823123f2187c0a581470eda13a470c8a430bf6024402880f11fc615640d1840b21a22384a378851237e3f5c6f7839e82971374405888101d637da0a3c61f21b213743bb8cc5028e1e1c406805111c242b20a3c61f019243643bb84dd0e92293c5218207198a1f3c0a38a4500a2052c81381c3038d051e30f814711a2065a0a3c4dd29a643643bb8749149e08c48fc90f30c3e17ec2ff8091198a070c23581470ffe3e741e080eb033e0f8c24b41478c3e) (ReplayFast.packedGroup 6 0xc143f9416f82de0ac2244c8330e3e33346ee886d1ce20c6e0de891e82df190c18d810315f227f424488d9170e1eac5958ee3093641140b7449b9ba612aa0b7c48902de0c6c0818af913fa1eac5958ee309361f3c3e287c7058212cc25188a7081e101c051c2c10576028c004856d22161f0a251c9fd0fd20c344d4894f12360c7c022810315f21a3c45085870c1e139404290a70f3e1b3c36f81d909462afc1af8ddf245a0cfc2a0810b1f862d02272c10315f214b42d4882b194a00240b88455216a462c3258abe89670b0415d8a51170606ac6c88009162615b488587c304a1126e45288a307fe2094415882d16fa126c34d84ab81222d5224dc40f14a22e0c434810315f227f44e5830d0c1e12546c88b130e8e101411290fb03b22afa1ffc9fd117222ec23f89ef07fd1226434810315f227f45bf87d30b9a4ef48228e791a3e44e46b1841d071a0c0423f83ff863e1bb4439438d8f6a1edc39285830b6228cc2b2416f90d2174c4708b8511b22e1c0b78b7f277a382a0b7c10315f223845c288d9170e27f43d58b2b09120c6c1c688a5081e05bc24d807907fe291c04b84b28937167c6bc416f8ba6040c57c88e1170a23645c3831b13fa1eac5958489071a21f419088a5081e3b8c4348075093602642de85bf14d64ad412890fb02de2afc2ff81d8893739ec72a800889132e1c02285d316fa209443987cf0fa62dfc3e287c70b7a164c2bc82bb0afa47fc2ff807900122d540b581fd25262c4a1ffc079148e0aec2de857902fe10221c6c8690f9e1f8c3e28b7b0b7a164c25594d50be50c6e081831b0a9e190a18dca51170623645c388e1170a11140818af913fa121424488e7170231843d58b2b208a22ec89c8ca508b64ef44168b130676443469583870a5614b449f80fb0472313474d8107112e07e43068911049e126413882d31c5603240cf836316aa081c75b80e285db1174752410382060ac213ec7ed063d040e3218045069a23645c384e516fa040c58982ed1656145413e844508ba117c45e8009063638540dd880e8637190c46c8b8709ca040c589834d05da145413e84451656117422f800909362d541c68abf03ce0f4445e86cf1176206c21190a713fa24fc3148d73033e1fac45188a50d1e0b5c16d887d0636174c5bd871528d2505c63f856d1f4d0e360228b7d0d0e329485389fd11a224fc24a80870a562ffc0828d73132e253401a8345071a067c1278fc30fd60ffa468ce150202203e5b393670719126e5288b8311b22e1c32184e516fa0bb413e84451656040c5899449157e126c70a81fa8937011465290a713fa24fc2958bff020a225401a86311f86126c5a080f11b3a2dea176c1031626190c46c8b87008a27f41f2844b06863c441768ca5221a03ec1e881e719c6015c5aa427d96560d3432188d9170e13945be851521ea0b045ed84231cca040c58990a713fa09f431490e51c2a12544b489a1101e1fac3f4830d012235cc5aa480f869a2c4c45188a5032a107c03282d705b61a7c43a831b10362dec95a84b1018d145643489fd16fe4ef43e98e791a3e074c439819505ae1624402427d884623645c3864302062c4c8538b670cf62dfc3e991391ac6114c0ffcf150fe5040e0818b2b0343116c0ff41038c8623645c3804509ca2df40d088bb117a206c08186dd16ce09f45a0851524f6270456e8abf008e06c228ad2792281040e43488d9170e190c2728b7d034222ec9de881b20ba32941f289fd00ae24fc5aa8629020649ec7c887bf24e6024c38984650ada049c03b920d0f9106861dd89fd088a113c93d86e718e606845aa80570b524394004812316cd139632188d9170e27f48378c61104a2dec45c81bd101e2c4c1dd88d116561134272805716aa040c3c68a3d168214545bf44e58db61392468c6430846317c8b48a55034222060799292901f29445c188d9170e190c6308825117206f48378b7b13fa429c7988b2b18be2b7447a824518161fca0d6c1ad03a9005e1e780168c8723845c2427d94a22e0c2fa85fb04f913966308825088a113c45c839706bb1fcc18ec23918150bb65958a51170628c41a190d484fb1a841dd8fd1233e2a9c103820116f60e6c1cb9297199e18f48df8b7f035e47645be87cf185907fe639842d01862f6a0e0cc991c52015a0d0c10316f1050e1dd91bf092e06840e082e682070eec081909506de0eec04881ff0bf60392081c3bb15ba050c02885fb249210d4909840f0afe2afc17680c90206024400e842316560eec13e8b4109b217a475185591d0603943b18ec284fb15fc307804513fa011c09d88e71702411c453818f0b0d040e30780450c86194c5b38b41008e04ec09b8103114e063c34f827d03a90bb61dd85fb06e628e40484143886a484c92481e701da19546c9862709b23a7a022ca5117060e842a7804516aa050c56e83b507562afc58980ed145a3dfc8b482ed015638320a1c54f028601145aa80910742087c69b414382862e042a7804516aa1f8c3e98b7b147a2dfa0a1c8e716f101165bc82b114a22e0c0228b13075a2afc2a780191682050c18e8b7a828721a45288b83008a2c4c5bc83ad157e079c2a7801907562b74407860f0742227c116835d16fa36e43bc891d00fa050c7ce85a30ece139446c912286bb203c0228b1316562de479885cc808b153c1d08a511706)))) (q (q (q (ReplayFast.packedGroup 6 0x11c40e48203134246640d08899055608040e280c326aa01d40cc901b27720c5c92c83c51b150c5e0b7881b109a4b7415ecdff0f6a2b945cc90bf1601080e84582bd09f507268d88471073e08e40b7800d062e09a410184b3081a188c0e488d524b2206c94a431788e20e6470d908b0d42024406384ad062e0b1c1ee4317802a11c470d8399073e05bc006807700e605fc2359259108e1d8418b88d924a212bc3338051215a0604a40431780e60efc8ae8e6682df11c408d839f02de38d48408cb1062624242fe874b095a031a0cdc19b11c505be08d847109160e620a2c00d114e3c9c73c93fa823711c4006811b02de101208dc00d08e2046c15e831724b2236431d81448a6f12b43a542bda1160b1c03980c2823711c400681a1057a046a0d0d2cf0965046e15588d9001a11c44d09199074207ac46989c524b227cc3dd81230236002442681a1091632c40ae80c3030617ec0068537008a3eb45c693d5114e106c68f8ba5187a157433b47bb91a627143dd925893e749740e28c9a8f772da440d80fb001a01143178b8d13e619bc3dd87b70e3e1f4c5c58847171d27ce4538d1f081e2e3c658884d038a00224e2c00d08e226848cc81cd2242236a472c00d008a12bc33a48e382fe031a259c4050966103246dc3c5024d234e46c8b929133003423889a1078646622aec3410ab90f76245840487b31f1c05187c484e706e40e74169890e2712090c6130c2a034c47640c18cb228d2034c069002b22645198015024203040b488da802b0f7400a827307b244da3b2c40f26c109ce139938082d300542fd88e502d109ce00a8ed711a61d9431488e311ca2e3c6c1816982d227ca0f6c27303d9236e7588edc87bb030476e88db11ca0f740af8afa9467234c74a448f801a01121ecc48f07b117f610094e8855b29a415643038bfa0112060c8e5002a0304469876511c64ecc9688303117128c66b28b68802b388400a89f2818323940604a2790363842060c8db07ba00540608b568b9f041c30640c191b6239404885fb07ba030446994430ec9170e2e785c30e29280e8ec82ec93fb1b4c57b49f391b60f724d7d443281926861018e35081a4b3c2138d74924f455c493476389621d8c062839e9227244c03c496d804a009c1b345639dba2cda2aec5630aba25ea48dc1d70a591bfe7b788f287bf34a432040b5816a0f7a37dcfab25b61bea2b7c3bf1f564b6c93a40b7994a0d0c05b80050add11e64e0847902361bfc61f4907912e23c63a8863091d70d042a14045808a2de2468c461194522b64f983f29067033c6ef82db06c1203e12e8c5d0f8746fc81047ab88b619ea388c44505da2fe462e4643860a0fb448f45f18eae1d6c39084f88b9b0c1448f45c98f8a17c444945bd912a1d442c9c0fd0e5915f62288cac8acb108c1ba8371079e08ca2a7d0e70e1d151e05885448a2b1a8416191d889cb03ec70d44b3833635d2251c8ad268d11ae0e4854687ff131469186170c26033c106881486530d2c2a141c78372071a188c82521ca13cc62d875b0e4609320fec4f303b31254388832882e3373c048416f94ca1032022c16f1036011436788d911722e1a081c7e91e2901162e688e7170205bc40d810315f227f44708b8507fe1fac3f4831111e20c7c45d810302de239c4708b8517020ffc3f18b7b0fa62dfc2728515096607643f587e9062201148ff817116fa3994235417191ce2e040b7881b02062be44fe8c611172229c0de841d063e0c344ac817116261144376849510f6302c122816c82e3239c0818af9037a079c0b7881b13fa0de41e2900705c21c0c5b387bd060a48ec3ad4045862212cc4708b8507fe07640f3810315f205bc4738b81008a1f4c5bf881b09ca14543f487eb116a27f403a842b16aa374c45388bb063e103c732817108d607f458983c525260b846fd80c324a911ae40d88530a462c4c22884a282e3040c57c88e71702229c0b785151036192c7b5846b02e22df485388531626148e1e284f689471a840b8442b80ee195490984a30e290c4625988e1170a0ffc0ec81e70206239c5c087d316fe13943f487eb13fa1a3c188860f0caa161c38a85ff030610ac251c59322b60242215d0b90b910c4625988e1170a0ffc0ec81e7020605bc4738b810fa62dfc40d84e50a2a0f943f58b550d3a22ec45c81bd0856148c8ff849706420c446b484a28a4701d42a7442b91ce2e040b7881b11c222e45c288bb13fa0ffc3f587e90d3a0c7c45084b303b21f4c5bf8045116a040c57c83c516260cec22881fd06c21bb40b8863910a61844291842b1681153e4738b810fd21fac4fe8b550d3a0c34450810302de1f4c5bf881b09ca145445d88b9037a153c5aa810315f201141b080cf01920d7c0f3816f13fa225c54a82090a8209c424c872105a62df4061928528b2479a2a7c16f103622ec4fe88e717021fac3f4831f12e6040c3e98b7f09ca0f9445a8af906762c4c22a82f50946170c2c984f7260507660818af911ce2e0402287e316f613943f487eb13fa2afc2a7840f23fe229c0ec860f09be161c3a5820700dd153e0818af902de239c5c087d316fe139428a8abf26da076228ac44505da31844298b7c89cb2e044fe87ab165512ce3e7864307ff239c5c0816f1036040c57c88a3208a229420e83fe89573c4487680fd02ed126e19d90d48563) (ReplayFast.packedGroup 6 0x506557826c81bf15d43e2401b8aba47bc00d8b148143365c4d0401b8036025646c8b228037157400d85e311ce2134027865f19ee0e8445a809501421cbc08c8b1900120cbc14340a1916a0254473884d0742238432f804f03ce056c67b80a101be52643c888e9054a08849b140df8f0a1db2050c84d009e197c4e28df919ed025642683a10aba239c00d88e10bc6013c32f8cf703ce025400481190142172c102826e81432134027865f19ee157400d85e30742079c47388e1012a00240ad80c901be1e1412b8555014212d4268861707cd037e426804f0cbe33dc1d081e711ce238404a815b019209bca4c90d31f523cd41f34095809e025412d825322fa52640d28140803747bc473884d009e197c67b81e70742236448480df0036025412d825322fa2c640a088e12822069628188e88037013c32f8cf703ce006c0e6803922f9006e32f804f03ce056c00d922d034a23842e5826f2932434c55745cb8cbe079c027872f04ae1414050917c81bf197c02781e702b633dc06f8b190f0a1cbca898a5d0aae15648be88e10b962ab438681a50b4219b459540df8cbe013c0f3815b050e0ccc47094110f224f9c2ab82a50ab201e411084a901bd0a1e1538791050d006e32f804f245a155c2a881a50c4a1e4400d8cfc850f2384a0841c38c5a18bc143852b074e041c491898928c6070a59bd3cf166d2d361a683b1022503063c880f1009e03025a0c44917712cde708830287331b9ca3e839886930d2441b4b2b8d521ab403c4b1f84ba01b205fc17f017d2c160bc84068e4b1c94582453b8ee614ea589c3a507b92c1639380d695f3199c574876311c212ba574c8e70ccd22c697c946b257506763a287431486168445886c5033a102a425c4d3022a051e0f081468de7097484343318ef2212c12d83310ed6224c379874295bb09248f44acb954633240864aa789b6134c92484470a0128de3b989411c064f4a4dfc2452545232e15590f4855b0c0415647d78ef237f22fec6b30bf910be217837106de03cc2e045bb8eee1a847fd850b0b751f563eb87d50619230e2fd8ed290b726fc6e748318122363428047618bd64f8a378c3031c7d17f635880788bef05fc36180e08b83102c51b85fc8af302542fe90b288ef1d6445d4289875e0f72132cb7116de1f4c5ba4185919e119c0c240c581ca03141cd418584ca0614811920124fe0022132ca9508ee235c8f5826304ca1f3c24792dd01221d8437888c3106215e466180c50512362c2fb85370b823e9ca0e4761a3d6098c465885b0ec2427485584ad007e330a545ca8b15991d8e31187d309f511de3e78a9510a21f1c55391db08ee3ff415f8762957f18b45ba4aa78f9e2364428817b10634294661912118c91ae638f883118a117be2f786b9207d1ebe34987ae95431d0c3a5879114852a760838544952b236457d467b88c219ea4d9c721059526764118534918304244ce458b869a0ecc4d9815f15990cae13188c0863321d42c5887a841b465c18c89c083c7078c356871480bf017c106416d82da0caa548c01d0d41196e44a865a921b13cc48642e188b60b821eccd4907b1000e3e9800291f74ec447d46cb80e6527a336c66d0d951b1633686c48d8719b46ba417f8cda05fa2bcc66d0d8503de3368578808b03dc02246b38d660112341c683008905ce0b9804482f305e4022468b8d160112340c68100891abe35780448d631ac402246e98dd20112372c6e500891b8e37180448d5b1ab402246a98d5201122bac575008915ae2b580448aef15dc02245718ae20112301c603008929c624784b2838b22540e24531804a14c2106c58d041925b63498f5291bb25b446e404b9882012a24dc3a70935122e2288a7080ff122c03f42e1878a0b82547c69319c129f620b8a7c879319641e445858efa161212cc3c304b12a2e69d84ae94d334b4257432d865a12ba4a0c78b128129961da8cf881af009406b495380ba254a47dd4d723ed23b601388fa82231e140884891805223b2433c0271121153632f854c8df700a4433446388c647821dfc3bf0df5148e8df8522872b19641ca4a258bf628922f2c77d0bc929463c28a5e92eb009c4ba42e787760b9a527c3bd29f11ae632c86b8948b194c73a4a398f22503a0a4c777029128d63298ea29467195488d42298ef208a2509c797290d028e16180a293e731e466049c790024faa073c0e7012127168d28ed2936730dc2b147958f2a11c24d0d18104050f9e1f38e3e8cfb19f42b14909a6ea3a52379c4a90de5044e089866891d3134c7d448e38d9e359a016ca8f00591a36346804491ab407c02248d3976e360c5d44899875a2b12431c079253e4e5492d8232802b00544e3484d802a26ca423c01520051eee00a8a128f6b005443147a3802a4d5a3d0c01527151e6e00a939e8ccb00543324669802a2ba2333c015172118ee00a86668c4700545d7455d802a2c7a27dc015176912ce00a88e8895f00545dd4471802a2d32235c0150cd1103600a8b0487bb00545654383802a1e8218bc015174d0c4e00a879a840700545ce4201802a1e8a0e4c21f2845048e0918ce6838b1c6c38e888483430594306419b89e60e0a08dcd490d41030e5d88b9f176e2d8c3cc8d32801b11c400680c3012a046c1cf943d062610140cd840c8187003423881c9040626848cc8c9b001a)) (q (ReplayFast.packedGroup 6 0x21341d291ef074e2a5458480bb01d61fd47ce8f8b0ef202541ca8a24812b213400d83a5074e2a5458480bb01d61fd47c587790ffa2c1c8f78f9d0ffe02543e783a107ce04442a68779009e197ca898b61283600240a491e7028d0df658389e5161222f457d864b15ee078e36e80568223006c1d38b07109a2a548f781e1227a279458483a1025a17cc088844505da2bec45e8af10d9e02240f1412d809e396c7348b6126c61414474411180360e9c583884d23de07841d085f315f6229445f840f03c6125c374832f001103ae05d884d00360e941d38a95161247bc04a87cf1f1247c44038b0701d60f9c088878b0a9903ae08886be8177213405d83e701d643643ca40eb80360e941d391f30a32213400d83a5074e03ac00a80bb07ce44f457d88e1152a2c242d18b0681d702ec1f3801b074a0e9c8f78095109a0e843fa87ff1f3a20040f0839501d617cc57d8655242604b455681548177006c1d283a713ca213454a8b090f9e09c405d87f51f3a1ff489e818305e22c1a05dc557074a006c1d38a9516120e848f7844508962bc42ef913d08a20df43e780bb15ee22e43188afb0d5623844b594c910ea43a416b841e8bbf202c0f084270ca102ee00d83a5074e2a5400a8b0923de1f3c89e8afb03ce192c05d88731172174c36788e1291e1c522abc01b074a0e9c2ef4507847243720a0c64f009e141c2ab815b001205040d18caa8bbf2a5445d8b08874b025400d884d074210341d286ad100e202c2ef84ae8d7f1e2c51245df87ba177c0f083370f9e39ba356c4d10b7e12cc2df84af003610341d283dd012a1f3c42683a103ce1ab4004832f02be22942b1840f08ba125a356c5bf095e1f3c721884d0036025420683a507ba134448484fb0b7e12bc2ef81e70742461c3568f9d00f20054a47859f1e76358c2b186cf160a1c5404d864b1da51ab620680950b7e12bc2ef87cf0c4919b658285628c4b006c20683a507ba079c0af88a30ac61a3c0b58b0513f622fc1f345df85da17460af85628b7f238433345578232141e3278e6889a323643334095812a0d6646c801b152a0e9c333412b809e026439785070c9e04ac2ab83210ba621e204ac90906b2025c00d884d074202548f783a7227a2bec0f388e1160e13440968f9d002a43642d1c003051e2bfa096c65501d617ec0aa812d012113461d0884d003602541d38afb11c22c1c8f781e712120d6489e89e50f9e09c41f384d1002a3e740c1850305e23e2c3bc854d917e0d3a281c04f0f22178c32f8e5b1dca3a12178c8a50d0e0bc443a44d187ce006c04a83a7109a2bec4708b0723de079c4848359227a279413887a5103e51bc05d80790afe347c34e8e7903a60bc685382d710b102ee484881f109a0e8419982f11b9902564848359003621341d084fb081a199c1d283dd03ce02547ce801509a21b1c18b930b017601e42ef85990ba213a46c740bb80ee0ccc05d886c89a324241ac8f9d1376006c20683a507ba079c42683a109a201dc19980bb1175134642687791f3a00546458359003610341d283dd03ce13ec4848079291e177c2d1854d051e4c2c38a864b0ef213ec769809b069f1afc46a428f8ef2289204ac66700360d6427d89090f9e21341d0807500e60d3c4708817095e1344769828f036a0c5c3bc809516c20df485488d4836b485479886ad0dca15d40da428f86420a7414794b5216e0c5a268c84d003624242688317104a22ec222844b18a6158a268c77908f714443ec434f91c20e8400d8075081a0e941ee81e7121202ec039835909f61f3c4268817095e0d3c864847a869f0e8400d8075081a0e941ee81e7121202ec42684d108f60256a5e8ed3003610341d283dd109a025432f8c95069d0256429801b081a0e941ee81e7109a228c34780950e29134623d8853050d11ee630831686b32ba41abc01b04db0e9c8f941b58d1a05cc2b140bb888a112c24b91ff0ac502562df88fa8037157400d826d1639006e58a8095036a006c05d884d117622f440d882516321de414389c50da60d3e51088d4850f3c0412b86a0836b11ec58a855d1642111457781b502be2c2c14388d91212358c45c879f002a206c4158e65123e06e446a87af215207ec5874287964221a405d884d081e47fc45287cf27c20a1c1f39147091e15c46c48908850f47fc26f809104421d2a0dac09516422bbc822815f037a213413881b5209e05b422a894f12ad06d645b88b516422bbc0af8b0b037a1b3c2ae91ef03ce111400d879510d20e8443a887b0f9e4f842ea891f05ea0c140da8497081e47fc21583e7228e096e2b88253a2b623520dacb2115de057c585801b0f2a123473281b516321d6c27986a1138906d673281b50012214c1ec8406836b05d43028633160902ee00d87950aba2bbc8f783a11342096c507913d255a242458a81e7050e111424b88e106422c843f1907b017622dc43a40bb96421f8c4f4887d0bae094c3cf835906ae0d3c20e87030e6e0c340da81b901761dba143cb1511c24ab448488bd255a242414386dd0db210f630189c4850f1574507913d255a2424577801b0f2a2684590907b13d2213413888bb105a329424a89570a5a1f8c0b6887d0bae0c7c20e88a484df22740b6426d91562bba12dcb15081e15744d088e111ce2c84720913c84a739045904205903e21d20d2c43d0229) (ReplayFast.packedGroup 6 0xdf442685a3009e0e844d087a30fc61e14397866703ce197c35f871522fa01fc2f48624812b03ac2e584af09f602842e585a301d602541be884d074207340968666839b12bc27d88b5081a0e8418b8d9b0ac612cc3c88cc51472013c0f3865f27ce12b403c92150a06050476941cb81d613ec2d1884d03961cbc6c18316839703ac2e584af09f622d41be884d0b46013c1d085bf03ce197c621917d03960734197868f0e2a17a41f389a10f461f8c3c2807f0c4b461c312807887cf168c1be80eb0b9612bc27d8095003621341d0812d21b20c5c1f386931e6212b42b1432f8b460df42df865f109a013c1d081e722fa025c07585cb095e13ec2068095003619343f182030f2204b418b908d104a174c197464d81d6172c26145f3a3b215522e5c8e10b7f03ac33345a381d616fc08d4555857639cc17686831d25139e3bc834e82370d6408d44cf895e1744206437b9806092c39085428497300c3ab87550496133a08dc0eb095e13ec00d840d012a2134484837b103626ec412831707c62684273811b0ba1139e25784fb0fc63b4c273828721b6158a1f1c7790f8a1d0c51293a286f70dec25980eb095e13ec206904512121a3c1be81e701d612bc6608095003621341d090a711722f6436785630b460f8c2e9851b0e2a0c7c32a869d07cd0f8e2d18cc104e215541f145a38d361a5c37845558d3221cc2568af88a37429c45c86ed11750dee25980eb095e11c427d85a30142242445c80eb09f624242f985d3003610342578d9b0ac60df40f38095109a0e8436786d31da6192c38a85cb0666484c1f3855506f6146c3ad45cb81d612bc2e584fa8be703ac20684af1b36158c1be8095109a0e8425685cb9a3e00522d1c0eb00361034257890906fa12cc27d8095109a0e841974555862e12bc6cd8563095a08842aa88b88443088412b8eb68aab1b4c3508ed2865f366c2b1827110e62be425690a711721b6436b832e86670ccc21282bb250512b60f383a505da094c212918684a7094c2b891ff029201e21d2c57504a50cbe43987eb010e2574193887a810325644d5832701020bc604286de853b0044143885305da00240ed811903a305e40e84287802235243e285750aee15c4176800923fe05d210bc82d0c9903ae00d83a701d62bea06fc85301bd03ae473821707ce07ec1d0884d06fa0e9420788e7042e0f9c0f3801b074e2a542f980eb15e20a1c1788497065e2c242738b05001218a432a809722fa0a7451242f196121114327421780360e9c075884d152a085c58383a5012a09c4178913c86af22fc30142f196121a1c578840f13ca43a435d880505e222fc166881b1f120524152c5a30f890a1e00d83a701d62bc442685f3074a103c1be83a1009e1e143978afb03ce197c621812d0d7e45f4966840913a60a9412b85cb23ce12b42aa40eb86ae44f432883e7074a006c1d38217160e106420b884d152a2c244f2837d04e20a1c34d88a105e220b4415885901d621f235fc04f0e5e197c6d8917c825b079c32f812c850f0d5c89e865107ce0e9400d83a7042e2c1c20c8417109a2a54584844b0be627946cb89a10d0e22ec853831f103609b414389c48d5b1dfc512465180360e9c54a8b090896193e2fd8af7192a0c0a2f9c01b074e2a5458483571f162bfc32785f30029193e00d83a7152a2c241ab913d1f162bfc1d2840f1e6222e445d8af1088a399435089fd11a917ce647837b86f622ea2d1c57100f10e9600d83a7074a2bea215d17d039a072c522807900fe461a1d2c01b074e239c89e88e1160e0e9472089a0874b10ac426801b074e2a5458483a50f161de47c543a5874a213404a841288570e941be85a30caa079c00d83a7152a2c2404a83a117b22bc44708b07117222eca0a86cf088a1c5447385d3227a532443d8321092e10ac8ff45a380360e9c57d43a580360e9c1d2843d98262c1a1d2c3e7114e1a74349869b00360e9c54a8b0906ae44f44f288a5214e1fac18f843d04db326470a852c812b0df400d809504da0e922cfc7350e761c7416d8866874b199c1be88e701290df600d91ef16261032088c7310e75025608883a5012a0df4238840d13421f3c2fd83e70f6a0d6a2abc6930c050d6e1ad8f66874b04441d28909003602544d0840d06fa3b4c2df87cf095e139c39887cf0e760c0c3da454d905a0c9a261c8a3095d0e9608884d086fb0444268884d022202541d083a511c20df43d143a58cce044604a801b109a0e841d38a950222085c8f18afb06fb1cbc02781e70cbe310c8be8db1039a0df488b9187268d0df63c2871500fe17a48c38818842f006c1d38c12829305cc0a3d10511a9044600d83a715f6238400d83a713ca213454a8b09012a44f44d087cf04e22c1c57d8111028e19546cb83e70d3a0bc20a3c3a1109a025400d83a7152a2c2457d81e70222051c45c88bb17b21b3c2228af10e2a167c40c91ff230d051e88b9347117611148c341118f2a44f4426801b074e2a54584882d160e279404a89a10f9e09c445188a5032a02ec43e87cf00360e9c54a8b09227a2c1c04a88a5114620ac40d89a11022524c07582cd208e0b6c03c8af11ece16641f38c21012103ae2c485d3032a1a3c57d81e7160e2c244f283eb100a26942258eb101121a7c367837d0e2902ee16b885902da353c26189590e3a085c39d40958036))) (q (q (ReplayFast.packedGroup 6 0x3cc444c48ad9e62468c7888343089622b260acb15165a3cc45c54a878da62c545968b691e622f645438b8a982723848708a6d981e0f3c4708a6d195210bc679821f01e62f6c22285f3117a1b4c3508b6898232be45af4c0f94da23845fbcbf716ad2a1e40d8a8697ef00545c48b1515822bec604833b219a35ea543c785195d0a96596866b103620945c583cf087202f43599413054922ce5978b271a322c92281cbf7087223845368a870d1e02f445987cf0dfa140a603cb89171e2c542e78b2c97ef23845368bf68be717cc5fdc429029245b22f9c6b30d622f7403c82bb0be52fe65c48b4318123dca5fbcb5715f62b0437e8d2294db0c0c53688e10bf62f92536ca6d06062fbe4708bed8bf62fa67bd85be94db0c0c47085fb14d92f9e306873497cb16fc2d188b721c129b62df85a3103629b25f0d3ad1659044e344811297af2bdc90a8afe97ab10e48bf4a81963a2eb45d28ddd15cd23ae5af8b5b25aa3182432c52b0a5a150c18f86911ed504b61ed812c897b0c14540447b88961d3c79088ff23463a1c23d88eb10ca081c17a84bc89c73afc3698b6f09c62ca25e7cbcf0c2d298602a8a6123452f4e2628f73179f0854067876e87df207c6da8d33208244e46b18c1f1b4e07bc18082cf07de242a5e3c89f019e377c1b082db08412f0644b852d092a14ac30682150782377a57ccb5d25aa44e2316c3790da638a464a879f088a247c81084108b6f2dc43698af9192a18b431783090b6e06e40b449a1931e22541a590790a8a12fc4d086128b9f4174886844b17b23c4449f85cf042d2eee19d8e15112e429c83b871b0a5626242a18fcf020e18c25dac107215116562ca8bb509c63afc3698b6e89c7207c5dd4137808e299409b81d501fe138a5decb9b1d662eb22cacb1d1fc216525ddcf3b0c652ed659d864d96162ca49e590a88b2b2ee458e8b350896193207bc59501ed2ebe61e8b8a821b1514494852d021a268a5bccb5516f10f3661883cd112d23ce09488f2974f035c8658362973b1d9c3b4851107a647425c8c3bd27052e1e49790ce970b21440bd891d0f8e0f4c8dc91f92746431c835497d9ed6184c25f907712fa010a198c6090662285a5c1d14900692e06886893e81b336f406c4b7f8d6222ca5bec22711a90dce070837296f3218438c9077112e0d04448861706aa4ba23eec7190fba2de2021c615008619d25bdc32b11a92de6108873696e70fbc44b463d8d42098c6af8aad0ed218f4939820096cf00a4012802722e227924f9c9f313c9017e067805e96c3130425b834896ab1a547cb47b1a1aa1ec2589c6d31d612c163bb8bd685df0bbc3ab499fa1d6267a57cce1116e12b2e1f78d268b4f17a426d85a691e30cec1f68c310e46150c08388f09573163440a4aaf95aa494c55b4855837a1732322c5ad0c8a215401c4aad8a161dc2322c5ad0c8a3d0a2d6c50b228116ae2d585ad0c590d261a4830c94c307e412745cf8b9e225a4e2c3191389131e2968495063e027426389d6897b377c25e4643917638a432145a78ae2169a52ec4bf1325291638d80d6944b225c4d68c2e94431de49d44a0f8bae164443e49fd8e2e40942798a6092331cac3d284b5096e3f9448c8207000a07e45654547a01618bc7b985490a8d27ee0b9807893a71ba400449c5933e21ea4d2c4c517fa14a4a1b85d70d452686a1b86a29213061c33b42a597ba0a9241ec387112e3a1c9038271040105d6161817482d305a441e48fb8c1a225a442cf21110923ae3bc847b00fa529a474c6d70b3a236e34a8fb2915f206c8a046df991622bc36f42ad9ac644e440f8f15037a0ab2455cb0d163a2c6c88f8b0e913b43049a1487996ba2d7c04d8b52903321443e3817b09b241ac3bc91b90f520f4a40bc7fd100f352404847b5928e0c323d0c77914411e5606580fd02691cc619f88ea8e1b01ac5b445c58b8a03da378d07707bd1b7e0b98406814302840bc884289cb193c64a8c6116d9132658484c915ed097e181809103f61b7c12f8c950da642a422284e5135d097e12f8bb28dbf2c24580809b16051b1e70886d31c5219d410b9005131e1a92156c2ad183d1afe5c48b2d162a4fb45c64683974219b65918b3b27da2eca328cabd192a2b3a277ce7f16a22ddc27786d10c59193e5dc8c9516e1193659a8ac9163a35545b8462597e61f322e5c3bd085516fe7088b688b4732545b445039712275c5c542f981da0be226cc17b10a20fc217cc4d905f110ae2fd80910e26039612a80e484bf2e8412f8d03177d0f9e13180e4873f36cc3eb84df0d7a4cb205ac0b501b50e5e1f589a486fb07b41c3435988b6098c1cb88db073d0cbe3bb850b1c6107362b887ca82830f645ed412b884603ae06f801105da2c1400440a182e602547658044812b15dc3e2407f866e1dfc4738f3d1b423c2455c401581d62ba4075801506b23a5200dc659072a1cbc3c2804f03ce10ac621401581d60df442685a30b9622d400d87a30e5e3b4c3c28095002a13ec02783a10136199c0f3865f0d7e1e848be807f1609006e075809513762be400a84fb06fa21342d1801b074243643c88a39009e028476986670136079c32f93e7025a396c8be8079062e36c40d18f310cd9028633381e70256050204ac0eb012a02841f386668397180c76940a1812a1a3c0e586cf01d6172c25784fb116a) (ReplayFast.packedGroup 6 0x34c1568439171a2f8489c8445080e1b7c0798a831cce17f2156c43917c22fa421784850591034e363843911c2007c66c80d30bfa08bc3f840d3803e1b1c21c8cd90d1e1ff447080f9055a3b6c7d68b1515822b7c5ab90a71cfe184c30a84b5019a034c7f28207097653545a18d711daa36f425b8325047a25ea25dcb15243a2e2c79b827f18c2300c192845309751b1e36586c711c203e444f86030e211b2e36388e101f20ab457d8b5716aa3b6c7d68b15171a2b047bd8adf16ae0cec87690a701aa529473f8f211fce21922aac5550aea1b2a363c01f0ffa03e415688e105c740b4105c8e115822bec5ab8b2d01aa082c54140f9803e0dfc2fd80f911c22fa418140f9855a007c47087fd0bf60b8c07c84dd15421f1c40d85bf06050b8e00f82e311c21ddc18187fd0b7e206c3e387c5077f0f4c8358770855b007c5ea88e1113e0efc15686c70e2327cc58a8ac11ef62beca268b570b7e03548c58cc90c2a43a416d8ab88d8f0ab447083bf003e436436393cf1d691b1e00f86bda1b20a3a35bc1a519b10e7e3fe86b7073e03e2359c7cf191621d40c182fb10b20b5453b463d968e2c347988b24877f0ab44708b15171a2bec19d8baf11c22bec58a833b1582005400f87790bf62d5c6048d7b040e3cd43a442ad91c22bec4708b1506762b04500801f0ffa429c6c882ad182a2e2c79b83330be62a0c6018e7f18621a3c35e852b16ae3dac2a142ad8ffa1de41cf940922262d5a111c5470b8d007e470801f171d017e13188d4803f23845c4801f00be1a9c111820711c236d45c6422380be238411182ad1711088e00f86a7258610e447092db251e2f748b683bf07fa18f411187cb0b2e4b7a31ec3fd01c208cc03b87cb0d8a15da106c20d046e465a2a9c55309ef46fc27b43bf8872007c96d916d17ba1a9c96188e117920efc10f86b10b2e038429c92111036186685085be855b007c02f86a708722384156861911c22e2c79b8c610cc2111491c46198776154c8df81430dce498a2a9c3fd23b2189455544818d4218f4091c123211d0ab600f805f25861a9c10f82ad11c22e2c3c78b691b061b4c46a443191aa180c1f3440b88b64402156d27b24e6203c232855280bf017c00f88e117122e347bd87d115f61c6485f8adf055a0a646d342ad88b61d1c8808b8b055652ba02fc8e100be2e22152c79f017b38a448f405f817a007c4708afb04be2cb481682a5078a0ab45ab8a01025e32145a186fd1df63dcc5fe943700be2f3a152c8e115f6097c59685fb16d2439415282ada5d62e2a152c62d0605097e47090a1049a2da43698d83193218b45c540bd91c202f45c4424d8852087622d81a19cca235205ec8e1017a06840898b6715822bec5ab848115bd0686470801f017a0f0c138837915f62d5c83b8bf9190a2e2c79b871718c219846c18ccd060a06f412640bd843a238405e81a104be343481691d31b69097e00f83c30bf6039404841a1817a007c1bc88e114022b045968afb053240b41d980551a4a097c0d08b8a84bf417499d871718c232dc666859d089e09343f28a9283432cb4560860f113e203c1818b690766349450085bf112e1b1c28e81a1042d02f600f80bd04be007a05ec45b08524db200fc8e1171e087405e801f08610a5e05b8bd8817b0a941568037003e04bc4708b1516860a5c1d58adf08162d5c60a86190179102e07c8a2f01790a5e58a8b2d0686280414b42ad91c20a94097801f002a38045b38297962a2cb414b910d08962f6431480b6852f43845b486d3180d007e8bc821d003e0a944708297295600dc1e8903d289233cc10380c91b6a2d247b98b5c852f007c15283db052e00dc81e944919e6081c08f80c91b6a3dcc5a44297803e23841f28b8d1ef61f4457d8861183e35640f782ac851b043424a8969178d007e10e82a50816007c1468014803f102c15288e1003d0a3690d903d17ba0ff450190f4803f0f94097889f162a280456f801f15f60cec10986b3105631bc43987e51199007e01b828d003e2d0c34782968d67429c44f833b1b22084c30e8495140e06444b4842105ae0274032828510fa3d24290804a881710a415288e108161acc00a440b91c22c5421482a511c2102c359c037003e2d0c08f8f5b0c331a3c5fe440b91c2429c1528afb067636442058b6921ca14b42f98a01176a23ea205c8e115f617ec470811f1b22429c500889f081622e42f984fd9b220cec85386d71e7e2d545e0440b940209c4097882b1e6e085c24a872f131e23f45a186fd00922ff4a1b82150d222692152c40b054a10c64708be0854b23845c788e1162a0a9476d88e108162b045968c152646468c5ec8b690472206c55682011739102e4708b8f11c22e24218840b11c22e34253d139103e11144658c1e886345e415288e12956102e1528edb11c218642188fad0d66102c36c86d70da62e245c78b1516ae2da4853852b131229b42228c6117161c4444a8b83006a3fd433784bf09fa129a536c4291cca29b2240c0d50c3a185444a8481217d1ace47082a5150e10c630c88e11e05102e2148bfb0d661ac403c82bb0862102c242929c950f2e2458a8b5715822bec6508ade8c33238430c9443117a11145fb8a6d97b610c407985649463147448f4503962a28c456042a591c229b45f088e1171e304c5368c0f0a06238454382a49133)) (q (ReplayFast.packedGroup 6 0x14de4738afb0a5e41ec205d07708161c6c02d8ba68a5f007c5c944a191ce128225dc01f16721d1c59044a195f6007c44a84291725123620d88a488f7355c6a8886d060a1902220c6dd117a06e470b443ba0ee29ec83d901d02be1b4c90f8c95061a24543848541094218d2037ca7b199a41ec44b90771c520cec1a08641122a18c455486f704260ec403740a182e630ac05044398d3613046ec43078766374c8c18d1b1a46225c25b833f06821cc42a083390836237445240ffa30636ac2798dd30766348c07f84b70a82254c18682eb060d10be21784390e2e10a221cca09168e13146e98bfd1ee61a6c0678a250ede181a217c01f169e1e645d48717144910a683b840ba0f6374c44b8341112226b439c439f9f8e22f21bfc01f173e2d3c3cc907706a3007c575853f0c8e3d246178bfd0972420c2c882df01ad0c760eb81c485c738a40cf42c993e60f2a158c3cb0c0500ae00f811329023eb46e9802b15c22b0c5b58b4501aa348c7148fe7096e04da015c01f2902374c0898fad14f241ec02d802b04260c347148c9922ce1252156c3370efe342200fc8e1003d0a3656f8b15171a2e546ee8b8a84bf20d445c424d9bfe272200fc8df003d092e5b48b8b172a01ac5a1401f803e199a115c8d916ed069690a8ed2833b40841818127888a3252091cd1b0d2a1a44664918b05b60d4208ad2b30d4103e635081230b59039e7988562803f233c470801f1729034e1e881e101d2056a05fd15d00e1007e470801f01a6039c21c80bf25861a9c2b78227045e20340708a9101f22fa45bf40f9901a336429c85fd103616fa05fc01f01a6039c47080f9171e02fc1e88b8d17c20a343589468817f0f4421c8be1134e40f4a3485c119e615e403a80be81f3034c07383d10872007c4708cd906fe1a3c3e08b5681cf23845c7819d11c203e4073801f022a2e346f9822b024d067607c80e7003e2384115937c822b238407c837901ce034c00f87fd034a067459682711be6093482e8b8b1e6e2d0c6c188bb088a113c1888b690fe60c7495440f991c22e3c125811501ce007c4708b15171a3dec9be93972272097c2228a830bfa03e43bb94c10a5e1d1207cc01f11c24df4073825f15061a3c56f94a515f60cec07c8b5716864024a6f88ff1e42035a14fcb1116de3cec594424b822a039c069801f11c22e341258a390bfa2f84146ca8304bf44e422286de8497238457d8b15067603e45ab81151ef62e345008271002a039c00f8b4320122f8489c910d0d662a0c34785fd1ed60b343eb8b8b0dea092a08ac8e1171e007c07381a501f2034c470811526f9082e60694d4834b1ff45fd85fd0d62155208ac11514721e4421741158be6045207cc30301cf23845c780d311c2069481680f901ce3dec30c8b2c81cf005407c80e711c2069481680d3025e2c545008b8d1ef62bec5ab8adf067616fc2458e7f117218a436c88ff1e421254086896916aa2f1a07cc1a501f20676470902d01a62bec12f8b2c81f3005400f87fd01ce23840d2902d162a280457d8adf165a0cec2458e7f1506067488684950a56121c2348969131224d407c85190eee2e2c98f8f3711ea17c207cc33b11c22d5c44b8a01003e03e45a141a581a6007c47081a50416279c92985be841700540d2827101ce034c097801f11c22c545008b8d1ef62bec5ab833b0b7e2ebc314872f0ef211ec79088ff1cfe2d54853910d0519069600f81a51be6034c470820a849b28e43c8804f1c061d0c42584d31399082e5c592531509069600f87fd01ce034c4708b57041628e43c88743034a12d48b78cd88417238457d8b150676039c5ab8a01002a007c5a188971cfe429c886852d0a56121c498896b01f204565108c1481f324ac5aa833b0ffa0f945418bc70d1e0f3402186130da62462073c8e117da007c07c88e10ffa039c52187c710360ab207cc01f073e2fba069c8e1171e034c00f81150d4e089c46a80d301f2045496180f313b6007c353822f044e03241dd875f11c2082c5008b8d15823dec5ab8adf165a185445c8691294a23a489c420b88721ff466c92110882165c362411591c2034c00f8115205a082c596822b93b605cc64586811505082e4708115205a2cb4069840b0556238407c8115205a08ac5c68f7b1c8a082c6b1866f0f9e1eda08ac22b11c2034c00f811504990a661d98728849b093400f80d30456279c470805305920ac2126c01f01a608ac470824d022b37cc08a8b8d024f2e2c14c8c3c822b1e441e1842908b6276c2058e3d13aa461c1638115003a09540b5855f024e01b2126c9e706f2014c1648b8d15f62e2c6b191390e3e3e6c64786d91df61732115c8e101f2034c00f82e3049a4e9412683c3053e1e44a04822b085f17f435b429f8ffa014c14f8cd90bfa1ac42fc822b0a6e138214fcc67087612340e685711ef24e9c14f42e3803e1ff447080f905c6007c0698df311c203e4722868f085e3cdc2df442f885e0f0c3fe8cd918ce10ec241855f192e3f02217c4290f550e668df839881f303e418142b1971a2d0c5c58c611d1e22e40de94330d720ac2164c3c30ef2544c37940f981f22fba156c5fb0b7d03e600f87fd073e0dfc0738a4301f207343578a3e81cf3f9426f8c6701ce336207cc01f06fe0e7c4708afb0bf610442df8b2d1036205a069c8e1171e007c47080f90d8e) (q (ReplayFast.packedGroup 6 0x2e7c90f88a31b82126c6c8869729221b5c12f433d88520cf200dc02b07b60e54621804f0036544c08b83c9001110a6214829d0baa1d3c01585fb1a0617345b445d58056340c47385fb0e9e16da2e6c6d31c223264714879f02d1170618481c7192916b65c4852791ce2e6a27ecacf019235fa263c8a1219d10be00f819114320e044b78f4108410d6e00f8a19072e0d6a214c01f111e2eda1cbc193032a0d9a1adc3970d490a7600f874f0056183c58389e515fa2c241ad8aef085209c414e81a31b2e1f8c20588a48347365c3f188a5032a39fc34b842f1b2e1a5c85387e305b60b5c667873710ea225438d910d034614ac4b8860d189a159c9038387071622dc77f44a1860600aa217c31f100a25241a1844b2346435430f824e88530d6c5778afd0056183c14e801f160e365c56887e3114a279458483510817429c0ca87e304b2225438c871d221a068c498895112d6263c34f8065055e107c22583f31e210dfe225910d0f61046e023811a86b72c24015829d06b60dfc18143ff803e2c1c3f188a5003e1d1c578905d160e105c13881950fc627944af887d14a202ec579437f803e279458380890e8e2bc21adcb09053a00ac57e8ad1003e183c58389e506060d466cb87e3114a065473f80890d2e201416d83250e7621f4142852120610c2604087591c210a768fa8afa84b3065439b8d1705b6161a08dc31f067224e4491910701b9020664a8e111c5240a418481688057007c250802b040602043d184fb003e12bc71f8ff9091d020608d802b002a080c25084fb1c7e0204206421d80be48f2040c01f095e1f8c45f8080842b0cec88690a7034714b410b8c6f1ca1020600f84af0fc650644528563081e020208dc01f0056080c25784a109f638fc2068cc10d0e1f8c4518dd30852196c5e74081803e12bc3a380810cd24da4311402b823600ac5ab411b80562e2400f811b094200ac53886931b2e2e3a08dc01f00562e4a061c01f096500ae00f84a10056030c46c8e988187007c0158b6316b22bd42508b5f0e9e030c1d883a702be495a061c01f16c62bd43f189f51b2e057c681907b114a2c9c20e811f11b22b643108b6521ae42fc8b38587063e0c3444a871b0ede39fc296898d016718742b380b30db219e2040c8d51cca0b0c3128d148057236400f84a1043a00ac04080c3140a2e7c5a28b9b17422e5c9af8d831ba6057c822868711760ce4033838107d60c7c0de8901136225e449d9107019e115435586ed29220dec29384f100920e9c3ca40cf917606f4042904f060a21ec3ab875b09e634d477c40c3810200ac217821c8103007c250802b043a146406780c3140a2e7c5cd8ba1172e057c6e990450d0e4d7c630831f117206f44b9811108aa1aac376949104da1d6c43d8f9b048a0202088c085209e2712067c01f094200ac10e8015169a0ecc9a8865f03ce494c2ee8c43009e296407d80c929fe185c27484b50aa2178c2f4800904b201e40d189d48187102c00f8c6325162edc5df8ba90cc222ec65e88b90e2e4cec53d81bd0b6a131c7278f5f123d00ae00f84a101862e845cf84fd043a2d146e98b9b208a2814343831f1272441c0af8b2f005618a40678b17214e3644a4882170baa39fc45c887b10e61b8c04087cf1d3a05f414e8ac2819f1d1c8508ae102fa2b0a015c01f173e12846e98b9b208a2814343831f02be2cbc5b58e2905c6085c853904f1c222c5c0e988750e8e2e643e780df0a4600aa061c01f09fa087425080c302362d343a380cf02be473c9f28110819f007c5a78799176e0d6c7b98a2520ee1f943f38a44818713f410e80c3003e12845b3840b169e1e645db8215286e28941ff806517a5030e1bc80cf0816007c250907701862d3c3cc880f06a1033e00f84a116ce102c5a78799176e2efc1bf8b750976185c5128c991c5241740678a6e89fb007c10e84a10b2213f45cf8b9b174216b458b8dd3003e2e7c50290450d0e429c6c8831f04da524410b8b6b11721b5c30145ad803e2e6c5cf8a050a32057c6e99045165e1d1c570859716d6180c32292dd117d165e64c899f1e0e0b8a2c8c01514a22d3227ec21d0942164430185970816085600f8c7d16aa3cfc5db8bbf164213f473f849b1b220cec758897d092a225c32d82148b2f007c301864525ba22fc5bc8bb08b23128428c874f0b22102c00f8c7d176e2efc5ba8b2119322eea2c8c40b003e12845db8bbf16ea0fbc64c8bb114a24e3c22d862d11aa098c73291851d6d087600f84a123c62c1c4f28afd16122c0c3f1821d15e613146cb869b0d3a4bec68c8f731ece229438e871b05b6167c18f830d100a1bbc4a3905d206e02cc05882af15ee18bc31886ab0f39087600f851915fa2c1c2508b030fc627946cb86930d361a7410e8aef0c062bdc2bcd0a7114a385464c82e3092a0b5c4cb917a843b007c5838afd09422c0c3f188a5081e365c349801f13ca2c1c1f78b010c8a2bdc64c8e2900ae08745784163a4a6058a250c4a115d1058e85081630ac514de68d83dc894338cc4738b8911ce128400a853715f62d34016842e855b2b048508b2c805b0ab4029825d1f4200b229bc8e71712235c473852f172a14dc4738afb002a2d341d98a5114022b045c592530adf1c5c0378b688a6f38cc250c8e709422e22205d07b0816225421444a1894214da2aac8e70a5d) (ReplayFast.packedGroup 6 0x1a5c38e40a3895e080c27d87e30e5219a410988a5081e330422d9293080a0aec11280a321f60f7439c857f0b5a01e40b5908e8e731f8c452841d091a0c3439c889723361dba39cc7e3112a1cda394c4af040613ec3f1848d19821d1c2ae801f0d2e1a6438ec31f1c22385410b471b80aa12bc101840d0e2213eca0c85628e23239c384c0550ccd1c0e70a84948def1d6472f8494898746c4231947c803f007c26146f5803e2a2a379c01f157d162e00f858a84cb007c13246f1803e234a36fc01f2945003600f800c82df007c0b746cb803e2392363c01f29251b1600f93188cc7007c33146b9803e398a21fc01f087d1ade00f92e08d67007c94546b1803e4d42357c01f14d1197600f865c8c03007c30046ab803e4512353c01f110d1a9600f87988d3f007ca7e4695803e3aaa348c01f29951a0600f94c888e7007c2394679803e32f2196c01f065919ce00f94408cb7007c9774647803e520a31ac01f293118be00f90aa8c43007ca37461f803e4d3230ec01f1d31186600f8e528c1b007c9b24607803e1e8a2fec01f25cd17e600f92dc8be7007c9f745d5803e507a2d8c01f2721110e00f84428b5b007c5354587803e34122b7c01f176115a600f8b20895f007c25744fd803e2b32267c01f175112ce00f8bbe8877007c5a74397803e2dd21adc01f173d0cf600f881084fb007c59c40af803e133a037c7ef04f9015602a88d900dd015602a800b015e00ac5cb8b9b174217ec5b5831ba42a0c0a057c8e700df2e2402ac00b00aa2e2c00f806f00aa2e4a037c055015e01bc54a833d171d02be46b806f80aa01bc057831b06b62e521b6d0a1159d0d6e01580550016318c1ad43658bf600aa1adc5fb0add0c6e02a8afa815f002c02a8b8a80df14bc02ac8d9003e002c015805500de239c8f180af067a0c6c5dc433d8fc6294a18dc0af05fb0c0c00f8717199a318c17e85fb1ca502be00f860f18c6340c0af94a320f609c45d28bab17461f8c6cb88a5032a0c6c2c3825912be15fc728887d103605b453589570aee15d43b782ed1dc602ba18dcba51756057c631860f1cfe0d6c00d9392853b02cc0f6c41906d902ce5398717199a407448a859d13c501be00f800b160e00ac2fd801f17521c5c5df8a7b14322dd44738bb7251632fc63088b9037a1bc202ac29d00aa002c0378bab15da084c64e836480df00ac307800b00aa07b43d2829d18c6239c05981fb18c601ba059d07b174a2b8c3f18d970426435c1cb8587061a39fc059835a80df1c5c03742fd8e2e225c1a0843a857b28c464a429d803e002c47391e2847f0d2c7148641090e14b46e489950ad215120f6c055001607b474e8dff217e340c57241ed9d3a002c5848aff16022b448f8866111720af4121823f13ae28ec4528c1911760fa44854055803e002c5d48717177e2bac5838a7b199a239c5db8055251631846bb831b1171002e00581ed1711002e0058a9500560a7417e87e3114a340c20788d91d2e2e34193c46126d90bf60f6852e853b07b4a03800a83db2364005c01f0e9e00ac14e833d00162efc5d087e31b2e057c82288a51676107425985890b1a435c68b8e5110fa1cec576889505fa07b43a383271646255c1c38aa3129e06e422c44b3803e2efc0af8b3b208a287443484b31a06365c34787e30e9e0c3427e8aed0e8e2c8c19d85ad149a21d22d6c381138604a442c8e37107d13f650e82131e9242fc25a88950ede1874a7184fc8b03007c7838a1921422c8419d910d140e31dc2968191063e23348244215803e2e7c4348bb125ce398c8208d6322720c042d8897f037a28aa005c02b06060cf414e802b0c1e002c2c085ad17121f8c6cb854d0d3228048228e97063e1d1c10a8b148b5b39fc2a6921f208a2e243f190bd06b6340c18680b315bd160600f800b17250f2628d887a84bf2ca43a38b108017002c19e829d0056097c19e800b0a9a0a74822921f005607ec36983c88a9b1fa4623453fa09e1c0a12fc15f1cfe183c3f1835b217a006c0fd40b3931a42f410990bf22ce12e444a876f0166125200dc6d32016006a005c01f067a002c5a7825f173e39fc14e802b03f610be00f8a190da6325480590a9088a006c07d83e5163e4fba1f7c01f173e0fbc5d8425f803e002c5a78b9f067a21a473f829d0056104429f84b9003e28640fd801b8da6384464a9077038e1e7c8548217153a247a005c02b0c1e0a7419e851904be0d6c005878500362b0c5288b170bf602945b544299c2207ea12fc01f0056002c3c2801b159a29445908011814a07ea005c519067a21a414e802b0c1e1044005835b15c22cbc5029045243e39fc28c825f0022228c34b831f1332176443982171b221b6458b88bd0c8a06e48548b6a8023281443487cf0fd20044186831f133217647838495035636448478009162e47041ec856d04a1097e00f8a0510d22e6496e8a0b1ac644e412f811114e90d6e822921f1cfe1f8c6cb90bd0d2e0e0418f833912ba26644c085d91c46394443e82130a99002e00f8b9f067a0a745759065176214fc43484110056194c307800b0e7a3d248428895096a187406481910c4e1a3c90982cd084210bc4b48581170d002e00f8a190a321f943f388cd06b6225419d800b0e722c8424e8645192219ca0a7c0df029d0f263cf8e291932524219ec02b06060cf42d6425f803e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ae1c08339128a13e2080c52f04d200840f591ef04922bec5008b8b171e2c5456f931f15820cec0af89cf27b2243c1c5810101fa073c6bb8c030e42150c19c87e908fe228a124c26903d647bc02a872b004209c4022848f152a28045c58b8f162a2b042a6833b1862243c822838106720c7c4a2824909f30864a71854284930924601838b020224ca1e1c41b114a0b744dc41eb84d20084022848f152a119c1e1811314022e2c5c78ac10a9a057c596800d243e411418f830d09f217ec5b480910a3a07ac7328933081e3ce47dc854089f32d5c3498e44898717ec5ad43c3808a2a5413483c307662b021e1c271008a2a542478269051228045c58ac10a9a057c822921f165a0c7c8d8893901f60f0c5b4851d1b5607543c043c387864674006846709864484938428980422e3a134c52f05120084134884d008a22d42478a9514022e2c5c78b1515be4c7c2a689cf06764f640af890f18620e04033838b12f2262c0dc81cf08b223d43ad80851cc2176c27c83c98a3e21ea134c289008a2a543848467078a0034850919917963a3413488571dc50b2e0af8b34851314bc0228a95091e0a2400a805500421c345008b8b171e2c542a6833b121e30c48228339075e047c2fd8b6901820b2c5a143af8d263dac1e643359c96184c86782f39eda159a145c31f10b20f22144c3db008a123c54a8467192e177c006919d24a23a344e68857001215cc3e287cf012200ac08f88bf05fd065e30285ec82c713cc3a6404f93f60942022c021018500b63448289081900864738667004200b400a9291169a2a540168021002a4a445a68113074240b45788523247a49444248263139a143417980910055008646b88e70cce2bec01683b3158200840229435005a0e8400a8b4d02c6011401081970cca177c3fa878b066e116c2e48843022e076c919815905161d12022c52f005a2d3400a8a1310ee09540b18a3900420ebc163804f032e1e2c434870908b6047c2098405211647fc0bc83350089145e0af8b30875f14bc5a68197169a1e2c4348709023e0ebc209cc7d0e510ebe19f8f98832f104c86c85ad032e12cc150c15f1675065e0cb852e82c700b45a683b30042005401582a102c62b02150cb950a5e0a8498b8e9d1bfe1e1a150c7a510d214945b68b4701020c0a0b1c7970a2d0086473802106ca058c01683a1002a10341ee83af0cd20cdc15086a082c70084206802d002a058c74a402195f600b438d802102250a8612a82a08e3700b400a90a10e36494c8f2471b805a00549298b4c804300541d083b3159e2b142c5802108b6130c91e85ed0472354456388430ae63b24213871a805b235c016473d974628345b78b1b16922434572471d8e3a190a39dc39715ee2af486f8b528e7332541cb47119616057c57746fb8c6638445ec8b28804311bc0104367841e0d9a306c8c9008e090c821875a8b83384c387411d823a12245b786d32641143e3498e07192a3e4c53e88a6893b2cc4594806b16490cfe26d84d323fe094497e817328ba01120fbc71f187a348c68d87b3067e0d042c6849d0df503fe0fb80fe86632b642448b5c854f2d249338ac6834f133c21d83970c1a329c2b7402d91ce00b20cbc15f16622c9459481a7194e2cca016c66710d22bec2978a01054e143c3888197172a0a9c0168331171a28042978afb0e9e21a40788b43243e370432185c10bf62da238ec49b1b221d647a584948c8726d4623830c805b28042978afb10d200b4287c72916ad00b6500852f15f61c443a7886901e22d0c0168b150676057c596849b1b22143c5b4808119322ed479088ff1325143e6d491ff0ee633b417685ff0a1e21fc51b42a7972a28042978afb0e22065c1818b5702be374c59682a70662180c5c68b691b8238a40cf849b0c862c52153c52f02be2cb45ab8dd314020a9c3a38b8d0c062c546e08b6909360b8a287cda912821dcc2878dbf27a5190e22d877311aa098c1958e1b21620f148d992f904a10cc63048a431ea10ab647f8884854f21043fa828706623d420cbc667172a0ab481682a710d22d5c5c58afb0a5e28045968adf1ba60fe4394871d162a4c7c2be8d91139e065a156c667172a0a9c434870d07ca047c1568c7d17162bec2978b691ba6381c64c87290e5a2c5438e8783171a1c7c6e08c3d0c860ce43ae87308e5b38a46e9857d07da0bac0cf47298d26346c1e5471d88b60284a2c88d4855b1c34153811f0e3a2e343c18a010a5e2bec5c59399117606f46e989b71b820fac49d81d5055a47ec58a42ad87ca42848d882ad1812445238ec11f140214bc57d8b8b0e2221a438e8b1506763644301869305923e6c7b5872c8e3b1fd428a84c28e37116c85087748e1b2bec2efc7090a5d0a9e5ca85fb054e2e2c292cb430e1a0c0a153c711054e40b426e87891f320fe65c58b8d09122b7a153cafb0a5e1c4415385250bf60fe42d6c78b0b590fe61fc8bab17662d445bb8b230e3e066a1fcc3f90605149686c871087f31e0c2df42a78e221c2486c841307860cdc3c58053054e0fe4292441388b60f0c3c585df08251c260af8b2c8b5b1fd4209448d90da39c442a8d50842701744ee40a3a636244a00fc055081a080c257801f1a06188a00fc05506ca3b4c74a8709081a080c2578cc100561c4427d86070fc6123438d8303114a1074051855d003e) (ReplayFast.packedGroup 6 0x35e000808501fe0f9424783c905de2bb45bb8a1d01ae2c8c29e833b11ea04240e793d881af123c1778a1d010a2ddc1e48aed0002411407f80550e56116c1818b651ba61a1c18680670672260c2b990351e721cc42a180d71ed608d41b084cb1142344c6d581bb0a690bbe1e48001010a03fc1f280550e56209463082ef06f20cec62483030b9223d42448b5285df20941f2872b0606172465c8825117206f42ed8dd3121e2d4c44a83411f263ce417745db904a22e40de904508aa0bf418f8b530fd23e4c4fb891e88ab209445c81bd12e60bc422a8305288e04422e4d04515b2278456d8dd30d0e3ce42d643c9891e000482280ff00aa1cac13883c9143a17245918e2b06062d9434383ed0e4216b22e4c48f0002015407f8085079228745bb8271208a1cac22d830316ca1a1c2b98f391ae616b61c08339128a1cc444b872301ae08641b14573891e206c8b584c39dc623521e4c271208a209463082cb067615f47158c4905161fa434388a312be21ca165c825117206f4138904507ca1cac181811f18fa0bf44ac897313560bc40b684550db6033c6b989c4810b000408082cb0c0623640428b1917560ebe19d854d1cfe243c82290a71b223c8a042c10101fe236430182cb0c520f94000854d208a487c1d784c315da14f450e8b23048a0c7c19d838712e6261c0dc8459039e021473085db0eb60f242f844c3a43e41142a688251cfe22e436c84c3067615f462483a8898727a4569831f12e60aa21d7d21f208a153446c8055098628745918339067617ec1d78b64898709c490f90450a9a0f943958003104a318473f88b90d9e1b6426189e91636247c2b9831f13ee023408881e70c9626ac3e785d3019e1c541999213023d130e82284c28ae727a455a891f048e0c140f587210ead068621281a08a1b1a1c17e84f9842e0a2a244cc61104a22e40de90450d0e374c244833b08a231243f98ea704d1130e19d8c4904d112264f482fd05e10b2e07f90a105962b1430190df09850b2e07f90a10202015446c837907ca1cac00090450596180c90f854d074e10e656785fb21be2d921d3c82518c23e6c45c86d9123e091c1828757112a1c84624830d129e0aa40f58ab085fb41143438dd3063d0bc60de897313560bc422a42cb88b6065a137cc970d4103fe000802101fe279454a8aff16122bc47c58c61011222e4227826f15ee1b6c139c057206509be07f8001152a2c244f28af10207022430140ff8002040408180ff02be312c5988ad5165209bc7008b0b048a4f6447a8273154509be1bc826e81ff040c00080ff0a2e0b2c2a68e0102be243c8228c4b16522c2c478833885970de40818001020209be46c82ca81ff09c4081800105fa145c700848f01fe0b2c487815f208a312c59d8f93221a09a441290a704de0c6217ec48f06f2145c165c15f208a312c5948b3b21ca209463088b90dba247c82783050eae1d6c44a84f3121e2712081c0010202040c0af904518962cc456a8603243e153418f82cb1c022c2c12293d911b22a8c59d81b91f36122c29642cb8a9a0c7c4b9837902760aa64128c6111721b6422a808d048604442ed851f0eb5040e000810104e2180c08185171c021534487815f208a312c585813b04d32094853828a8207180c00081010a2e15340af921f020604ee46c8b3a8207312c822831f12b2057c13880550e562094630816d1172111443d8aaf0bda1bb424c824703d503fe700848f0042243c0af904518962c2c59d90a72776364441287f302060a2a000c10100422e945818001169a2b9c165805507ca03fc564813b16e2261446c8bb909123e4c5d6850d00422dc45d28101163a23645dc8f9308b645dc12a88d51cca3b8c161842726b509561f282f5295a247c67a413b80422c0c50885fb16be1ca430140ff80422e945818001169a0b2c1f2805515ce284408081e701fe2dc409d8b5f0e52123c5dc84890e5a2eb458e82e1084e10947ce8252827700845b88101060623645dc80910da626ba07fc12f00422e945818001169a2b9c1658a110c52428458e833b048a273c9ec8e2b154606e42fd8b5f0e52123c5dc857d181611a4296892d063e3fdc34d8614800300845818ba50202000400a83a707662b2407f87bd1696057c59a88d921422ee45b88f9300d612342568bac81ff00845818ba5020200ac5cd88d905fa2ee2000c271004228445818ba500aa1cac0af8b3509f22b24134811f01aa1ca46e9848f177200043018b711f26381c6918255027613cc07f413b899624144c1813b127a441a12ac4f50c6203ec46a82551be900060108b0314221ca42478bb91ba62b2402a872b163a0cec2be8d910786000421c857307510006664833b1ba6035468d8617112e1a6c00082a88ae720e46668c030e423bdc0f5426980420404134802109f22b24581815f174a17ec5b88f9306060294286c2bd1076384227cc021020209a40108b0302be2cd402a8a11174a040427c811f0e52143458e833b095a30f45d644ad87b612b4292cf9d084e0522286c12f00422c0c0af8b3500aa09c45d2810121421ef45b88b4b1f264c1c220863103b203ec41d8c691be913e609780211606057c02a8271174a43645a584f9163a15f46c885fb16e23e4c98381d889f32d2c59a90a116e201ac181447f8dba113c45e426991b22ee2124c5fb072d)) (q (ReplayFast.packedGroup 6 0x31bc4a1895b030d009e46c80270965020e08088d9000210f400384fd0766008498984cf04fa09c402a86b3096622e445d8bd9220606f42f98027072e439406784950876255c4cb90d9030e39b487585d8804f22ec2228196800f040446c802707ca00840009313087a001c5a6814d099e336c08086b3096622e445d86cf037a02d41cb86d321ca23d424680830ad102d632590a10ad2091473e8aa2804f008400080070037040446c85b0800f040446c801b000e008400084cf087a040435984b3004e0e5c05a856911720cec36984ad187a15ba05ac001004e0e5c259801b000e008498984cf02021ef421d8e8f0882485432e90e5010702142b74027800212cc01086b30036001c0979313099e10f466d81010c52494c00a856918c222e419d81bd08a2300c2fd8e6d004e30c473f8b55021a20cc4324027895a1fcc2da8694803700040109313005604042fd8397099e236418d84b2800f00040808007000209f4013801b072e008498984cf0202020c2f98c60810709c41bc87bd019e10ea013c001099e0d6c38b8efb0879006e080802100024c4c26792530ad23cc4003c8d90965000608080271116009c0808007002a2bfc5a683b3158a494c5b683790002008400d87bd168e057c8728b3108b6020c36982a51929020e50484ad01062e8c831937103a6402473c86dd0a7d006e0138101000e005457f8b4d07662b149298b6d141200040158b970fc602d41f2830301ae2d1c872801a81af116c32a81e715fe29641ca85dd1a0622945d1840f1cca4a4c0bf80e2816b009c28b8afe804f009c0038001152a00845848003160202d406b8af71f1600546c18bd70dba1b6c04288ba81af005422d83a1214209bc08940b5804e2a540008b0915e202d406b8bd7060503fe380867502ca150206bcaf713ca2bd47c981e31b05033e2209103062102d60138001152a2c244f28102804f0004003801502022d341d98027016a033c46c8acf16ee03fc5d087bd16a236ac07d91b0819f23641b640b5800e005401380b507662d34000810101ae04ec06792151579033e1bc87bd242a487c82289f9167e41bc41283e5117222ec7cd86d9123e413c18c830d1352033c0fd811e827700040038b4d016a009c06b88250042384433940d7800e005422d83a104dd009e013810102be04ea013c0b5000e0ecc1d880150202009c06b8162830f0b640b6887a82c72d340af858b0f7a127206bc15f155d009e45a8021004d02d600383b3169a00540808021091e02d406b8acf24a6058c25687bd266d058e06b8007000208c407fc7171005035e0038015016a2d3400083790942209416588ba816b123c150848f000e000400a8101004220943018027016a360c36e86db169a0de40af858b0f7a22ec5928163123d02d60af8b28804f057c75640078002008407f802713ca2a5457f8b091f16000c63088b9037a02d4264854d1cfe035c577857d0a5a25c48578007063e35dc34c8721114e159c48440078afa12544cb89570a5a25c4295854d000609a40b6869910f6229c2ec818706f619dc003856681af39fc2a68c6107ca0de485085fb123e2acc57a824713ee1a4c82c87eb1c26184c0668530816b009c57f8001152a2c2463080211f1622e40de80031602279407f90390db63ce40428aef0afa300c296852b0a8a00d40838906810b11141f2837904aa247c4fb87cf0169009e0808027010a222a060d00b04fe041c47640bd940e25d44524085818202140138b6d0da622e40138001010a030407f83e5017a0ebc58c40bd905620b445a8b6d00420de405e84e4818302140138b6d000209d40608b190676243c06b8ae3139e122c8728e1504563c8a06bc1010002015401380c116320cec4878275010a2db407f802101ae22e436e86db214e08ac8228f228457381c1818b5a81af0cec13a8b6d279e12b45628bff088a020a060c02704ea03fc247808516da0f94000802106f2116c04188b921ca22ec36e891f05f60bd443a81d30f9e2e8c05ac3a5260600242b8817904a1020e40d84c3279d009e04280ff07ca015439580010202411406b854d243e0aa41218025061a0ce4159898d016a3ce439883cd187a225c04180c1004e1bac46c8632804f001401283390e620fac4928381128a0c7c4b98ad3043216b40f58107004e31da060c005004a0ce439883eb124a0e044a2831f12e60f943958271043216b40f58363023e02c46d58027161a030455a40b587ca0aa41154027816a3f1422c4025804a009c63b89e88567035c08080ff010a000402a872b07ca0aa41158243243e1534822831f12660acc46c8b2315da042429e42b3800203fc02a810111b20bba121c0550e560f94154921f0a9a41141bc845b11b22ddc50e831f061a0ce44b98947131a0d04576835f1e7240d43988543187a0acc041845707921b44296832304860c2a1e4ca1d1a2630e40b0c52d06462712041c0830daa0584800435f903645ac4998ee30daa1ebc0488b648683487c822854d00aa236450e8381128a0ce418f872b04e20bbc79c8731079a001410c81eb06c62b3c05887bd1b562d42177c81b22d624cc36a8d130f5e2d4486c811e8553487c2a690450006209463092151cfe22e40de89f9063e0c341c089730a5a24bc4c68945214e27dc123830505521d5c10c88950e420d7c1b18567098d) (ReplayFast.packedGroup 6 0xf0c5518239180222e436d852d063e381c2bd40278002002c01e80210086079c09681b9004e27945818b0915ee2bbc87290a71c2a121c4ca80bd0a9a022404d8c95176a0a8a05ec021004e2c0c000803d0016010c0f3812d03722bbc5848af315ee429c8728e1508d224d42958c4d13ca09c40f188ad15ea2bc48c18d73095a3e241154027800200f4005804303ce04b40dc82710042009c5dc8a1d16462ddc19d890f02be411459d82510a9a13bc44b80bd063e019c1868995125e124c29681291f8a3984083887503a6059c45090130ced09460968b5116ee28740f184ad023e2ecc8c1810f83ae0ab2013c001007a002c02181e7025a06e4087802713e605b60f4854d1622411490f86331c520c7c10b4027821e0004005804303ce04b40dc82710042078c0af89f3004e047c82282fd1ba612b4343816c848f429c136416d92b205b41028d91214e13e2102d3e1040a2c6a0f1c12d051d06e63bc80210e8e0974a6b8229178a48cc76894b50952423c004866308862752087c0010e9e00845088b7102be2cd43a38b1d021e061e2e68dc103c5043e01080010016057c59a8747163a126c5b88a11008604b42568bad1b820a3c5af80e39ae60b8a01ec0210086000401e801500aa2d34089813b206d0156000873306c900f602180010016043c071803d0c0609444f28b0915de2acc0dc805115a202242a68af1030e429c12a8af3008e090c11880550d32091a12ac6490eee3fec19793e7211e0b0c8ff90b283732acc4f280890a9a2bc42fd81b9023d0946301803d01c6043c21c825103d30cec4879045004a07a2128cab521be2a92123c3d7114d090e3f58325114a0b6c76a4231a1f22a5a115d0a7215e0a2a0bec04702fa0c7c10cc7e90bae228c2c68f4c82fb085c2968f571171009e5858b271b22429c7158026807b038c301803d13ca2c242a680890bf62bd434988bf0a9e451a01ec60301c6043c01e8a1d16460cec2a6890f02be411403383eb132a24d42fd8b650d26184c68f86151eda433c64f896c807b00840008043001617ec01e84110a9a39fc822921f004a05f40f4d0a71b2201520bed21f004a41141f5893500ce26545878693228e18543098d1f02f9048e3258122807b00f40f48219023d0456397811484331a4c73f83c705fa08620f4c1e90d26374c2a68e7f114e105420d89ed063e08668538d910a5907a64fa810181122c9a01ec72f07b6192c58786930c2a347c45180c916361f3c01e908f07c5038e0108b030c0604040718ac883c7487c38e41018042043c08086028247395c3bb8ffb0a160b942dd908f2976136c31085870b85043e000800b0086048c09d810f156627945848603011215342fd8af50373451c2e088be830f27940108f8927aa1a0480c86991009043e0008043001604ec091873306f218a430185fb030e437c5b289f515b22c142a68b3d008e411490f833907d624ac49d910714ca04e4065810f032f1b641cf418793ba2b3c55d815f1cfe1a4c2a688a71146107420d87d300ce0fac4ca8935066a41620bed0cf06a60bca0b7c0d5151a05f20b1c939220e22e445e81350372085a09dc733160a2312091c00100161ccc0108b0326f24284564860301c7437c0714043808614ba086c12921e101ee3a785190de63f3c1f64043800201142478a95008601ec00a812313e6487c09d8289208a2c54560833b21be04345ab413b808a2a54021848f1582437c2fd8b5682470054005848f01e22b0486f8b5681af228c05ac69316ad01ee0218045152a000403d8b4d0e8e162a03dc48f0016057c5968ac102de437c4288b5703d20242021c045152a123c00080b501ae005403d89f302be487c1449045162a2da45a1833b112e1534033830d132a24bc249810d16ae416434986130086433c39284b70da2159a086c74f16d2123c2a68493061a0c7c00588b5051e2b7c0868535052a208c479410d8f9e1f4c40c8b8c80f7000406b8045152a123c4f9815f243e04348228b15067617ec2a68b57061a416444b8693125e433c39288a30ab601ec5c6410d8042123c080c12f0592038e2fd8b5e81af00040228a9508ce035c8108b4c81af00040228293152a002c0af8b2d16d205bc92888e311a102d60228a95091e00840008519016a0054005872b01e227cc042921f208a2c545ab868707da1a4c3098067093e519205ac045152a000454d8b4d00161ddc582815f165a1be40b78523012e19fa042c41316bd020e00080210c59015673f854d0751009e822850c8037091447a8897104e23041c540079366225a000c10111b2006c0008027029a008498984cf087a001c27e8cdb0d6612cc45c88bb037a020c2b48055072e4854872808481070ecc19d82451816164c5514055800212cc0109313099e10f400384fd07661acc45d88b9037a006c1f28027029a015439583790c063e6c48f904f13ee0c142fd827f06320b747368b55074d006e00080270042006a013c10111b2000400384fd004e0e5c04180212626133c21e83b319b61acc259865d1172485487281bd010a15a4082849b180618c43a883de810b12cc1f29313099e0de4042848d0add009e13880210002133c21e8007020218a446c86b30966009c2b4849b180617ec2b488bb087a13f41d988b9037a015439580212626336c73686012316048c16d87f30432))) (q (q (ReplayFast.packedGroup 6 0x542036c021004e2ee4584803d16ee0094567904500262bb450e8001001603c45a88219060613bc90f851d063e24e429681d5064633ec76a80cb06aa23b40988896804f00940098001001600f4010802713ca2c0c57b8ab315a2019c57980f10eee2bd46b98597203231ac54440678486011c03383d7114e063c0c98a64804f00940098001001600f4010802700da03c439d80851932020c083406d804e00f400980250042104490f8fad009a13bc2a6904502920c7c0418abd15b62cfc0238197016101365b88ac90c9e1b4c28e80a519320f82013c001008600f40098025009a002c39583031f5a01b482280d101b6041c2358167004e02346b98e2b161d041e87290451f5a14643bb810b06763644853852d092a0bf449b8abb15b239343c98de9102608e48838c01027209dc4e240db9f5a002c55e8b1116a60cec6c890a71c56041c17e80d50eee14b40b191ab0f9e3c52068c02100da41147d684110002002c395804306f20344088846b02ce009c046841d1ae6243c48b88a715760d5406d408d9f5a019c55d8e0705c638a4186882d0f3e413c04688bb0a6a1b3c0e985d3060a1f3c5638283029e14840ef917480cf4394023821900ce0c7c0584027804e2cf20b3cab115ae2b641838d231c0e374c44a849f1af607cc0f54111a08a3eb43bb833f02f214640b3816d022105e620e891712962292088d0e50b2e05e4416811082f3116c1bc891f0a5a44e445d831f16ba206c2bf82870806013a0b6c1ab0dba36149324167a1ca2b646e982e3133e0232068c0211f5a104455e8b5305fa03546e9893902c6441c1788135117606ec10b406d80423eb40008ac915ce2d7c03680d51c0e384c58e845b01a20c7c49c9107026a03ec0a8ce1b11a9034620d8366809b00849c6804d01a1041e8228fad157a2c4459f8adb067643b48538e2b02f903467d6802108224b649c68ad5156e2c9482290e5008e019c10c80b1063e107406888a701b7063c53240b1842e14b445d904f0979019e36e839e804b00f4010802500ce27945818b0915ee1b4c45c808910363e2457894430f5e024457a4067804a00f401080b1177228745bb815f0a9a411490f806707d6265449a80db16ca1a4c82c91471a3e184c86783531eda159c368896c81b702c450e80211772004c5769045004a153490f83eb126a0ce4491831f061a057c59d803d16ee04bc000800b0c1e03c427780c116460cec44b84930a5a04a47e28e61048214d4083827f02ce23b406d84a506c2228433b40c1878a217a058c025007a02c4060814983d227a40b640c18162008400980250086079c01e8001078a03048228149196a0b84746840f23fe451c45288790f9e36b20a4c021243e10449c689ed0da61e7c0e340c1878a010c0f38001001603c432a8e9f02b2077407d80c106b20242060c02121524e32058c0250026000401e80210e9e28445b893790da602c40c38b1c81630f146b38cb4804b004c000800b007a008401289e516062c2457b8ad121ca016457790a71c2a12541818af51ae60fdc1718af10fd64064452881b1f12103c0a4405980422c0c87289e50002008c578847f04e5009602181e70026000401e8021004a2ee450e8b7715da057c59d802316460cec71580b116a20c0c5b2805923060bf40eb852d13563f1473082410dc20302058c0211772004c5768e2b067641140af8b3b007a2ddc50e8001001614640788b6505fa075c02c852d0252058202cc03d16ee00845dc8043000216a44ef829505da03ec3e79387029e1ba40e8402580260004005803d004201640588151208a00940bc833b1b22429c71583030342071e010938d05c64f1a0bcc021004a4114208800116222c345858ad306062c3c8c18e2905fa374c1718217061a413c45d8535040a11143e7814f04a605e403b89bc82a302c402c80130002002c01e80210a3203c4822802502160cec6c890a702a206860d090e50a5a0bf4487831f0afe1fa48ff88a30b1221cc40d93b702930a1c0a48f9c834300848538d9116a624fc17e8445042e146c43987cf04ca06841294151804201349c6410b96222b4c0138b0e8163016401e8021163a0c0c036c33b00422dc45088b5f1ba60fb470a82eb21aa067a02cc021002610440978001007a0de401192d9271a2b544f69045009a2c9418193c705fa374c7148929042e0b8c45d904f011a0c1414185210a3e185c31880b10215013601092d908222b5482289ed0016146407893c7004f374c2cb4023878a0872009c03d004e008c584802116062bdc55990e513ca0004005877904e237cc57790a71c2a0414295804d15e63f0c01a838b0472004a026c0211606429c8728e15092a24dc47e81050a3203c40268af5027235cc8834023804e0004005803d0042008c5dc8acf143a2ddc0af904516761d1c0a58b2327ee2d4419d81051026268c02c83030a3a153427783a880b32ddc5b29183038e277c02c82988047009c000800b007a0084011806d13e605b405ecb711592029458e406d86f20974114806d01f6057c854825e80470004005877900460c0c1a740238002002c6f980bd04e2146407889f3208a054408f82fd0d0e374c49c8023220e51dc55a8247157905460af8711164e4f2c0a840bd8002002c3bc802114222dc4564815f166a1d1c58e833b020a36446f4849b1026) (ReplayFast.packedGroup 6 0x540009253009d0166000804300422364303405590be1e6a027d0a10f35011601686688017002c46c80438002199a00fc42517a1002e01080011d2a13ec257804f00b23b4c369800b1c7e026c31180d51171004e0008e95004212bc27d809b0c461b4c06a87ba8017013c0008e9500b23b4c7088055003e010c0788e9f0002013c74a80591da61b4c02580450042206c4dd800b00261574032806907b901960488d49220a3e749668a3280b3000402a804f003e010c022802109f6103406d85fb1c7e12bc74a8669198201942ae833b091622e436b86d900b1036e0008e950042013c27d840d198212bc4dd85fb1c7e035436c82fd042d035640d87ae80cb12bc2fd8e3f0d2604ec29b4055809e007c021804500023a5420680551da601947088021095e206c4dd83e30f9e0a3c0314065895e03c409680651c7d015600080430096013c00f8021095e01543b180b18bf6018e45f8e3e80ab0884350404f8042000474a84fb081a013c31186031da6015433483031c7e4394058833b0916358c36e80628163000474a86031da6008427d90e5009e26ec02583e50c4612bc3b18d630dba44e44f7891e80ab00043018ed30086008474a804f0096188c27d840d0e8e157418180551c7d018e6608059095d01566b186dd0db6330403184ae809f007c021804b01a247fc29280ea808700840008e9509f60c5c02a8ed3242a0004206802109f63a54021805500da158c76983170c0e01140588471009e02be7478622809f3b4c23884fb09e62094013866901a202bc4e8855c804f13ec7698d830d9e12b4013846b1656034402780790aba07940da926c81a31ffc12d40b18002103401084fb1d2a01540368ed3062e02c431180d121ca1232068d1fb062d032e0008623004212bc3b185191c7e13ec18b88250e5610342ae87bd03ee0f72058c5190002103401084fb1d2a010c71f805500da158c7698317104a181c0228cc1095e020c334807b015e157419d82451ba60e1c229901905fa43940b040afa3fe013c15d92fc80f71aa403d4083895a009c595807b23fe01e40f2817301ea06a203dc7ff0b4d01b60af84ae80cb437c1ee40558042000427d831700ca19a402580431c7e3a54412840d095e180c02a855d00da188c53388b880ab3a5466084af06760914245838708a6015436b805880db008422d86a11dc63994a2c934f084e1b0a032c001008610340328e3f07ba035425790590c05019600080431c7e008427d8317081a494c2ae8603095e3a5466080550dae1b64031d0a700b30bf429640559b063a52025c001015d010e0008e95004213ec18b85fb06363b4a01ec0011da6008474a84fb06360c5a013c8010665004e21391ff17ea3e7426f8a628017116c520400180022364021400180020084009843d262612cc00580150b222d3402a843b1be60e5c015835b21ca10bc181400b802612cc0109313087a0004013814d082200f41cb90e500b215a46c890a70a5a25c40058e6d0096018c64a809b0161012e1cb83ed21ca3644853852b13121d3c21d8fcf1a5e012a031c33b00c625ac03680651dce43ac260842110fa14a413d8a0680db018c4c78cdb063e1a8c192820f0c2623347c7404b872e0cec03190e51b22429c29589890a5a25ac24a8cdb0e9e146403d804b00ca3b9c875842110e621f450388b706f9018e8748f5c8097012c192831e8017008400993130966009c0a6803d072e439421e80590ad23644853852d12e2248429584110002002c66d860f01e210ec18186d3014a325404d8bb520160a8c2a18063227d01660108013262612cc013814d007a0e5c872843d082216c4000800b19b60de422d80591cda020c714802309fa175430f80d51fce01b421d8cfb096e063c09b406d896a1ddc036882d209e22ec43a83050f9e3c7413f406d923e44e445d856f1036130a02cc02100264c4c259803d072e439421e8083060500f601080132626009c0a684b3087a336c01e85690676364485385fb1cda180c73f805909fa1804691820f04122d547b6886480b300840099313004e0534259803d0ad2429c21e8d910c0639fc29685fb1cda10442d880010016336c02181e70c96048c21d8e9f1ae22d5418f8325041e160463b828504fe174c06485210472054c309863f256100f600080210026009c0a6843d0b62002c021813b08b613f4582843b008e17ec736829901f64812013c0010016004c2598021262610f466d80430e9e09c46f985690676009c1cb803d1cda225c70a8c99214e14b40438971129a298413e80590ade01b409684ad08763254058cbb51ae20a8a036c601065a07cc127405986763c843938545049e518201ec6bd0001009e000800b0bf60452009c001002600540138b09169a1d1c15040278026005401e8021004e27945818af700da044c0588af50d0e016445f914701121aea058c11300422c0c4f280150002030457880890605023637280858bc648b2036caf7000201b40158229178a37e458f406d800237cc30780010e8e2bc40108b0313ca2bf404483ff1b2d009e0098015007a010c0008591169a1d1c2c581e7037200ac0ce800106f2057c12f4025889e278a009c03d004200040058013004a009c5848bb9159e28745bb8aed02be2cec0368b6521be0bf406a8dd3127227640b781d516a204d40a580fb08b6)) (q (ReplayFast.packedGroup 6 0x174071812300420c0c05b8149a49245fa05bc02d197202dc23f8c9900ae2e9458e93c915cd04de010808301c6048c000917f26e22a042258b1900062c6a091c00100420eec1818123086e4b6c098d19f11a9048e0008021010601740718121060614042bf86a9024632e409680a981d615c404b8f9d2605025e04b86e501521a32096d3cf27b64bc4a069371208e41342ce8c9904ca3c52091c6a9060601ec2f493cf02461f3c2cc8c8900021a3491680f31c8645a2091c00109b61fdc46a41218186038e010808300ba038c47385a30b7e112c45b8b1502420004342807129c1048600083bb1dbe202c418411180020eec76f903e80cb000426f84d70e820192071c8e70002017408880210d0a020c335881b171620bc090873d0fea1f143e3857111aa0c0c3fb82b901c50486000811100421a143c4828d0fea04565be87448223239c00083bb00421a1402e830300e23a7c33294350fea036c8cf811100e610dc90891690aee4a7a088c00101d6140206dc00101a60004280880b0ae21f147468842818300041dd91ad01a6202c280874309aa055a038c78900e218ec0288761000201c4028878907764924280844709a615648db80c10e8501c600083bb0f1222c202ec629010617ec301802500e204449dd86d702260d0c2258bd921aa3c4406d93711f9a1254295805d01fa1e941fb83cd02d1044e4f480891639044600080210bf601c406183bb020f3b8407ac001249a494c46240718c0617ec041802111ce01c205bcb5b25aa44aa038c0010d0a02dc00083bb0d0a03d48cf8071020e10dc8b4810b91362d5a083c00122ba2d5c7bb916881eb00041dd8c8681d701dc7ce85712421038e9d1873f09c1036e225829681ab0004924927481a30dbc00040cb854e2b92060c88d028502de58a931f2345027e51e80008107004c0108083013e2c9c70380b7117e1aec8a340b79652027c5938e291ae6381c4f68b31212e2cd4630803d033e0c7c8538454813f2ca45988b2d0606485424e85ef1669020e4f685fb164e180c3499147117e0b7c7aa805480db226c8b44065811e4e52021c00107a228b201ec825215d008e44b85490e2e490c1a58e2920f2440c23d8a5d047d0086010802306b6133c2598717199a14bc13e9103072e11fc2958cdb11ce1acc79c88970a920ca2015c4171151008e0158023172e2e845978b171712112c6308526804700ac011802b004200f40218064807b00ac010803d14122cc458c8b6d1c2a0d0c22588970b9e1c643d8403d807a00ac010871718c616bc53d8ccd00d200b423f8915083241344538015802a2c3a034cb2916162c9c70a8d73033d00f60158021060600f4032cb3116322c4c5b6403d804200ac1818be518c60a7401e402d808a2c42015c02100562e5c5d08b2f16d628140168b5917123e4c23f80570a4d00b6010802b06062e845cb8b6b17121b4c45c88e726bd00ae010802d00ca28245d58b6d00d22d6c5c58c9908fe015c015406980d200045b68a09077602242d985cc80d300043078a0914e62e2c4738ba51b2e1f8c452840f13964ca42c693f880cb00040218b9511ce2ee4025c7e3193a1d9445240438e2e16bc631802d004229ec021804b0c3a1a7c82682e280971c5c2d78a7b11ce2da40718b568087318c14e8302805b425c36f40218042010c267827d06b6391c2b44021808618a40108b9717422cbc5028b17005a01162258343008a3ac2010c0210bf601945d58b65143a012a032c0430bf618a40328a0916622d6c0348a73009e02241e5406996622c642258343013e011686a8ca50089019601080430e2e41bc47390fe80b32c3c96a83431701015600991470b4a4162010cb8900860084011cbab00462cea010cb8b008618a438b8c5514f633345968021162a43841a18045a21a1fca021c043008a00041ad84cf0966239c35991a70cc1010e00080450c52010c5cb8ba1165e281488188e717364d7c0448c6111721114227835d23d5003e5328611001d010e022804316622eac50488e702062e92027c69320b215240668120808701142fd8c6300862d94025cb3b09d61c5c6b588a30d26012a021cc63008a010c01e404b8e2e16bc45188a513ae106402589ca808b0114297404b897e0d22022cb9517122cb46318b8b00870a74301403d91ce1b7a016c025053a3e6c58b933f0686112c8d180b7186212aa015c8e71749009e56f93c91629008e7238b2280430a745c5401583123872009c34d0001002e5c687d3171d000602188d9004e002c00a80010056004c0168df30cd1004e0158001007a3b4c0108027001600546f9879b0182008c0098e3e805700ac010800b002a009c1d0800100aa000425780270016005420687470ba100f6013804300160054000836502761ccc02240278086236402c8001062e010c005802109f610342578e95009e00b4334804b1da600f40328471242a057c2b18027015d0196000804f081a010c005802d0cd2012c01e8ed3062e008427d8e95104a016400a837900da158c06580830da61eea025c0010016013c0168669002a0e84025845b04dd013e01080011d2a016418b80430016005427d84af03ce013c76980650f364854170840f23fe03443b188a480cb0004027802109f604bc005801506f2103466084af04e200f41dc8e3f05fa258a027c0210016) (ReplayFast.packedGroup 6 0x44e41f4838c83bb2d745b7859715c907465cd8b5f175a2ef46d3854906962242086c101011a029c00380f106060434a0581978b2a071a086c1970001040604680a7000e1d3c3d28101021a07447d681dd03be06a40f294d5096a07a44c88b6483d3022432641e5814e3eb40d98089038d077e00080a7000e142c0ef87770e8a089c19741df83be0e120f1cff916c9077e0038fb719d2044a0eec001014e001c3a780170e5e06a40d9818701120e8a0e8c10d02020234053800701e217ec0e380bd0c9a044c04482131e21071e50e8b3b16ee2e845dc8acf1646365c2a681050686359431886991f8a0e2482386388373044c0448bc31e2104360008007021a04563bb8114821b023418180a71f5a040428c8603036606d45bb8ba117722d945678b230fc6016c82382951c26267c1a1831f021a246a0dac02d08fe06d48728057161e4c8c55d41b595924c8c58e41b3814e146459d8b35164e473c5858b291c0e35cc2bc41af8002235410f8fd082030004003808d0776066c7d681a1020206ae3bb8aa729a9040605387a5000e1d3c0618645020206a62db8bb88343000406f91bf033b017c8f5419b8002001c0cbc3bb031f17ec0c4c3e70121023600080a7000e00dc1e88e8d09ee02ac0c4818f1d3a0234451869301c627d45b2819381122d7a0c7c0010eee53546d28744811b000401b800707a213dc0538e9d11461a3c04680c283130264003812f014e423c53f8cb901be05b4080c18711461a4c0808b64830f473c3f18089174102ae00083d109ee1424746802f01e2288c7bf840f086a02ac0d7935882fb51ac00041798002484c17c8078814f239c05341578da21dec5ff414b8eb21bea0a1c2111009029e46b8001000e029c0a1801902962cb45608b69172a4c8c58a414b8002029c00381430efa142c862814b1ff6005c3b68a1f1c61052e74e80d70c05050e81581431be601c20a1c0010b0a40ac31d877d07760cac52f80510bca320c17340a78002001c05380190bf62cb45608b6902864c8c5ca4143800e2c54053c00101e21df4053840f249222942f587cf1d3a210431b40a7800216143be83bb065603c40539329143608cc1748142810700040ab8b26803700041de80e4800f001c46c801a800f14bc0a580830036123c0c38fad000e2e2c5c78b2d15822d0c5ab90470d26384c3098b610e4623da003c14b030e020c7d681790036123c5c58b8f165a2d0c0be8b150686001c0fd417d80020eec0be8edf09be14020c3c0010296020c00d848f030e035c7d68b8b171e2cb45608b57208e0fdc3f487d31c26451c82c898d0672103c0648a8f22d250a41e6418782f2052c041801b09ba2e2c5c78b2d158205f458a8343281637b45b4809f137e2b7a0bec001077646a476f823928663e7450a417981062cb4025884f1715012e0008b8b171e012c5c4414b829614ba0b7c00109ba03b432c86270122285488b8dce82db28441e58b5e82cf27b459a8b2702a71a1c02a40338002123c06b87cf07a246b40198cc2829700041e8814b0036123c0a98b5702af1a4c9ee4153945a00020a5c0830036123c0ac80010036054c0a5940b02ae05968d481631985052e000848f003246a46618e8d0296058c06b87cf1d3a2f2c42b8be3262a42920b1c00101da342c9b941538002006c2478153045a28a406b87cf0e9612d400d848f02bf26445ab41538106053c00d848f02a6055ca0581599b3e035a0abcb8916862e2c38b8b6903362c520a9c00107aa123c2338e8d0e16325c004815101ae3a74763927082a31c4c000414f805e00020a5c479000104460888070829313cc61c814880571a4c47f88f70fc200aa0a4c51d0c19041e3e780d681ff31f41e540e380022cbc2d98b328107235c00d405d80262cbc010c5af1009006e00080210036133c259808300ba1acc98980e318c222e42f9852f0da60eec083839681c7006c259808300ba133c98985fb242a0e5a041c001003612cc13e84cf00420174359931318c211142f9844b089a0eec0618603072e32640d98f3912e2020c2b780a900f64924280932b0876079496d8c1d040e033c27e83211da9020e38f8acb187901ee000807b16fa4caa02ec5550037008402e8bab143a2cec071808317721534823862b0f4a006c5b2869307ee451c826898d081e0ce40368b23068630c444b83cd0e46059407f8c9f249501b60368000803718ac5d58bb9143a027c576812116460d0c2fd801b16ed048600083bb1dbe048428040e380ba2cec50e8bab01062ee482380e316460d0c1818b65209a1a1c1fb831f0c062ddc0eb813792660e3a091c1490001038e000808300ba2ee459d8bab208e030c50e802106062d94826868707ee0c7c4d4860316ee038c28c84f31a2636ac99b81bb015224cc37092490b564f5c1c18cea81c70174010808306062d940618bb91676413450e90470d0e0ce43018b771302038c0549387168221cc14a899e81c7000439592490a024cac8b4822701924a7c11a8499099502de00081e707a2192c0ac40839b020176041805d01c602dc091811308961392091c0b701c601740418021024632e40448ba516e2143c5af412380020eec76f850102424f3c21441218002137c3ff8a14816f048407180830042048c05b80a9279e04dc20788a517b24f82054c6a900ea02a205bc0010106)))) (q (q (q (ReplayFast.packedGroup 6 0x400b80ab01024d642078007060617ec511814b0776055c072916924f6320404784652405052e0558081032d02ae055886901023a7400b80070e9e0604148805d114a106420b818302c2052c3498697004a2cf45a983090619058604080ab02c1052e00b80810302239c0a54183a1823ae20b0ce9d03d6180a0a5ce9d114a0a445c48b43171a1c6468c82588157005c0b0830310d2020474e80070e9e228c34c869705220174452840f082e055c18685fb0d0600940a580aa82c3001c00b86ac82af00049478156815702ac58d415780020eec9949169040e03240ab8ccf168a2b8466e8ac282af2d245638cdd15c9017674e8291030222940ca8b33165e1c6468b805c820f172c00040df93ea0452040c0df000e005c040816102ae08040c1818711b2041c26c418782c2005c0c18081000e037c3d2874f03c63eda0c1c081002e055c1008161000e060c428876907e249120c1c00102c2020406f87a5030606c40d58187114a103c0fd8a23038d07ee00081ab030e22942078a2303d106ae62b8290830700040098081002e055c1008161000e037c3d2874f07760cac9b980c901da3eb40d4854d030e228c4528699081e0dbc1038233059a2014044818282af058400b8081000e037c3d2874f04e2055c07181ab03c732e40d480890535055e0008161000e020406f81b903c62364389815683c700040038161037209c404080df0f4a06c40f18713038d078e0f181130112112c64a89f883c7004c003874f13da2cbc0d18b0a837300043df8f9108c6024c42980770ada1f2450b82c51efe006a0b0c0170102001c06f81e3040207dc0dc885111b217ec0b087688373001c04081f701be17ec0dc8fb683ef00041dd848083c7001c00b808101be09c440785fb01c606ac0dcc0df0f4a06c40dc81e3174106c6003874f177206c459a41eb91ce035a040c8e703d6005c00388d710d2037c3d2874f16d22d0c0408b9483d717ec43480df11ce035c59680b5114e0b7c5ab83c70796013c5c4418396a22bb466e8ace81c7473c0fb40df891e038c00b87a5000e1d3c30180df0f9e0a4445288a3032a07ec10083030326060c0e2841717722e845b290c116ee2c8c34381ea83f7000407180df0f9e22942078007079e1efc02081ae83ef004c45188a5032a2cd45928b27165e1a1c0f9c4c50b3d037e301848f01c6005c3d280070e9e06841818cb901be060c0e28bb917422d948608b771646411c34387e3209a07ae39a834306390716016847f0362439402b8b59161e06ce1a185ce836302ac58e4183802e32e459d8b35164a2c9c8e78b0b16522cbc4598ad50a961a1c6b98fd90389037e00080e30c06001c0d0801701be0f3c000848f11aa007412b821f0a261dc41b7881b081e4cfc7208432828b00041e8864b03ce4d7405b4125891e030a071c48f0f4a005c0038603060604940a287cf185606cc0718183002e32e445281eb16762e845b28b5115da2b3c5bb8b23082e460c68c80471aca06c40e241eb90d2239c003874f162a02ac59641b3800230ac74f83bb11ce19940698100828b180c00b8007024a21043e287c703420efa092c001002e001c1e7877f066e3684924807f18561fec0928053257e4ae47bc8c1b0aee218a092c0011b6e087c46a40e3a4360002055c34306fd029e5dc8f1116390236000877711aa098c11391f91cb2049200bc0010156001c053808d01e21ddc00b81b300321d4c2478fad01c6051445288a30d321a4c34b8b2716be2aec5a98b5d15b2105c28e8643063e26720a2c0010f9e18bc13293e10e8a12d411381451c62228427486132549038e00080170eee03c4247850b1ff60cbc3b688450f9e038a0d9c013030a038c24740ab814e0234055848f035723640ac419b9d3a038a0b0c0d707a6331a055c001000e029c04680ab0032123c2fd88d902af2cb45c78fad208e15346cf88a30d322c542818ac116d20c7c1a181568157004c24781850156038e46c80d6815700043d491a8811b001c05580f101c602343e780a71972066c45140ab8002038c04687cf014e02ac00c816111463eb40cdc6930229058600080ab0032038c04687cf014e17ec14881c703d202f2055c007014e023407187cf11461a4c14881150156066a071c001011a1f3c0538519000e0c0c071833d0c42005c0d98019114a103c4518fad032a079419781ab16762ddc5768bb317722d945918417052a1a6c1a1831f03ae208c0b041e590b600020d9c33d021b1ddc0c940e380020c0c04687cf014e001c07187771f3a20043ff818325be22944518fad0326180c0d58b3b16ee2ee45b28acf1646105c08641ab9f5a228c0538519036a2cd45938b0b16521a6c2bc419380020eec5bd40e380020c0c04687cf014e038c00c88a511463eb40ca86030366105c0da8b7717722d945678b23021b0a5434d810506860c7c0eb8fc50a59038e000808d000e1f3c1dd8a51114a103c071843082030f9c46a40e380020eec2a9836e811b029c003808d020204347d680e3022a1a4c1058180822b2d940c98b2681c700040868101011a001c0718115014e3eb415b8603036606d433640e38002001c1dd81ab0002001c0538101021a023430183bb1f5a146474e818126b2065452880e3082e07440ee8ba115da2ecc5b287db0696369a0eec417032a07740efc81f1ac6) (ReplayFast.packedGroup 6 0x32e400b80ab024a002c002800f0f9e228c347800700ba00ac45284e71d3e00b402c8417032a01140ef8aed16a22d9459183f70d0e0d0c1f5831f127606b40348acf012a029e0f386e30c96029a022cbb316ba2c6c85382e30089029e0a28715264a1a32016c02b00b200143e788a5082e228c0ca800f024a02ac0164059800a1f3c09280ab166a2ccc4528d1f032a067a015c005001e1f3c09280ab00ba001c3d288010ffe180c65c81b1002a00ac0bd81b516ca2c8c5678b7707ee0d0c6b2829503ae26a4370402ba5be000200ac0010ef250fa007c7cf03c60172002c1250156005c007800501be1a4c8a388a3078e0b7c0b380150f4a1f4c9f0802b02d900560008013002e0174003891d209a1a4c451914705be0f1c0d887e90e0202244c6833915da2d44491861320b23da425b8b61151e081c06c8542800b003c0558125000a22944518195002a067c20b802d00b228745068f3b13d101660558125001e001445188a5032a00540cf841700b22ecc5b28b230d360d0c3018095821e2dda034c04711f204e482188210cad01660558125001e001445188a5032a00540cf8417005a417457c81df05c6011458d402d977228445d68b5f0866029c58e8ebf0d3620d40dd86f7061900560008005001e02ac02e8007123a04943a787a50c0606c465c8015005a2bb45b28b2316ee0fdc1a1829503ae07aa016c001002e02ac02e8007123a00144528015082e0494007860319721e940d888a3032a00b482e805905c60c3459e8ad925aa2c3c4af858d141e414c7744015800202ac007805d000e24743d281b10c060014452840f02f601a41e890af01a2206c11380950159001600780ab000e04943a78005270e4e249f08ebf17b20d0c0228e151a721b6c9db812919721e9c02b8168800b003c05581250f4a06c43f487eb002a228407584190c0632e40008013024a005c055800f00ba001c48e81b10e561d3c3808339124601645768b5116ca2c8c1a186130c2a225c7b484b71222081c00280d983f2036202cc125001e417402c82e30059016682e92d5161e0164877870281d704940af4015800202ac007801700ba001c48e87a5036204944538603197201a400a8aed16a22d945918b77209a0d0c0eb83eb127607540758fc9159d03ae00083d101d6498446a40eb800203240748235096a1fdc7a780eb00f1005682e802d08fe439424a8057002a0c32034c1251972003c59d8b0b214e01a2007c00101560174003891d024a07140d0800f03c7229420781e283bf06540ef41e380020eec5be836e833f004c59d8b35164e2ccc4db881f215e49f2007c001002e01740558125001607140039387038e4e240cf8a1116962eb45af8ae7001e1f8482688a707d626d418f840f1276078c8b4910727360324532419f8fa61fac82e8a0d16ba4134301826508fe067a007c1c714222d2c5d68b5f15ce1f84826830d063e24e44cc910703c6003c9cd41e380020eec09d84f704ca16a423f85c708ed071606f806da28e103c036400b80260494055800700ba071424780d70f9e06140ee800a80572d2c5d6802b16bd07765c28000824b049446c800103ba1f3c02e8043000e005c055915f1f5a0c0c45188a50d321a5c20781e30bf605ec05e81e909de105c0f941eb91e614d20f1c0011d8a4ca20eec12511b2000400b80ab00ba001c8af804303c62294207830311461a5c34c81dd1f5a07ac2fd916902f602f420b84e309de07ce18f8acf16ee2c8c3bd8d5483d70004021915f019203bc0e884df0a0217ec05e84e315da2d4456789ff16ed02f605e8bb883bb000400981e300ba04940218007002e02ac8af8fad0606183c3a787a511b2074445188a50d321a5c20781dd0bf645a40bd81a9082e07a419c83eb15da2d445678b23124624ec023834301bb06b406e41e3824a2364000801300ba010c00380170156457c7d683030c1e1d3c0f181c7270e4e240448b4b175a2b9c56487e103da046a0f1c1d10002137c92484b50f4a010c0ee85fb22d24e540d481e9040e2bb45a88acf1e9a21c476a41dd8002137c92484d701de023c03c8227221212441b741d1942a00020bdc0171f5a2cec59a8b2515aa2adc0338b28824b000400b805d000e457c092817b0f9e07420bdc001024a005c02e800722be05ec0e8c8a3114a1a6434b8adf165a28045a1840f082e0fac49d8171000203240768ac1151a29920bdc0010026071400b80ab00ba001c8af818502f6002a0e3c7e90fbe2eb20bdc17b10a21f1c2fd83d320d646e20e2c0ab01850496055812482bf004c35d8b26815702ac0e281eb000e01740e2877301561f3c3a184b511ce057a0e2c0ab000e005c02e80010ee64bb446a40c180020eec0cb8e9f0ee6030427b8ced0cc9066e00988a70b4a186a0cbc0010ee650fa055c001000e02ac02e4157800202ae6d492490ee605f403c80ef02e102062a4886680bb02ac02e848f0102066a055c05d11b2065c00b80ab01024d6420781570d7d065e00080ab01020f3c00093590297103c79940ab91ae01760408e9d0156228c0a5805d02c31a4c06f405d815602040a58017113a4d6402e84171d3a0a444518195000e1d3c3018161040207440ee819318220adc88f81c482c30004138818717b222ec0b0844524f5061e0098e9d1eca4edc735918303e5058645582b68297)) (q (ReplayFast.packedGroup 6 0x439424a40cf801e057c88181610c7a3cc40678b1082c32d2c2198b71107238a40fe415f801e2cc459a8b2916162c9441284011175048e0078005024a001c03e80530742048c0af8b6517722ecc2ab8d1e82bf003c9e788eb27764dc4219868727ea000c3e98e7914122cc478a8a7c82470004325822d03ce048c3ff874b0b36168426a871506e600e415f81c881d7000411683a1006e3f42029c00100fa001c138800f000a1b7c31a80eb0c3a00bc043807100a604b2038c071096504b6631904d02aa04b46eb415580262e945cb8687098a1f8c0a2c59f114904b6009814517b23ac4225904d22064d7c49f8717203a06ec56e8976810f1aac5a8407d800e09c4007800502a240ec06880eb21b2027c9e785fb261e4f6c5ec863d019e0a7a003c00104e2003c1bc800700fa021c267827d09664c4c1cb80cf0f1a10ea043c00100fa04c400393d72492103c092808109b60e4c71d40818afe003c0e280a919724cdc096930e80fb0004098800727ae10dc83e80050742494c8ae84830abd001e0928271001e00141d086df010e04c430e8c63000e1a7c02984cf09660d6c011c7170045014e0098d7300322eac5d08bb9193a1c5c02d85af010100666318c9908fe015c5d2807d1735001e0008463000e00641898053149e1a820a2c69301124492098c001000a0e8421540878002004c1bc8271025e00bc07a8713076e1a7c30e8967197204a404384cf0d661b1433c412997562e845a889fd1771021e64c847f010e015c8818ba4824b003c06140eda4f24aaa075c635075a1ac2038c4cf0be61972007c8e7001e01c404a400f91ce0014038800f00bd01fe1d68b0c801f003c0928005074203ac03880ed02a2199403f81970a5e3a7406b88d480ff000419b877f00fe30ac07481e119ca055491794f0824b00040388037000a01c402f40ed91ce001403880ed00d104460a683ab0ad1043e42485e1112504362b483ad09f903b6007800507421a84075c00104ae2222038c8e700e1030611188bc80e3003c0759291000a03b4086807101820172086c52f001e4a44002805d000203b400780eb252221a400283a1025e161427b86651d3e21240698cb901f22e2446a85b317e63b245c640f987962d5a076c001001e00141d08edf01da36a428040ed801e0014297929100ba000494883a11dbe13dc74680ed251e3dfc9b9840f07fa098c5f9839b257a10fc45240eb801e00141d08399109214448a040dd829a0ed427e400f91ce003c29740db95c20ed456140d98dca274a068cac5075a2c62007c8e7001d02ce57683b5159d009e58783ad1575006600087ad19e1003e0078019004d02560348004804f00147458b8b004e19f200cc001001e006443482710d0a02540598bab16762c8c7238ba08167000401b812f17162e2458a90e116d22d0c23e8a7b1c2a16e40fe409580be0012030cab7075a2c2a007c019012a018400780ab8222092a007cc631712003c5964095972a000400283a1012a0c0c098801900c2025418180710cca3a7c06d9434812b0064631830316ae2e2c5c48b2d16d238a4826807d94e61b22030c001003200141d0868517162e245ca8b2d14022da4539847f0d9241345ab842b00010066002801900c201a63058ade80c3000400c8869000a1a1402f812f0c06318c1e5940b16ad017e58a83ad1581006600280190c0617ec05a805d000200141d0820d10b9017656f83b5158100660008b2d0d0a318c3018b89001f07b45c580b31729001e000947d05cd00160038005001723642974007800a09f400384b300164c4c00c800f00be15a42f9805d0e7212cc652905d004a121c4c584691276249445d881b0a5a0d0c21d91a31e2233a411c84e91e02053474f823d002603ec297862919b61d3c05b84fd008e03f47ff8f250a8a21bc25b821b00c2037202ec5690966180c1cb90e520ba11fc89c91a31e2211a4043893512aa017202fc00f000a00640038069005b0004259802d00022e44259805f24f2111445788ba80d30004007800500164c4c2598007077601a422291390ade06847a3819280d30674000405f80020eec63991eb138203ec11c86af1a7e1bd2007c00500164c4c00c84b304fa001c1ad905d001e15a42f9834317b24434652881b010e253441e405d86860fcc0fa82af05a20184a13400f800a12cc13e800b2626006421d905d00ba39fc012852d07de0d6c66d800703ee0e5c3698c950a8e003c736405d800e00140059313003210ec259835b042a0c0c736804580020eec0d087cf1ece34fc7b94019800a12cc13e8007003201740038045000a12cc0008b05005901760028007096609f402e8019800215a400c84fd26460e5c2858ce880bb001c0868045800a12cc13e8007008a01742b485f317b2468c64a881b04722ab41cb405d808a001400584b304fa001c02c8001077603e4016405986b64c4c2b786910d722dcc89c4045800a002c989835b096609f466d8045036615a2022c005001609f4003800126260d6c259830320ba14643a783bb0c060e5c872847f0a92121c296898b008a03ec02f839a808b0e5c7368cdb0c6226847e78896805b0e5c015ca9f1929003e00084450be640841dd91eb18e6098c07d816314b60324357400b8aaa001600588d90156049400287cf1146058400740178fb208b403e400f824a) (ReplayFast.packedGroup 6 0x17a00bc8d7000d003e0008007000a0e84661800f02625084003800b000e2a6c46b88d90095003e0098007000a0de4138848f025e0edc4b188d711b2003c65c8b2d0a5e05b405a80d7208e229c3f48419063d003e00088d9153628a4025852e800f00040158017000a001c02983a10032467c007804f01ba02cc65c808911a901b656c83b51575014e0028ab7076a2b52015c0010032005c003800f000a0e84015867d1d16044401b806d00d201cc0379047209a1a1c82e807d19720c7c03f83ab00a501fe569826d15b501f60008e9f0c96029c06986a901a901ce4638ad880df01b4088811301120eac4f0406d963a0eac57340598002079c4e391ad0c96034c1fa8f9d25c900ae0008019000e00141d0802300ea0164259807309ee3a3429781e7027601b41cb802b00dd01ce00780590966006401180c301ea0e5c37886d3015201140d340598032008c03a8017000e003c00283a100b213dc746812503ce01b40e2806f8d521b942b5868c80db4cf48e682d280b300640118017000e003c09280f500b2287459d8aed16ee2d945dc83f700de01b4054406f943a2eac2248bb3206a3ce438f883680b300640118125002e03d4040800f000a0e8402c8cb9008a022404140458bd2011202cc0190046049400b80f5010217a4097800f14222d7c1e5804581521aa49e78c892459008e000850100e64b7a00cc017000e003c00283a1003202cc06e8edb01b601140118430809f2b241da8ae68047003c7db80df117e29cc63e87e3009e0f2a00cc001001e001c00b8005025e008c33e8e8b022200dc00c807d07562c3c4f48b1d00a7070458840198002003c0038023006e080474f800502223a2c33e83a1003204940f3864b0c0a02dc0ad83f50232180c02985110ece206c5ec811280a7000400486cd061e3b3c1b58496804700141d08019024a003c00b84f70132008c2598ba116ca2ee43f188bf1b2e0364024868f010a060a011c019000a0e8427b85a9024a03d43a7812f001e005c0118cdb04fa0d6c7369313072e016482e847f00921b4c06081c2809306842ba80530d8e128c04b88d48047006400283a109ee16a4097800f002e32e40118fb7022a01241e54023824a003c0038019000a0e8427b802304022dea011c09903ce197c2f1802280a7214c2ba8a46809307b482e802500ae14b45ac806f00e1008e06c87150d1e060445187cf034100660008125002e001c00780050dbe187400c869f01ea17d474581110c6a1aac1d5812c8033187465c801909662eac5768ba1177241344fe8c9d0e2e3f6c3f18279188a267c43e401980320d6c01184ce8033413400c40178002001c00283a1002e014476d8edf0092140402980610bf60624000800f000a0e841c18a4880c3000435a865301e2502c2f48a35012217fc76182271d064ca2029c005000e005c02e4049800e001400b8edb0166003c1d0818f008b0374a4e83b5027d005e0078007000a0e8400b8e9f024a009e00081e70115005e0008a23243610d40bc80c2800f003c0028271000e011402980172076043401380611fd200549d580490fc6365c28c88a50d3a1a6c20b829120ba216418f887510fa266441585d88093004c7f48027021a4eac3f18d97114a1a7434d859f098a01fc11d40178002014c022800704e2003c097802f002a005c05d827d096615a42f9835b1cda4c4c21d8397117a326436986dd17b2429c10b852b131e240402489a4802f0004007802f000e01140298015002e336c13e84b30ad217cc1ad8e6d0d4a4c4c21d8343117a429c6528603004a35c45fe9437092a19c418683fb05a2387205dc013001e0014071807d17422d945a890c1177235cc3f19183028901f60098cb900fa411c82e808901761a1c8268381063e259c1db844b1d6209b449f8b3f16d606dc26287e30b3e387205dc013011241748238473167a2d643f188a5083202ec4af887c80fb2d2c5cd8b5f098a460c539904d1105005e000802f00a6001c03e8779002d01f60008013005e014c138800f00fa2cec5d08b6521822ee43f188a51b2e106434d859e80fb0004007802f00a609c4071807d0356040a03ec053001e04bc50882b116bd01c653988a303da1a5c18f4053800200140228151021a003c7f4800722be4eac3f183a10002052c45240458002001c0078b9124f611140298a5100e212cc1ad8e6d0d4a10ec2fe81f70e720112038c00100e200141d0800700a6294403e927b08ca3204901825d018901f6000927b088a32045c8880f01da33d40c140718002004c02980071f2216a493d844504ba2e441bc812504e2003c002812f005e03d41db896112c6259c481804900fa09f403884b280fb003c65c80e300e22d945a88bb91ae6460c823831e80e322ec40d877109d201c482e849508fe2cfc5b58f8716a501c65a58b9b1f0e2d7a029c001000e49ec2328c811722003c00283a10bf605440dc80e5240617e49b1837122a6103c10388a50cb5001e138800f000a001c03e807100a640ec06880272776018482691031fd22264412803d0d0e27a445d831f10b21bb443d406180c20012038c00f00e1014e097800f000a001c03e805301d609c40918cb9019e2eac59d8b2316ee2d945a88bb91ae636ac8c183f7208e0c7c0848136819f003c65c815f019e2e945b68b5b163205861fb905d1c2a))) (q (q (ReplayFast.packedGroup 6 0x1cdc2d780d103e2225a09fcb6b014a2c5a09ec005025b014c019812c810338f4040413b8db2114c45e413780262b62099c851100d000e5b68b7700062dba098cb5b16ca000c5ae401380260d42097c0130345046e009811a8003129c000412d9e660002095c7f7000104a65f88000824b04ac00041238282000208cd3d7000104562b28000822705c40004111a7060002085ca550001042600987048207269c00040ff9e9e000207dc501000103e687a800081df45a400040ed9b9e0002075c78d000103a66be800081cb4ca400040e3827a0002070c2e70001037e63a800081bb3754000408f811e000206dd2ed000103663df800081ab2474000409381260002069c927000103460098866819f41f400040c5a85e0002060d46d000102ee0098804816f16cc00040ad9e8e0002053ce67000102869dc800081334cac0004097a33e000204ac0130e1d022e2168000811345640004087a35a0002042cedf0001020e62f80008103334c000407f8776000203ec0ef000101d65ed800080e7004c20f406f86ea0002034c3770001017e1b8800080a7108c000404f86d20002020c22f000100f61138000806f08b40004033879e0002017c3bd000100ae1e8800080430004135946d0121006600987191146065400283e5217a345c010401791aa000405082c3220a455c3fc81cc801f0004002842307a2003ca3489a729ce0dc403a80e1002e123c46b8c7508c205fc87a81db044a125a00bc00107a20014211800f06e2539ca3489a701c20064259802b002e4c4c29781e7005e15bc04d86a1072d00ae2aa801980020f440028423001e0dc406494e728d2269c07094490032005c01581e720b22d9401786a110f100be0008075000a108c1b78f9d225a14e4931881b1b9900ae061801980020f44002842306e20324a24812f10d2005c47380f920b227d200bc001001e00144d388d4801f0004002944907a2003c00c802b002e336c0a6835b262639b42598033005e079c52a80370ad23a7c21d86a51ae23dcca1b80c91fb2429c0ad831f0c9609b41cb403380020014a24800f003200ac00b8e6d06b605340178a55006e10ec3528bfd08764c4c7368fd919b600cca1b881480671f942eb8de1141d00be002800f0032030c015c00107a2108c2478c7508c243d41fe822506ee125c07481db0bed005e000800f00320014a24812f0056295401b801702da010400989f515b22d945ac807306a1005e0098001003200140158a55001e51241f2802f0096005c5cd86870066229c2a788a2806700040098019000a00ac52a800f289200bc00b8b9b0d0e2e8402583e50d3a00cc9ac8f65215e2012019c01300020014a24800f003200ac52a802f0d3a005c58b803717422e6c853868715c20eac5a2804b04020f9401988a5100a406401e8f2b1036337c5cb403380021f3c3f5812b172e295c27884532921005e000800f003200140158a55006e5124017804b002e00ca025c1ab1421005e0099183098a00141f280170d3a012c74e9359009e48fa025c0132306131400283e500961f8c4528f67009f050c2cf404b8002004c8c1800507ca2b9c58e804b174a04ac3e788a502863d9a025c4c5048a1c5c6278cbb1a7a13b4377403396a227c45868b4b1b2e1f8c343869d0af20d5c59f402f93ea2d945ac807316be2c3c6cb87e3114a004c20540198066002c00080052892047c017803308761a94007931306b6336c13883d108460f9425985fd003235c4353943701920ddc10386471ece12e43a784bb0fce0274853831f05163894136882b10d613fc6f54019800212cc017843b06b6006426786b30c06409430c403380020014a24811f001e04bc019848f11b21a4c00283e501ae05b46cb87e90fd6281402a40338002003c01780052892047c097803302da0106349800507ca365c3098a05168a130402a87eb117d00ce0008013001e00bc0029449023e09c41f2803303063a740c0935905221a7434d8805030e0b6c857923f173500ce000802f001e0014a24811f04e204bc00c808718c6180c34f8129193235cc714918302aa13cc6d580fb236218d42be81d9007a09a2015c00f018500660008423008204aa00bc8a711460b7c00283e50fda13140cd400f8aaa00040029449025e003c4738869000a0f9400b8007197203e200bc0131d3a0604a3d829117122d0c0ca8b8d0e3216bc6a78804801f0004002800f11ae0f44211803708b610b42c28a55002e399461583710e0e04ca00bc01318c600141f28e9d030237fc4528b891a2e0654010400f80020014a24812f005e239c2978005023e09c4434800f01fe001a007c01328f63a740c08b890d3a1a6c37e859e800f000400284230142051a002c00711b20014007805d000e002c00388d9000a003c0348013005600640078007091e236400b804b01ae06141c180328097000400c8023000e3a3466180050742136c025925f24ba29fa025c001000e236400b80190046123c01580b5235208e40978005074205b406b88a70f9e103c3a587f7015a0a04a19402b8002006400283a114590066003800b000e23640158017003100ae00388d9001e001c04a81650001003e003800b000e23640008007091e003c05a802b114e103c08592c68057001c0058017001e001c46c8019800e0564247400f800a003c0a8800711b2) (ReplayFast.packedGroup 6 0x1dc00b800f017a15341f28083002201a465c8081a28e22fc16f805480ef2354060808304d501b63018019002e000400283e50106502c0348693228e22fc1e382df02a60082034cb5f16b627d45878fcd1cfe318485384530a562b64587800f157647546bb8c030eb61c842a180fd0ea1006600c860f005d006600c8017001e01b4034800300ee28745d58acf270e2ecc5dc8b41114652bc43a8ebb060642bc34c82f70a3a158203bc017003201b40018b3700d1000e0018b7080db006400080050106001a00cc0010032183c007800500a6020c03f808b01de025c05f40198002006400b85fb00d304c45af401b80320014041801a8033003c00285fb00321ffc35091ff012e03041c88e64808301dc0208088809700dc3c581291012202c01cc07d0141006630186a10a2a007409580f722b5005e00080050106005c473800507ca0062017c00500a6003c44080ee80330fe45ca40178032001443480170043003c7d6800507ca1a4c8a383cb1146184c709858f012900660008005010621a400c815900420c0c01781510bde00e40a48baa8073003c00283e5023a4fc43698b6c805f0014000808300320564010830311ce02aa010c001000a020c00c801b8bf6056200cce330002004e2fd8011800a020c0108007800a050c029800f01ca01fc22d9293046e46cc1ce40018026123c000835b000e39b400784fd1e7e00449898cdb000a0f9446d80190ade00342fc865b0bfa447c6d3856903e20f041a3853313360b5443a887d1042176200cc0070026006400280df11b223440ae86cf0d950066000800700224c4c00984cf06b600140298461080a0aac00c881d183d0066007800501be03cc23080530ade399400f811480270004259835b000a0f94009856f00224c4c32d85fd0d7241046b1913906020b3c0f7890a8027004c0028053000212cc00784fd000e050c00893130032024c00d85690276429c0528e7f092a14b41cb8039005e3d0c3509017220900be00080071cda003c27e835b19b61a943539437019a02745f3401b800a014c3a38068803300440614013802200041ad84cf0e2e12cc00283e526261bc4359865d0eaa06f42da8cb714f6393c48f401191ce000429740078002002c1818001001e13f4259813d000e00442b4400782960012000c013000e051c0004007800a000400380130032003474e848f001e118446c80f90556228c2fd8b8d1712140c38c866f0f710066247813310a202443638ee3232211d4361401391ae000600780190026012c04080a303020004349806c8003001405180130032006c5b28b5916ba00045af401b8032028c0c09359016e180c0ca804b000a0f9434d80bb05ae0b6c0178ccf00362eca05bc603011d01a6007800525264bf403f80f307fa01a2051c0810032003c009804b01460504036c06d16ca2d6409b8b5e81470014003809380a6235416191051cca1a2c3e682ec811f0014029800f00fe4f12040c00f0026047c002402f9732282c0e98b9a80374d6416d81810d36065474e804b0b5e3d9c6678f63175a15e458d4013803200141f2860f01023a74181801b0bf600bc00988a326b22e8450e8bb30d321a5c38c85af017500be007800500a601fc072845b196a0ff454c401b800e020474e85fb003609c41818019001e00141f28033012615fc452804b030202f434c80bb215e282c6e880d1016e3d8c5d980a51635006e0078005005e3204810801b08de480c0478e4300bd02063078019000e1d3c007800507ca1e942fd8303027a02040278edb0026228c5768a1d159e2ddc5dc86990d2e229414a851d01760b6c37f90ae809f00142fd800f01220b0c13183e70c4a3adc027846c80270064003874f001e012c05e8013027e2b0a009c00f1db6004c0978ad281030064003874f001e00141f2949703521f8c5618b6b1cfe0294708882d0579006647380811d3a22945c6801917110206003808110d21d3c00287a502b6005c0a08b650b9a2d4a040c8e7000e028c0408e9d000a0f9445282910302065406983028197003c5638b6f1636041406540d38d2e2b7c5c48b8d0fba02ea040c00500a6003c3bf8093066e036408782ed11ce020420340a3800a014c00388412636028c3fc8c2b01a601f408a84851cc9028e98d81231a920bb408a807d0145001e0a28165000a001c006815f11b24e5a0b2c15f000e05940a3c48f028e236460280d682cb0014003816380a60c9a0afc8d7000d056600283e516ca0cc45ad4007800a001c0a2814b049a318c6ff8e9d000a0f9445188a50b5e345c02dc1950175001e003805b02b2050430e415980b6003c00386b1000a05141f2814b0c6a318c2fd869f017a029428e8aed175623d412281cf0171016e0038145060618746b98c63000a0f940ac8aed17422eaca4b8fdb00b602ec4524159800a014c46a8e65220a111434588bb10363082003c15902b6001c007800507ca050455d8b6516b223bc5ad8b53248629ec05282bc82b7056430188e702822d5a0a4c00f15da2b3c5bb814916a105660a285fb000a052c18188e702a1055602980e308be05d20a8c00f0a062da43698b948297014c97e83fd01c9051e0a0848e828b0014007813d023f047c01981af02831a4c0a088a28287117416080f882831a4c00283e5114e184c16f80290b1e0152068c6990d2e)) (q (ReplayFast.packedGroup 6 0x6e07a80970d4100660058001062e3a5430380190c46006c2ae801d0ac6008e04180219bba19a200ecf31001d006e000800b0c0e0c0c03f80890002002c303801101d63a540858045004500660058001062e181c0088e9500f601dc00bc001001e039c2ae4013800215745ec85628023002c061400f8016000427d400d992a3b4a005c8e7000f0004333400580023302001c4af00030004005800280030044006800300020014003800f00a6037c23088d9080a03cc07680a701d21be41634011800600340028001001e020c46c803b1db6004a006c00f0002001c00280030bf603c404887a10012003476d8fad003a123c1f2805301be118446b88d901da057471a901b171e03244f585e70196206c68f8e79215e1a6405d4009812200f409987ff00723e72003c00700124c4c0078011099e336c00280030002014c06f8083005e03cc0a6856901da4cc42b782ff07b21a8440d88f5072d001e00188d9000e00040028003002200bc0048083091e003c1f280d7016a4efc9cd81c7114e4f0470980290129001e0008011000e000c46c80138006123c00480210a9a00140178461001e0f9406b80b51f5a1f3c3f588a7012a048c02a818d0322215c55d8b0f026a05543028e4c8023000c46c8001000a020c001800902c600349cb400991ae000e007800309fa004c73680170ad200442599313214e006466d8001000a020c0a6801b014a39fc46d813b072e125429680090ade1adc3ea94a510e643ac18f401b800a014c00880032626003c0098001003212cc049856f2272111403a80f300d90066007800309fa12cc66d8001000a133c00b8569021a0044359865d08a6020c0a682451aee302c2de875a802f00bc009c003001e005c08685690002004c078843b096613f466d80050106053402380352626429c11880190ade1adc6b194a520123d5c24a830d00360414124401b887613f40a680470272062c3574019801e13f40048397014a0c0a00bc0030026000418180f10059004e0018001000a020c0a684cf00221acc00b856900264cbc2b740178002000c259800f000a020c181852f00a2133c307808b003603ec1cb806100d610ea008c5550007000c0088001000f003c0028083005e3b6a001c011074200040078005002e0c0c00181111db6013c020400380220c0c00b860f0002003c002808301663b6c00d800700064f3c70840178022000400780050096239c02e40118062005c0078fad00220064010804d17662f7c5b2404d8042153400283e5009a39e468f881f032a028a010c02116bd0136007800507ca2eb45638b5d0a9a027201dc00500a6003c03f808b01de025c01d8cb4803300440188869004238ca008c011000a000400a8031002e003c7d683e501e200645678bb315da2d4401a8bb90a9a39e468f824300b50066000801101e2183c00280150062005c0078fad07ca00d42fd804d0a9a006404d8e791a3e207c55e8adb167e0654857811a8033003c563801916dd010600a805300fe116c04580ef01ca010465a86e7007a498c9b182c7092e10240df817e806b001402987731b5205f403c807d022500c60088001000a180c00b800f1f5a0f9400a808f00622b3c5d98b7715da2c8c082803516ca35cc31884e91b022ee473c8687017640641218a891036141c5a840358022000400a803115da005c5d9800f159e3eb430780f102ae2d445dc8243043239e44e58d1e8063004400280010c06023c00a8053002e003c7d683e5060600d401880730d0e02846b980671cf2207c051d0af0175019e6b98687001e3eb45638b1b15ca429c03382e30fd615e2050c26516de2c446b19139214e06f40ff4073800a0f949db8b53161e2d7485790e51c2a39e468f86f7032a25a40394031801e00045d68b71163a2d7c5648e15193235cc37b8937220e00c4064806d81da235201ac8e7002200043b9817d06060014301808f002a014c00b800f1f5a2c545b48b8d15822b7c5ab8e15020a32647038d730c621bdc4da830d09d224dc45291071e5600c411c80c90ed614ec07686c101c5006657280671691005e00c800100220024036800f159e00147d683e5011e005c05e854d006a2d9404ed147117e236c04a403580122ddc0078acf000a023c5918105270a005457680f100d22d442228fc301722ffc120803512c9006600c80108113025c46a408191aa098c060406d800200440048005001e3eb41f2808f002e006405e854d00da02040078b5315760294587406d802200640008009000a023c0078fad002e02f473f854d002a1cac30780f100d2111432888bb117a325441686d915b62cfc24380470486046c4c184cd0d3221ac451406980a64db200cc0930009005e00a86090ee61fd442083d31f3204943e2876b18fe2f342e24009800a1a8406082c304c2038c0048053149644140cc80ec802300040078005002e004400c9371281a01b4222800300a61b4c03a81730606079446a40198022005c00283e5143a2eac9c38bb317722d0445188a517d652bc75d90af032a42242c187b48023006400b8001001e00140088a1d17562b3c5918bb900d22ddc0828077120e18c44ef851d112a0d141a384f50c8205dc414875680d3005c0088bb9000a000400c86030a9a2c8c5d58a1d07ca020c57685fb048a2d94544805480230014000801900da) (q (ReplayFast.packedGroup 5 0x3a54010801b1da6439400080231c7e158c0078003000a009601280568047004c03f8007034202b40c9401b80fe006c0034021802601fc0038027004217ec1f380ad00ca074200ac00100263a540038777011a1914769807f010e289c009876724ca1424282803f01c1001e00c800f000600040038e3f002a3fe4101400780023a5400a80070bf63b4c00ec12700d100560098093000f003c0008003002a38fc10187e3117e000400a8e3f0ac63a543018ed3000e1574001800502c2003a003c00b002601fc003804909ee040200ac00f00020c0c74a85fb1da643940008ed31d2a32540078001000600142b18e9504061f8c03885c6801b006400980150002000c00e802300c604b400080030046007403180010ac6008c74a81070aba112c2fd800c8047008c04980128047000474a8563005215741818bd90002072c0078001004500a600086670016004c02487c2804738fc415801f801e000c0028e1500ad00760078003002600043e787e301aa080a00cc8d9000d005e029867a80270004268800b00020c5c74a8607003a15740098623004600042ae93f30ac5004e007800100320c5c74a88250052002c00780010c0e005c18b801d003e0e0c2ae8669048a3a7c74a88250bf6004c02986670056372c03a402b8056017c02c80f28057000423883a100560f740798047232a01ba00fc00f0002157474a808301cd0076000800f00320c5c74a882500520004005860700fe005c18b8019003e00b4000800308e2033c064801d1da617ec82c8e3e803f002c000800f00fe006400b86071d2a0c5c00f81a5001600b61c180870d41008603f808501b9007e0008003013e04647bb8e3e8033000418b801708e200640e5801d800202bc00740198016000400b860700320e0c18180db11a9004e000800f062e3a5441280128033002c0078001062e3a5430380830ac60064798855c8033002c0008607006e020c04c80a90ccd005e0058001062e3a543038019003a157400b86230042002c00080030ec6436403140178002003c00c83171d2a2094014800b0002000c3038019002200b471f88bf0006003c000800b0022192418b8607005e006400e855d1d2a20943e787eb0fd2005c0a1803100a222ec00f844509b617a40918fd50aa1007e0078005104a429c7cd88bb02761114296801f26020c7a018c1030d4100be01980c4805b137432981d101fe3e74909807d0c4d0076001800b000200640088607003a1d8c031807f21b205bc329808500a203ec2f48a350d6a17ec04884b1007a3b0c74180e4803b002c000800f0032004418b8e95104a181c00e80299c223b4a00ec12100fe) (ReplayFast.packedGroup 4 0xc80010012000c00a800b000e00040028003001e00341818e3f00260044041866907ca3a544dd8e791a3e1a1c0ca90190175004e003800100060024009884704060c0c71f80170cd235ac39b821100020034003800b000600141018de726b21a7405d40178002003400783031c7e080c00b911f08e1005e019814f035d004e00380010016004c2ae8e9513762f62009c0070016004c00d80170082004200dc01300222354131807f2479005e00880130e8e052a008c0010012000c008801581620004006800f1d2a026c76940118002158c1818e3f0c0600040078003000a3a540e08ed2801b001c00086228013001c001800b00021d8a003c013000e00540088009003607747ce848f001a050c00b80df11a20c540b58266802b000474a80050006000400a8ed30036157400f86d3003a38fc3498108803b000400f80151da60074008401f8026024c008401b802600540088053000e020403f808b08b64a4c65a8e65018e05fc08b91b2802b004402980070d4217ec07481030569004600084d100023a542b180110aba112c00a801b1c7e003c0018005194a009200dc001000e010c1ee80a51185005600780010022157474a85630c063b4c1818e3f21ca007a008c001001e003400880151d3e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475505 : (runProg 6 (evenMask 217) (s2475505,get4 s2475505 0) p2475505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h48 h52 h58 h59 h61 h96 h105 h122 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475505 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2786,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z824 65),(R Z3923 u48 48),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1462,(R u121 (R u105 Z2100 105) 121)⟩,⟨⟨(R u7 Z295 7),Z2888,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z975 u52 52) u148 148),Z3991,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u96 Z1616 96),(R u105 Z2309 105)⟩,⟨⟨Z480,Z3353,Z480,Z480⟩,⟨(R u7 Z1124 7),Z4058,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1773,Z2427⟩,⟨⟨(R Z631 u69 69),Z3635,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1334,Z4136,Z1334,Z1334⟩,(R u6 Z1912 6),Z2681⟩⟩,⟨⟨⟨Z35,Z2809,Z35,Z35⟩,⟨Z875,Z3939,Z875,Z875⟩,(R Z1505 u32 32),(R u105 Z2150 105)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3178,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z999,Z4007,Z999,Z999⟩,(R u1 Z1653 1),(R Z2352 u48 48)⟩,⟨⟨Z516,Z3413,Z516,Z516⟩,⟨Z1163,Z4075,Z1163,Z1163⟩,Z1812,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z673 70),Z3742,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1375,Z4152,Z1375,Z1375⟩,(R u70 Z1949 70),Z2698⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2833,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z903,Z3957,Z903,Z903⟩,Z1526,(R Z2221 u123 123)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨Z1045,(R Z4024 u48 48),Z1045,Z1045⟩,Z1704,Z2374⟩,⟨⟨Z556,Z3489,Z556,Z556⟩,⟨(R u57 Z1226 57),Z4104,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1837,Z2583⟩,⟨⟨(R u71 Z717 71),Z3823,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1405,(R u71 Z1993 71),Z2736⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2854,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z937,Z3973,Z937,Z937⟩,(R u96 Z1564 96),Z2268⟩,⟨⟨Z450,(R u128 (R u96 Z3306 96) 128),Z450,Z450⟩,⟨(R u70 Z1086 70),Z4041,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1741,(R Z2406 u48 48)⟩,⟨⟨Z593,Z3581,Z593,Z593⟩,⟨(R (R Z1292 u58 58) u154 154),Z4120,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1866,Z2627⟩,⟨⟨(R u96 Z777 96),Z3905,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1421,Z2040,Z2762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2791,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,Z3927,Z847,Z847⟩,(R Z1478 u125 125),(R u121 (R u105 Z2107 105) 121)⟩,⟨⟨(R u71 Z301 71),(R u128 Z2899 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z979,Z3995,Z979,Z979⟩,(R u128 (R u96 Z1623 96) 128),Z2317⟩,⟨⟨Z493,Z3373,Z493,Z493⟩,⟨(R u7 Z1130 7),Z4062,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1778,Z2432⟩,⟨⟨(R u6 Z642 6),Z3645,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1345 u59 59) u155 155),(R Z4140 u48 48),(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,(R u6 Z1920 6),Z2685⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2813,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z882,Z3943,Z882,Z882⟩,(R u96 Z1511 96),Z2170⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1003,Z4011,Z1003,Z1003⟩,(R u65 Z1670 65),Z2357⟩,⟨⟨Z524,Z3424,Z524,Z524⟩,⟨(R Z1187 u32 32),Z4080,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2511⟩,⟨⟨Z682,Z3750,Z682,Z682⟩,⟨Z1383,Z4156,Z1383,Z1383⟩,Z1958,Z2704⟩⟩,⟨⟨⟨Z162,Z2838,Z162,Z162⟩,⟨Z913,Z3961,Z913,Z913⟩,Z1546,Z2254⟩,⟨⟨Z421,Z3257,Z421,Z421⟩,⟨(R Z1054 u69 69),Z4028,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1715,Z2379⟩,⟨⟨Z566,Z3500,Z566,Z566⟩,⟨(R u57 Z1234 57),Z4108,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1842,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z727 71),Z3866,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1409,(R u71 Z2000 71),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2859,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z947,Z3977,Z947,Z947⟩,(R u96 Z1569 96),Z2273⟩,⟨⟨Z459,(R u128 Z3311 128),Z459,Z459⟩,⟨(R u70 Z1095 70),Z4045,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,Z2412⟩,⟨⟨(R Z602 u5 5),Z3598,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1306,(R Z4124 u48 48),Z1306,Z1306⟩,(R Z1876 u5 5),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z787,Z3909,Z787,Z787⟩,Z1430,Z2048,Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2800,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z3931,Z858,Z858⟩,Z1486,Z2135⟩,⟨⟨(R u71 Z309 71),(R u128 Z2903 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z984,(R Z3999 u48 48),Z984,Z984⟩,(R u128 (R u96 Z1631 96) 128),Z2334⟩,⟨⟨Z501,Z3380,Z501,Z501⟩,⟨(R u71 Z1146 71),Z4067,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1789,(R u128 Z2477 128)⟩,⟨⟨(R u6 Z650 6),Z3665,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1353,(R Z4144 u48 48),Z1353,Z1353⟩,(R u6 Z1925 6),Z2689⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2818,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z892,Z3947,Z892,Z892⟩,Z1516,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z370 1),(R u128 Z3200 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1028 u5 5),Z4015,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u105 (R u65 Z1681 65) 105),Z2363⟩,⟨⟨Z529,Z3443,Z529,Z529⟩,⟨Z1196,Z4084,Z1196,Z1196⟩,Z1829,Z2551⟩,⟨⟨(R u7 Z695 7),Z3757,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1390,Z4160,Z1390,Z1390⟩,(R u7 Z1973 7),Z2713⟩⟩,⟨⟨⟨Z188,Z2843,Z188,Z188⟩,⟨Z924,Z3965,Z924,Z924⟩,Z1552,Z2259⟩,⟨⟨Z433,(R u128 Z3296 128),Z433,Z433⟩,⟨(R u6 Z1065 6),Z4032,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1721,Z2393⟩,⟨⟨Z574,Z3519,Z574,Z574⟩,⟨Z1274,Z4112,Z1274,Z1274⟩,Z1847,Z2610⟩,⟨⟨Z735,Z3897,Z735,Z735⟩,(R u96 Z1413 96),Z2005,Z2754⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2875,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z951,Z3981,Z951,Z951⟩,Z1573,Z2280⟩,⟨⟨Z468,Z3320,Z468,Z468⟩,⟨(R u70 Z1103 70),Z4049,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1752,Z2416⟩,⟨⟨Z613,Z3606,Z613,Z613⟩,⟨(R (R Z1318 u89 89) u122 122),Z4128,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1886,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u1 Z800 1),Z3915,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1440,Z2059,Z2776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2805,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z3935,Z868,Z868⟩,Z1491,(R (R (R Z2142 u41 41) u58 58) u170 170)⟩,⟨⟨(R u71 Z313 71),Z3052,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z992,Z4003,Z992,Z992⟩,Z1640,Z2339⟩,⟨⟨Z507,Z3386,Z507,Z507⟩,⟨(R u71 Z1153 71),Z4071,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1799,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z664 70),Z3690,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4148,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1941 70),Z2693⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z898,Z3951,Z898,Z898⟩,(R u96 Z1520 96),(R u105 Z2207 105)⟩,⟨⟨(R u1 Z382 1),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1037,Z4020,Z1037,Z1037⟩,Z1696,Z2368⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3470,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1212,Z4088,Z1212,Z1212⟩,Z1833,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z703 7),Z3811,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1400 u32 32),Z4164,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u7 Z1978 7),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2847,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z929,Z3969,Z929,Z929⟩,(R Z1558 u32 32),Z2264⟩,⟨⟨Z442,(R u128 (R u96 Z3300 96) 128),Z442,Z442⟩,⟨(R u6 Z1073 6),Z4037,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1730,Z2398⟩,⟨⟨Z578,Z3546,Z578,Z578⟩,⟨Z1281,Z4116,Z1281,Z1281⟩,Z1851,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z769,Z3901,Z769,Z769⟩,Z1417,(R Z2033 u48 48),Z2758⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z2883 u64 64) u184 184),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z962,Z3985,Z962,Z962⟩,Z1579,(R (R (R Z2302 u41 41) u61 61) u173 173)⟩,⟨⟨Z473,Z3327,Z473,Z473⟩,⟨(R u7 Z1116 7),Z4054,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1768,Z2421⟩,⟨⟨Z622,Z3611,Z622,Z622⟩,⟨Z1322,(R Z4132 u48 48),Z1322,Z1322⟩,(R Z1900 u69 69),Z2677⟩,⟨⟨(R u1 Z808 1),Z3919,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1453 u61 61) u157 157),Z2063,Z2782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2787,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z830 65),(R Z3924 u48 48),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1468,(R u121 (R u105 Z2102 105) 121)⟩,⟨⟨(R u7 Z296 7),(R u128 Z2890 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R (R Z976 u52 52) u148 148),Z3992,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u128 (R u96 Z1617 96) 128),Z2311⟩,⟨⟨Z481,Z3357,Z481,Z481⟩,⟨(R u7 Z1126 7),Z4059,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1774,Z2429⟩,⟨⟨Z633,Z3641,Z633,Z633⟩,⟨Z1336,Z4137,Z1336,Z1336⟩,(R u6 Z1914 6),Z2682⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2810,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,Z3940,Z876,Z876⟩,(R u96 Z1508 96),Z2154⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1000,Z4008,Z1000,Z1000⟩,(R u1 Z1656 1),(R Z2353 u48 48)⟩,⟨⟨Z519,Z3415,Z519,Z519⟩,⟨Z1170,Z4076,Z1170,Z1170⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z676 70),Z3743,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1377,Z4153,Z1377,Z1377⟩,(R u70 Z1950 70),Z2699⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2835,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z905,Z3958,Z905,Z905⟩,Z1532,Z2250⟩,⟨⟨(R u65 Z405 65),(R u128 Z3245 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1048,Z4025,Z1048,Z1048⟩,Z1705,Z2376⟩,⟨⟨Z557,Z3491,Z557,Z557⟩,⟨(R u57 Z1229 57),(R Z4105 u48 48),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1838,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z720 71),Z3824,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1406 96),(R u71 Z1994 71),Z2742⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2855,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z939,Z3974,Z939,Z939⟩,(R u96 Z1565 96),Z2269⟩,⟨⟨Z451,(R u128 (R u96 Z3308 96) 128),Z451,Z451⟩,⟨(R u70 Z1089 70),Z4042,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1743,Z2409⟩,⟨⟨Z596,Z3582,Z596,Z596⟩,⟨(R (R Z1293 u58 58) u154 154),Z4121,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1869,Z2630⟩,⟨⟨Z778,Z3906,Z778,Z778⟩,Z1425,Z2042,Z2764⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2792,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z3928,Z849,Z849⟩,(R (R Z1479 u89 89) u125 125),(R u121 (R u105 Z2109 105) 121)⟩,⟨⟨(R u71 Z302 71),(R u128 Z2900 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z980,Z3996,Z980,Z980⟩,(R u128 (R u96 Z1626 96) 128),(R u105 Z2320 105)⟩,⟨⟨Z495,Z3375,Z495,Z495⟩,⟨(R Z1132 u151 151),Z4063,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1780,Z2433⟩,⟨⟨(R u6 Z644 6),Z3651,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1346 u59 59) u155 155),(R Z4141 u48 48),(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,(R u6 Z1921 6),Z2686⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2814,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z884,Z3944,Z884,Z884⟩,Z1512,Z2188⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1004,Z4012,Z1004,Z1004⟩,(R u65 Z1673 65),Z2358⟩,⟨⟨Z525,Z3425,Z525,Z525⟩,⟨(R Z1189 u32 32),Z4081,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1826,Z2541⟩,⟨⟨Z686,Z3752,Z686,Z686⟩,⟨Z1384,Z4157,Z1384,Z1384⟩,(R u7 Z1965 7),Z2706⟩⟩,⟨⟨⟨Z163,Z2839,Z163,Z163⟩,⟨Z916,Z3962,Z916,Z916⟩,Z1547,Z2256⟩,⟨⟨Z424,(R (R Z3263 u123 123) u125 125),Z424,Z424⟩,⟨(R Z1056 u69 69),Z4029,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1716,Z2380⟩,⟨⟨Z567,Z3501,Z567,Z567⟩,⟨(R u57 Z1235 57),Z4109,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1844,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z729 71),Z3868,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1410,(R u71 Z2002 71),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2862,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z948,Z3978,Z948,Z948⟩,(R u96 Z1570 96),Z2275⟩,⟨⟨Z460,Z3317,Z460,Z460⟩,⟨(R u70 Z1097 70),Z4046,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1748,Z2413⟩,⟨⟨Z609,Z3599,Z609,Z609⟩,⟨Z1312,Z4125,Z1312,Z1312⟩,Z1880,(R Z2643 u113 113)⟩,⟨⟨Z792,Z3910,Z792,Z792⟩,Z1431,Z2049,Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2801,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3932,Z860,Z860⟩,Z1487,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z310 71),Z2908,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z986,(R Z4000 u48 48),Z986,Z986⟩,(R u128 (R u96 Z1632 96) 128),Z2335⟩,⟨⟨Z503,Z3382,Z503,Z503⟩,⟨(R u71 Z1148 71),Z4068,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1794,(R u128 Z2480 128)⟩,⟨⟨(R u6 Z651 6),Z3668,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1356,(R Z4145 u48 48),Z1356,Z1356⟩,(R u70 Z1935 70),Z2690⟩⟩,⟨⟨⟨Z88,Z2819,Z88,Z88⟩,⟨Z894,Z3948,Z894,Z894⟩,Z1517,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z373 1),(R (R Z3209 u122 122) u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1029 u5 5),Z4016,(R Z1029 u5 5),(R Z1029 u5 5)⟩,(R u105 (R u65 Z1684 65) 105),Z2365⟩,⟨⟨Z530,Z3445,Z530,Z530⟩,⟨(R u96 Z1200 96),Z4085,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1830,Z2560⟩,⟨⟨(R u7 Z697 7),Z3767,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1391,Z4161,Z1391,Z1391⟩,(R u7 Z1974 7),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨Z189,Z2844,Z189,Z189⟩,⟨Z925,Z3966,Z925,Z925⟩,Z1553,Z2260⟩,⟨⟨Z434,(R u128 (R u96 Z3297 96) 128),Z434,Z434⟩,⟨(R u6 Z1067 6),Z4033,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1722,Z2394⟩,⟨⟨Z575,Z3521,Z575,Z575⟩,⟨Z1275,Z4113,Z1275,Z1275⟩,Z1848,Z2613⟩,⟨⟨Z739,Z3898,Z739,Z739⟩,(R u96 Z1414 96),Z2011,Z2755⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z952,Z3982,Z952,Z952⟩,Z1575,(R (R (R Z2297 u41 41) u61 61) u173 173)⟩,⟨⟨Z469,Z3321,Z469,Z469⟩,⟨Z1105,Z4051,Z1105,Z1105⟩,Z1754,Z2418⟩,⟨⟨Z616,Z3608,Z616,Z616⟩,⟨(R (R Z1319 u89 89) u122 122),Z4129,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1890,Z2674⟩,⟨⟨(R u1 Z802 1),Z3916,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1450 u61 61) u157 157),Z2060,Z2777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2806,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z870,Z3936,Z870,Z870⟩,Z1499,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u128 Z3095 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z993,Z4004,Z993,Z993⟩,(R u1 Z1644 1),Z2346⟩,⟨⟨Z510,Z3388,Z510,Z510⟩,⟨(R u71 Z1155 71),Z4072,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1800,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z667 70),Z3691,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4149,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1944 70),Z2694⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2824,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z899,Z3952,Z899,Z899⟩,(R u96 Z1522 96),(R u105 Z2209 105)⟩,⟨⟨(R (R Z391 u41 41) u137 137),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R (R Z391 u41 41) u137 137),(R (R Z391 u41 41) u137 137)⟩,⟨Z1039,Z4021,Z1039,Z1039⟩,Z1698,Z2369⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3472,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨(R u57 Z1220 57),Z4089,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1834,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z704 7),Z3816,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u96 Z1402 96),Z4165,(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R Z1979 u167 167),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2849,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z931,Z3970,Z931,Z931⟩,(R u96 Z1561 96),Z2265⟩,⟨⟨Z443,(R u128 (R u96 Z3303 96) 128),Z443,Z443⟩,⟨(R u6 Z1074 6),Z4038,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1731,Z2399⟩,⟨⟨Z579,Z3547,Z579,Z579⟩,⟨Z1283,Z4117,Z1283,Z1283⟩,Z1852,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u96 Z771 96),Z3902,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1418 96),(R Z2035 u48 48),Z2759⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z963,Z3986,Z963,Z963⟩,Z1586,(R u105 Z2303 105)⟩,⟨⟨Z474,Z3328,Z474,Z474⟩,⟨(R u7 Z1118 7),(R Z4055 u48 48),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1769,Z2422⟩,⟨⟨Z625,Z3613,Z625,Z625⟩,⟨Z1327,Z4133,Z1327,Z1327⟩,(R Z1901 u69 69),Z2678⟩,⟨⟨(R u1 Z811 1),Z3920,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1454 u61 61) u157 157),(R u121 (R u105 Z2093 105) 121),Z2783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2788,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3925,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1476 u89 89) u125 125),(R u121 (R u105 Z2104 105) 121)⟩,⟨⟨(R u7 Z297 7),(R u128 Z2894 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R (R Z977 u52 52) u148 148),Z3993,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u128 (R u96 Z1620 96) 128),(R u105 Z2313 105)⟩,⟨⟨Z484,Z3359,Z484,Z484⟩,⟨(R u7 Z1127 7),Z4060,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1775,Z2430⟩,⟨⟨(R u6 Z638 6),Z3642,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1339,Z4138,Z1339,Z1339⟩,(R u6 Z1915 6),Z2683⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2811,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z878,Z3941,Z878,Z878⟩,(R u96 Z1509 96),Z2161⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1001,Z4009,Z1001,Z1001⟩,(R u1 Z1659 1),(R Z2355 u48 48)⟩,⟨⟨Z521,Z3417,Z521,Z521⟩,⟨Z1176,Z4078,Z1176,Z1176⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z677 70),Z3746,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1378,Z4154,Z1378,Z1378⟩,(R u70 Z1951 70),Z2700⟩⟩,⟨⟨⟨Z141,Z2836,Z141,Z141⟩,⟨Z907,Z3959,Z907,Z907⟩,Z1534,Z2252⟩,⟨⟨(R u105 (R u65 Z409 65) 105),(R u128 Z3246 128),(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R Z1051 u69 69),Z4026,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1707,Z2377⟩,⟨⟨Z560,Z3495,Z560,Z560⟩,⟨(R u57 Z1231 57),Z4106,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1839,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z723 71),Z3825,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1407 96),(R u71 Z1997 71),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2856,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z942,Z3975,Z942,Z942⟩,(R u96 Z1566 96),Z2270⟩,⟨⟨Z453,(R u128 (R u96 Z3309 96) 128),Z453,Z453⟩,⟨(R u70 Z1091 70),Z4043,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1744,Z2410⟩,⟨⟨Z599,Z3583,Z599,Z599⟩,⟨(R (R Z1294 u58 58) u154 154),Z4122,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,(R Z1874 u5 5),Z2639⟩,⟨⟨(R u96 Z781 96),Z3907,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1428,Z2043,Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2796,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z3929,Z854,Z854⟩,(R (R Z1480 u89 89) u125 125),(R u105 Z2112 105)⟩,⟨⟨(R u71 Z303 71),Z2901,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z981,Z3997,Z981,Z981⟩,(R u128 (R u96 Z1628 96) 128),(R Z2326 u125 125)⟩,⟨⟨Z496,Z3376,Z496,Z496⟩,⟨(R u71 Z1139 71),Z4065,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1784,Z2434⟩,⟨⟨(R u6 Z647 6),Z3661,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1347 u59 59) u155 155),(R Z4142 u48 48),(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R u6 Z1923 6),Z2687⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2815,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z886,Z3945,Z886,Z886⟩,Z1513,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u128 Z3198 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1025 u5 5),Z4013,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u105 (R u65 Z1675 65) 105),Z2359⟩,⟨⟨Z526,Z3427,Z526,Z526⟩,⟨(R u96 Z1191 96),(R Z4082 u48 48),(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1827,Z2547⟩,⟨⟨(R u7 Z691 7),Z3754,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1385,Z4158,Z1385,Z1385⟩,(R u7 Z1967 7),Z2707⟩⟩,⟨⟨⟨Z164,Z2840,Z164,Z164⟩,⟨Z919,(R Z3963 u48 48),Z919,Z919⟩,Z1549,Z2257⟩,⟨⟨Z425,(R u128 Z3293 128),Z425,Z425⟩,⟨Z1057,Z4030,Z1057,Z1057⟩,Z1718,Z2381⟩,⟨⟨Z568,Z3505,Z568,Z568⟩,⟨Z1269,Z4110,Z1269,Z1269⟩,Z1845,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z730 71),Z3895,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1411,(R u71 Z2003 71),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2863,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z949,Z3979,Z949,Z949⟩,Z1571,Z2276⟩,⟨⟨Z463,Z3318,Z463,Z463⟩,⟨(R u70 Z1100 70),Z4047,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1749,Z2414⟩,⟨⟨Z610,Z3602,Z610,Z610⟩,⟨(R Z1316 u89 89),Z4126,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1881,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u1 Z795 1),Z3911,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1433,Z2051,Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2802,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3933,Z863,Z863⟩,Z1488,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z311 71),(R u57 Z2927 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z987,Z4001,Z987,Z987⟩,(R u128 (R u96 Z1633 96) 128),Z2336⟩,⟨⟨Z504,Z3384,Z504,Z504⟩,⟨(R u71 Z1150 71),(R Z4069 u48 48),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1796,Z2483⟩,⟨⟨(R u6 Z653 6),Z3670,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1365,(R Z4146 u48 48),Z1365,Z1365⟩,(R u70 Z1938 70),Z2691⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2820,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,Z3949,Z896,Z896⟩,(R u96 Z1518 96),(R (R (R Z2196 u41 41) u59 59) u171 171)⟩,⟨⟨(R u1 Z376 1),Z3211,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1032,Z4017,Z1032,Z1032⟩,Z1693,Z2366⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3446,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1202,Z4086,Z1202,Z1202⟩,Z1831,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z700 7),Z3769,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1395,Z4162,Z1395,Z1395⟩,(R u7 Z1976 7),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨Z190,Z2845,Z190,Z190⟩,⟨Z926,Z3967,Z926,Z926⟩,(R Z1555 u32 32),Z2262⟩,⟨⟨Z437,(R u128 Z3298 128),Z437,Z437⟩,⟨(R u6 Z1069 6),Z4034,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1725,Z2395⟩,⟨⟨Z576,Z3524,Z576,Z576⟩,⟨Z1277,Z4114,Z1277,Z1277⟩,Z1849,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3899,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,Z1415,Z2017,Z2756⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z954,Z3983,Z954,Z954⟩,Z1576,(R (R (R Z2299 u41 41) u61 61) u173 173)⟩,⟨⟨Z471,Z3323,Z471,Z471⟩,⟨Z1110,Z4052,Z1110,Z1110⟩,Z1760,Z2419⟩,⟨⟨Z618,Z3609,Z618,Z618⟩,⟨(R (R Z1320 u89 89) u122 122),Z4130,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1892,Z2675⟩,⟨⟨(R u1 Z804 1),Z3917,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1451 u61 61) u157 157),Z2061,Z2780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2807,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,Z3937,Z872,Z872⟩,Z1500,(R u105 Z2145 105)⟩,⟨⟨Z315,(R (R Z3102 u122 122) u123 123),Z315,Z315⟩,⟨Z996,Z4005,Z996,Z996⟩,(R u1 Z1647 1),Z2348⟩,⟨⟨Z512,Z3390,Z512,Z512⟩,⟨(R u71 Z1156 71),Z4073,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1803,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z668 70),Z3694,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1373 u123 123),Z4150,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1946 70),Z2695⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2829,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z900,Z3955,Z900,Z900⟩,(R u96 Z1523 96),(R u105 Z2211 105)⟩,⟨⟨(R u65 Z396 65),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1041,Z4022,Z1041,Z1041⟩,Z1699,Z2371⟩,⟨⟨Z554,Z3475,Z554,Z554⟩,⟨(R u57 Z1223 57),Z4102,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1835,Z2579⟩,⟨⟨(R u7 Z706 7),Z3817,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1403,Z4166,Z1403,Z1403⟩,(R u71 Z1988 71),Z2729⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2850,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z933,Z3971,Z933,Z933⟩,(R u96 Z1562 96),Z2266⟩,⟨⟨Z446,(R u128 Z3304 128),Z446,Z446⟩,⟨(R u6 Z1076 6),Z4039,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1733,Z2401⟩,⟨⟨Z580,Z3550,Z580,Z580⟩,⟨Z1286,Z4118,Z1286,Z1286⟩,Z1860,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z772,Z3903,Z772,Z772⟩,(R u96 Z1419 96),Z2038,Z2760⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z972 u148 148),Z3987,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u96 Z1614 96),Z2306⟩,⟨⟨Z477,Z3351,Z477,Z477⟩,⟨(R u7 Z1120 7),Z4056,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1771,Z2424⟩,⟨⟨(R Z627 u69 69),Z3632,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1328,Z4134,Z1328,Z1328⟩,(R Z1902 u69 69),Z2679⟩,⟨⟨(R Z814 u145 145),Z3921,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1456,(R u121 (R u105 Z2096 105) 121),Z2784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2790,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3926,Z845,Z845⟩,(R (R Z1477 u89 89) u125 125),(R u121 (R u105 Z2106 105) 121)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u128 Z2896 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z978,Z3994,Z978,Z978⟩,(R u128 (R u96 Z1622 96) 128),(R u105 Z2315 105)⟩,⟨⟨Z490,Z3372,Z490,Z490⟩,⟨(R u7 Z1129 7),Z4061,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1777,Z2431⟩,⟨⟨(R u6 Z641 6),Z3644,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1344 u59 59) u155 155),Z4139,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,(R u6 Z1918 6),Z2684⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2812,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z880,Z3942,Z880,Z880⟩,(R u96 Z1510 96),(R Z2169 u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1002,Z4010,Z1002,Z1002⟩,(R (R Z1661 u41 41) u161 161),Z2356⟩,⟨⟨Z522,Z3422,Z522,Z522⟩,⟨(R Z1184 u32 32),Z4079,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u57 Z2506 57)⟩,⟨⟨(R u70 Z679 70),Z3749,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1379,Z4155,Z1379,Z1379⟩,Z1952,Z2701⟩⟩,⟨⟨⟨Z161,Z2837,Z161,Z161⟩,⟨Z911,Z3960,Z911,Z911⟩,Z1545,Z2253⟩,⟨⟨(R u105 (R u65 Z412 65) 105),(R u128 Z3247 128),(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R Z1053 u69 69),Z4027,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1710,Z2378⟩,⟨⟨Z564,Z3498,Z564,Z564⟩,⟨(R u57 Z1232 57),Z4107,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1841,(R Z2590 u113 113)⟩,⟨⟨(R u71 Z726 71),Z3854,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1408 96),(R u71 Z1999 71),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2857,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z945,Z3976,Z945,Z945⟩,(R u96 Z1567 96),Z2272⟩,⟨⟨Z457,(R u128 (R u96 Z3310 96) 128),Z457,Z457⟩,⟨(R u70 Z1093 70),Z4044,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1745,Z2411⟩,⟨⟨(R Z601 u5 5),Z3586,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1295 u58 58) u154 154),Z4123,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R Z1875 u5 5),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u96 Z784 96),Z3908,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1429,Z2045,Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2797,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z3930,Z856,Z856⟩,Z1481,Z2117⟩,⟨⟨(R u71 Z308 71),(R u128 Z2902 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z983,Z3998,Z983,Z983⟩,(R u128 (R u96 Z1629 96) 128),Z2329⟩,⟨⟨Z500,Z3378,Z500,Z500⟩,⟨(R u71 Z1142 71),Z4066,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1786,(R u128 Z2469 128)⟩,⟨⟨(R u6 Z648 6),Z3663,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1348 u59 59) u155 155),(R Z4143 u48 48),(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,(R u6 Z1924 6),Z2688⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2817,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z889,Z3946,Z889,Z889⟩,Z1514,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171)⟩,⟨⟨Z368,(R u128 Z3199 128),Z368,Z368⟩,⟨(R Z1027 u5 5),Z4014,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1679 65),Z2361⟩,⟨⟨Z527,Z3441,Z527,Z527⟩,⟨(R u96 Z1194 96),Z4083,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1828,Z2548⟩,⟨⟨(R u7 Z694 7),Z3756,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1389,Z4159,Z1389,Z1389⟩,(R u7 Z1968 7),Z2712⟩⟩,⟨⟨⟨Z187,Z2841,Z187,Z187⟩,⟨Z921,(R Z3964 u48 48),Z921,Z921⟩,Z1550,Z2258⟩,⟨⟨Z431,(R u128 (R u96 Z3294 96) 128),Z431,Z431⟩,⟨(R u6 Z1063 6),Z4031,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1720,Z2382⟩,⟨⟨Z569,Z3517,Z569,Z569⟩,⟨Z1270,Z4111,Z1270,Z1270⟩,Z1846,Z2594⟩,⟨⟨(R u71 Z732 71),Z3896,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1412 96),(R u71 Z2004 71),Z2753⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2869,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z950,Z3980,Z950,Z950⟩,Z1572,Z2278⟩,⟨⟨Z466,Z3319,Z466,Z466⟩,⟨(R u70 Z1102 70),Z4048,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1751,Z2415⟩,⟨⟨Z612,Z3603,Z612,Z612⟩,⟨(R (R Z1317 u89 89) u122 122),Z4127,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1884,(R Z2645 u123 123)⟩,⟨⟨(R u1 Z798 1),Z3912,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1439,Z2054,Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2803,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z3934,Z866,Z866⟩,Z1490,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z312 71),(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z990,Z4002,Z990,Z990⟩,(R u96 Z1634 96),Z2337⟩,⟨⟨Z506,Z3385,Z506,Z506⟩,⟨(R u71 Z1152 71),Z4070,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1798,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z661 70),Z3689,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4147,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1940 70),Z2692⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2821,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z3950,Z897,Z897⟩,(R u96 Z1519 96),(R u105 Z2200 105)⟩,⟨⟨(R u1 Z379 1),Z3231,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1035,Z4018,Z1035,Z1035⟩,Z1695,Z2367⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3469,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨(R u96 Z1207 96),Z4087,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1832,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z701 7),Z3774,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1396 u32 32),Z4163,(R Z1396 u32 32),(R Z1396 u32 32)⟩,(R u7 Z1977 7),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2846,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z928,Z3968,Z928,Z928⟩,(R Z1557 u32 32),Z2263⟩,⟨⟨Z440,(R u128 (R u96 Z3299 96) 128),Z440,Z440⟩,⟨(R u6 Z1071 6),Z4036,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1727,Z2396⟩,⟨⟨Z577,Z3545,Z577,Z577⟩,⟨Z1280,(R Z4115 u48 48),Z1280,Z1280⟩,Z1850,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u96 Z768 96),Z3900,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1416,Z2023,Z2757⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z2882 u52 52) u184 184),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z957,Z3984,Z957,Z957⟩,Z1578,(R (R (R Z2301 u41 41) u61 61) u173 173)⟩,⟨⟨Z472,Z3325,Z472,Z472⟩,⟨(R u7 Z1113 7),Z4053,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1763,Z2420⟩,⟨⟨Z619,Z3610,Z619,Z619⟩,⟨(R Z1321 u122 122),Z4131,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1895,Z2676⟩,⟨⟨(R u1 Z806 1),Z3918,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1452 u61 61) u157 157),Z2062,Z2781⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2808,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z873,Z3938,Z873,Z873⟩,(R Z1502 u32 32),(R u105 Z2147 105)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3158,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z998,Z4006,Z998,Z998⟩,(R u1 Z1650 1),(R Z2351 u48 48)⟩,⟨⟨Z513,Z3412,Z513,Z513⟩,⟨Z1158,Z4074,Z1158,Z1158⟩,Z1806,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z670 70),Z3696,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4151,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1947 70),Z2697⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2832,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z902,Z3956,Z902,Z902⟩,Z1525,Z2214⟩,⟨⟨(R u65 Z399 65),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1043,Z4023,Z1043,Z1043⟩,Z1701,Z2372⟩,⟨⟨Z555,Z3488,Z555,Z555⟩,⟨(R u57 Z1225 57),Z4103,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1836,Z2580⟩,⟨⟨(R u71 Z714 71),Z3818,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1404,Z4167,Z1404,Z1404⟩,(R u71 Z1991 71),Z2730⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2853,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z935,Z3972,Z935,Z935⟩,(R u96 Z1563 96),Z2267⟩,⟨⟨Z448,(R u128 (R u96 Z3305 96) 128),Z448,Z448⟩,⟨(R u6 Z1077 6),(R Z4040 u48 48),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1736,(R Z2404 u48 48)⟩,⟨⟨Z590,Z3551,Z590,Z590⟩,⟨(R (R Z1291 u58 58) u154 154),Z4119,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1863,Z2626⟩,⟨⟨(R u96 Z775 96),Z3904,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1420 96),Z2039,Z2761⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u128 Z2887 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z973 u52 52) u148 148),Z3988,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u96 Z1615 96),(R u105 Z2307 105)⟩,⟨⟨Z478,Z3352,Z478,Z478⟩,⟨(R u7 Z1122 7),Z4057,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1772,Z2425⟩,⟨⟨(R Z628 u69 69),Z3633,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1333,Z4135,Z1333,Z1333⟩,Z1905,Z2680⟩,⟨⟨(R u65 Z821 65),Z3922,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1457,(R u121 (R u105 Z2098 105) 121),Z2785⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475505 ok2475505)
