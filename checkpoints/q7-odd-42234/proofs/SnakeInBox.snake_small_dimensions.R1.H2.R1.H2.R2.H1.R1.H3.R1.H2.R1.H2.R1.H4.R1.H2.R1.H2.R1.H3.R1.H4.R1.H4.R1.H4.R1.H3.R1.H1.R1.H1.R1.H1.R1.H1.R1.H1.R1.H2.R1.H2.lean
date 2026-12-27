import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 140203907735727) (lf 286739) (lf 286739)) (node (lf 126455515512999) (lf 3342685) (lf 126455515512999) (lf 126455515512999)) (lf 9371810785588751483038) (lf 119311441764505)) (node (node (lf 10182981059645553156114) (lf 140754468700348) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1433647) (lf 3506559) (lf 1433647) (lf 1433647)) (lf 13758963909) (lf 68725718556701)) (node (node (lf 10404369013426501156891) (lf 3178765) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11363464596172608782356) (lf 119859250413626) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129207314784459) (lf 9371954918370892693662)) (node (node (lf 53328528777241) (lf 3473717) (lf 53328528777241) (lf 53328528777241)) (node (lf 846779546229620890) (lf 131957099724906) (lf 846779546229620890) (lf 846779546229620890)) (lf 132506252353737) (lf 16711999657))) (node (node (node (lf 13423149193) (lf 7584210993) (lf 13423149193) (lf 13423149193)) (node (lf 11342766245) (lf 3359079) (lf 11342766245) (lf 11342766245)) (lf 141300197744829) (lf 136903761928345)) (node (node (lf 47830433718291) (lf 140754603065534) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226795) (lf 138548666662936) (lf 12819226795) (lf 12819226795)) (lf 113812943986883) (lf 139103322218653)) (node (node (lf 4093878299) (lf 3277077) (lf 4093878299) (lf 4093878299)) (node (lf 66524816023605) (lf 136352327729216) (lf 66524816023605) (lf 66524816023605)) (lf 630853) (lf 141302345490649)) (node (node (lf 1008894837821505688) (lf 3408193) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 68723839311901) (lf 14430150867) (lf 7181459531))) (node (node (node (lf 13825851550) (lf 811059) (lf 13825851550) (lf 13825851550)) (node (lf 10994736874783114616866) (lf 3441009) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595480224) (lf 104576584825607806998102042)) (node (node (lf 31338296188951) (lf 141304224751809) (lf 31338296188951) (lf 31338296188951)) (node (lf 11216124835161333678124) (lf 139649252048936) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 44535120437257) (lf 53332690001951)) (node (node (lf 12684861589) (lf 3178785) (lf 12684861589) (lf 12684861589)) (node (lf 136902151184553) (lf 126458065109076) (lf 136902151184553) (lf 136902151184553)) (lf 7449731147) (lf 9445746397716005126304)) (node (node (lf 12013887651) (lf 3424585) (lf 12013887651) (lf 12013887651)) (lf 139101174472885) (lf 1531274456545656852) (lf 8389533773))) (node (node (node (lf 12013723795) (lf 8389615723) (lf 12013723795) (lf 12013723795)) (node (lf 1417261) (lf 3506553) (lf 1417261) (lf 1417261)) (lf 13624729795) (lf 1810525)) (node (node (lf 119307817394325) (lf 3195139) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959857203) (lf 1572928) (lf 3959857203) (lf 3959857203)) (lf 14564270217) (lf 123710025162959)) (node (node (lf 10805829783) (lf 3424553) (lf 10805829783) (lf 10805829783)) (node (lf 94905178124558541550600218) (lf 128657491050586) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1712209) (lf 1612349146651181094)) (node (node (lf 12148088997) (lf 3473749) (lf 12148088997) (lf 12148088997)) (lf 69823350956063) (lf 52232641372183) (lf 61030076833839)))) (node (node (node (node (lf 1335443) (lf 140203773485263) (lf 1335443) (lf 1335443)) (node (lf 31338833174565) (lf 3342687) (lf 31338833174565) (lf 31338833174565)) (lf 35738356260921) (lf 136903762043081)) (node (node (lf 99516339626131) (lf 2089087) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449485359) (lf 1245208) (lf 7449485359) (lf 7449485359)) (lf 1630279) (lf 123709890977997)) (node (node (lf 120407060603027) (lf 3293453) (lf 120407060603027) (lf 120407060603027)) (node (lf 103915996995749) (lf 131953878499386) (lf 103915996995749) (lf 103915996995749)) (lf 129207314768067) (lf 53332689952801)) (node (node (lf 10625756950164884652056) (lf 3277113) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738222026797) (lf 136355548954736) (lf 35738222026797) (lf 35738222026797)) (lf 1080987069898670280) (lf 1974441))) (node (node (node (lf 147339658756124) (lf 17248952559) (lf 147339658756124) (lf 147339658756124)) (node (lf 12416524453) (lf 3506535) (lf 12416524453) (lf 12416524453)) (lf 106115691323553) (lf 9150562459341049888920)) (node (node (lf 1252047977422446610) (lf 141304359002361) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 16040583343) (lf 102265856147496) (lf 16040583343) (lf 16040583343)) (lf 118211393151171) (lf 8265136760400524181660)) (node (node (lf 6241394717) (lf 3277079) (lf 6241394717) (lf 6241394717)) (node (lf 35737953443865) (lf 117661166649416) (lf 35737953443865) (lf 35737953443865)) (lf 14832738507) (lf 123709890961617)) (node (node (lf 2617548835) (lf 3547567) (lf 2617548835) (lf 2617548835)) (lf 95509714816837451367415836) (lf 14698602707) (lf 109412288176132714901618730))) (node (node (node (lf 3422724115) (lf 1720498) (lf 3422724115) (lf 3422724115)) (node (lf 102815948431523) (lf 3539313) (lf 102815948431523) (lf 102815948431523)) (lf 4765294659) (lf 121510733439179)) (node (node (lf 10330428900450345598996) (lf 141303956250849) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132503030849709) (lf 109963242962996) (lf 132503030849709) (lf 132503030849709)) (lf 1477224663142154248) (lf 69825364451415)) (node (node (lf 1302559) (lf 3326241) (lf 1302559) (lf 1302559)) (node (lf 1116998273120764072) (lf 138552693194836) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 100949364644900102929465414) (lf 6913024067)) (node (node (lf 29140078338083) (lf 3162443) (lf 29140078338083) (lf 29140078338083)) (lf 139100905971869) (lf 117112149942421) (lf 1639378441600598060))) (node (node (node (lf 7748434236364146507923) (lf 8523833435) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288703013) (lf 3375485) (lf 3288703013) (lf 3288703013)) (lf 46734143692867) (lf 53332555816989)) (node (node (lf 6789122479188201341064) (lf 3326211) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840787) (lf 1785946) (lf 3959840787) (lf 3959840787)) (lf 58829979623499) (lf 140202833862815)) (node (node (lf 12819095707) (lf 3162411) (lf 12819095707) (lf 12819095707)) (node (lf 105016045559979) (lf 139652607492186) (lf 105016045559979) (lf 105016045559979)) (lf 53331750395977) (lf 16040911047)) (node (node (lf 25841275035683) (lf 3408215) (lf 25841275035683) (lf 25841275035683)) (lf 11732696719620923932702) (lf 1540282755446259734) (lf 69826438291503)))) (node (node (node (node (lf 1122313) (lf 9372026984762366017742) (lf 1122313) (lf 1122313)) (node (lf 31339370061861) (lf 3473761) (lf 31339370061861) (lf 31339370061861)) (lf 35738222010401) (lf 136904298930389)) (node (node (lf 117108525703317) (lf 1720444884832075838) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243495) (lf 116558433779736) (lf 4228243495) (lf 4228243495)) (lf 47834058006599) (lf 139103053766869)) (node (node (lf 120409073901723) (lf 3244303) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163571364) (lf 109964048269376) (lf 846777897163571364) (lf 846777897163571364)) (lf 1679437) (lf 12986944728738600452128)) (node (node (lf 106113677910169) (lf 3506491) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064504349) (lf 139654620758136) (lf 33539064504349) (lf 33539064504349)) (lf 6107603027) (lf 16712081609))) (node (node (node (lf 13691617436) (lf 17248952529) (lf 13691617436) (lf 13691617436)) (node (lf 12416524425) (lf 3195245) (lf 12416524425) (lf 12416524425)) (lf 141300197728441) (lf 52233044189211)) (node (node (lf 86871620378770) (lf 141304358969585) (lf 86871620378770) (lf 86871620378770)) (node (lf 62125695688745) (lf 117659019165736) (lf 62125695688745) (lf 62125695688745)) (lf 963883583378350274) (lf 9298167940976408625308)) (node (node (lf 85837127663781805736280084) (lf 3490073) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11511308769138242289688) (lf 128656283091016) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 990906280989769924) (lf 123709890896033)) (node (node (lf 3422871587) (lf 3227973) (lf 3422871587) (lf 3422871587)) (lf 139101174472891) (lf 14698569875) (lf 130857655943338))) (node (node (node (lf 5570224147) (lf 25233924152) (lf 5570224147) (lf 5570224147)) (node (lf 129204361715875) (lf 3473779) (lf 129204361715875) (lf 129204361715875)) (lf 5033746499) (lf 122610245066907)) (node (node (lf 88520954929301) (lf 9482770506747171700960) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607917) (lf 123157382692916) (lf 132504104607917) (lf 132504104607917)) (lf 14564270279) (lf 69825364418639)) (node (node (lf 6375612447) (lf 3195173) (lf 6375612447) (lf 6375612447)) (node (lf 1531963) (lf 126458199326806) (lf 1531963) (lf 1531963)) (lf 16040730831) (lf 13060772241828601151522)) (node (node (lf 95119098552483) (lf 3342667) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401632412) (lf 121510330671253) (lf 62129856929839))) (node (node (node (lf 46731190509587) (lf 8255135803) (lf 46731190509587) (lf 46731190509587)) (node (lf 499757) (lf 3473789) (lf 499757) (lf 499757)) (lf 1459212463857246274) (lf 68725718605901)) (node (node (lf 7969822190145161576584) (lf 3482023) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12148170899) (lf 1966192) (lf 12148170899) (lf 12148170899)) (lf 12175256455500821782594) (lf 140202699612367)) (node (node (lf 14966841503) (lf 3309867) (lf 14966841503) (lf 14966841503)) (node (lf 103916399583387) (lf 136354475212896) (lf 103916399583387) (lf 103916399583387)) (lf 12396644407632502292552) (lf 1974503)) (node (node (lf 1324083581899038754) (lf 3539287) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 140200686117051) (lf 999917878962176198) (lf 110621361574202983892762670)))) (node (node (node (node (lf 145140367032329) (lf 9372026984762097385646) (lf 145140367032329) (lf 145140367032329)) (node (lf 10920724719606218145828) (lf 3162467) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 11806208975238511067168) (lf 136903762026649)) (node (node (lf 954848893111279762) (lf 141304358887615) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11879702695) (lf 126454038577176) (lf 11879702695) (lf 11879702695)) (lf 56630687948871) (lf 123709890928845)) (node (node (lf 981886983818403986) (lf 3522835) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 846777897163456660) (lf 123158187999296) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436448837) (lf 123710025212113)) (node (node (lf 123705863938201) (lf 3211583) (lf 123705863938201) (lf 123705863938201)) (lf 35738221977645) (lf 5839151171) (lf 1925227))) (node (node (node (lf 148439304618014) (lf 1007715) (lf 148439304618014) (lf 148439304618014)) (node (lf 58827831877675) (lf 3309935) (lf 58827831877675) (lf 58827831877675)) (lf 141300197695665) (lf 104575551798932480008470554)) (node (node (lf 18143619768341) (lf 141304358904001) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446957) (lf 128654135607336) (lf 62126769446957) (lf 62126769446957)) (lf 1035945575865442498) (lf 69825498701915)) (node (node (lf 14832345243) (lf 3244315) (lf 14832345243) (lf 14832345243)) (node (lf 101716973658265) (lf 139651399532616) (lf 101716973658265) (lf 101716973658265)) (lf 6376005711) (lf 141302345441441)) (node (node (lf 11476967587) (lf 3227975) (lf 11476967587) (lf 11476967587)) (lf 139100906021037) (lf 1531274456545771588) (lf 7584178253))) (node (node (node (lf 10403094675) (lf 17249018041) (lf 10403094675) (lf 10403094675)) (node (lf 1053937981860438178) (lf 3408249) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97322144410151951708749891) (lf 999920078253867162)) (node (node (lf 101715631349911) (lf 9482770504547611443392) (lf 101715631349911) (lf 101715631349911)) (node (lf 1080969475564880044) (lf 136351522422836) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 114912455598217) (lf 123710025195735)) (node (node (lf 4228112407) (lf 3211559) (lf 4228112407) (lf 4228112407)) (node (lf 34638576050203) (lf 138552827412566) (lf 34638576050203) (lf 34638576050203)) (lf 14966972615) (lf 61029808365639)) (node (node (lf 11611185315) (lf 3342673) (lf 11611185315) (lf 11611185315)) (lf 35738356244527) (lf 990909030104334484) (lf 69826572574799))) (node (node (node (lf 46732801155093) (lf 1711436586065559612) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686309) (lf 3383707) (lf 11879686309) (lf 11879686309)) (lf 117111747289283) (lf 53332555767837)) (node (node (lf 50031738740763) (lf 3178761) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482805) (lf 105565599039546) (lf 1482805) (lf 1482805)) (lf 120410416455883) (lf 9371954918371161194702)) (node (node (lf 35736342749209) (lf 3195187) (lf 35736342749209) (lf 35736342749209)) (node (lf 102816351084699) (lf 131956831289446) (lf 102816351084699) (lf 102816351084699)) (lf 123709085573321) (lf 16712081639)) (node (node (lf 127005338443943) (lf 3490139) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866527) (lf 999917328870719638) (lf 132507192090799))))) (node (node (node (node (node (lf 548883) (lf 140203773485287) (lf 548883) (lf 548883)) (node (lf 126455515504802) (lf 3211615) (lf 126455515504802) (lf 126455515504802)) (lf 1144019871287591070) (lf 123709622509769)) (node (node (lf 86321931657363) (lf 140754468700348) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 3539327) (lf 3288719403) (lf 3288719403)) (lf 14295834821) (lf 105180088500219139439820828)) (node (node (lf 102815008792731) (lf 3195149) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363446580124630417428) (lf 123157785346106) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 120410416439491) (lf 1843297)) (node (node (lf 53330676293661) (lf 3506485) (lf 53330676293661) (lf 53330676293661)) (node (lf 855786745484361882) (lf 136355146301546) (lf 855786745484361882) (lf 855786745484361882)) (lf 1008921229322191048) (lf 15503794345))) (node (node (node (lf 368669) (lf 62129856716849) (lf 368669) (lf 368669)) (node (lf 12416524455) (lf 3408231) (lf 12416524455) (lf 12416524455)) (lf 106115691389105) (lf 9150593986187843240136)) (node (node (lf 47830836387863) (lf 140754602934462) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452267) (lf 139648178307096) (lf 16040452267) (lf 16040452267)) (lf 118210990497987) (lf 139103053717709)) (node (node (lf 6241361947) (lf 3293461) (lf 6241361947) (lf 6241361947)) (node (lf 31339638497305) (lf 138551351017536) (lf 31339638497305) (lf 31339638497305)) (lf 761933) (lf 123710025179297)) (node (node (lf 1008911880453079196) (lf 3440961) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 68723570810925) (lf 14698586323) (lf 7181459499))) (node (node (node (lf 1204243) (lf 679987) (lf 1204243) (lf 1204243)) (node (lf 96218878664867) (lf 3457393) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933327044768) (lf 122610379350227)) (node (node (lf 31337759301641) (lf 141304224686305) (lf 31337759301641) (lf 31337759301641)) (node (lf 11216124835161333661736) (lf 1474612) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1477224663142154308) (lf 69825498701903)) (node (node (lf 14832345237) (lf 3211553) (lf 14832345237) (lf 14832345237)) (node (lf 136902151184537) (lf 128657088397396) (lf 136902151184537) (lf 136902151184537)) (lf 6375989319) (lf 9445746397715736690848)) (node (node (lf 801734203301724323) (lf 3457353) (lf 801734203301724323) (lf 801734203301724323)) (lf 139101174472877) (lf 119311307530437) (lf 8389533741))) (node (node (node (lf 14161207443) (lf 8389615707) (lf 14161207443) (lf 14161207443)) (node (lf 3288703019) (lf 3539321) (lf 3288703019) (lf 3288703019)) (lf 14161633475) (lf 53332555817045)) (node (node (lf 119309428007061) (lf 3219847) (lf 119309428007061) (lf 119309428007061)) (node (lf 3557187619) (lf 1638472) (lf 3557187619) (lf 3557187619)) (lf 7969930299079227113608) (lf 140202833862871)) (node (node (lf 12819112095) (lf 3457321) (lf 12819112095) (lf 12819112095)) (node (lf 94905178115550791936065562) (lf 131956025983066) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 53331750412361) (lf 1612345298024710182)) (node (node (lf 12148121765) (lf 3490133) (lf 12148121765) (lf 12148121765)) (lf 69823216705583) (lf 1540282755446358086) (lf 69826438324303)))) (node (node (node (node (lf 1597587) (lf 140203773485231) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 3375457) (lf 22542605918217) (lf 22542605918217)) (lf 35738356260897) (lf 119311441666201)) (node (node (lf 117108525670547) (lf 69827243532351) (lf 117108525670547) (lf 117108525670547)) (node (lf 3154468903) (lf 102264782405656) (lf 3154468903) (lf 3154468903)) (lf 43435608825923) (lf 139103322218715)) (node (node (lf 120409073885339) (lf 3326221) (lf 120409073885339) (lf 120409073885339)) (node (lf 99517816152213) (lf 136351925076026) (lf 99517816152213) (lf 99517816152213)) (lf 981897982156300482) (lf 53332555735073)) (node (node (lf 10625756967207516225564) (lf 3359035) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738222026781) (lf 138554572243056) (lf 35738222026781) (lf 35738222026781)) (lf 1080987069898653896) (lf 2040009))) (node (node (node (lf 1417373) (lf 16175194321) (lf 1417373) (lf 1417373)) (node (lf 11342749833) (lf 3539303) (lf 11342749833) (lf 11342749833)) (lf 141300197744817) (lf 9150593986187843141784)) (node (node (lf 118207768879251) (lf 141304359002353) (lf 118207768879251) (lf 118207768879251)) (node (lf 8781505959783715651750) (lf 105564391079976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007486173379) (lf 9298167940976811344028)) (node (node (lf 4093878293) (lf 3326231) (lf 4093878293) (lf 4093878293)) (node (lf 66524816023593) (lf 119860189937736) (lf 66524816023593) (lf 66524816023593)) (lf 14027432133) (lf 141302345474265)) (node (node (lf 2885984291) (lf 3391811) (lf 2885984291) (lf 2885984291)) (lf 106115557187765) (lf 14430134467) (lf 131407411765419))) (node (node (node (lf 5570207763) (lf 2039929) (lf 5570207763) (lf 5570207763)) (node (lf 129204227498147) (lf 3359091) (lf 129204227498147) (lf 129204227498147)) (lf 5033730115) (lf 121510733439131)) (node (node (lf 10330428896601853558792) (lf 141303956250817) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106114751783081) (lf 116560312827956) (lf 106114751783081) (lf 106114751783081)) (lf 1477224663142137864) (lf 52232909938719)) (node (node (lf 2214846491) (lf 3391779) (lf 2214846491) (lf 2214846491)) (node (lf 1116998273120764056) (lf 139652204838996) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 14027448523) (lf 6913024035)) (node (node (lf 29140078370853) (lf 3195211) (lf 29140078370853) (lf 29140078370853)) (lf 7084401006900703232156) (lf 121510599237829) (lf 1957999))) (node (node (node (lf 1220629) (lf 8523833403) (lf 1220629) (lf 1220629)) (node (lf 401453) (lf 3391869) (lf 401453) (lf 401453)) (lf 46734412128323) (lf 51133398294605)) (node (node (lf 7969714099905612644488) (lf 3350935) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11289668610479358230546) (lf 1835104) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 50033081278531) (lf 122610245099727)) (node (node (lf 14966579355) (lf 3195179) (lf 14966579355) (lf 14966579355)) (node (lf 105016045559963) (lf 126458870415456) (lf 105016045559963) (lf 105016045559963)) (lf 62127843418185) (lf 16040911015)) (node (node (lf 56627600613411) (lf 3424599) (lf 56627600613411) (lf 56627600613411)) (lf 11732696719070832476190) (lf 12617996332616565440534) (lf 110620845065368920025317422)))) (node (node (node (node (lf 40134926082057) (lf 9372026984762366017710) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786647049) (lf 3490145) (lf 26940786647049) (lf 26940786647049)) (lf 11806208975238779568176) (lf 123709622493337)) (node (node (lf 117110136316053) (lf 1720444884831944766) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468967) (lf 117657945423896) (lf 7449468967) (lf 7449468967)) (lf 56630151028807) (lf 121510733455517)) (node (node (lf 120409073868947) (lf 3260687) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163571348) (lf 116561118134336) (lf 846777897163571348) (lf 846777897163571348)) (lf 5436448843) (lf 1585320401457250336)) (node (node (lf 123705863954585) (lf 3522875) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570860085) (lf 139654889193596) (lf 68723570860085) (lf 68723570860085)) (lf 5704933443) (lf 16712081577))) (node (node (node (lf 385055) (lf 17248952497) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 3309933) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728433) (lf 51133398278171)) (node (node (lf 117657945956498) (lf 141304358969569) (lf 117657945956498) (lf 117657945956498)) (node (lf 62126769446959) (lf 119858042454056) (lf 62126769446959) (lf 62126769446959)) (lf 1035941177416278210) (lf 1826911)) (node (node (lf 10805813403) (lf 3522841) (lf 10805813403) (lf 10805813403)) (node (lf 106115288703145) (lf 131954818023496) (lf 106115288703145) (lf 106115288703145)) (lf 1695823) (lf 141302345474209)) (node (node (lf 6644129827) (lf 3342661) (lf 6644129827) (lf 6644129827)) (lf 103916399665325) (lf 1744981) (lf 15772237994))) (node (node (node (lf 5570256915) (lf 25233924152) (lf 5570256915) (lf 5570256915)) (node (lf 129205167055019) (lf 3506547) (lf 129205167055019) (lf 129205167055019)) (lf 5570617411) (lf 122610245001371)) (node (node (lf 84122774184073) (lf 9482770506747171700928) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607913) (lf 126455917625396) (lf 132504104607913) (lf 132504104607913)) (lf 13490512009) (lf 69825364418591)) (node (node (lf 2080595991) (lf 3227941) (lf 2080595991) (lf 2080595991)) (node (lf 34638710399027) (lf 128657222615126) (lf 34638710399027) (lf 34638710399027)) (lf 13893198023) (lf 1613989)) (node (node (lf 99517145063587) (lf 3457359) (lf 99517145063587) (lf 99517145063587)) (lf 9298010295745849426076) (lf 990910679573217476) (lf 69826572574823))) (node (node (node (lf 46732801122323) (lf 2072701) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686315) (lf 3506557) (lf 11879686315) (lf 11879686315)) (lf 112713432342723) (lf 68725718605853)) (node (node (lf 7969822190145161560200) (lf 3514795) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550824099) (lf 2031736) (lf 12550824099) (lf 12550824099)) (lf 12175328513094859710530) (lf 140202699612319)) (node (node (lf 8191210140627843104918) (lf 3178801) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911276715) (lf 138553498501216) (lf 105015911276715) (lf 105015911276715)) (lf 12396716465226540220488) (lf 2040039)) (node (node (lf 1324114368627269666) (lf 3359067) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 140200686117039) (lf 999917878962176150) (lf 132507192090855)))) (node (node (node (node (lf 110512261243017) (lf 9372022478413690945710) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920724715757726105608) (lf 3195235) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 11806208974138999439392) (lf 136904298930377)) (node (node (lf 954862087250813074) (lf 141304358756543) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819243183) (lf 128653061865496) (lf 12819243183) (lf 12819243183)) (lf 12027664488512367419458) (lf 139103322218709)) (node (node (lf 1286173) (lf 3178773) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 126456722931776) (lf 1515577) (lf 1515577)) (lf 6241787981) (lf 141302345490653)) (node (node (lf 123708011454621) (lf 3277119) (lf 123708011454621) (lf 123708011454621)) (lf 35738221977629) (lf 5839151123) (lf 7449960547))) (node (node (node (lf 1433759) (lf 1007699) (lf 1433759) (lf 1433759)) (node (lf 58827831894059) (lf 3342703) (lf 58827831894059) (lf 58827831894059)) (lf 7121298999747529801888) (lf 104576584825608357357961242)) (node (node (lf 13745439023113) (lf 141304358772929) (lf 13745439023113) (lf 13745439023113)) (node (lf 62126769446953) (lf 131952670539816) (lf 62126769446953) (lf 62126769446953)) (lf 1646665) (lf 53332690034719)) (node (node (lf 10805813397) (lf 3277083) (lf 10805813397) (lf 10805813397)) (node (lf 136901614280873) (lf 117661971955796) (lf 136901614280873) (lf 136901614280873)) (lf 7449747535) (lf 9445746397716005191888)) (node (node (lf 12013838499) (lf 3342663) (lf 12013838499) (lf 12013838499)) (lf 139100906021021) (lf 1531274456545771540) (lf 7584178221))) (node (node (node (lf 12013707411) (lf 16711884985) (lf 12013707411) (lf 12013707411)) (node (lf 1053944579064430763) (lf 3424633) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13356277955) (lf 999920078253801626)) (node (node (lf 119307817394327) (lf 9482761497348356702400) (lf 119307817394327) (lf 119307817394327)) (node (lf 1080969475564880040) (lf 138550545711156) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 14564270277) (lf 123710025195727)) (node (node (lf 6375596055) (lf 3227943) (lf 6375596055) (lf 6375596055)) (node (lf 94902964506261946789871642) (lf 139652339056726) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 16040714439) (lf 61029808365607)) (node (node (lf 12148056227) (lf 3375445) (lf 12148056227) (lf 12148056227)) (lf 35738356244511) (lf 990910679573102740) (lf 69826572574767))) (node (node (node (lf 46732801187861) (lf 141304224522429) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685025453) (lf 3408255) (lf 12685025453) (lf 12685025453)) (lf 13758931139) (lf 68725987057741)) (node (node (lf 50031738707987) (lf 3211529) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834773) (lf 109963645616186) (lf 33538661834773) (lf 33538661834773)) (lf 129206509478091) (lf 8265145767599913156766)) (node (node (lf 53328528793625) (lf 3375413) (lf 53328528793625) (lf 53328528793625)) (node (lf 855787295844221098) (lf 136354877866086) (lf 855787295844221098) (lf 855787295844221098)) (lf 132506252353743) (lf 16175128777)) (node (node (lf 127005338427555) (lf 3178845) (lf 127005338427555) (lf 127005338427555)) (lf 864796144299262110) (lf 123709622509781) (lf 140203907735783))))) (node (node (node (node (node (lf 548899) (lf 131407411994831) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 3277151) (lf 1384489) (lf 1384489)) (lf 1144019321196232862) (lf 136904298930391)) (node (node (lf 99516071190675) (lf 16980345020) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 92369177608216) (lf 3288719399) (lf 3288719399)) (lf 14295867589) (lf 105181121531399715726917660)) (node (node (lf 120407194837147) (lf 3244301) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464594523139899412) (lf 126456320278586) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129206509461699) (lf 53332690051153)) (node (node (lf 53330676293657) (lf 3522869) (lf 53330676293657) (lf 53330676293657)) (node (lf 1548349) (lf 138554169589866) (lf 1548349) (lf 1548349)) (lf 1080978823360118984) (lf 2040049))) (node (node (node (lf 630813) (lf 7583965233) (lf 630813) (lf 630813)) (node (lf 11342766217) (lf 3424615) (lf 11342766217) (lf 11342766217)) (lf 106115691389089) (lf 8265118743802991411352)) (node (node (lf 47830836371475) (lf 1153061708313116862) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819226791) (lf 98967321215016) (lf 12819226791) (lf 12819226791)) (lf 118211393167559) (lf 139103053717661)) (node (node (lf 2214830101) (lf 3211543) (lf 2214830101) (lf 2214830101)) (node (lf 66524279119913) (lf 139650862661696) (lf 66524279119913) (lf 66524279119913)) (lf 14027432139) (lf 141302345490641)) (node (node (lf 1008911880453079192) (lf 3473729) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 68723570810909) (lf 14295916739) (lf 61030076801099))) (node (node (node (lf 1543675923) (lf 1666398938913718322) (lf 1543675923) (lf 1543675923)) (node (lf 102816082665643) (lf 3482023) (lf 102816082665643) (lf 102816082665643)) (lf 9445602263833815416992) (lf 122610379350219)) (node (node (lf 18143619751945) (lf 141304224686273) (lf 18143619751945) (lf 18143619751945)) (node (lf 97318524526761) (lf 102266661453876) (lf 97318524526761) (lf 97318524526761)) (lf 12101424440460528091144) (lf 69825498701855)) (node (node (lf 14832607389) (lf 3244321) (lf 14832607389) (lf 14832607389)) (node (lf 136901614182553) (lf 131955623329876) (lf 136901614182553) (lf 136901614182553)) (lf 7449731143) (lf 9445746396616225063072)) (node (node (lf 1351717) (lf 3490121) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 121510330785989) (lf 1639371844128178220))) (node (node (node (lf 12013756563) (lf 8389615675) (lf 12013756563) (lf 12013756563)) (node (lf 3020251173) (lf 3187075) (lf 3020251173) (lf 3020251173)) (lf 945866985711370435) (lf 53332555817037)) (node (node (lf 101715631349897) (lf 3227907) (lf 101715631349897) (lf 101715631349897)) (node (lf 3557187603) (lf 1736788) (lf 3557187603) (lf 3557187603)) (lf 1663051) (lf 123710025162911)) (node (node (lf 14966595743) (lf 3506473) (lf 14966595743) (lf 14966595743)) (node (lf 94905178124557991190806554) (lf 136354072559706) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 62127843434569) (lf 1612349146650951718)) (node (node (lf 810742502202319010) (lf 3539285) (lf 810742502202319010) (lf 810742502202319010)) (lf 69823216705567) (lf 1540282755446358038) (lf 69826438324271)))) (node (node (node (node (lf 1597603) (lf 140203773452495) (lf 1597603) (lf 1597603)) (node (lf 31339370061863) (lf 3408225) (lf 31339370061863) (lf 31339370061863)) (lf 35738356228129) (lf 136903762043033)) (node (node (lf 117110136283283) (lf 69826438225983) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243499) (lf 105563317338136) (lf 4228243499) (lf 4228243499)) (lf 47833655337027) (lf 123709890977949)) (node (node (lf 102815008776339) (lf 3162383) (lf 102815008776339) (lf 102815008776339)) (node (lf 101716973625493) (lf 138550948364346) (lf 101716973625493) (lf 101716973625493)) (lf 1053955576194228418) (lf 1585320401457348688)) (node (node (lf 106113677910173) (lf 3391803) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723839311931) (lf 139654083887216) (lf 68723839311931) (lf 68723839311931)) (lf 1728595) (lf 2039977))) (node (node (node (lf 1679517) (lf 16175194289) (lf 1679517) (lf 1679517)) (node (lf 12416589993) (lf 3391851) (lf 12416589993) (lf 12416589993)) (lf 141300197744801) (lf 9150593986187708924056)) (node (node (lf 118208171548823) (lf 141304359002337) (lf 118208171548823) (lf 118208171548823)) (node (lf 1450033) (lf 109962437656616) (lf 1450033) (lf 1450033)) (lf 127008023044291) (lf 9298167940976811278492)) (node (node (lf 6241361941) (lf 3408153) (lf 6241361941) (lf 6241361941)) (node (lf 66524816023577) (lf 123158724870216) (lf 66524816023577) (lf 66524816023577)) (lf 14832771277) (lf 123709890961569)) (node (node (lf 6644080675) (lf 3178821) (lf 6644080675) (lf 6644080675)) (lf 106115557187757) (lf 14430134419) (lf 15973834954))) (node (node (node (lf 1812127763) (lf 3080313) (lf 1812127763) (lf 1812127763)) (node (lf 129205167038635) (lf 3391859) (lf 129205167038635) (lf 129205167038635)) (lf 5570601027) (lf 121510733373595)) (node (node (lf 10330428900450345598984) (lf 141303956119745) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132504104607919) (lf 117659824472116) (lf 132504104607919) (lf 132504104607919)) (lf 13490512069) (lf 69825364451407)) (node (node (lf 2214846487) (lf 3457315) (lf 2214846487) (lf 2214846487)) (node (lf 1116994424494424216) (lf 119861129461846) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 14027448519) (lf 7181459523)) (node (node (lf 1315075283132653602) (lf 3244363) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 9298023808194401697964) (lf 121510599237781) (lf 62129856929895))) (node (node (node (lf 29138736029715) (lf 8255266907) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009381) (lf 3416479) (lf 4094009381) (lf 4094009381)) (lf 46734412161093) (lf 68725718605909)) (node (node (lf 7969822190145161576596) (lf 3416479) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550840499) (lf 1884262) (lf 12550840499) (lf 12550840499)) (lf 58829979639883) (lf 140202699612375)) (node (node (lf 12819095703) (lf 3244331) (lf 12819095703) (lf 12819095703)) (node (lf 103916399648939) (lf 128657893703776) (lf 103916399648939) (lf 103916399648939)) (lf 62128917192781) (lf 15503777959)) (node (node (lf 56628003282983) (lf 3473751) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405487) (lf 122610110882003) (lf 110621361578709332567638062)))) (node (node (node (node (lf 145138219417609) (lf 8855513644349823500462) (lf 145138219417609) (lf 145138219417609)) (node (lf 31338833158153) (lf 3514795) (lf 31338833158153) (lf 31338833158153)) (lf 11806208975238779568160) (lf 136903762026697)) (node (node (lf 117110136348821) (lf 1720444884026638398) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449600047) (lf 119856968712216) (lf 7449600047) (lf 7449600047)) (lf 56630687899719) (lf 139103053766861)) (node (node (lf 837756402579759250) (lf 3293455) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 828761849185206420) (lf 117660629778496) (lf 828761849185206420) (lf 828761849185206420)) (lf 5167996997) (lf 1585320401323032608)) (node (node (lf 123708011454623) (lf 3277117) (lf 123708011454623) (lf 123708011454623)) (lf 68723570860077) (lf 5704933395) (lf 16711753897))) (node (node (node (lf 647199) (lf 16174948529) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 3342701) (lf 1400875) (lf 1400875)) (lf 141300197728417) (lf 52232909905947)) (node (node (lf 117658348609682) (lf 141304358969537) (lf 117658348609682) (lf 117658348609682)) (node (lf 35737416605737) (lf 123156577386536) (lf 35737416605737) (lf 35737416605737)) (lf 1035945575462789314) (lf 53332690034775)) (node (node (lf 10537361557) (lf 3162395) (lf 10537361557) (lf 10537361557)) (node (lf 106115288703129) (lf 136352864600136) (lf 106115288703129) (lf 106115288703129)) (lf 5436465227) (lf 141302345441489)) (node (node (lf 87650737709102135901454371) (lf 3162439) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665309) (lf 51132995624981) (lf 130857655943338))) (node (node (node (lf 82814444134824463330082835) (lf 25233924152) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129205167022243) (lf 3252619) (lf 129205167022243) (lf 129205167022243)) (lf 6644359235) (lf 120410684874907)) (node (node (lf 101715094462613) (lf 9482770506747171569856) (lf 101715094462613) (lf 101715094462613)) (node (lf 864788446912544936) (lf 128654940913716) (lf 864788446912544936) (lf 864788446912544936)) (lf 119311039013061) (lf 105784551419033653416149022)) (node (node (lf 4228112411) (lf 3309861) (lf 4228112411) (lf 4228112411)) (node (lf 34638710399003) (lf 131955757547606) (lf 34638710399003) (lf 34638710399003)) (lf 14966972619) (lf 1605796)) (node (node (lf 11342749859) (lf 3178833) (lf 11342749859) (lf 11342749859)) (lf 9298023808193998979228) (lf 990910679573217428) (lf 62129856897103))) (node (node (node (lf 29139004497941) (lf 8389615709) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611234469) (lf 3539325) (lf 11611234469) (lf 11611234469)) (lf 117111478853827) (lf 53332555767885)) (node (node (lf 1269787) (lf 3547567) (lf 1269787) (lf 1269787)) (node (lf 12550824083) (lf 2064508) (lf 12550824083) (lf 12550824083)) (lf 12175328519692063703115) (lf 140202699579599)) (node (node (lf 1318945) (lf 3211569) (lf 1318945) (lf 1318945)) (node (lf 105015911276699) (lf 139653010145376) (lf 105015911276699) (lf 105015911276699)) (lf 12396716473473078771788) (lf 1892553)) (node (node (lf 96218610196643) (lf 3391835) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117023) (lf 972895731106496662) (lf 140203907735787)))) (node (node (node (node (lf 11275534473) (lf 1974385) (lf 11275534473) (lf 11275534473)) (node (lf 10920724719606218145800) (lf 3228003) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115691421881) (lf 123709622395033)) (node (node (lf 954862087519248530) (lf 140203773386943) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16040468655) (lf 131951596797976) (lf 16040468655) (lf 16040468655)) (lf 12027736546106405347394) (lf 123709890928797)) (node (node (lf 2214830107) (lf 3195157) (lf 2214830107) (lf 2214830107)) (node (lf 35737953542185) (lf 128655746220096) (lf 35737953542185) (lf 35737953542185)) (lf 663629) (lf 123710025212065)) (node (node (lf 123708011454617) (lf 3350935) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311925) (lf 6107586627) (lf 7449960523))) (node (node (node (lf 1695903) (lf 1007667) (lf 1695903) (lf 1695903)) (node (lf 58827831861283) (lf 3375473) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545776) (lf 104576584825608357357895706)) (node (node (lf 31337759301653) (lf 141304224751857) (lf 31337759301653) (lf 31337759301653)) (node (lf 11215908654132681343016) (lf 136350717116456) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 44535120453701) (lf 53332690001999)) (node (node (lf 12684894365) (lf 3326235) (lf 12684894365) (lf 12684894365)) (node (lf 136901614280857) (lf 119860995244116) (lf 136901614280857) (lf 136901614280857)) (lf 5302214727) (lf 8302034753247350751392)) (node (node (lf 11476983971) (lf 3375433) (lf 11476983971) (lf 11476983971)) (lf 106115557138605) (lf 1531270608053633044) (lf 8389484621))) (node (node (node (lf 14161191059) (lf 140754200232120) (lf 14161191059) (lf 14161191059)) (node (lf 1053944578930204834) (lf 3449251) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13624713411) (lf 990912328639266970)) (node (node (lf 119309428007063) (lf 3162371) (lf 119309428007063) (lf 119309428007063)) (node (lf 1080969475564863656) (lf 139650057355316) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 13490495625) (lf 140202833862875)) (node (node (lf 6375858207) (lf 3309863) (lf 6375858207) (lf 6375858207)) (node (lf 94905178124558541550665770) (lf 123159932829786) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 16040845519) (lf 61029808136231)) (node (node (lf 99517413531813) (lf 3391829) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956091) (lf 1761367) (lf 69826438324327))) (node (node (node (lf 10182836931263069331474) (lf 17181941980) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 12684992677) (lf 3441023) (lf 12684992677) (lf 12684992677)) (lf 14295802051) (lf 68725987057693)) (node (node (lf 10404224882845128286226) (lf 3227913) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661720085) (lf 116560715481146) (lf 33538661720085) (lf 33538661720085)) (lf 120410282221763) (lf 9371954918371161194654)) (node (node (lf 53330676293663) (lf 3391797) (lf 53330676293663) (lf 53330676293663)) (node (lf 855787295844221082) (lf 138553901154406) (lf 855787295844221082) (lf 855787295844221082)) (lf 123709085556937) (lf 16175128745)) (node (node (lf 95668787273890) (lf 3195229) (lf 95668787273890) (lf 95668787273890)) (lf 1144019871287689390) (lf 119311441764553) (lf 132507192058031))))) (node (node (node (node (node (lf 141841429446674) (lf 131407411994799) (lf 141841429446674) (lf 141841429446674)) (node (lf 26940786663461) (lf 3318163) (lf 26940786663461) (lf 26940786663461)) (lf 1581121) (lf 123709622509721)) (node (node (lf 117108257235091) (lf 140754468700348) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228259887) (lf 98966247473176) (lf 4228259887) (lf 4228259887)) (lf 954875284611965122) (lf 123709890978005)) (node (node (lf 102814874558611) (lf 3260685) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608667668) (lf 128655343566906) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314800843) (lf 53332690051105)) (node (node (lf 10625612834976808796184) (lf 3227961) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738222026805) (lf 139653681234026) (lf 35738222026805) (lf 35738222026805)) (lf 1080987069898670284) (lf 1974473))) (node (node (node (lf 630829) (lf 1657386792661942320) (lf 630829) (lf 630829)) (node (lf 11879653541) (lf 3457383) (lf 11879653541) (lf 11879653541)) (lf 141300197744825) (lf 9150593986187843240088)) (node (node (lf 1252017190694215698) (lf 140203706269886) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 16040452263) (lf 1376296) (lf 16040452263) (lf 16040452263)) (lf 127008023060679) (lf 9298167940976811344076)) (node (node (lf 4093911069) (lf 3227927) (lf 4093911069) (lf 4093911069)) (node (lf 66524279119897) (lf 116561655005256) (lf 66524279119897) (lf 66524279119897)) (lf 13758980293) (lf 123710025113761)) (node (node (lf 1335331) (lf 3522881) (lf 1335331) (lf 1335331)) (lf 95507501207548606221221916) (lf 14295916691) (lf 61030076801067))) (node (node (node (lf 1812111379) (lf 1728691) (lf 1812111379) (lf 1812111379)) (node (lf 129204361732267) (lf 3506545) (lf 129204361732267) (lf 129204361732267)) (lf 1597507) (lf 122610379350171)) (node (node (lf 31338296188937) (lf 141304224555201) (lf 31338296188937) (lf 31338296188937)) (node (lf 106114751783085) (lf 105565196386356) (lf 106114751783085) (lf 106114751783085)) (lf 1477220814650114056) (lf 52232909938767)) (node (node (lf 8117414157133615939732) (lf 3277089) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 864792845361676440) (lf 136353669906516) (lf 864792845361676440) (lf 864792845361676440)) (lf 7449862223) (lf 7181492323)) (node (node (lf 29139809902627) (lf 3539273) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971885) (lf 121510330785941) (lf 1639378441197944876))) (node (node (node (lf 14161240211) (lf 8523833451) (lf 14161240211) (lf 14161240211)) (node (lf 368683) (lf 3219847) (lf 368683) (lf 368683)) (lf 1613893) (lf 68725987057755)) (node (node (lf 119309428072601) (lf 3260675) (lf 119309428072601) (lf 119309428072601)) (node (lf 3959840803) (lf 1753174) (lf 3959840803) (lf 3959840803)) (lf 50032947060803) (lf 140202833862863)) (node (node (lf 10671579287) (lf 3522857) (lf 10671579287) (lf 10671579287)) (node (lf 105016045559987) (lf 138553095848026) (lf 105016045559987) (lf 105016045559987)) (lf 62128917192783) (lf 13208364209366475784230)) (node (node (lf 1368103) (lf 3359063) (lf 1368103) (lf 1368103)) (lf 11732417495893935505438) (lf 1540278906820018198) (lf 69826438291535)))) (node (node (node (node (lf 13020446866) (lf 140203773452463) (lf 13020446866) (lf 13020446866)) (node (lf 26940786663433) (lf 3440993) (lf 26940786663433) (lf 26940786663433)) (lf 35738356162593) (lf 123709622493385)) (node (node (lf 99516339658901) (lf 1720444884832075870) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468971) (lf 109961363914776) (lf 7449468971) (lf 7449468971)) (lf 56629748359235) (lf 121510733455565)) (node (node (lf 120407194820755) (lf 3211535) (lf 120407194820755) (lf 120407194820755)) (node (lf 103915996881045) (lf 139650460008506) (lf 103915996881045) (lf 103915996881045)) (lf 1053962173398221003) (lf 1585320401457348640)) (node (node (lf 123705863954589) (lf 3440955) (lf 123705863954589) (lf 123705863954589)) (node (lf 33539064504365) (lf 138555109113976) (lf 33539064504365) (lf 33539064504365)) (lf 5839167571) (lf 1646761))) (node (node (node (lf 1679533) (lf 132507191877809) (lf 1679533) (lf 1679533)) (node (lf 11879653513) (lf 3178861) (lf 11879653513) (lf 11879653513)) (lf 106115557171361) (lf 1794139)) (node (node (lf 118208171532435) (lf 141304359002305) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737416622121) (lf 116559507521576) (lf 35737416622121) (lf 35737416622121)) (lf 127008023109831) (lf 9298154428528259072156)) (node (node (lf 6241624093) (lf 3424537) (lf 6241624093) (lf 6241624093)) (node (lf 66524279021593) (lf 126457259802696) (lf 66524279021593) (lf 66524279021593)) (lf 14832738501) (lf 141302345474257)) (node (node (lf 2886000675) (lf 3195205) (lf 2886000675) (lf 2886000675)) (lf 106115557187741) (lf 14698569923) (lf 15973834922))) (node (node (node (lf 3422740499) (lf 25233924152) (lf 3422740499) (lf 3422740499)) (node (lf 102816082649251) (lf 3424627) (lf 102816082649251) (lf 102816082649251)) (lf 6644342851) (lf 122610245066955)) (node (node (lf 10330428900450345582600) (lf 141303419248833) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 106114751766697) (lf 119858847760436) (lf 106114751766697) (lf 106114751766697)) (lf 14027399367) (lf 69825364451359)) (node (node (lf 4228128799) (lf 3178789) (lf 4228128799) (lf 4228128799)) (node (lf 1116998273120665752) (lf 123159664394326) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 14966989007) (lf 7181459491)) (node (node (lf 1315079681447600162) (lf 3260747) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 9298023808194401697948) (lf 119311307415701) (lf 69826572574827))) (node (node (node (lf 46730922074131) (lf 8255266875) (lf 46730922074131) (lf 46730922074131)) (node (lf 368677) (lf 3441021) (lf 368677) (lf 368677)) (lf 1459208065542299714) (lf 51133398294557)) (node (node (lf 7969822186296669536392) (lf 3449251) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12148170915) (lf 1917034) (lf 12148170915) (lf 12148170915)) (lf 58829979607107) (lf 122610245099679)) (node (node (lf 14966579351) (lf 3260715) (lf 14966579351) (lf 14966579351)) (node (lf 103916399648923) (lf 131956428636256) (lf 103916399648923) (lf 103916399648923)) (lf 62128917192777) (lf 130857387475110)) (node (node (lf 56628003266595) (lf 3490135) (lf 56628003266595) (lf 56628003266595)) (lf 106115691405471) (lf 122610110881991) (lf 110621361578709332299202606)))) (node (node (node (node (lf 145140366901257) (lf 9372026984762365821102) (lf 145140366901257) (lf 145140366901257)) (node (lf 89462576903014139050622984) (lf 3539297) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 11806208975238779502624) (lf 119311307448473)) (node (node (lf 810733705035423890) (lf 141304358887647) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11879702699) (lf 123155503644696) (lf 11879702699) (lf 11879702699)) (lf 56630687883331) (lf 139103053766813)) (node (node (lf 981871590655615122) (lf 3326223) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846776247694688404) (lf 119859653066816) (lf 846776247694688404) (lf 846776247694688404)) (lf 630859) (lf 123710025212121)) (node (node (lf 106113677893785) (lf 3162431) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860061) (lf 6107619411) (lf 1117024664419893416))) (node (node (node (lf 647215) (lf 1153054011731607728) (lf 647215) (lf 647215)) (node (lf 32438613270563) (lf 3285391) (lf 32438613270563) (lf 32438613270563)) (lf 106115288670369) (lf 104576584825608357357961290)) (node (node (lf 1253401) (lf 141304358904033) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 126455112319016) (lf 62125695672361) (lf 62125695672361)) (lf 1035945575865450695) (lf 53332690034767)) (node (node (lf 12684861595) (lf 3195163) (lf 12684861595) (lf 12684861595)) (node (lf 136902151184565) (lf 138551887888456) (lf 136902151184565) (lf 136902151184565)) (lf 5436465223) (lf 123709622460577)) (node (node (lf 11208532131) (lf 3211591) (lf 11208532131) (lf 11208532131)) (lf 139100906021045) (lf 51132995510293) (lf 8389533803))) (node (node (node (lf 10134659219) (lf 17249018073) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654370) (lf 3375481) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644392003) (lf 999920078253867210)) (node (node (lf 119307280507029) (lf 9482770506746634698944) (lf 119307280507029) (lf 119307280507029)) (node (lf 1080961229026328744) (lf 131953475846196) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 14027399365) (lf 105785658228184424664121374)) (node (node (lf 6375596059) (lf 3162407) (lf 6375596059) (lf 6375596059)) (node (lf 33539064487963) (lf 136353804124246) (lf 33539064487963) (lf 33539064487963)) (lf 16040714443) (lf 1892455)) (node (node (lf 99517413499043) (lf 3211601) (lf 99517413499043) (lf 99517413499043)) (lf 1564735) (lf 972894631594852500) (lf 62129856897071))) (node (node (node (lf 46731190542357) (lf 8389369917) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992683) (lf 3359103) (lf 12684992683) (lf 12684992683)) (lf 13490495683) (lf 68725987057749)) (node (node (lf 50031738724379) (lf 3383707) (lf 50031738724379) (lf 50031738724379)) (node (lf 837768498751226002) (lf 2080894) (lf 837768498751226002) (lf 837768498751226002)) (lf 113813212455107) (lf 140202699579551)) (node (node (lf 35736342749213) (lf 3309873) (lf 35736342749213) (lf 35736342749213)) (node (lf 105015911211163) (lf 128658296356966) (lf 105015911211163) (lf 105015911211163)) (lf 132505178595533) (lf 1892521)) (node (node (lf 127004935774371) (lf 3440987) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866543) (lf 999917878962077846) (lf 132507192090831)))) (node (node (node (node (lf 13423018121) (lf 7584211025) (lf 13423018121) (lf 13423018121)) (node (lf 10920724719606218129416) (lf 3309923) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115691421857) (lf 136904298930329)) (node (node (lf 1237015) (lf 140754603065566) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 136349643374616) (lf 11745452199) (lf 11745452199)) (lf 12027736550504854511682) (lf 139103322218701)) (node (node (lf 1946378261) (lf 3227925) (lf 1946378261) (lf 1946378261)) (node (lf 35737953542169) (lf 131954281152576) (lf 35737953542169) (lf 35737953542169)) (lf 6241755205) (lf 123710025179345)) (node (node (lf 864779649745649816) (lf 3375425) (lf 864779649745649816) (lf 864779649745649816)) (lf 68723839311917) (lf 6107586579) (lf 7449960491))) (node (node (node (lf 1695919) (lf 811091) (lf 1695919) (lf 1695919)) (node (lf 10994520702001000833058) (lf 3408241) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545760) (lf 104576584816600607743361050)) (node (node (lf 18143619768329) (lf 141304224751841) (lf 18143619768329) (lf 18143619768329)) (node (lf 11216124826914795126824) (lf 138549740404776) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 44535120453641) (lf 69825498701911)) (node (node (lf 14832378013) (lf 3490077) (lf 14832378013) (lf 14832378013)) (node (lf 106115288604825) (lf 123159530176596) (lf 106115288604825) (lf 106115288604825)) (lf 6375989323) (lf 9445746397716005191840)) (node (node (lf 12013854883) (lf 3408201) (lf 12013854883) (lf 12013854883)) (lf 106115557138589) (lf 12544200348022960848916) (lf 8389484589))) (node (node (node (lf 10403111059) (lf 8523849851) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 3473785) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14161584323) (lf 999919527894007962)) (node (node (lf 101715631349909) (lf 3187075) (lf 101715631349909) (lf 101715631349909)) (node (lf 1466419) (lf 1523770) (lf 1466419) (lf 1466419)) (lf 14564335817) (lf 123710025195679)) (node (node (lf 10805829787) (lf 3408169) (lf 10805829787) (lf 10805829787)) (node (lf 94905178124558541550665754) (lf 126458467762266) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8781650092566125297862) (lf 1612349146651181126)) (node (node (lf 11611218085) (lf 3424597) (lf 11611218085) (lf 11611218085)) (lf 69823350956079) (lf 52232641470487) (lf 61030076833871))) (node (node (node (lf 10182981046451145187346) (lf 17181941948) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 846773498580123812) (lf 3473791) (lf 846773498580123812) (lf 846773498580123812)) (lf 117111747322053) (lf 68725718556749)) (node (node (lf 10404368998033204142098) (lf 3260681) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782372) (lf 117660227125306) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206375243971) (lf 9371954918371161129118)) (node (node (lf 35736342732825) (lf 3424565) (lf 35736342732825) (lf 35736342732825)) (node (lf 855787295844155546) (lf 139653412798566) (lf 855787295844155546) (lf 855787295844155546)) (lf 132506252353741) (lf 16711999689)) (node (node (lf 126455112851618) (lf 3277149) (lf 126455112851618) (lf 126455112851618)) (lf 1144019871287689374) (lf 136903762043093) (lf 140203907735759))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xaec10e4da7830a1c3a6d2c32f10a5368e6878a5691e723cc4f74da18cc21d026cfc58f0b7136762b78d9b8d6a1c326ccc7cf111d365e2d881149b2b1f2c44f4d93870a22126c8c58f0b752eb64228bad10a5363e286865e9b1b0f746434d8b915621fa4d3c8ab10f923d647a89a69b13143432e4d878fba1d7a6c2c6bf111d360e24a87629b031f743b04d7f8b32237a6bec8c3110d35ee2c98595177d35e6454887c9aef1a4443e4d7582fe01d406448e194ce23826b9c185083535c60c18bcf979e00e26b7ccf9098535b63d4851709e1288651088f791ee35ae52b884c9ad301d41804ca580f232926b3c32105c20e1c17f4901920200a26b2c6b30e81358e1ce83211921358664688509abf163c6aec0790b752f1e193885091bf237c5e34d5b892a178a6acc84d00f2355e5308c690b7535561ce88789aa701e41804c9d8b5232726a8c0390fd624545038a389a9f08e411e863b0c6e03dc07d89c989de13a45df43cf94ca27221e6c3cf00560f326a6c5a30cb1352e4628c9390fe324c6354d4980c202c2635c3c518d5351e6a3869f10f9351e43e887f0d4231aa6a2cc190a15350e29784869a833504596860516513506304861b169d34fe43e887f07862f9269ec3231a77004c0674d3982c205b42204be58d2e2f9269bc61d0e8534d61e083129a672034020495f92be25f2645c601191534c6370873a9a5f0c844284d2d91da28343874d2b94b22132694ca7d1a4f32f44264d25948a270a478c4c7138623c452f884c9a471ad43874d2198ba2962479c84f11e6298268fc33d10b930f661e875e9a3b31545344d1b8fa631ca68cc38510fd29de47b8a7719b9257e536895e9a2f0e746244d158d7e3374689cc370bc5344652e89ea9a1f29e44f34d0d8576087a685c03907ce34264898a3713352f465e889fc9a0f0f1c43f4d058e8e340e24a875e9a031a444424ccb8a72332a63ec33318f933fe17683ab0621245e50488eb807223ac48b4cfd87260d7a67dc56f0e2533e65108a79137933de2cb86b50c7533162d48cc499eb27745368a0c99e7210c2de4cf192fe0d7c477898e99df116c2594ced8fce223a675c56f099533a61db888499cf044c1c1496791ea259a4b0ca5d12c133965d7887899c71b0c44a4ce1806212143aa4baf975e25fa61ecc3d1451337e5d789de99bb1afc4494cdb901a227a66cc88f19af3154505492d998e24b266ac2a50081334e4778a0e99a3331c4d04ccf8d8633363898ccb8a76223a664c33710b9331e536897c998b1b642f94cc394c224c650a893098b3213c3e98c58998332ec42747678fba1d9a65fc47f0ba532f64778a5a926b299449a4cbb94b629744d14cb982e2100a65bc8930a8e224265ac03901fe243c49bca67126d32ce2f18545111d32c63ec888e85a70b4c2214caf876e0df2656c30f0ea932ae3ff857b106d32a6461887c994f12140184ca58b1e16f2651c38d10f1258e478896299431a6c64fc8ad10f932763758c9b8a0e197a64cc3b110fd325e457887e992b1fec4504c938d4621f2648c853191f21e4646ca5914d729b45354c8b8b4217d2644c3f11771321e35c8892990b16842fd8c838dc617ca618cc310435320637785f898ff0edc43f4c7d85a6111263bc5a318ed31ee63882fe98f3230443f4c778d0e19624c2c8f5130931d6400804098df31bc4ee4c7391ee29dc4484c7192fa31be4768c6d94b22142635c3c3006131a647989e298cf230442e4c658606318e4f18c61942a260a62fc9bf18bb29b44ee4c5b98aa26f262cc89118af295c62aca7914ed314e42a8c518ebe313e6128a56989b209c52d8a5d1481312e37685f89893199c43c4c4789261d7a622c9c3148a297a621c891185f30bc53b495b94aa256a620c35d131723dc4c54c3f915e21f2618cc3112c530f626389c591e6271261dc69b10f930e624c85e30a8e1d7a61bc9eb14ba29f24dcca55137130d63a388449867165c36384990bc530c64788a5f10a530be47b8c2d94ae214a5ffcbff12f930ae45783c110fd30a649d896f946e25ba613c2e107260bfa612ca791441308e2978030984322cc30f885c983f12142e78c1d862e306e1df83bd00613066294887c982f16842ff85f2982b156c6074c13901e156c0204c1184aa1ed2607c2a900813036458889e98172fa4604c24f0705301e3e68b6a980b211c1b78658980709141bf4c0187f20fdc0204bff94da29625feca9700f22b42513ca45144d2fee030884897f30fe437b88a697ef044c32c4bf58de62fce378804097e301cc2dd4bef8eaa1e340f24bed91ee279c2f14beb8cba2fa62d88be78b5e003a5f2c69500612f8e1dd8be1877200c25efc38117bb0bcc5edc2f5001d2f6645488a297af14040184bd590162f4e404804097a3299c4a14bcf921e2f3601488e391c6240a5e5c2a700812f263e68760978f23740034bc58a121eca5e1c073178301ec5dfc007005223745328900977b0ee44424bbb8a0e1bc432b4bb985da0eac1be4bb7894e17c2250c4a1176b140c2324bb3800e00e44708a67121d2ec64878038975f23bc5374bad949629e452b4bab88ba1eb25d4c5ab0b5a003a5d3c2ff174b07143aa4ba388fa1d525d0c0930bad2e665cc8b96973f0c845704b99973207845cecae117370cac5534b9986360c445cbcae106422b0a5cac1350061) (ReplayFast.packedGroup 6 0x28562848464940f0614194841a93fb09d40f249f9918e351a4cec5ab1c590b6614b82d8805326740144007933a001a4a4c99d129124ae4ce892a927b267449e4039940e00e2491ca071245241e51b890691d328dc47448e7946e239a4e7ca37139d23fe51b88fe922b295448a48e594aa23924c3ca55130d254e52a8952924f2954493491f94aa247a47eca5511f91d46533875085d7299c17549f594ce28c24f9ca6713f9272e53389ca92d7299c4b5495194ce254248eca67123924665328918932f29944cb496994ca25a24abca6512ad253652e894c93df29b4738445994da1162485ca6d1215274e53689f4931b29b44c6494b94f2252a4d4ca7913e501564d48054932726a44c94933935224ca098ca15026126ae50a89f892f328544f74549948a15220daca45036921165298844929b293c422494b9496211249fca5110891d4650d8750923328643a84915943a1d42489ca1f0ea115264e9854888b326ac22c42eb92f20baa0dac94d0369242e4a581b4826324fc09840559232015201cc9150071241e48980388053242c0144905920a00a2474c9070051001e474800691cf239c00348e591ca001a6a7c86f1a9d3c3e4288b709c7316c471c4de38b62378a786c8c51a7d35d618f8d749e171f3468247678e8e1d9a657c2ed195d3c2642f88909e0f230464c4f05866e33fa750c3331d4139562938e5491bb1d243a58007039a2374532894e85b309cc16c4f03830a0c7c20a4f01828a1ac477fc02f07a93bf628386569df7141c3d94ef98dd6195a61ac7410e7606743144a4d94da293461a4ef78a0e1eb277ac507100a1eb2779c5070abd3bc674b8b449ddf1acc39e4eed985e393a775ca5718aa3662774c2ff12ff29744bf4a2d94da28b2773c133087d3b9642f8ecf0fc6243e01c890f1207299c48187bf0f7a00a2771c24505553b860b5837c9dbf165c59d4edd80da032276dc24d06f5243648680389db312547484ed78a5e1d5276ac6e311453b4e29387549da31324265844908e13b3e33e8ecd874a21e2765c6c511253b2603a83a506013b1e09683009d8b0104760cbdd1d813b0e75887149d8304341be49098052281c4844ebf8b2e178a086c10d001d3af63338b3c9d7712242f84eb98f6e2d22684cd0900712386470800691c70af401488e312e926c652a89b09d6f059c32f4eb593ae26be53389ae93d729744f585e49d67016409a809c9d6319844424eaf837e06f41bd4ead84ea0dea755c7cb114d3aa62be873c9d4f1f744474dcb8d72372a752c25506f53a8e0e282fe9d43078467f4e9f894617c274ec6ed114d3a6e2d488489d33057c09981a09d233a443af4e978f6e2d0a74ac50508c93a4e2cb8b3c9d2320fc2f34e8f8072243447c4e8d853e1eba745c2bd1d1300e44868972936b29944da4e8791220ffe1ee8ae087fb0ffc01d83fc9d0b12544268da30bd138f65378a0f0cfa38f443c4e838da6224a740c83d108238ec4484e7f8546096263dc83d18f539f635286a3006139ee34f86a1006139e635e87130a6e178a73bc02d005e0f2a73ac3150622050404c4e73960e0e3458e4e71949a2112737c4bd0e1930f60098c3c9cdb396c735c80107ee2282734c6f70081399e4518e6587ea0102731c29b106d39861708ade9cbf16842ff85d49cbb0fcc0204e5b8082300437b88a29cb305b42fc4e578cb2196c231850c921b29944864e5588ba1432696c8451a5a178a729c8a7113e0fc446d49e78072029c4898a37125123de47b89e69ca30b8417f4e4f90be3612726c2550f65392e45a83fa93bf29744ef4e498a121eb2723c803113d39162f084c8925f29744974e3b9c7629fa721c8b510b9390642185ba938329744e04de58bfa379271fc8290f5938f6093870e9c77289c3af4e398016017c6c74e3783c21d5271ac867112138ce0f082329c63019408a4e2f988a130a716c00b095a02c42fc4e2b87ae1062714c56f1c4f061438a4e2591561fec44f4dcb90d2372a711c4951c43178c3af8a2713d9387e62b888e9c3b30bc4494e1b801638660068e1785ee212270acdb3111d384e65e88549c2335846514e0f94be004c4e1ca451386131a706c2ed1091382e2cb8d5a9c13119c6fe4e0783761d52702c6b91b71380e53f8e01904e290e5228a429bff12542b784c29bfb213469085b89bf712546edcdb51bb6178a6fcc2f1109131862d085f093c7278c63083009bef0f744484df58fa612546f9cd13111d244648880389be312542f34c5198a221326f7cc8d1099379e6f38db49bdb216c2214deb99ae1c3a6f4ca0f0e29379e52d8854942728545094de58b422eda6f1c00b0226363a6f0c8470a12197c1bc8bc49bbf1da42324ddd90ca0e4c43c4ca390ca328a6edcd0f141537663e588369baf21043b04dd590321eb26e9c2ed06f9374604980f29b9f347443c4dcd8fa6372e694888e9b931c3c43c8dc794d628326dfc7cd12fb1d1c3af48ef87ae2282476ca0d141e23b4477897d13820c0c265806b1b7d371604683169b87102c3874dc18692024c1a74dbf88ce175a6dec7cb111d36664338d989b7730944ed4db99b6a296c4264db780f20c0a6dac56f0e1936ce53e8a2594ba28926d8c0791b5f31bc2dd4dad865a2142696c9e914da29324eecd2d13b9334e196818510a21c3c52dccd314b536ae1c288789b53)) (q (ReplayFast.packedGroup 6 0x15bc5bc4f6b8bfe217418d8e5f1ebb01ac7ca83009417224c44783dd1eb9245648a8af51e823dc45058f6b17222dd45608b5b16962da47bf8adc9ed7282c7a08f711ed62cec5ab8ab1169a2b345a785910cc60c944288a5914ae298462e89d318aa284c2dd863b112601e407c8f6c9ed73dc47a08a0b1ed52fb65f68a569efb284c3864f6b9ed62b4456c8acf1f06372c56a87cb1bb53dae1708f7d0b2e3dac5b8884d14b2295c4f78d0f18aa178c44787cb0eb2376c5b58b6d0ee236645b74f7d967a2d942c7884d14b2295c4f78d0f18aa178c44787cb0eb2376c5af8b610ee236645b14f6b85c2165c7be8893111e3f141f283e307ba1f2c3ab8fad1bb63dac7e38b829efb165c53e8a8113be344465e894d1426178c4268b470cc63df27e2c59705c2224c44783e507c60f743e58ddb1f921dc47e586631f8a1dd43e78fcc9f8b198c5c48fc510993f365c18b311b722e027e5cb431b322d127e4c59716f63dac7e3c84d0cc63f165308d5914263d526edc7ad10fa21fc60c8dda94172bdc5058ae69f871e8431b4fbb8fa633646da4a0b9e823dc45054f6b967a2d045a185971f59376e0a286a894ef239c4944a0b8f0a1e2c5058acb15a22b3c7dd8ad71592163c3318dda94171e2c3b9878514162cf45958b6316be163c6fa4a0b8f161dcc3c2859714162dbc5b58df51659282e2cb82e10f161e1453b8a0b1ed6178a505c9e912f231745408893111e0f743e98a0b168a3f0603c8fbf8cc616ea7b5c597092a2c9c59986630fa6223c53e8a8113be25345098f7c941725e46878a811416224c44783e507c61f4c7aa8b4494ef165c3b9878516823ed45bc86631b6a283c50689df1a22274c2dd85b90c7618dc03c807301f23daa48ac91514ee2bd27dec8f5150529de57b8a7715853eee3b9878b15a612545644fb98e8e388a53bca7715d53ede15d831d08253ed63b9878b165d29de7a08ae71ee229dc5744fb394fa29ec541897f131a23d47d8c30106be3c0c20a811d008e052c7d7c0ff00fe247c49c4a7794ee2a9a7d6c7470fba27bc7cbca7b111d29de2cb82e10b6629dc1ee831d070e337453e8a7b150625fc688894d131a23d472883010bc617941af8f03038e011422a80f71f2d29de2cb8f8714fa34442f18fad092a1dcc53b4fad99263eae3c58b109f0f3e1c4494f5d94ee1f4c6498b1e94ef324c58d49158b663d047b88a7716ce2dcc56d8b8f16b22afc5c9859705c20c944288a5914ae331c4e989ef18aa245253bcf711eba2b745688ad9159a324c5638f4d14ed3e0e6e587cf0fba2b5c3b88ad29ebb2bdc5738aa71e823d747c18a7d197a3e8a7d4c7bb12013e962d2847d08c93e665d88f858f762f327c1cf711f4a274c6638af315d2224c1ee85b31f322456192889307ba0f8c1f2888f107e214452b8a611a1e284c2f185e508aa1d642a28f851222071c7c189149ebb0b847b88fa9157a2acc2cb89ef1eb93ea61708f711f4a27bc7d3c59715d13e9652c8fa39f362bca7d0c54d0b053e7e15888269f0723943d28f829f3b0f941f18bce9f370c944284a7790a20f7453b8a569f33324c58c4f9780fe239c4904f95870a221a7c9c0fb177d3e4618d83009f1f13943d94f8d91262bda7c5c8e1124a029a7c4c6191eed3e160ac83e3111e1514483890d1242251c7c4863b0e1e03dc7c24f8985c219a43328901071e0c147288045064601fa7c3cc9307fd3e161aa8187064639427c1c04d0c813e06635887e9eff0c94170858f0cc6214452c8a5714c231744f78d0f1426178c7becf6f0e193dee237800713653dbe22a85370b7616e403984bd0a323dba7bcc2e113dd3dde1a1885c9eeb3d4c07e4f73829a013408e80fc9ee321ac4388b689edf11bc4d689b511be1d2c24e4f6d87c60f747aa4f6b8bc6179429e84bd0e1a282c62a88931ed30f8c4f34f6793de29ea7b2c66110f93d8e0c38f6191d2251a4e7c18709e6273c4a34f5f959e1ad45664f5d94b23d227adca971eaa2a527acc8df01f23d5e4a081869eab1644331870d0e1e332c4838947030e0474092863b0b76277c4fb4f53926e2ec27a8c9cb09e53d3e2cb85e4999f1c3c6678675179d3d367a6832b06422a927a6caab064a2b1a7a5ca7d197a3d264288f47954e0c945614f4590d621a45804f4390d63c727a0cf411e862d743648b4e9e871ae435f8b4c9e832dd45ad86b516d13cfe12387b09e7b2dc43338b649cd31bd47344f3b96e22e2454f870f0e1a06040bd8f398ada159c5e74f37812a0efc1894f35954e0cbc5444f33865e004c10f4f3196ea199c5b44f2f82ca0682796c2a3054e070a795c1fb0edd3ca612a87ae9e4f15543d64f2590ca21845834f238f6e2a722c4c54f0b113c86431886116c136063a38d809e3f2db43338b609e3b2b7c78dc3ff11253c665788f179b322bba78ac16b02293c4e5518b7515822ce4788c56f0026132237cc6f90aba1bfc01d816f10321da42fa4e718aba2064716c03b0e011bf617788488df31bf401e86f8980f219442f8b0e94f316944244a6d82de02d2533cc0716d9299655383291511297614f804094ab2d343338b4e94a700340e0850b0f69294652786ad0ba5293e2eb81430ba5292e17885a7109129164318865160128de16b82730f5d28c604980ec943f1d544fec1b913f9287632287ac9437240450cc14d1219) (ReplayFast.packedGroup 6 0x263453e897f070e0f743178e51205a40a4813502f8b1e1792816c387205705f420a5029871e0b84132835d1a7e0f74555502794fa25fc8088a7b131a0b841ee838706be0d747288301008e06ac07f8939204b254c0e6501185c20e447d9c07b06013e860da8fa110d640445c94fa1836a3e847d98af4a0470c0408f835ea043004c10e501f8a2e1ea280ec93712d609041b1804701fd406e4b58bb0a03327f43d750178026132a809ca5914c6331c4c688f520253ece8088d771f662d1a80ac1870e213ece55783251f661b14361885110fa29645318be5198e263447a901316260f0c43f501385c20f741c390129f4306d47d08af49f632a0c47a8a7b131a29f44bf82e107ba0e1c7d84fa19f4240466bb8b4a9f430b843178d77155e3ecc35986c50d861afc59d85a910fa1a545f290111a7e2c4c1ee8387202a3e8444889a3134225fc4c6830106be0d74023811f196b0a3c65a5015870e0b8453e8a7b150625fc4c688f520270c041af84131e061054023811d055e01fc48f8910a0230c6c191885d0c1a2a427d0c87f070a31ac13d8b1307ba104c781889105762a443e58b450c1a1e4441b8fa10be13ece170862f1a7e2c4c1ee8387063a3ecc4494faf808e3eba807c5551ca94036803835e836b2b0c0da8aeaa00f264c5414fff8ee61e146edcb6b0fa62dba0dac1b515ed24562338ba4840f116c2fc41b585c206d448a8f71154e081c1928ddb0d721b143618b3d16ce214452c8a5714c231746638c5514263ffc5d88911121a250480389ef2012402c6ae85b90b76113c03d8073179a239428c81ad0e2a359c0c3500b8cf219d45e65009864a3f461708fd0a00f2cf419282e10b26165447281c71ace0c0c728807b00f216d41c78187179a1c542b4856d16561e1c5b14ddb954e0c94572885114ae298462a8a13111e401c5b387cb1bb62d846cc87dd16c61dc45af500791260f741f183e51ffa3d527adc6651799081e57a8f71040e083c7ad5005889e11ba801c60d10ba1dcc3c2834316be2d8c800c7d31d0d3ffe1f188910f961f946ed8b609af7071c0e58d7a9eb72ba45798f71111e1f2c44983dd07c60f941708ae50b22198c7fe88ed0c1a3d6c6ed8a0f141a2a6c4a689d30f4a18da7fec6630b220b8419180791aba276c4f289a9130a18ec1aa83009ff70c8c632c07918ca3572103ca7b13a629f41708351040e2d1c5b285910cc61ae44a6863709ca1e845c18ddb10fe21f43d9814504ee0a8c35482570a5e28be0dc8754840f29fc52182e1040e1ae436286c3167a1dcc3c2878b1ff62d7c5b18b2b0fa615bc413826b05760ac443f8b17121a31ac51785110f8d3fee53e8a2514f61dcc3c58b5f16561d1c6c38d8113de123c2ca8fe4840f081c5744ff18b26165446f4f778cea3f5a7acc60d1eed081e5408a1314fa277c1038f591fe216443318d5d11da1834304870d151e15bc3c28a9c91db23b442e4ff986862a227f8c87d0f0a1e2c7f84f59950623d453d89d3131a29f44bf82e107ba0e1c18e8f0306be3944180835d082603dc07d81c703960abc120897112da248c484807f0cca164431b894d08ae2392103c20714fa277c53d82e11fd62a0450989d315ca1644331894d0c763574387874f01ee03ec7ac4ff78ee62c6a103ca8311ea29f4512897f07ba0e1c18e84131ca20aec1038d811feb1dcc3c28b789fe729f44bf8d191ca13fc63308b451fdf36d45934fed8b222b9270ec59f11c9282e1ee832b1c39084e224849e836b2bac50581b5041f1ae457441b594161acc10789151ee22e445608b9316d22b747c183250d6e1aec5c382131bca2dfc4278a59036a297a109c2e115820c944288a5914be331c5218d25036a2dfc7f582130ee22e32109cac1167216cc2ee856f04261f4448688eb135a26ec24f84c30f7211c27f5c74d1fd316744f74fe7830e1c52109c2e1064a209c15b82b10f7224344d689011da20e4410982fe836b289c170874713de167c2ce8fe50ec21f8448888e5047a071c0da4fe583da07ac5d94a0b94162bda7f1c17b121a26b27efc6010ba53e1e70f884e9417083c57a8ac31ee23e1c5058a7d150625fc5128cbd11ea21346498fdf16413f863328fd694171d5c5054fdf870e0f7455e8f83063a2e0c2098e51040e36027eec84d15e53f5e2b4870c9417224c4478a0b07ba1f746a58f8316393e1e7b88f8707ba0e1c4498a7d150632f447a8fd70ee221347edcabd1f6e2e227ecc2bb08253f5e5bd8f9b156d3e1e7c38a7d197a21346498b209f0f3dc47c34f5d9eba17527eac48518d53f4e3cc8f189fa30e3c7e7c1cb05fd3f3610f821d035207ca107c915041e2bd2789c2bb140d083e2ff878b0ee61e1442e820f0d6631842448fcb16ea2b045c68b7f16723e0c2b78b870e8e1f343af8a29184a271451e8f13104e0d0c15d8b249f972ba47e4c6b915d53e0e7c18fc79cfa21f2107c20f15853dae2cf859d01f22eca476ca8906862b82107c2e10bfe217418d878b0ee61e142d08f6b16ea2b045c68b7f167215bc43e86611cfa1c347c18a0f14222e1c5128a430e8e1f343b08827040e083c4764f6b85c21dcc3c28f71141629f4540897f14263dac3308aeb0f161e147e2c70d15c615bc5784f95970215bc5984f8390fe09f413b87550f5e1ecc23e85571a893dfe27983cf12013db63b987851f6a))) (q (q (ReplayFast.packedGroup 6 0xc1284ec2e10726426c65b8a7d14f625fc535898d20223f446ee835f0cfe424c49a8900a1370b841c98907121a24ec84d8ddd0cfe1a044808c419fa2099c620897aa1370b845378a6912fe262c849835ea1332ad4170839316e20c947878a5914ae263462a835d11221e7c11a87cb0f5e2db284bc6771bba29a462a88930d861b14448839305c2262c1ae828f06be29bc4bf89df0c5e2fc44838bb1127603fc03d83050b7606ac81e509580f60c12849c2e120220c0403980fea12301ec840c3050b76071c81e4bf18b2a2fc283ac351036a301c83a908115d5423e513893ea11b1244689508b90ba18963c5862499671b4465950898a8a178a843c90d210b1f0c4804d138da2344c6765081954e0ffc83883230cee37745448a6914e6284c5378d1113be0b8484050838b1e3da42f25081a0fa1afc2c7870d0bc63dbc4a5507f95120ffc83ecf5915cd41d655383e307ca18bc83a8b71064a41ee4289079864a0b841c98a5914ae29ac663898d1bba402472890110602148c0e380730b6a240448288e5129624d44b4874d01fe41de1208362a0eb41c4839c32515e514ee387888f0e1a05d429d843f0886243413d894107a6046c0c350718cee37745398a1314d23154537897f13be0f8c1f282e1072639448088fd10602071c039846b207f1b0c81f446b921a11ac5d841b5836a2b0a837cf390e1941b656b87d315a541ae03b80cea0d324345d8900b20d240f46d7506980ee01bc235c90108d62382833c9cb1761419635f902e836b06d457550638fba2db2830cb6f0f9e2db20dac1b515e9417e8058d5d207b164c2ca88e0815301340544ff3837a095a7b4c3e51ed13e868268d669c13214452c8cc71fa240445308a1314ae315443581c7209a40f41f283e3111a333a0dacfa1036a3fcc435886f170e38245c883510f1634fc2d9887f1cee21f45f2827704fa2f1424387549c1321ac560883b064a214452c8cc71a7e2c946b381c510fa1d543308e089fe73fcc57b5035870e40d2820c58f16b5409e4f18d908417082c3b14ff39fe6409c8208abd1a7e3d32820d0271fe60c9418e8d3f1641409e69f9026999f41040c38cce842f0b844288a59198e0c0c03c80731fa240445308a1314ae315452f8963131a224444986c50d86416c819890d176223e44a08973120224dc805818701fe1c541b285690ada06bc00b82c1042d417607a8658a0b70a241498218a0b30a3c5e7491393de16f42278912a067214452c8c5d206541364288a5718aa224c36186c5112229646639011131a31740e382e1209a263462e81cb038e0b8433a900b1af624245d889ef0fca1fa41478913089e0d7417e85bca09b415482685930b72415e22789eea09b239c472893b122203fc1478364a07b214452c8cc72022295c62a8c5d111e224436286c307c640ce486891117622404805846b20aa2392813cff30c5e409c819903d0d8a1b0c8268b211d0e22344288a59198e40444c682e110fe21f41c2866106be0d7465a90558b2a01cc6d7446b8b2611ac2dc5053997a263a826c62f1fe6409c81e86c50d860f748198891209a41464c28a63209f2144579504d85c20f741c3862f20220c040398af310a229644c6835f196a0d72825c5b92093119c3aa503d8c5e40cc170889307ca0f8c1ee8b2110a229645308cc7142640447e88ccf208240f40c350419282250c486900b207f332c386503d80f20c0c0e39040a06729f465e903310a22c82819ca7d12fe3f4480882e1150623d453d898d07ba0e1c816841306be0d747288301055e06ac81e502785c218bc55e8aab07ba0e1c81388511122224c52c86c50d86331c4c6901106020d7c1ae807319693fce5538ff3063a34fc5704ff39a7e2a9c7f9903f20921acc35f888d06a221fc43e83851cee1a5c72883cb198e09dc4d087850f9640cc58f87cf0f5e2c72819cf0308260aec8195049954e40fc1a8887f070a39444bd904598aa3c7281fcd3f207e3c6c362835110fe21f473b86970796411482150478fa62c6a822c87f10fa1a5c1c2888d0d7e1acc3e58351208a331c4d08f0308260aec3c29032a08b21fc43e8697070a072c0e387cb05c218bc1a89011060201cc03c878520660aec3e787db082626844c6835f06ba30a607f8c29048140ce54e903316a9410643f887d070a198482050439fee1e143e98b1ea08301e4180898318d2284c6ae85c10e1e1c347f881810a32240281fcd3f207e0f94821503f8c5e2a0c47a8a7b131a29f481f8ae0a0732c743e78b1e9fe740e47f99040a07340e4820cd3f1d0d40e655390410d861b1469f8a7d12fe404453d898d0396071c170862f208a0f8c4888bb110fe0e14180807320724072822ca7d12fe404453d898d05c218bc43f838506020d7c03980ff126e2b8454188f508260abc5d85041954e223c53e897f1fa241041f2888f1a7e410e54188f5205a2b82820d0411a7e0ffa820c62f154e223c53e8a7b131a2a0c47a903f12fe4044170887f070a0c041af807300f203fc49d89351282061c5408a1311d219d4387503f92fe404417083dd070e104c728830106be0d7415782b5038e40f603980ff207724e449d896f048240e647290378b261d344a6503580f23c0c6688300a06716a430685f30be202b405581150cbe154c230850d2063003c814c24b0f5d409e54188f514f6) (ReplayFast.packedGroup 6 0x32d44498a7b14d64342801d0ef21f629a462a8cdd20062d3287dd0ef0b66434287ad0f5130a29d487ccddd0cce2ba287ac3dd07c60f9417083931ca23f4418081c715d2199c35c8ddd14d229cc4d48c55142643d46ee8a73142629a462a90f7a07e1c3c7abc90d024a3d5a87ad0cf00da43c2879c5a10bad43c635c903f0e1a2ec45e688e10a26167431b50b996ca35846388e13217143b6170839321da43bc59e86771bba29a44c58c5506ba22444498cb7051e1b1484d50ef8cce1ae46ee8d1d112543b68388ae4a1d741c459e8b4721d3199c873415382a6013407f50e79ac237723adc75b15ed43960ac814f0199438e0aa90a8a1bf011c025836313de0a3476e475b8eb62baa620c2e1072637742918c4121c2048c096835f060225fc4c7492d85c2377429190df21c204a40968ec9125a033a870c68311d227fa86fc1cb1fa209ac4af821ea1bb35841c982e11bba41d486dc12d21ab31c418050758a461a0c50090a700511d6e83a81b50eb6435455350d993023494261505985c2296452b8cc7131a3154728835d112209bc82c50d585c20e4c1a88c0715ca435418d83250646435c4498a7d14f625fc688898d06be0d74535862f05c20e4c1a88c071bba3b3c33d826715e62174229c4532145435e35f8af32146217286ad02321a5434681190d0a19b4334811c2e10726408a869c62f05c20e4c8698a6f14d225fc4c58c5506020d7c44980470d8a03fc49c891f196a01fa869c62f21a30b841c98ddd0cf63104866889314fa29ec540892f12fe26345098e5106020d7c1ae8bcd120223a40e380472152275c4b48921006600d40a9814b00fe09043db8713019a004c2b94453920223a44828935124242c403f80ff060a054c0e385e90bca114c47250239d9e29bc534897f1316408a867cecf175e3b2265ac6c30d8a0b841c990cd14de29a44bf898b18aa0c041af835d112201b465a50cd8d861b1417083931bba19ec6208bcd12122ec451990cd112229f453d897f131a42a41af50cd8fca1f6c3e24c4185c23102865cb47064a432642890c785c20e4c52c8a5714d6331c4c68c551bba3b3c1af88930cf61b14854475b8eb62a9a862ca7314261c3a7ebc67b1fad42ee49289431762061c85d50a58bd2178c02880a6a0ff0f741f183e5072641fc4288a5914ae29845358cc7131a31544988ddd1d9e394433d826f01522f34484888f176228cc852507f8726214452c8a5714c229ac6638c55142637747678e510cf609bc85f475ba0ea0d440da8c070eb641fc572832307fe3e2454450c3808a166c2f250bf979a41445d850bb8e2639e429b859b014e17a283fc1b506a2301c83a90730eb533360e583048eb71314317875b199a0e4c170897f06023b2472881c71fa225841f183e520fe29a4539898b18aa284c85e888f217642a4480836312d242fc48650bb911e0f741f183e505c20e4c33d903f0e1e1c3401c8bb1018a3ce44ae89772176407285ec3e307ca0b841c986c3217941fe1c982e112fe0c040368ec900d63f4472883e307ca377433d90a91202242485a890d14661b0c83f836313262a0c44790a59dca1f643e2507f92fe3b2433d890112d219840e38edd129a16647facae51cbe2b9a666c97f07260b84180862f199a29cc5098ff50cfa049438786bf20fd428e2ff861915253fd66668a73142629a462a898b12fe3f441ee83e307ca3fd4828c6c3207e332c33d8f630e253fd61c9897f1ca2071c17083011fa22584483803912222ec4490894712ba25dc47e8bcd203a01fc0c3867b00961c544a68f390ad21d1c160801720a133361c9897f1ca2071c17083011fa20f741f183e51bba3b3c33d90a912022f344748969128624840c3807f009624344a686c31dba0d8c4c8899314262a0c6664edd8f4609023adc62f131e29bc53e90c3130225ec4c189631262428c6ee867b07263b3c31780a9111e18bc3ad8ced0fb23fd23adc3e307ca241c5d8893b0eb502a61f183e505c21b0c35f8707120e2ec449d8929179a099c1b180ff01523b72851c62f218626044b1897b14de377433d86611d9e29f44c783dd07c60f9485290c52146223c3adcddd0cf60e4c76783e307ca0b845e68ee50396099c135836301fe014c000800312961d443ad8218a18b0f8c1f282e107261acc3618bb115ca2f34133836301ea3532861ca6f2171131626290c194de413e65e904ea17f1f8c12050bd97622f343de901ca1771f74160905183e60872262cddd1d9e198433d905112fe27046888cbd05c23f44474892107260c040358bcd07c60f944288b470b462ec436185d50bb2119c2418b350ac642ec0368013216a122c26250bb968e01fc54f804b008a18042f28b56a0a318bc82890b994fa263c6ee867b1d9e0f8c1f282e1072639447e890a9038e2f344848363176225c436182411dca223a857c3dd07c60f9485750b78906174a85ace511fa242ce0e38bbea163166c02685e4a15f214452c8cc71fa22f345d886c3214542b623e85d2a15707cc10c50a985c23f4418088e9008e24ec07f50a394fa283c4a190a31761429e6389008a14b29f4507893b126a241c4a086c32147332c0c38712a0eb41d457b5097829e1c3a83ac1b506a2301c83a909715d5428648489710481427e1708a6f14d225fc4a6898b06be0d740d987a70482008c0e580ff00e6)) (q (ReplayFast.packedGroup 6 0x41ba054c0a915e5084e17083871e060d7c4c689a081532bd411b832710a229646638a5f1486263435f86b90d6602a443582e1036a084c5598ab10d223b1c6a685fd01ea2ab428a86c30d8a0f8c1ee888d00722aac4bb88c515763d562b7882704d60af2109c237064e214452c8cc71ad2297c69286bf0d861b1435c86b3015216cc43581b5214e3d544488f5b1e82404c58b88c516c61f4c3ed8f3916be24446f289b91656004c264821309953d6e4c686b310d60b843488d4d01ea14527aad0a7064e214452c8cc714be349435c81b515d20c9c6b482e11d8e1a441ee86bf0d863d5458a90fb179a144410b4f5587c61b0c36285fd1c1243ec79c8bcd0a42405c5714ec78b461a442ea806b1b260c0211bc0a915ea08dc35c8ae9154e0c947cd8a59198e244c4c690a70d6619846a680f50d8621ac170905f0a29382657888c507fd244e1708ec6846f1ae40da8ae915ea168c35986911a9a195c07a8aa7064a3e6c52c8cc714c2284c4c690a70d861b142d9886b05c2404c11b85159b260d7a11bc6c30d8a0f8c483894715c20b844628af121fe0e44180806b0bb2149c10bcc6b110902a6575886b05c206d405482171126223c1f283e307ba08dc55f8ab3157a2abc55585910cc6231455d8d990fb243ec4e58d590a2908de435889307ba0f8c1f2888f1c120c8c11b8b49168e2cf45898bc7118a429c52c8a61168a331c50987d91ad243ec5e68f390cca1c3211bc86b11263ff411b8b650cf219d44894e0990d6224c1ee888f1c122d245a38b3d16260c944628b450fb2213c87d8a5914c2331c50990091e7619a47ad4f3b90d6224c1f183e5111e1f64483894707ba0b8483790f707220c02704c86b1126382433186790cea2d941928f9b197a42ba704c86b11260f741f183e5111e0b847048b8f16ca2c844628b891b321f6487d8ccf939614562c88f55141e28344ef894d13a616e431b844f0a2a13ca10bc6b90d8a1b0c5598b67167a2d947f390a71f36440410b8a6107c60f7487d8a13120e2c5c8058947118a061c5b18f390e2902a60da8f3b01522a9c435889307ba0f8c1f2888f199e0c8c8348b49168e2c4c5e390a7118a29645a28cc70fb235a4855ccf1176141a6191886b11260f741f183e5111e18bc17086790cea244c5c78b21118a2e246cc87d90fa62e0c5d88911126e402c4ad838f03960adc7e8898112f6258c4c5906906c603fc00090aaa0d31f2c881491380f20c8c435889307c60f9444782e1178e429c52c8c5d198e0c0c0e39069121233b43f18d7b1225333e435889307ba0f8c1f2888f05c2333c5a48b4716260c944628b450fb2213c4838a5914c2251c6638a13201241bc763c3911d8d41be0c38fa19e721c4a667c67915e621ac44983dd07c60f948538cce81532a9c35f86c30d8a1acc330886b05c23e8419180a916922d1c59d90a71f3616a452c90130cb2331c4c68b1301ea35a44628b4520be22441b287cb0f9e08d43d78b42a0bf43ec678c523179902a619186bf0d861b1435986610c5e21ac1708fe7171e2d5c2d4865901ea02a44489035164223145c487db1762402c1c78cf11fa102a633a867906461b0c43590fb20160e3c7e8897b1306262c49880a89f433e84572504d97623fee4b582409f4318bc57986c3214e402c87d82169e7718bc0da8fa115e62a9c5728f3b1c113e865538fa115ca18bc5798fe78d861b1483483e320993e86572862f15e644047f38217864a3e6c52c8cc710d63e8410b4fe7864a3e6c5308a13197a1b0c362886b07c60f741ff8af5118a24348578af1128215b47f34f3b90d6224c1ee83e307ca0c8c11b8b49168e2c4c5e390a7118a29645308b45198e284c6b4906e846f0c8c435889307ba0f8c1f2888f05c244245c78b21118a2e243ec90fb126e3cec1c781cb1fa23fec4bd8595207a262c11b8363004603fa79dc32300f202dc79d8a0f13be25fc82f910b838e0c0a884c86b178e41a45308a13207d35a617083911ad140d61709034a20f440c1ae504d80f20c8c43582e1178e2964663904d060541a603c832305c22f1c8538a5918ba331c18181c720d144161b19103846a1eba704c86b11260f741f183e5214e4404667cf9b14c2284c6674217864a21ac7048216a2030c944288bff2021429e19290a6a1ff3ce47f350fd872a099c1ae4f9f8fb63e7a87dc3e507c62ec286bcccb0a8a13220dac1b51585400e44983e307ca21e4386903f072a14745e747a58a4a160a3adc8e9128e05340c341b5836a2bda29dc4e70c6d06d6553875b036a14ec3d28aea939f29ac6ee47a586a2301c8778ae88a772bac8018323063a0c9418d875b06a206d460387a521ae2ba43338ddd14e6284c5348c5507c60f941eb887306a214ec1ff47a587c60f941eb8351180e21cc75e8ddd14de29a453989a918aa284c57486b9111e1e9429d8b128f4b1ae44ef83e505c216444a686370c7615043d2845701ee16e4387870d0a32273a75ec6771d79400e553900315d543d65ae8351180e2dc46b0839305c2377442890ed94b2295c4c68c5506be18c444950df96e231c45b88d61072639440e382e106023f445b88b5d07c60f946ee85230ce62f344848bb112e228cc3668c6d218e42d47f587c50fb23e1a863c98d21bd400e3ad8351036a301c87a90ef218e21445b290ef204643b42d99003152a) (ReplayFast.packedGroup 6 0xc8c43582e1219e0e4c3bf8ddd14de29a44bf898b0602309c7e881c70d7221ac85e477f90d60b8419190cf0d863632229c1c7217908de1078453046e29ec53590f8846f2954435888f0fa61f6444983e307ca3664054820f08a606d411b840707263e3c5378a6914e625fc4c58a130efe43ec4b5870f210a417a3bfcf8f14e6284c1f183e50cce1dfc4838b2b128e33327c7c86b1bba3b3c6c6c67b199f1f0c7ce4a55836a02a44658af0846f232c1c9886b05c20c8c8678ccf1b1a29f453d897f1a2229ac1808ddd00d601b4330867b1cbe295485a8599046e25326c6c86b1126223c6cc87d91b193df66da8dc71bb936361f183e510d60b8419190cf1b1a25fc7e88f391efa199c7b6cddd1b8e1c32667c86b05c20c8c867839316c6199c8778ddd07ca0f8c5378a6914e625fc4d48c5514260c046138fd100da071c8784453815206d44658407041e3e3c81a8a7d14f629fc540897f1a222894535898d1486284c578886b07261f0c3db8ddd0cf6198476785a30c5e16cc1708ccf21a20d7c1ae84530baa01ac18282090422071c7b687d30eca1d8441387490ace15bc48289b911ca42c424d4f6d8b4619842ea806b060a071c8508f6d104d42863ed90a0999f21ac1c987c30b463774330867b1d9e0b841f283e32176428c2ea8f3900d60c041828211104e1f6466750bb87c60f945e690baa127343c4de508580460b84092811d060a40ee1b181c70481333e6ee8ecf199d40d643588cb15e2223c7fec7d31f571dcc576477f8efe2bb27c7c62f015206d446585b3041e0e4c43582e10646433c7c78a7d14f625fc535898d184e0c047e88ddd21a2071c035806d0cc219ec1f283e31cbe42a4480836312d23b7412089ef0f6e2d542cc90b49f1f02a410781b5119618bc435888f11262bc46cc87d91efa25fc6c64f7d8646309c0e38fd107260b8418083e307ca21ac86790fb1e72084c80e867b1efa26426c6c3e307ca21ac1708323219e29bc6ee8ccf921a19ec84242af863e40d2107caa7015206d410782af15e930a62c785e2893f004c24f42af90d60b8446088bd055e30a466783dd070e0c7415d8413134626844cf897f131a31541808e511fa20d7c4498891196e047c0e381570d721f6c6a7c7cf203a2ec2667cb13162e1ae43318ccf1502284c6da8faa999f198c35c886b05c2224c4478d9907ca0f8c7fe87d9199e2ec2614c86b05c22d145b18b1f1b1a1ae42c8866307ba0e1c53d898d13a60d746a78637046a3e3c5c042af8c5e30a453e8a7b1506263447a82af21962b82157c97f10d60b845a28b1f07ba0e1c18e902d08260c04728835f06ba3f441578047038e40ec8494c298c5e21ac1708af121721b1457083dd070e0c7415d889108261f6c3e789a3134225fc4c68fd1060239441af835d008e047c0e38c28a17321ac78d4ccd8ade1c4c8848186893f405c2648469093d083e666820f15e9084e1918d691fa22f32107c5b3015206d446088bd0426083c53e8a7b150625fc47a90b92192432e1ee8fb7870e3eda864c8c115c142e64c6886b05c22d8c58f83dd070e0c7420a8413060239441af835d1fa2060c1578047038e01fc48d896911be3fac120420f90d642e41ee820f112542e60da80a9118221ac1a88b1721331ae478e4d8d90d62d8c6c68b1ea0ff0f744494213836a02a44608213150623d48868ae0a0d305ec5e74213864622f446083ff10d60b844498891196e1ae43628b1716c60e1c88682130fb6268c483897f127635a4180806d01fd333657a8ccd0c5e02a42d9886b036a23048348fb1112141a60da80a9118218bc2d9886b06a21f2c834907f1f633ec4570507f8b461a444498cdd0d66428c32b8d4d0baa174c293845d1e7602440438b95022a00f400790291ca941a60da80a911822b84348862f0b6621ac7d88213112603d43598d4c999b02a40da8ccd15e941666da8b36999b23041ff438f85c20e3c6664e8790d63a1a787d0690cad02a60548af2898b238487d40a9815221ac2628ab5064a41fc3179059167e3c3c84c83e507c641e283fc86b21be43d282cc5b3064a18bc86e44c59e8e30bc05484c520b243a4559505990d618bc83f8893196e1b14428886b20460e4c52c8a6b1bba19ec82c44c58152432443590b9098a43bc86550c98cee439a838cc8d1bb9131643590eb20e2131285cc0a910d6445c35c90d321724322869c5b310d6131481185b310d6131486951178b6621ac44984c521d242e288ac75513fa1eca889c67900f63642054c0a91e962bca888c90914661f1a881c6692205443e5e689011762237c3ec84eb0a913d86387870d029a061c2b68f60a21b0f74781c3871e053ec6435831d1f6144262b78db502521c4a054c0a915d5440e07b863a815302a4579510193a61902054c0a915e942be00984c6815302a4553506982d6197280acf392029417e0c39013920e251a7f3c7130a361c3a763c01321ad382605088e10b3227bc11bc4550bc502a643580a9112606d47638e09064a213c52c8a61198e284c80482369eb713943d64ec7836a3b1c1928bc714b2331c6b48a611426429c435888f11261f641f183e51e7243ec678870c9e7704d402c8096846f21ac44787d911260f741f183e5046d3b1e4358e0911251456435889307ba0f8c1f282e10722244c87b8300846f3cec4838913128e)))) (q (q (q (ReplayFast.packedGroup 6 0x448c4d189a1133e25fc4c68c551ca20c047e8835f226a22440e3811f1a9d133e466819d0e7e1d0c29684cf0a9a16128a7c86b176243ec878514d8b461a1c2ea5145922e1b528a0d1412289452e009858f00f20c8c17089df125e25fc4a685bd01960c0c6b48fd108da113c05090b2a29311842a984b0a28b451457851478e7e1d142a78584a28b2b84665c31d19953d7634d85a11eb9450e5128d1122394506147903b227b44f457a513f892a2c9a89ec8cd1a8d44ee4478d990fa62dda147c28f154d449e4ea85709fb71b943708040851f3f6c893886b05c20a3a107c20f224544e603c8d3ca26f34fc574513590d60f8c899c7db112144c64e28982a25f295c62a8f18a25b1a6c895c5a10ba94496345887ca12b087c10d828505813f6e57a89f92075282e2b8802913b10e46170839121290a3e505828f224a2c841ee8fdaa24b213c53188f507fe4492894c9071762281436a8591179a11b433585b8836b055c0da428fa24e21ac1708b89163e0f741c3884f14b2295c663898d18aa3f446b3830106be0d7465b8891038e055c023811f051e00e44838bb111c225c449d82411fd603fa505d12710d60d445058ccb1642213c722d04514ad332e43583dd22463ef44494a0b90d62e245058b1e8ad7332c2a184c8842735a40098fd110d61b4c368912911221f6c4838bb1128e084c0c5856b1c8a0332894cf9d0ad6148480b5127864a0c745905125a2462b827edcfdb070e083e4d189a1133e25fc4c68c551fa239441af820f06b9448e1c38fd8a24301e42de511f8c1e1a1c2d190b69fb72c841c38fdaa23b125488dc75f107e178a878c7db056243c288cc7c321fe445e3e08900a1ff19f41cb8878a0d315bc6da8fd70e2619f483450f985120a4c10e50f7921a24444b9895b1f9a09ac16050f5843a086c13482c08fd70f8c1f288eb1f3a28ec3df87eaa1e3380c44850ef8652061420c50eb8e9607ac3b050e99e76176281dd03b1585438e3a687c4a1bf43146ee50dd891a178a86bc4950985434e47e8904a1a3061403f50938ade12542f190930985433e38681510e293b5e76b875510521e1c5d58486a19b16442dc50c98e9a239285ec48d0efd42ee0c1812d0e1d428e241909ea14301ac2ec509f8b4217f42e950838c021752837c287043941462d186910ba940ee0548af6a027404c0c44edd83663b72811c97f060102a60548aea9ff70b841c984530cfe1a047ce838f00e6420a65ac90912e20e4c1708cb4999f21ac4bd898518aa29d44478ddd0fb2122e33f8681199d08de29190e0842b0f8c1f2839305c20c8c1098ec9184e0c0487d90e1120a071c036856511ca122c887420f996e22440e38157051e06d65d887cf1ff502a6553820f072602a443582e1036a08dc10a90ef15ca19dc6ee8a69131631541af8893196e22440ab900585c229a44c5835d051e0d7c537897f0072241c5d889711276427c2ca903d01fe071c84a4fb18eaa1e2c2434faf975e377210ac21507fd114e1918d52842b232c10a84530e222b9457882e107263774537897f13be1b0c87d90810f8637741f2807b0d860f8c483894714e6284c1ee90fe8a2b2ebc180445390d60b8419190cf0d720e4c28a8ddd14de29a44bf898b184e0c047e884528a2b21ac1708323219e1b0c33d8677199e2d1210acfaf0a2a3ec45398a1310d629a462a8a6f12fe0f741f183e5042a0e3c87b87118cee2b9210acfb114e6284c4358a6918aa223c170839314de25fc4c589c113be408c388903b004a01ec1828215038e4144802903f21f540164ef89af207a253480285bea0a321ac86b85bb207a43ea81dc86b07ba0f8c1f29051202b417c387471190d6223c1ee83e307ca2d146cc87d921f6241c4b58947202a421440f8710a04719f481145159f6229cc5098a6918aa29bc4bf8fd107260b844bf83010a2a21ac44783dd07c60f9487b90238cf619dc7ce87d916893ec61ee83e307ca21ac6ee8ecf0cf619dc5a287c31f3a23a43ec8947111e2a04509906e9f5f0f8c1f2839310d60b8419190cf1f5e29bc5348a7312fe262c4d48c551426309c1808fd1111e071c03c806d168a36643ec90fb1f3a407433890f09f5f21ac1708323219e0f8c1c98ddd0cf619dc3338b450f6e1f0c7ce89090fb225c44478a7d14f625fc4c68cb5984e438c81d4237841e0e4c43582e10b6608dc7d886b90d8a0ffc65a90a1204643445378a6912fe262c1808faf06bd428618e8ae0a06b16842d18f40996b21ac1708323219e1ae465a4fb18b6621ac1ff90ef1f62224a71dc7e7092638ec6764ccd8906175a3bfc5990bc508de054820f036a08dc35c877f15d129563e082128eff232c2d1877f14aa2bc436186c50d720e4c43582e1199a37745378a6912fe262c62a835f06ba22443ed87cf0072241c4b8893b1f1e03fc011811f0482071c1824f8f8002011c1c78240999b1afc85186c30d8a0e4c43582e10cc219ec33e87050baa01ac666889114fa29fc4bf8a4306020c146c6c211104d33363ed908694ab1afc85185a30d861acc1a88af10f8625bc08d87b715ce318460b8a8915de02b4055878b0ee6045464e865f0a1212ca4b7c7c11f391dfe36286b911960e4c43582e10646433c578877f219a29bc534897f13160c046138fd106be0d7403681c701fe24ec4b78c5511221f6c3e782408eff) (ReplayFast.packedGroup 6 0x23347fb41f387c60f941c9886b05c207cc5378a6912fe262c4d48c55184e0c047e8888f1b32071c3ec8bb112d609041b1811f008e2f3480e88e10ce23dac29d41f390d60e4c3db87c11bba19843e183e305c225bc7ce88e9120a24243ec892112b625c44478a7d14f629fc4b0897f1a2226346138301196a071c03590c70cda239403f859d09d6253422a87490a9207cc412821d0176179c7fa50078726377443587c30f6e25bc3e083e31ff6333c3ec8cb5200e223a4b7c3e307ca21ac1708913024626044bd8963131631541b1888f0fb2208482681c7035e086210ac20f207625bc10a500d80f63e725d7cbaf0ea118c636786cd072621ac1708ddd0f8618c4338867306be2f344c98bb1150644d27b4c39310d60b8484e90a9201a44d26c6c39310d60b844c58c5506be44d465b8157213525be4b78f6915e50e467ce8d8d072141ce87d82e121223e72012c93705c2009428c85bf00e6407407f81b306c540063db8b829ed30e4c43582e1064a213c52c8a5714d6331c4c68c551bba1f0c17f913512261f043db81c71ed20d7c876815721513da648982e1072621ac4808cb512d218c483b496f872621ac170870317120c947cd90a714b2295c5358cc7131a31546ee89130a46242451987c508ae1e7e1ae879f1121115e52c8a6b1bba21ac2918cc7064a244c1f283e31f3a1b3483c9074842b083c1c9886b05c240ec381821515e225bc22b889314fa29ec4b0897f1a2229ac4c68ddd0f860d741af87c10f6e048c5e68901124a24d48788323153e181c3098b57168e40044f5c153205d115e4b7845706462a7c30e86070c262cd45ab8b4709cf163c1c78a7d14f6344453585e309221d421c7cccf0b1e21ac4478d990fa61f641c7875100e629bc7b489ea88af25bc435845709ce183c2fd8613166a2d5c54f801320e61f642b28491111e316c2645073a0e643ea273c39305c22d1c273845316ae181c54f50738c2644124b7c86b064a213c22b8a5718aa224c4b7888e842b083c1c9886b05c240ec3818af1042a443c4498a7d14f625844bf8a6b131a37743e1835d06be1f043db907321e3048c170839310d6309c18081c7179a240447489d712d224841208033006e0ac4878828b215215c410e866d002641c2887d07307c60e4c43582e108ae0c047e8806b221e29f453d8cbd14d626344278ddd16ae198448987c10f6e32d4336912b168d443e22b886b111e25bc579510594aa2a7a4b7c7d91fa2213c52c8a6b1bba244c4b74215a076083c10a8af0a00334442cb80f901f6253405381b30bd6115446f4751891637721c7d0fb072621ac170838f060a071c7fd8ddd14de277c4a685bf089e1d427fdc6810cfe3e7210ad0730429264633886731f3908561c9886b05c2115c1808fd1042a139c4498a7d14f6344465e8a6b131a213c6ee835f168e1a0433f85b50cda24042f2893502a5139e4c8859709ce29f453d8cbd14d6213c6ee866d168d139e435888f0fb2309c0e38fd105c20e4c18090fb1ff6213c5a3901100e619b47ce88e11bba139c53489a90c6d3fee435888f0fb243ec4b587d31b320f8c1f282e107260c0452c8a5f14d627bc6ee875108aa244c338881f218e443a4c8c3e31fa221ac4c88a7d14f632f4535898d109e37745a386810cfe1edc65a499190d6223c3ec8d9907c60f9461381c71fa20b841c9830121f626444f48a59109e2d1c8088ffb203a37746a9c99314e926461708393060229ac4c68ddd1226407222bc39310d60b844bd89851316315453a8a631126223c6cc8ddd0f86213c3e587d917061f047ce8123220908561c9886b05c21c0c180806b229a08544498a7d14f632f4535898d109e37741ae835f16ca198448986710f6e08d407d86330baa176c5c190b5129a169424287490f661ebc5bd88050a1508561708393060201ac61381c71fa216cc435845714fa29ec53f8cbd14d6213c6ee8b650cc2244c33885db120223a4241896912422cd4863821500fd115e1f18c27038e3f441708393060216cc435888f1b321f4c3ec90011aa6165c87d891d12d609048388363131e26444a689ab0ea2115c320507181f603dc03f4d53984e071c7e882e107260c045b28d53109e244c838500190d6223c3ec8d9907c60f9461381c71fa20b841c983011d9201b46a98597200229a44d489111f3a2394338853aa0030b8476487d91fa237743388f9c9aa70f8c1f2886b16ca213c87d8a59131a40723f5c597064a21ac4278a5914ae29ac6878c551bba178c447812d0ce2125424887ea841f083c5534d4f98d22112668c2b3082531ce0ce873e8f4f0c7c6a9428f8b1e2aba107c28f10d60b8481d9141227a1e9c5c58b2307ba0e1c18e820e8f4f0b8445f8af10f4e187c3088605224a353c58a8b3b15260e1c18e8f5d19a2114a3d3caf1117e44944d287a7198e26846398f5d87ba448a639c8bf0ee644944d287a712f6315443590011635269618d885c8f4f353c8a886cf0d9a3f44359886b05c21dcc4d28c730b222b841ee8387224639444d189a1133e071c4a6898d18aa0d7489a88910f4e4132639c86b16262d041ee91230fa631cc4cf49a5917e1dcc170869b0e7615847ae8b1516a20f7415d91230fa638044d24f5d917e3d728a8c86b162e0f748918773133e346c5af4d4f90d60b8436986d10d922c5c1ee8387063a)) (q (ReplayFast.packedGroup 6 0x1e7e191886b168e2c9c009885114b2297c52b845714d6349462a888f1bba24b476389908ea31634467839310d60b848a685d50cc21a7434c8ddd006229bc53482d1197a262c62a844104fe1cc411a883706c61f2c427888f0c6a2d92109c20f2076084c57a83ff1192351a2efce7b10f914ee366888e8427083c81d853b15e6084c2ef8af48c6315fc3a245df91860b8419283dd10d60d44654869f0d1605146358b170796164413b827d109e29642ef8b1d0eaa1ecc3d7855708ba35122efc9ef0e8e1dc458d44e989d22f3a2a4c5910c75151602b80968a772b94107903b15ea139e4618c3a897b15fc018448b85a220da235c86b0b2e17942f18e090a8a43ea109c21315e90e464619124842b0b0410c4213918621fa107c025154d07ce03c8bc717fe0c020dac1ab04ca09020d9c7d9092237ca01ac1ad03990096107903b042a07cc5788025006a0c7419181b5072621ac170821314de29a44c58c5506ba0d7c89a8891196e055c3e79005176216444b5894d03661f0c1204213806a0c7419181b5072621ac17087031bba1f0c318867f0d021edc4748029179a240449d89d904261b4c368858f17621f6c158913514fa29ec53f8a25129a2634521835d06be152414580ff000624644138765092a15c2109c4e715c106d64358703042629ec4488a89036a2b92109c39310d60b84535898d1bba1f0c318835f0f82084609190e0836b133c821403584220e4c43582e1006a06d41088391133e25ec7ae8212872337743368d8c842708446ee86810cfe0e4c33682e108a63da443581570da60d7c4c98a831122139c821403590d600d401b86cd213908461c9886b05c21c0c1088213036b29bc534897f131631546138fd106ba0d7c89a8891038e06d2109c86b0c623102108c86b0d9a32dc68e8c40804b2bc40f9839305c21c0c012861f0c22181430d821106462a44109875121f629bc4ef897f09161f0c84087c120190846170839307ba08441098baf07c60f941c982e12022309c1808fd1038e01cc7fd875119be11aa109c6d10a8614e46a08a930026114c89884c884232a4459d8b270d92004c4968a6f14d224bc4bf89c118aa084a012c1f315e208441c984bd14de25fc534898b14e614ec19183e310d62a243e087c30f6e177c01286cd21f63e744b5807b210a03dc09840258e0614ec25e8a6f14e2290c534898b0f861f044bf8323111a1e7c368802507211e7e27383fe8bbf1acc2ef402587ca0f8c4758a0912220b841c9897f091643ec4ef886b0daa163c4a6879f0a3200942df90370e9e01cc472479f8726122c3e19072804b009c012453b87c621ac25e8a6f14d225fc4c590111fa21f043db8f9d0d9a32d225ec6b31bba1d44330866d0da20ffc4668c73119a1cfc0ca8ae915ce33142d48d491091084657881f3097a0c8c44686b307260b845448ae50f3e29bc5388a6912fe290c62a853b0d922ba48a6868700d60c1410888270ac20ffc466873a8f3f1acc6ee85df8cc20ffc4668c72897b07cc4468af107260b8457284bd14de29a44bf8c55060201ac8a68ae90d9a1b2487d8a550a773a1c273ca89119a41f225ecae507c61acc1c9886b05c21c0c6ee87c30cc21f043db838f0236244c0968129024625ec4c1898b12620d8c25e86d121f625ac12081a70366252c2c685df0baa174c0648a89010e11f400744cf919a3e2225ecae71cbe305c6308057012e133c1ff438fa1c21b347ce420990d6263c53e879e83e70e4c43582e103e6187c30886050c3608241c7889314fa29ec4bf8d1114d626346ee87c306ba0d7c3e087b7024623a449d84bd06462a44549866d13d512f61708393024624244b88905184e0c040e38047048200cc85488e50cda18cc59d90dd164d0e3e1c7832315222a4c2738a8e871f0b841c984bd14de29a44bf8c5515ca114c1c78a92897b0e4c3db87c10f8637744b784bd1bba19b480344eb926627c225ec86b15222c9c4828f9d002626c43ec8565111e316c7684209872621ac1708a9d168a2d54599832308a6163c8a58013130225ec4a58a7d12c6343c449888f0bc60f941f183dd0eb2151487b41f3872621ac170870315e207cc4498a7d14f629fc4ef897f144a29ac4c68a431bba1f0c1ae835f0f821edc09188e912122f344808209127625c44eb84eb0cda14ec2a482411fe200cc3ed828b129a03fc001807312321d948a78571097a16f22a4c97f038e06cc18285b5129914ee01a80371f1e03fa275cccb02462404512886b05c21c0c27590e10fa643ac29d420992fe0b841c98301184e071c09189610e0623a44848bcd124225c44eb8241006600dc3ed82b1051642a43369071104e0874009857083e72bc4104886b14d2315444787d303e6332c275420983e60f8c665839310d60b846ee87c30f821edc10486731322242448087d912e2223c2758a7d14f628944c690eb04820d8c29dc0fb0c66237c3a4894c84130e4c3db87c10f8637740f983e307ca14ec3408ffb199e23a4484893b12e221ac3ec888f14fe290c53d898d14fa289466582e109d643ac120836301fe01cc182820904221d9429b88268a77332c43582e10e064384096812309d61f4c4478a7d14f625fc512898d060a43ac1b1853b209913ae19184eb11d914ee1088209199621ac3ec888f14fa29fc5128a43104e14dc3b289a509d7) (ReplayFast.packedGroup 6 0x22828d1c167022d46863648d98a33f1254684c5970d6a178a1f5cd0907d546763688ceca33710fc21d883311a1465e2cb9196a3331f7471a51978d9217928cac185019121d641d88751bf9464633b9190a32705f45e75191a282210c6ae518f87c22f3a8c6c8690d92224a8c5c8ab114546262cb86b50bc9461e33b8d9ea30b195c8c1c55d0f59460640486f1114d45fe0a78151112545f64538829114545ee4308878a2f3065439e5175852245d28bbc1b103520bfa8bac285082545ce2348bbea2e3209420d516f876e0c5a8b6c861149945ae336886310f145a62c8866d0b75459e15d91658ade209a7e7c3991f9d458e1cc82ff04d309a4209405580e601528b0c7f511b543ce30090f2a2bf19dc81b515da1a600528adc5430ebd45664d08a6b1aa9455e1548402a2ab094c1fb8382a24b22fc8925153873a104a859c1cb21653ece1cd8fb29977214465d8414a2a31b4424885e2a29f1f3c71a514d94ae343c52f8d25092a356c26186b30ac21cea8a5c893196e45128a0c39d00f219dc180898312fe31a453785bb1076355289ec793068d278e03c89e31abd44c642e878d068d44ae2a985f8a24707f43b751198fc62432887c04701f9368e6d185e6a20b231443f50f78d2243c62d185d8a1db1ae443488930c760f5c07a837c932b23a44ca441d862a107418b50a78b22429a610c3431841439e3609096874f23a44ca83a6a1bb1bcc32b50c78dd2228a854c8652231429e03c8bfea13b252c52b509b87560dea848c29d05ad40b61ed902ca11b21ac1f28ecaa10b16442dd4ce38fb2338a840c8c710fd41f620c8127082541ee28c851b1b3d41e683b8415025204946c85077825e04ac6c84d939b26104a83ac36d04ad06ce36881b2a0e70fc445d90718dba228a758ceb11b5d413612987ae9bef21ac6fb503790be355280ec19d088540460b8816b06fd40360c28415134632f46d650078c0a40164668cc89ff7278c2e04ff7868a21724c0c495002601e42c7898112f6260c6928d0f18d224c42648d5b0b7634f42b086b30cc205d47fac74110ae1cf27e8c0f301de05840d14dfb8b1e37ea7e3ccd71b693e8e0c289dd1abd3e3e01f83fa9ed70fc445a88a29ed31d8c0518fe49ebb252c5344f43918221f2763c7471c4138262aa865c9be705940d14d8d8d7e3d0a6b4c5fb2255351e04983129a8b33e42644d41892e12645d94d31878e0f240184c2390fe21f41e383c91845333e1dc8fc6999716447e04cb584fa04dc1ea4ca786fa09dc1c1428b851606bc11f4c638576209a62dc84105fd31060b2819e98772f344b54bff872619b45e4c30118c616ea5d7c33519fd295637a89f1901a229a4d2c8b51eb1264e45d8ed492df059c058496b8a861fae0ae8bb08f3f166424685e68ad701b41728300898b17542eb8145194d11ae3a38bc888af1d4c298438f88fe427a109c213041e40ec2358af307c60f9440e886b1f3613144c98f9b14b2331c1928a6b1bba244c17083930602429c381856b071e181c3098b3b164e41d422b87ea871f15ac7cd8a5914d637741c98523198e0c9448982e10602429c3818a91151e17ec1c790750fd62a4a2b5c61d0c1e2a42262c39305c20c9438181f30f0e15aa235caf304261e7c19289a5041e40ec109846b098a00845728d61064a0d4443983cd18e237741c985230cc20c94467881d05c21c0c7e88301122601ac3b885d5229a16842d3884f14ae31544b7896b033a1cfc53680ea934b083c81d8351042621cc23583cd119e0e4c1ee83e307ca0b843818323134a07cc03c845312f6260c4c28d0f126229d46ee84c50cc219b43408b3516ca34f40ba818b0e7e250435986d9121a2d5c2488c28934b269457949eb8d9a33b24d2c20f2076084c38184c50ad5264e52c8a6b1bba19b483c446b88d6264c579479f864a1e7a4c9c32504261e7e1f183e50f3e19b4873479f864a21ac83d44c58f0e083a235c213041e40ec26283dd0e0611ac5908b130c26183c2b58a8c88d70e4c1eb881d05c21c0c467846b15ca264c57986130c1e17ec7cd90a7151e2a4c52c845714d6331c6ee830112261fac83a446b90d60b843818323134a2d1c7cd90a708ae296452b879f14d6331c6878c550c0637746b48c27111e2cec83a81c708d52696381860f0ad62bca4cfc59911c115ae19183e307ca21ac7cd90a714b2297c52b8a6b198e349462a8ddd1ad2148c3b8896f0026267c447856b1f3629645358ddd0a46429c7ce499f9d8e2f3a4b7c86b165e3e741c78cec898b0ffc107903b119e084c1eb84c515ca1e1c571899315e6214c52c8a6b198e3774330896e93270c6c192843f033a2a7a4b7c2e107260f5c467881d060201ac8a685d50b4225ac0ce8441106a1d124b5ca9f152a2a4c36487ea925f0b44496c69d0d3200c2262c4c5130a298c7d149198af634c23a8c5f50ab233ba262d03b041e233c05b832304260e4c1eb82e10e063b246138fd1060207140e3806b00da1e1c3cf914d0ea21dc426285d50d3a1a6401882d1069a10f2476c55b19dd13163cf832310d616842628a6914ae37744278523166a2dec5ab908d1f391316191886b05c2343c62a894b11da004c49684c5123124b64358b5716a2213c3a4845711c233b487d44c58d92178c2468491098924661918b651ac224b2476cb2b165e2ca43a48c330989))) (q (q (ReplayFast.packedGroup 6 0x217c4348b66a64f2d944348b90a64b1ecc3d682a304ad4c8e1508256a35f1a548d75321918234fa917ca2714fe28a44bc87d30d7e48bc6ad531f8d7e37d298ec55308c2142a98dc00d0a0a096298cc50100621a340828658a62f0bcc0075315901e229a96ac16725a94c4e068813b033d4c460b881690cb14c3e12687aea61b12942f8530b8fba2b52984c38d22d54c1e15c8412a60b06743a153038f6e2b52887c63f0c6e055c88753018ffe227a97fc2c9106d4bf61fa8e5ca5f70b4422252f994de277c6cf52f782da01a23d2c54b0f494bd63d5865ea5e7065402052f18b0a1cea977c1950e7d4bb681d8ac4a5d705f479c52e98c0a17c2973c27d06f54b9636d8040a5c7347483f52e198aa26a4449888f0c6e0a542a08d50a5bf14a428652dd863a2a9a96dc16d07f54b6632f86570272045296bc02b0d614b5602f81149edf228c7b7889e9d7b3af459f866d16b94b4e2a585250b0d4b468478dbe93bb06144ee8d5ca32b01e418f9194a59f0a843d752cd8dea4b2e404889ea4af202c4505227855220527b7c16d1829363641f8f6e84270be41094025840a00925ffc59117fd204e2038d8c83e70c9c0f9420f9112083a054c2f9015120462d092568d57204401f88128d4f1a9c01686aaa17f217c85f4213840a084a012c88900492ffe1708bfe841f0be410750fd90ca43f2054c88901513eb64338fac89ef13dc91350a785c2429a83fc86b20fd450618f91409f9f0c747e750ff90ca43fa881c87122053fae4368feaa59315747934d878e8e361a4f5c86913d54b1e401876ea25b17ec8964edd84ce3b727f9c29f1fe54a0e2a99282a0eb070483a51bb837246ea4b7c05f12dd4b165bb92c38f6e2de295fc67710aa296462e8a6b257d4b060f28754a57f21e441d85b8a57b0ec444152bb9072223a95cc06b06254ade00481db1ce94ad622f85a1090d4ace35f84950986446c4de52b185e62122957cc3b09854ab62498bb0a55705f46b852a99e1612546b752a78b422122952c8790e1e09c48fed17f23f94a8e17f830705ca01fa036c06d06054a068999280a5430c841ce8c7b1aa94a7e0098329043d118e231850aa53b1afc6cc529b8012025a94cc6c319614a5e3618ceca52b024c949c33906294a460f0833306213a3e0df81fc932b22d47c443a9932a0ea2625ce8f00290afe2d48c4a850f105420d8287057d28ee1f888a08fe328ec3f8528f87622212946c00b012d4a2e7ac80b0a513373c448528784d609c420d52858a46147438a5191863e4642941c46109654a063ed8826a4ff04a420a527d8c26374293dc5970d92356a93cc6730ce22f3293bc89324eb05642f2527398ba34aa938c58f1bf949be1d0926d8d0221e2935c67f08da16e2934c0f301e2015c04e51d585664752933c6e30e79499604f80eaa4c71d541148796a4c33d6c31b525f892a3da44de525d93fa3ec2844c079060d151e2a390889967343c62a8cb297ef16c45fb525b83b60c5a686c0130652343292cccdf22d1495e42385ad24ab026418b5253873e104a928c5090cad493e15d841aa49b315c71a524b92820622924d1710e2533ce19381f300f233ca7dfc5911f7d491e0bd870e882f208420b524584d6104a921c8ad110149064108d9294432884785523f82260e0291ec20304651e7652c8a5713a6315431b879d111d48ee043862aa473289c53f8e4e9c47163c71152378226197291acd0f1ab548ce5098db497f7018c5fd52318cc236ba0f4c2b103d20872885c2e3221548be41d888ea45b03c40798057016948ae04985d4a4532104181495d807207c64ae81f0a44f11ec3d6855b08c948961768ae124470e3456f5221876e0bb41bd51e190c2317441d86770b7201ec8f0521f950623d4209521d8286350c90dc00b013148661768311242f0ecc1da8030947723ac51d521587ee202c453521384a60dec15487aea42305c4020520f82220102899c2872265483643c87c1072e24027b4cc251a1e446c2f185e90fce20fc2cc859b1ed1446e6128d0f223538762d085ff0ba516762ce8e1ca4170bb46a352098266045a903c87d1cf648161dc887e9eeb190431b815502463dd2901c5810c1e1cea900c489092a2b9c2fd8c60a3ff063401851fd9fae1c343878563024e2f3a8fdcaef23f31edc57851f780821bdc8fac3f5114547ce45791f1901e47be1f988a0a3db43fc33d87c311c547ae0b780b0a3d31a1c6b451e79ac221e4383c7071975479617782f1001d0a264488cb722fe0a245d851e38b02233c3a24875998e29ac1908d55073a20f44308c7b10ea3ecc8f0c26f0a42477e0148a350f8938262d18e091a99477603d91db19ea36428d8c56d0cea46c28edc1830cf21c3a04dc05d013547660a08096a3af136c6a151d585722f3a3bfc4490efd474e4428385083547460a2813906fd473e3e68fb8a39b21a4364888ea397185c04b51c99182324a8e3c5270a1541d613b9074a01b0cb480651c5826e04528e1c25f04fd470624285d8a37f362c4d391bd878e39f22e6c1430d5217442e684e2a37709d412b51b9827611028dbc13f034146d609c8116a20b0f048824e33866638ca3f5c5390fd546ce36983e1112946c635f870ca35f34c443f51ad8bce150c2f251ab83da416c3b04d219a4216f27d7cfaf184d46a6403904ca34f200c45051a59156) (ReplayFast.packedGroup 6 0x217ca30c89314fa32f44269449a0022e22a1ad3d907ae119ca24945928b6136c26684d70eea517428392b10b1a50d4533ca6717162e4c5c78b59170a2dcc4268c572539299e9d794612002213452c8a5718ba3154a31885f1e123374533546396ea461c5a55461968a2e245b7945f8cee37f2a2ece4d0d56157aa2dd4590ea64f64179800d090e50ec2938e4d0cb61aac1bb876b038551661798e9aa8af070c3c78200a86b1cec39e842d286951565ab86bf16e1514e167827ea8a334a4449544f910a21f41d888d8a89b0c4418b83390131512e6fe9000a7b30bcc01f800d0de251249ec878b0ea61dcc3c688490402168c0e1848706ee149c32d5449a88e13e49b354478cb60dac44253d985e64f64a1cc5a310914f663a986f105e600fc9ec8cdb288a1e3c10081c306ee50e432d5445801a121c2938e4d287d510e5c58b8f16b22cdc5be8a21170951065698acd15b22b5c56a8a21159150fe8fd8af4a87b2b6c981d30315ad4f663a986f107e20bcc01f83d71132236c42485a92876136c26b87750f1e120439e820102ea070c1b48249006204ec18b8ac315ea2bcc7a6884f14c623d49ec8ae0a8771d4c179800d090e149c295865b0abe0ddc25a876d038550e62ab889ea86f29647ee543589f250ce3c5936711a550c636f81630e79135626a852b090d50be0858141070150b63778040a85700c4a14c5010f59509e0b68167070550961528402a847059c02f80b4a8432df43368b5ea83f00b401783d2a83b03cca0dc78d004150664679304a4a316bc928541783c20ccc18c541585de0bcc56e8393161d05ee0bd870f02b60332a09c1ed28231f843b0421583d60852318c8cf0c614b463a392d0a2df0bb48b7540f8b46382472a865ca81b479418b540b8bb201ac86a5409906e0a5c139878905a910460188c1b0821501e12587b2a80b14bc60d4d378b0234daa01c74715d95006174894aa7ff200c45353fda3ca21229fdc76f0eee07f29fcc2f105de4f6a9fbc6fd001d4fd69ac860124554fce0568040a2bb060c0c2915ca7e3024c87952eba5d610629f7c7b715e93e4e07b8f92a7db1edc5774fd986563f629f5cb0727d31edc58453e7926a03f28d2c80123494f963db8b7ca61b17f498653e38342110a9f0c5d7149e025a9efc7210e36174a9eec7b716b12ffe03c8af917fe2c8a9edc4ad001d4f661ce8414a7af29845098712a7ab12b43b753d38e421c7c41b47178e2e21f29e8c55d02e2303a835c17f20d54f3e403880500814f364a98904a7971fec45c88a4a793142499253c7895e01029e2d38d16b14f0e3338cd287170e2c79c53c191b6228a660ccc1270d4176330905ca77f202445353bd806212142e953bb805a04ec2c2873c99870cbc00988551986032a618c32f002630c29dcc27905ad4ede9d78b58a76b184c49685d4a767076c18a53b1991a328a9d7d38d16a54eb64078040a757008431180eea753078c3aa53a79cd216ac2fc4739804203bc07487390c454e9607780e90266068c39c889ea6331b7c98c53a385de003a88cc58f1a593ee614c82d69bd71f9488c4dc38fba3ee26d1c58f1b462132208c08f0625102635f885f0cee4e8c43c840910a2295c5308c551426370c66e44098d7e10242088deb19b94e8e33b885f0d7e29bc5348a73197a3154509885119ba103438753a18cda18fa9cfc2db04fd4e76419827ea73716443318dae99e333c432c51538b463534678c65702162f5a144c39d10be268c5378a7d22a610546aa826b051204a467853998b62003a9cbc5ff18c13b6e1dc8edaa4871a6c9215395915a3b529c9ca8927230cb45704c418e8a310439d538f90de21b458051bd90fe46f443e538d8f6e2d521b2c36506c20b9c1748397072a2efa9c5c7dd1c2a36029c4ca6b18914e1e15d90eea70b074c188527983b61d524c8c87114b2295c5358c55226a49e44c887d90a7526461f287c310e22644486920ca4f3295c62a913514b229ac3e18871112632dc367890d176249e490653838ffe0102863c8b926fe20043ff804107ea431a9c0c01d09c509461288040a6ff227c45081710dce39729bec885084221f29bdc74717594de60de825b007e3cb49bbc76f0eea12c29bac80f11414d163a39344a6e74dcc1e383c919c14dce42383170b8e22129b8c7e5179d4dbe418873ea6db0e040b48116a6d70ebc1d68030a6d3251c0c445c58eaa12142e2936797c622129b2c8ab26c7269c9b0c87f077239f29afc3111b820c5a9aec8c3240d4d6e40688a70ab21dba4f8c6e713e14d662d08ae6a48b09c4922426984da09a29abc117006205a41dc935584920dea9a9c55d00814d4618d83151e8d4d3e3fb934d8ff20102624c62f148a31229a5c271074d46d61c0837b02d246d29a4c58f17593c6e5348c55080e3c6c57b53478d261a3c018534585c20c845d65343826e045a9a0c31f0ad54cfe3798040a67b1cfc3a1852d0b094cee3718ed5113e0fe460a85f10bee16b40585339985e463299bc84d14c2284c52b8c5514b229ac35f858f0cee393c42f8ecf0e1e356481f889322fe0a5482f53358be217e430580b0a6670eec1dc836b00622f94280865aa663155c997c5a90cbe0afc32b932d82724b52995c05701613b860b88ee09fc73b447f187128ac7124c2b184c8990718146415329a6522e4c4318b68a653)) (q (ReplayFast.packedGroup 6 0x21ac4338b06a9ab2c3c4378b86a9a74b54a68c1371109530e21394c2a9030164a4054cf9e4a2c344378b84a99b51245c754c980be25bca4080f2a98710943a2500185360aa460d84210a5620da7dec02d005e0f425fecfbd17fa532402090010ea6530aa58c1d704fd40067de8bfd2992010415082a90b461d4c24184850f5e3954a078657296203d409b8885200252e63c2943ea003335402082a103860aa417782df0f5e0f5c80094b90d662bcc57a884d14b2295c4c68c5511262c3c67e8adca8872bdc4498c57299517be2f784b0a0030a6c154800d07ae226c36e86ed0b0612c441b8f2b28863c948008b0917122b5c426905319f953260b881691a992ff67de800d17fa1d4c60094c3008204440b8865b1caa140412a84870f5e1dd43c38818a9870bcc15294b5849e070aa3dc3f9008150d69c9884ea86350d4a3d4bfd9f7a52d426b84cd09ba136c23387530eea1e3c240878b0f0e2ff472a94bb008250c40b894bb008205a40b1816d07ae17dc32c858d108e530c40c87af049600c41fe821728be531ca628a7d13be32f4a6494cba0763d2458554c998360c440a3831b00d621542de8b46a98f301c4358b0ca98b224c448929d0fa64f62a61c8470b1a52ec020816302da0fd410081c304961eac018889f11b62214698838502822b0c0759121a86e317466394c1168e448454f54c19cc23d341808a8900f22b92a5fcb0b15fa07cc54554bb85524b3a5fec3d7296252ec359817127a2010466a87ad0542070c42382df05de197407a8137026622145fe94bda9722bdc4498a7d197a3d2455e8b0b004a2b625fec17107ae0fcc36e86ed069248b457a8ac31e4a2ff4a1b9487131a33f2a5dc65b020a010466a82a10386211c32b54b9980e51eea3d8b92a96f233c41b54b5801a121c3a9802d0a4e52c6a5894b382e205a432d54b18012010466a81150542197442381c2a95f00f4a56c03f0809520609a81149f7b00f47de803f29021012a39c7850f1a40ec57d8b0f15fe2c145838b0328e62c22a54d03b1619524e81d8b0a9b072d6c5bf8d8316715206a4085a31f7a00fc01e80090de22eec32b8e090aa6155c07a8115026a04dc442949309b61752a53c2e119f9524e2d184670ea61754a4994a7295252b442b889ea95b0f5c3cb884905be0bbc0df889f07f610ac45d8427046600444789001166e2d645c28b7316fa4aa62b792a8a00352b44269000a95b3c9452c8a5f131a289ca558cfd15f62bfc5828f0b160d52ae5698acd15aa3c2c56448f197122de45998b55092a23c2a54c76f037e2122a53c89f11720feaa49c2bf254e18046a454819f7a00fc01e800d08ce1d4ca4084f90aa6141c2ab854b0aaa3ec424384db09ba1dd43c78787080a522ca49873b11760feaa52cab7160a2c6c7db8ad2a9472d0c75c8b449a4334844265493a92630fc1fd54a181de03c409d809ca93f1d1c3b0549d96122c7c56b8b6f055e2a72a49c00907f602d41008af51e4a524c42382df05de196444f8eb3084e03bca4dcbfd29332b94a4bc58f15cd523e5a2858f16a92ff6a2493af109a296462e89ef291a5254a478bfd0b7952565a187471681524e1fd80090386096c0158277022a19642c6889f084e10b4916831128924ebc4268a5918ba523474b948f29231edc5b6548f8cee512aa46cb4515ae329454e548b8b5217c2a40cfbd007e00f4a408404a9131edc2c78b52a8e351c45ad548795fe163c57e548589b613342f854839ab62d4aa40c7531f7a00fc01e800d00121bc4a1d8657022a211c016802b090e133426b87750f1e157c404825b28c950ee378865a9f7b00fc1798fbd287638241bb87530f121dc4a32547f892a361aa3dc85f10ce2e12211c427084620daa33c3351a8d50ee7de87851f7a00fc01e800d08ce1e1c3a987890ee2121c01685271c9a50eca3386b30dd61b6ca3d8f0d080551f67a68854a8f70bcc01f800907ae08040e1884906d21634a34945f266e51ec59b8b591b862e12a3dd435112629f44ef8cbd109a2d1c5b894798cee16e2a2fcb9117262d2ca2f8b74a8cf3ef40068787090e149c3b887890ea60bcc01f94670cb551de4268b7aa8b32e445c98b2515ba3d341ce8cbaa8771e1c37887ff28b250ea99bd33716f951d6a1a8890a8df0b5446a8836a66f2dac5bd8b4115a62d442049336a8d300fc01e831701322ebc2014fbd85e650e47de545b966e51d45c5542597262d6435f8b72a7b32dac35f8b50a53b2e345aa86bf16dd3ef6a1293d905e600fc006800907ae1e2c3a987730f1a121ca2d8021005a149c35986eb0db63934a34858d28de3c1c674888510fa37cc04e836910ae216407981c303ce3b1c7de929d0fa6225453e8a251b021d94598946b892a2d4a94ed46b16b53ef65bf8b1b16d62d4455b8b7715324a747de9386a8df1acc3c5877328dd51d65c98b59170a2dcc5be9473a45e3c2a763cb55171a2de45c0946d0fba3b1aa38cb7516722d2c5bf86771bf551be8fd8b3717162d645c291cf16f93c8e7918a9aa8db2de424a8b32a8d72ce45c68b87239e2dfaa34c2f30cba519e1bb94658402070aa31d46316b550d642f8861170d5096179943927b20bcc01e83d708ce50d437585590aaa1b6c2ae8e4d289e5094533858d1091509635982f307ae4ac4328876f037a50941c083b115ea4ebca1b8c5d28c6) (ReplayFast.packedGroup 6 0x4c122dfcaf5299e10a41c28e731732213c52c87b718ba16fc5a250c1aa4a520432f8e550aae00fc1fd88bb113d10a62148b491bfa2e3a214c87914de29d44ef88f50b7e2d145a38aaf1fb22c4a20fc52f291655743468031299e19842338af5083e211c5799351109e430452c838518ba0c5caac441faa4a533c2338af52abe0fec45d8743084a10a420f831904fe097c0e08af326a23d248608a5918ba5562aafd525299e00fc150829b07e6395413f865f070a0f3408a806521820c6c18a50c1a18221e2aaed4cf0a5e198423386b1299a050c09c814515ea213452c8c5d14d621e4aac8317108e0bbc178955ba9ee197aaaccae71b3e2b0c1c98afcaaaf0bc420e549b8012070c05a82df05de03aca4d5497a91e525c74b4efb84963bec0205555a0762b7aaa9ca4b001d354e6a9835ca01b554c5868b7316462e3c56d8aa1070e4032aa9d55316062be45458b0b158a0e74806555390ca554443c8a6b286d55461c9838d158d553e034800eaa9b3d345328b20aa97219456f554988022354731c2a91cc552b6aa485f71caa05b4a5655498bee4b5432f55479092552452580612a8d552600780b505de551e0758346aa8b1174a6f554391721ffc24555338082549601e81692a43395432f550fa95a1c02a7acd311c2d53c64268b471b3e2d5aa6fd4470cbd51a65a48b5924e22e3aa23c13902d2045288bd217062d2ff6486911697cf2f9ca5d8bfd1dfb05c4964804097fb2f9ca5d8bfd24a2511c00785b11dfa0102a23c16926fb003c2d886589c6754c4243802f26492f9e5fe87532a1e38cca788be710fa22141dc83bb076200c429394471136100a5f3cbfd1c662f9c23e940f1e97044c0074be797fa1d4c71994f12a1e2f9c3c287730f1654c491b94df001e16bc02094fb0db61bac8fd945a97cf2ff43a98e3329e2543c1eb937d286253d45f386b329d653dc00785af008211ec32e837706d6042c1ba9469006209fc16882cf299a3d2ca614be797ee2f9ca7dcbf729ee195aa7ad37d2a1e100aa78c03f05420a6c5f48e55246e1974007836b021611eca9054eb8082155491b5463a8c62e4a91bc5b1246d4df61fb8bf507ee543c5fb94f729bd38cea7d937d29f6543c3a98bfd2a4a38cc23e85a309061214a758773080a00fc0078e5509663714a7a95330e021844a7855339cbe17fc02b85f4a9eb1dcca7a93970c2251caa75d52507ae54cca7586b328c153ae719952529d554ee5c38b39171a2dfc5108b5aaa4f1f3ca9355339c66121423e9525299e53ec3a98bfd07ae1e2400794eb0d66371457995179e962bda6e2cc1b05e23712a75d50f29d6101261ecb83166a2dec55e8b57153e1d1c3ee84951879383e5c88b3915822b745bf8b5b154612547078bc6a9132cc455c8b7716a6545c54d4209a3322c141708393041138cea9294fb0ea62ff471987850ee61e343c595332a761acca878405007e39545f494cf07ae119c19b9539070a306c23d800f05e2107403595410db22b9457a951b112629f44ef85bd2912523aaa0d4c3112629ec535953f95d62bd4a9ec8790cee3bc2a9dd4c32a6f2b0ca8cc20f15bd40062fc85f10c1a25ba719d52517fa0f5ca9986b31c664004a30d4cf28c1530ea808b92a8871acc3ba87770ede54a422d84b11e921b6452b903b18aa224c58750018d66533c3c4877128861b6457b8f671e973d2c4494e3397fa53eca9295332a1e101401f8e5517d21d4ca9b90011c66136c26b84812a32306c38094c32a7138ce5f4829b054a1d4c3cb83331c6654e400f8c1b08f6003c1788085083954663a984db099a11dc00785f505e2015c20e5001aa4a543c202803f1caa2ff45f482a929f61d4c1eb84670f0e1e24800953906360cd421194e30db2533ca8c55398632520432e55378d66533c1eb877128c351845c98b8f2a6b44bc4265461a8c25402a99cbe929f154c6293845d090d54be58287d3161154b65c28b7d171e2e2c4268c4f08d554ae426952996162e441078ad8aa4f295c62a88912a015496a7d8bfd07e62fa4a878bf329f153eea7d83fcaa472c2c56c82e106bd548613f8030aa3f2c345c9820f15b5547657f820f1599546e5c38b39171a2d6c5bf84950b1e1d1c3e68e20aa331acc6d9884f14be295c6928c5511262ce45608aa316b62dfca8bc495215d36ce5c88b83166a2d5c5bd9199092a36cc6c35515963a544e3db8b1ea9f753ec44e950f0de21b74a71889b10fa0fec14d8837287d544658a8b1116363c2c58f550f807a3954a59550da99e541c7b3884f14b2295c65e898d18aa2244a7e930b2a160a24586550b85c20e1c1af55099a5253127b3cb4716162e0c5ab8b7b15b20b842c787471ece4662a83cb4b161e2e1c5928b5b16fe2b745c882e106421d1c9a454a9a952540ca82d303041e4faaa81d03b161d54065c394ff8f6e2e32a7ecb1d23322c6aa7dcbfd17d2196432b81691f1e3952a7cc8490cb2195c03294f788ba003aa7ac5a329ea196a985d30b15a553d6a4085d4a9e7015c00754f18baa53bea40940ea9db023400754e7899a539aa75c5a3007e53a672a8656a9cf116c25854e586720c4aa71c4d70a56160aa41cc551a1e224c41d88671662520c5bb47818f02448aa70c37510912e7e5cf8af2a9bf0104a6ec6f117d2195aa6dc171080953668e28884a9af04dc96a54d5a9aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17cc0b680611df6003a20fc00b0a12537a20ecd4323ae1334a4544018ea62f9c297866107ae119c20f8171083a11dc23e912108021e143b9878d084652a436d868d0d16010401882a1053609fcab78c1b07f952a60b8950e884705c436c95750845392e5608add08a62a8a69fcb27167e36d45a244238f1a1e143588143028a52a418c833707f91006890841d08fa11dc006841f02e22f9c3a9852f08ce551c2118e4b17ca1a2c380803f0802097c69f8c6b085609fa725d4d502e219841eb8e4b0f2e55746d9953b07fa1014a84833318360a6c38d871d088955e636d871b0e32398c0204e4b82e20ff4a5784050e020aa414d8719296d108e89094d5083a11dc20f817117ce1acc3a9866107ae1bac36c804129c60a8414d842317ca09fc43d8e631c9651865c88b3517122dc47e388929c97213452b8c5511262ce45ba8db91719108e20f86d92242551c35983d70846392c3c4946088472f9c20e847d0a5e107c36c86b1028a050c0b886eb00820aa4a719547224211dc3a9831907fa0ccc2118796aa8f448420e847d08b62f9c20f87530a5e198423387710eee551cabc95430d1655a2abcc17107fa52bc2028c1b0e020a8414d827f2a931a34018554782e21bac66a804105521dba890c41d08fa11dc22d800d0016107c0b88be70c861acc3a9852f0cc2119c37686dd11362274378884919aa0104a7182f70ede0fcc7318c230d62050c0a2831922421e3419e8ae515ea4ebc2c78d9f13b627846878d250bc65224a5ec7b728d9510e52c8c5d1b3e2b9a890c31b299a2154ab38a5915ca2bd453585bf19462c5220ec41f02e22f9c32191210d0e120c2e885cb297a10743b9950f02e21bac42484b30bea35241fe83431eb210b4a0e441da97a2f9c8908687083e05c4a8794bd28862f9c89086870d22174420f86b30ea614bc1eb86eb29c651840b883d70f12552420e8e4aa88752f45f391210d0e107c0b8950f0ee252f45f391210d22533c20f81710c860f5c3758cd500820aa49fe9442a97b2f9c89093470d22172c2e8869309061a1c20f81710c861984376889b113a1bc442494e719aa538c3b794bd0f1a21740108e5d02e237ccaa354bd913a226ca5e9577299a213452c8a5f14d6289cab29557aaae4faaabbca4b274552f60b8848b1cc60fea890c41f02e22f9c3a9852f1a86475c7d884dd0eea1e3c3c39121297a55d65f283fd080a34fc635842b054209faa5ec6b307ae52f4ab9c64327f955c65a4858f16b1551636c86b129834794210512182e2190c33084670dda1b7444d88492a8a1a5c860887f184637cc1c294c100c2016c1a48ac301d24482a60c0b506922b0ca509121a24250dc663883b2982353aaa2c6ed299a559c4268a5918ba29ac8f295571692367c5ac441f97ce107c00585af2a8955bea8f8cc12a0254746cf89db13be31546128a6f2956555c1048b06a8e72d0ca398b4aaabb36cc6f79567295a555e6ee9302aa8754a4a6195672a3a083c9388acaa9e32c2c56c8393153d3fee4ef8cbd29e1353e5a38b0b17062d5c5bd8ad90b1e367c3a382e11a9d2a7e5a38b0b157a2a7c56c807906460b847fd54cb94de29a465e8c55109a22445c854ad969249c45ac5473a3322d02210c143028a0c5a20fc75317ce107c2d1868709061a4c2e885cb0842550ca65877307fa52bcaab84b3295a51caa93c78d29514fa658393e91619532e3488687299e172c34984830b460f5ca6594cd295e12cca5695092a75532e3488687299e17443a9852f07ae1ddc1fe841d2076532c5838b0d1612549c587441d9b8a4e8c20e554388422f9c20f86910ba21a1c2d187530a5e0f5c3c487710f0a392c1fe8dc5083a511c177955a9c97533c81d8b07160a2c2c5548b0f158a1f741928c4288432f9c20f85cb0d26120c2d195252a861084aae948b2ade2124718865f1caa155c01f8e4b113d55be2108be70d22120cab6d4cd109a297c513956ba3f65592a55d4ab15ad55965c28b3716b22df47858b8aaa67306ca0b44218b4654945f393470d221a1c3a98773109255941f9953319b610ac210827f0382097aab2c8db07f65586154889eaa872f9c20f86870ea6550ca7185511062227aaa1d3470d221a4c2d1956107e6550ca9955618b4654941fd803f05420a6c72a827f0cbe0f345258114aabb168c25a9283254e38c432f441f8ea62f9c297866107ae119c6a191d71f62137426684d70eea1e3c3c3841f2ac22f9434586972aba559469f8c6b0856109c13f956906220a84177825eaad354a481d956795fa521c6fe5565a9aa23646119507298a29f45418cbd11ea51f45858abd1712558e5908fb715b1558629783fd2ac2050c35884252abe306c188805b2745109621284270e8555861fe95572abf54dc57b5557aaae1072aaec5a92959555eaab93a2aa43070c0074cc195fa2d2c1078aca883f14bc7d8866108ce107c5f2868b0d2e4304660955d2a4a0feca40803f2a4133062338cc12abb2bccaacc58d1bfa2b92860c8af1a7d3306a9283d708ce068c1fd803f05420a6c72a827f0cbe0e1469880f525aa2b0c0758e61297e448441d835f131a50da2dfcc6f1b3d10a66fe8b45167e2abc5488b13065b0cb4660441f8a5e3ec4a45866107ae119caae868d083e01ac860858d108e16c404c9305299e10a457a85bf16160e3459053059176) (ReplayFast.packedGroup 6 0x1ac2acbd5970fa61f3c5bb559996f22ccc5aa8d051701565e5bc87dd17013e3633083d72b160e141b583b90cbe50c43598af510f229a462a8f8caadf16bc33083d717ca00c4a18810b02861a3432f8a6729861acc4498a7d14f6277c5358aeb15ea4c0c6aa956f07da01043758ae5230e4ebaab7ca8114262bc4a30cdb51621481619b831288571b6c2af440197ce14bc1b382310ea63ec42d1926886cf08c45f3852f080216bc22e845b26a654943a9847706ce2f9434583b910fe562c02094610b1655bc46c842b240955be5f988990abd518620082310b5e4d4ca92875317ce0d9c5f283b92b163c346c5840286cf100423e84770ea608c42d793532a4a11745f3852f2ade5184346803110920dd41b3865f2b164b92acac6db29c1562e150829b04fd561ea468b54aaf316bc5f994e0a8c316bc33083d70d62042c32f86b317e650c4a61945128c155be3a98231080216bc9a9952508b611745f3852f2ade1a3401895790b5e197c1bb836b04fe20d4ac5556f8ee22f9c29782310802117422d85af26a6549423e958728621e2423b875307ae1ac408581430cbe299c359956f15ee0fb4449804114fa1bac65e8f491b65561e2d783f72b0e01042a7857b2b27197c09c86b0a6a711742d787b329762eac1bb865f02e24d4aac8c68b11b221fa5f9c3f717e555be46a956f0805563e12687b2a9c3538432f558d969616fc5ad558ba73a09fc731882d2b13157c020558787ee0fe402086f10ffe157aac2c85f15e9560e5a986bf16d954960b89524ab033d2452c8a5714d6315457a8891112632dc43c930b074a2bbc8cc93710d8a2daa9b8c7bd26e155ce8cc93d8aadf00fca718e62a91725bc2fb53338dda354c60a889e880310042d1823124d32f744244ef380821bc44048ef2a40b55bc42451178fea1eba6a9c6ed2915299e176911688032f9c8eb82310a5e119c6a1875309ba133426b87750f1e1e1c2008a670d1a00c46a98efda97609343d787b30a0e20626a9c68b0d1a19841eb94311aa62bcc57a8f492666296452b8c5d18aa4c0ca39950111261acc2128efd033a49a277ec5c100f22a226a9c68b05da485c90c9573062e10944698efd069d299e23392051aa6163442385a90b62192c324864314ce55f6726800e94cf0f5c3558a670abe2f941dc887f0702236415083ef0081354eabe94bb2886354c28387b32aff0ddc32f4d53a97620646a987aeaafb19841eb8af31e92295c62a94731bfa20ec57b957b912255d657795598fba2bb2a6fc34d08894ccea248f4914b2295c5358c5526063554a7e9500a40b14bc176842124321ac4611842711b1108e9028be488032f9c6a187870f1e13743a991d7046214bc1fb83f105b610a420084230d1a00c4126956f0f661924424442387ee0fc416d84232666537c3248e4d17d14cce5f29333049a09faa6fc3f907ee1ac408594de88030fdc1f882db0a5e198423384010d1a1a2c018956f10922bd4aac9448aadf0dcc1b3827e9dfb037c3a1440187ee0fc416d83f90a5e0f5c2338efd0b62192cab7840117ca0ee4a6d827eaadf211c297921708420e0401894db8492003a77ec3f707e20b6c1fc852f07ae119c706840117ca0ee413f8d5386e62122200c3490cc21ac4200813f245910a6376841c88032bd4a669497085108c65f3852f0ea61004a5d82311dfa354c3c68fb10b461a1ca57d3fd2aa93bf677e841e9aa708c420094bb17ce354c2d186491a861eb43ba8787295e20626a9cbe704621004a5d956f0d0e536c6a9556f97ce475c1188401297619842338d43099a1dd43c78787288610140b685f727fa2bdc660952924e25472ab1d2712abb54745ad54438c8a1eb42ae8818a3af172c8eb4d5384621004a5d8be70cc20f5c6a984830b961a44a57840502da4ff4aaa87770f1212cc2fb9443286e29acaae8a7d197a2134a878b8eaabb551c5868b0f180e5312aa3cddd15e952767278afea8872b7456c94c72a11354e33084671a86475c266878f0f0e10140b685f727fa55a2118c40129761d4c5f3852f0cc2108c20f82310f0a1e347d885a30d261a449a3884905be4ff46a983f52019354e1eb83cd05b609fc11a8ac315be2bd443295511aa63772211c645113a1eb2118c40117ce14bc33084670846107c118868d0d0e1a2c0188d4323ae13743c794430b6219243d9824b001d510e9fe949d02da058c1fa834901e2510c57a550f9616377456c5443aa9a413c53794f11e92559ca218ca316255276a5d956284632f9c200841f084652ec330949d0b46120c34985d10b961a449a3950f2a8e557411883f52ac740344244c8f991e2132806ce3129bd08c61eb83fb25b640340b180eb046203b2aaec40129762f9c33083d70f2e00843fa87ad0f5e141c13994e3106e22e4806834925b603baaa3cef50eee212440194e71d1e1dbaa87cbe70802107ca4e94a98b464ff220fc5af083d5276211840129761d4c5f3852f0cc2350c8eb84dd0f1e1e1ca54950f0c921eb440492fd2939543ea5d852f0cc252741fa90c10d6204e4a6fc65f0a0e0102a4ec3d708ce0d241fd92db02c603c4aa6904f1346527457e8aaf168a2c4c7db8acaa93b553482789a3293a510c7a48b0b2ac62af2a54d3fd108e192421087ad0f661ac40188899224309dc43f4423880252ec5f385a91092107c20e85cb268e)) (q (ReplayFast.packedGroup 6 0x33ac59a8b7116f62d5c5a38b892bab15bc24a918718be130a675c84d14b2297c62e8a6b131a349467595a72bd253c4adf8b03230e2bf2adfc8652b7d53c657f96131bb933ae19995f9256e01ac0788d2100222c9c5a28ceb167d35be59a8b7116f62d5c5c4856f092a35bc3b250dd892a1d92478c22f0de61964087800f034e041486e852700620984118949b26f2059c0af93ff0f3200f4233862f1092228c9fe82df29e216cc24187970966161415f88f10e0622ec39e861315ea2bcc4268a5914d6331c56f939310ca554443c8af10f8243844898ac291e3236c47895d8a9e3149c01882610cb203d423395312c06027426d84dd09ae1e3c075873d2c4253c47a48a5918ba29ac4c695d52bd20e4c5818afd230e2bfaaf4cacd1596461c56855d5ac0221941b1835f10f20a3412096130a4625c44b4948d121242a43408b3ea6f31bcc01d803d0ea6395432b88470b4616a42d888a7001e20543ba876b090e070c0179378a9371bccad9422f8462526c2d18485045e1b746a695d5177657a402081092bb600c2aeac6dd2ba9585e1ce8af89c5f2b8c5788aed15de28845734a5d909a15bc24a8e2e845f58b4a4d85a3045e2eec24187530462119c424963511b6585c376889729ce56f43d795d70f2e003c02d804114ba175414b862b067e08cc478c01111e258ee579884d2c73297c6929618ac6f2bec6758b02ac332b8c5758ae70ade5862b0bc5a31776585ab1ac8a32c2a2282b19c84d092a446c52b562d845e1fd4a4d85a3177656f424187890ea608c4424917d1d3a228435988b9001e010c17880412bb62bd4670811b15e63d247a68a5914ae29846638d0f14262b9c5718aa715be2bac56190bd1fae554485a422fa936120c2d18231281e52042ea962d045d3b9e09b8ee6845f520442495d51c62019437686f1005604dc099862b29ce58cca1196350f2e0cfc074822f087558d63bb95fd2122225c22056338dda236c450956d275b1bc49d6562f82661102b16d49b0906168ca0794810baa08c4b1686ed2c5e18aab18c34901d158be3c48021290221247188065026e04cca1180e9274622e4220882d11414e8e9d18348ac5b168caea562b95c6356c576561995c6435c576549b8ea608c4a4d86dd2c3216c445396112c4e196c2ab8040ac4f04540168133090e136c26b873cac33526c36e86570cb254c426d84d70e7a04ccb02549b8462526cb0c91810082202cade8be8ac3316a42c684672c32589cb14d4cd109a296462e8af5275e2bac8c38ae4ac4f119c3c387710d662bd45799625909a295c687961b1bfa588e33b8aeaac372d0459d8d5b164d58662d888470ea6229c8be95cb0cb60454016802b090e1dd43c79611102a096ca3294dcac23211c7968be8a37305048dc56078212003aa4dd49b17765834240878f09ba136cb03960308ce18bc42482df2c22236cb0c88972b7a1eb43d7800f0ca608d4021805b00820bc403095db00625874b0d9621971e2d245ac8adb1542163cb0fc0791a41586eb0e961b29e158760cb80eaac37046c7a48f4714b23174535898d2c3a051c0cb8adf2c360e4c5668acb15a219dc2df561d82360e1409e80eb15be586e432836306ba21e40aa80ff0a46584c49d948d0f8623a2b0ccbbb0462585eb0788a6ac2308c445096112c2b202c5fa5613969e19dc59d5611977608c4452960f90160102b06d5312c1357cc02056078f0e1fd4ade8e32a937581cb0187530462119ca679609109257543788e550cba56d47188065005a04cc24384db09ba003c0df81c129362bd2b05ce552b961bc4452553f870a54fab03c7752c0d58263c39607aa62121c32e802d2c0b38c442456038dda195ca429530ac0352fc56255ff9a4204b46fe509da13a2132afec0411e56003aad0d5a10e4221f2afdc67716d557e61998314abef0454128855d0cb557d6af985012b7a1ebc123808aabe71eb415187b2abe30c9c54455ef95da1f4c57855eda98e223aaf5d4c71f0d3cfe4058f3eabd3010440595e7ab7a003aaf2cb5916922b6c6528aa0abc72c347438b92abc300ec40c95baabbf00ec40c55dd9612377456b55db9016091c3d755d9859e07040e881bf04fe10c411955d7a7fe3bd48d386f3112e4b1c52e87ae83f3203c0fc876eabab229cae58656aba7077418855d18db23182ae7c8d30e82057c0cf55cd862608a418b55cb8aae3952972c6df25c957266989554ab8f2b9cae2c6bf15d5413e7de8317062201ac18d904f1616348457e504fa09e3a1aae1cadf06c657061c98ac2ab7f0e4c1b155bd84a21ebaaddc105021e40c2adcd03b16162c345878f4d180e3e1a6c2cb25162a2c64a638d84ab6f091c020408b811600c2818d031006156d632b959f0cb956ce118917cab630b3402054f196e22d1c33b94f0ab5f520418b408b8116003aad6cafb15fe356c58255ab96b22df46ad8b36ab530d8caa88af4ab4f398456155a596a62db45f38cdcab47019442455a1a81e4144acfc16b2901567624b85e2a09f413c53e559b9e6a213aacacb9f158555e626d84d70e7555be0ff825d055554962fd8cc4a6a72adc582821315a5204e4098b589f1b1f746fb4be7960e0f7458e4401859a20da1b3cb43257e2db2118c46717ce14bc1188367080216bc22e93532a4a1d4c23b847d0f0a55e4ab7802b1f1a01042018f072b2a) (ReplayFast.packedGroup 6 0x542677c84830f1e135c26d822f08ce45e4a84946b2a5e1acc36c884905be568c1788041198254aca8f95292aba3d1c1408a57180e343ca8b95ef2bd5568e16f86b323ca3304a95951f2aba0bdc52b8c072b7a010462a8d0f0f960a0444795292a2f163c7a393492a2e348481785e321860564b21552f89061964ad19626aa133be426b84db22f2120c3a988470b624e64abc85070db6589c32d4ef989061e3c11784672a122bcc52e85a92a5e141c77c552f845e120423384830f1e54245798a5d2c0a0f443a996590d66596ca81903b2a5e56e2b2dd1e506220c5c1a7808f010a00c40208247179559662d49484aaf309445e55509845e1e3c57a88d32af21acc36f86db2a1221248f2952b14ae31549bc55098c9e58228c1c50723054abea12884d14ae315460392af27b24a74a8487d31b0a0f74b2bcb032cab1afc57f52af980e213452f8d2514b226345358b0f171a2dd456e8b251672328c3e190ff0e0a529c1ec8523255d594e59a8b7116f62e445c48b570ade1f4c959564f95ba0c845925047a08e2c7ab26d5f30ca6051c0188247058a09fa3acc8d31a9a1d0409995ce87a308bc1e887590eea1ddc77a964d2c9e121460d9554ac9f0e1423395312c1a1eb478787cb0b1a16a4a2f8af515e6531c4268a5914ae29ac62a887915d6393cb09564d9dea59342d98485183654aca8f952914b23d1c535964eaca309ec1e9564f980e0e1443c95a70e0618bcb22812d21aa2b0ab26c4672a62121cb06802d0a561b7c787819522f2196c2c685a90e8218a496a84310e72591e0358af32bdb34845724759845e1d64a3184852c8e2bcc359884d14ae3154af6964babde2bdaaf6d5ed15ed5926af590d515b9591e2d186570cb2141caf091ceac8b301c43c852321c21f0c57855d7abd62dfc5ad8b39092a446aa6bc6d90bf6535aa31d531090e38cc3d687b32be600b400495f7007a20623acc3d1045e119c26d84cd09ae120c3c784812bae306c8bc952b2a3e54a4ad38cc114ae301c7a38c551a1e58b4aae858f26923484a31884728d658e432c86b32a2e40bc86185e302b20104140964315da1d64447564396fe59063a58d40ac7304dc7185463a8c62122b16c6d929ad518e3a985b1238a518c28386db0cb50f467de83cd07a21dd4b16481390aa295c62a9379161a2dcc591881317254de66039378ac6f4ed41a743d1879a3ef41e8962da952121a9bccf1d15ed0f461e6822f11a6119c241878f07a24de48f28e9aa9af16a432c94d70bed58162d4803d2bc21bbc32c43d189ae136c1e695790e8a04f41e882770f66193c9fe55d7870a119c241878f0902306c660903b2a52547c5548b03158a0c9495f54cba8d61b7caf08658a8d7141c36d8656a8c72f2c128800e97971ebc5e59520a2f31b7c8bc537994ba2c2c5c78b7116f62e445a38b89164221941ee87d30cee532c6d54a5d909a296462e9463109a296462e82d914ae3154a638a5d298a0cac1ee8aa894bb531c42a8a5914ae317462a94c505b20f745868b0315fa102457f42d996262c8c58c9187162908be118822f110a269c52e82d926f223fc8e7c1372c09424e7178af299d72ddc5988f9528d6130a47fc6590cba1bc472a42d994ba08bc442838510fa327c4d390c10ea608c4233862f1776473c35986f30dda225ca7388492b7a1eb43d795d705be149c11a82d904ee34c40188ff3001e046c0a0813d0086018467584870f2e16cc102801f016e424c41d8af115e6565442a8a5f1a4a23fc03f90d506962b3247fca5f1a4a29644c6891b124224d447f80152c6e0d8ca50c35d02aa03fa849d09316f22ccc5c48b551ab656544795093a9422cd45b88b7b21262d5aa50d595294133ae26d84dd090633aa8e7ca5d177608bc4428385193e269c860823108ce19649ff8657026e149c96a80311a62576c020815f10920b7c8e784b3057e2bccaca8af1294358e442a548d95f62c0c6ff8b0486972b245688dff15a5007e00f834b0465473e26d84dd09063acc675cac301d62b94b208af294bb08bc43e8c9f134e221486082310b1a168c2d485b119d658b48e2963d0d661bc444b94e72bfa29747178b83166a2dec5ab91cf171129761c2846709b613743c784811a622bcc2c6947d14b2298c62e88f52c7e02d456195a706922b9ca50948d14ba59060f98a88ac7f2c0c5b58b1915a22db49a2c86f268958f645395cb0cb558b63a98231230258843d6864f114d5886b08804099d708bc64f85a90b62269c11884670de64de400788a727fe33ac5799603909a297c692961915e133ae01d88470ea633aab00c74921695196135882694bb2a445578f13162523c659f8b4f15a2329454b422f8ea608c4117803b0de6526c9bc93ff11e2163442385a30b5216c445188a7001e1f2c52e88bb19d65192ad4c36306be0a3412054658ea6119c24387972a6200b47de82050f66196ca26823501ea2bccad3884d1732296452f898d144e51945868b7d16b22cdcad495d99072340aa32ca5f144e29644c68cc72b4e2b94690946515e2576457d8ac5160a2be468180732bf30e743e188dd18b5576643295a8a8cb2bfcadf8acc94bb00ec3a988db14ba33ae3c7848128ca1eac125865b020a00c252ec75308ce121c3cb9531005a1ecc32d92d5046a03d40af8ceb171e2e2c5b98b7d16b2297459b4ceb8c46))) (q (q (ReplayFast.packedGroup 6 0x2d048c38b6aac4b2e145a98b6d230e2d0a1b3c367170957de4678c350d661b6cafa95f716162af46d9960584262b62afbc8cf00820b34a5b843d0f960c6caf555ed912657b45f355f5961e2e445c38b9316fe2b047198add05c20c948b68c6cabdb1f74a2a523596fe2d2c59c8b5b1c6616f491a89daabc3007ca1f45598ab212caa77c84d188a405a8f4d4ef23d1573ea9e87b716dd571ea9c831b109e295c62a8f1d0d66196ca7c95aeab8b234c36c865b0e76181cae754f985de53e228dc51b202d54d63599534ab870e1403583169c8b1acc722884ca2f32bac8bc888e9c3f21343598e1eab77565c7c355b99612083c56b55b7960e083c56a55a380be003a9a6c8552999096e81d8b0284af007c1178753007a395412b87870ee21e249a6825aaadb2bb43ee8aeb22f257aaa82caf707fe2b7aa4ecb0b293a36ca6c1cb91170e2dfc426874714be289c6c1425b807a39543ac84b3190200eca678467090e00bc12d82012a0a003c087865b0d661b7ca2f8af32a7f213452b8c552a2f55d444755058386211c7874c818b523202a57cb0d160619dc57e545f9c66517aa4ec3dd1641515658283dd1635095e00f803d1caa08bc1188257269b168c787475982de1d628f6d5c71e3145e635f8ae694bb51545c84257807a395412b87770f1e2974787504182ce17e252ec5a92ad91d660b3865a84af00f472a846704ae121c295875914ba530c82086b32a6a5332820c65b299a213452c8a6b11a200ec01782d7299e057ca9f844094bb1b7c8bc81bf0cb6059c52e8f0e9df34fb457a4e33a0822d2a52ec58d0b5218a4a6694c314ba3616a82951e94bb0cd439c881380d657b23acc8d31f7a06fc78794c3299e211c2d494cd109a2e6452b881318aa4a74ad287cf0eb1095e01e8e5508ce136c26b877504ae45e41e88f0e8bdf57bc44743d195ea16342d494cd109a517c9d78a572b2e31547278aea84af135c01e8e5508ce3c3c46985a9037e2974a66401f845e1d4c118801f0f120f442d18485230a17bc6c2934d0f5e56f477c8d4d04ae168ca574257919e095a6c2c5ef07a2168c8c2822f003e1d4c71994e31b0917be1e885a3090a08bc00f87890bde52ba6c2d34d11aa361212bc257091609dc168904f8e4e110212bc25701160b349e985d49c67168c8c2934d1c653be6b0395b719c138ce2d191852b7a1ebc020800f2bea0a5c12385d527a633840848d4c9b0b50243d747599b0a37dc586949d160517be36f8d4d2b76057c414882b0e810f4600f87890ee21e1c11787530462119ca9884871c661eb43d98e3f0a561f2c41687f704a2070478781bf0b1a16a41e895171e1e16342d4838528be2bd457994c72c4a213452c8a6b10f25714b0943d1a8be413c81d96572b71007e117875304620f4400f87750eee3bd48f684851df21ddc77a87750b0a1d642d195c30f5e56f4020829f2b4657d43b78d4d0bde1752ae1c807008157060a38030ab47581c0189579008150566e2800e9df308bc1e8801f0eee3bd4118877523da168ca5785a30b6618bc38186df1a9a043c007884927fa54aca8f952914b23d1c5358cc72a6e3be29bcc20f15853be65878add1df2244c6ee4759a82a54aca8f8a5718aa55543ac86b326f150568f2935ea3db119ca9884871c6658343d687b3280e14ac3e59091046a07048f6941511a2545e220816502be196aa0acf0f0b5245e436f81950c52196c21d80f5066a569ca95951f14b2301c4c695c2a3db3c3c2d4858d11a606fca2f8af31732213c52c8a5718ba315416c84dd9bee2b7a0dfc6df0cb6057c3a0401f845e0f443a9823108ce13743cb9463040a168c2429185003e101c0df941511a250e40ba884928d63534359951705e2010414082cb087a0c6c579964b23d9545e35988d1080e08148f282f72b7a01043e5829d050210f418d8af323db57ac4278b0f171a2e4c5ba8add1672296452f886521be15bc5358a4323da209aa35c1331c6150e68cd822d088150562d19185003e06fca1c8d4d1092545c2d188490d6646148f282f72b7a01043e5829d2af200c40cd964d087601ac18d8af305be57acb249415172550e638185a30b6618bca409533109238c408d8af3109a29645358af52c8a3beeae08ade9df32e4ca0a9644837f168c8c2803b2996578440c88d11a9a1ebc42481650382095c1678440803f3beca3584b31df21c04a1c91e5003e016c03080412c9a322c0d2401f8b460bdc02081c1037e56f414e827f003e00c430080910ba93be62598efb28d6168c6a694810baa3be4a84c601255f25bc2fc4ef981ea21248f28af3255e3be2a35c5a328d616143ac884923ca5424a8bc05b00821754391964caa13168c17b8041038206fcade829d04fe007c018809127691d6646987590c261cea77dc5a3007a532cb0295e11a9a4ff435996531df3565440944dd87a208bc3a982310f1e120477c950911a2545c77d84dd230b141c8c244dd84621d4c11783d10f1e3be4a8488d10902545c77d84cd09b613743598701109217d46a480ab001e0bbcade95032a523d1c3e595eaaaf3091ca97c2c704fd13763c784dd09b608c432c96592846520442480651c623b9cb0e93f706993bee42385b1273255e401f850723063bec3d687b32bee196c16b962eaa2f00f401d95e1103228dc220818d02ca00c432c90292731) (ReplayFast.packedGroup 6 0x3bd61c2827712ae21e43e587af1e49384e46d8661109a296452f8a6b144e58d47094ef396fa2d645c58b731bfe2cda722d5512c2e2b12709d4cf086255924abc8791072219457d8b051a062bfa4a4c52f0cc21d4c23386b1085225245c78b4716ae367c4ef8a6f2982543a4a4c6612ace2134a568a5918ba29ac6ee94c12bd1107600f91d70a5e119c34386dd1a86107426684d70f0e255c3438b4716ae163c5c48b8f0d1a00c436e86611c2622ec3a181951292512a709c687168e2d5c5c78b0b0cc22c8497c8ca292af1a1c3308467045d2526aed8ef2904729bc7a68e12886321e473987b704cb2c246518b1e84af1984117cae524e22b9a00fc22f003e21f4442826508621dc43bb825711b2085c1e0852729265354a81903b2b7256dc5548b03158a1f3c1928f870d661afc32b85a915fd095e21887770ee208bc132801f10fa221412b838510e6231c41184851a622bdc9008af290471ddc3b8838508ce54c4243851115e6543438187570c5e208c4a48b071612237642687cf11b9252631787570e06543441194d51292391432b49498c5e1d5c381950d104653542c6884d14ae31544a48b1d162a2c7c5888b131b3249c40d986d3226a2434aff89fb0d0925261ee884d14c623d45538fd915e1208e5878b8d16962b0459c8b2516b638cc19582bb109a49c4aff8a5f14c61a144b188f513f628047ec841b12ae25241ed83d91f9a004c0c4443195e608bc132801f10fa22142188823090a34c463588d91c3f1e24aaa4823a9aa095ca9888231e1a2bdc6e185a92b85370e4268a5718aa343cad28dc3290e387c58a858f1625370e7c68dc31c3e2bec5828aff0d7e356a6e1cb151636370c5884e1f87ba55cc83f4823a9aa208cacb8e2f0b52387c32b4823aa7616a432e8f0f239d10c6117826529aa007c43e888504ae0e143a984670c5e1c0c46188c70862168c242940f2b4234c432b84e51caa154c01e94d72c72208cacb884d14b2297c52b8a2d144e3154448888f17ce594ca2a4431aa625434717426595e6099477a87770ee208bc00f887d110a095c1c291e911b2085c1e083c3078a10c42938485264a1eccb06903b00120704ad38759158a027474d93ab297d47a6442838510fa231c8f484851a622bdc900cf4d2b72213c53188f515be083c5638aa507ba3f628f4d5310f5a1f2c57b9051909a237652b8c550bd73a1c56f4265845e007c43e888504ae0e1423391e9040a1e24a3185a3090a46146988c6b09662364a6b920116162cd45bd8b9117122b645908b5710d61f4c17083dd092a37dc53e8a7b12fe3444512898d1a06548c1ae883f01ea196435987210bd64144026806b060a099446e52018b4621f44428c6b11b2532c8c284b329ae34c41028385104648049facafb160a2c245628af915fe01043e98d2f092a0a0452f8a572236289c36886d326a3340c3b281f180721d2c0f852018b4621f44428c6b11b2532c6989047ab2a213c4248a572c72315432c86b321713a46435907f208e223a411cb0f171a2dfc59c8b5b15ba593c592849505c2213c70990d514be295c4d1806b1a4a289c6879051098e130c3098aa3018a02ec20d88231d2147a643e888504ae1e5c4618e3f0a4e57225e8cfe50ec5095e1c2887308ce18bc26d84cd09ae120c3ba878f09021e1c6988c6b11b258b4a9487031e9a33044278a6311ea095cadc8bd10fa65154a524bd1ab723d344278a6311ea295c62a8a5f1486296462e8eef15522bfca438ac515f249c465295ff057646cc631841b20f606245e886849ddf083c6fb8ac684af3d344278a6311ea295c6878a59198e33045878b8d16fe2b045ad8e3315ba2c947db8d211ca20aec1ed83d900e6071c20d8d4102ea3bbc2f1401f845e1d4c00f82572bc21e1c3b8878926a22bcc23385a3240247a4aaa8aed08ce168c9008af715de1f742ee848527ea3cd442695eb14be295c3598a2718aa53e456f8d871d0e307c60e8489265617da900d4cf15ee4804579884d14ae31545768aef0fba45e2900caf315ee55b4b268f4715da4804577556d95ee3cd44268a5f1a4a52245769201909a295c52f8a271b0e1f74aeb8ae30d6648029a8d5e10f121dc43c3801f045e1d4c9a88af32ada54c42d494cf2b8754fc3598656aadb119ca98950d299e2e44a8191e52b8554362d486d90cad507e6c38aeea6a357843c38487005a54c411787710f12095c00f94cf0ea6119c57b8af3283e58bc42686b314b2196c62e94811c6258949a8956ca83f007caf087710f1208bc3c38af3090e14aca9882570462589ca0f95f7299e2bdc5798adf1e8e39141ff865b01ea5432b13c22f003e57843c3878915ee121c29582570462589c4678c350d661b6c02082cd296e1f2caf5831b203a3cd2b13c4872a62533c3a98fbd1c8a571c32d85b12c4d3e365b58b031f1a2c62ae1cb9316962dd433b884d14b2317453585c12b8621e29a9d49d1721370e35f8dc298a70c9424a8c52940b4d4c3ee87471b0e360444782910a8605744838a0513361b541f38d03155a084c5644c4f8fba313c68156538a66361c6c087dd0e8e46640f387a902ba0a4411a81af120e070c502800f0daa010c6a0564d8c2648aab25c129083558beb179477109a2e0cb24cb35168e2d5cb22c7dd2c871d1c711562f94b2295c62e8c55111e58943ee8b7d16a2)) (q (ReplayFast.packedGroup 6 0x52143db9462a94b1eb4af98818a927007c11892e3246e33a4a2587970ea60bb4243802d289a0e14295846721ae524cabe94cd109a296452f8c5d14d63494b128ef310c2573aa49c23125c648dc3cb875305da51347508ce908ce1b7432b865b0e7a16340888371033e1ecc949806b291b518ca4287b7171e34845a45485971234845a25463970634845a1544b8ea60bb4240921714ce0dec6e994db17294b8e1768527242e1d4c1bd8dd314ce044c5ca824929ed38b601f8e2ca053168cada85d484af0aac020401f8852007c3c2878d25c6095c2d186911aee221424288491e86215c69885d5273e050402d8031001e40a45618af70f962b7c1ff8e87150650e647a940f95e250365538fb715c1095e971801f0f161dcc3c287530852119c7d88d432a6200b47a1946310fa095c45f8e9b15ee501e56f95971d0e29f457693f7938228945758ceb1b0e4fdca368b54a7ef2704b0c53adaa362d2a971d2e3003e1e343c284292abd4e7e2d195b5281e395497cc03d29013756af991851ba94b8ea54801f0f161dcc3c284291a86518ca5c51d78b1e4eba8e7c61f200910a600f91cf0ee610a28e7c01f115235dc43e887f0a5e2f9486cc27d1f6141c637e94ec8853007c21485a30462212483891cf21b22bd28e7c8b523ae216c8e782571dce197286cc8b50462228445186f10de61e1486c86452c1247ea86cc5a30baa56d4b07960aa0e3007c21485a310921e343c28753046255dc1e69071268e436457a8af125c60bdc032865f0de61bc402095db27d94b8ea0393eca1b3191445395cb10161eac9cf5071803e10a42d187850f1a2124118820b2aee1e2c2339071239e095c32e810905ee07043d9943ea0e30b7c2d190d70baa01ac86c8afb15522c345818b0516122b1457f8af9092a15bc1ce9070a1b32bd457890d915d9473e42b88a311425854b0550d9aaa201ac57582df15862b9c86c8aad155612542b78f2fa5ba3cba86ccae1063a2b8c18084950ade4362838c31d1e5f43641804429803e08c43a987850f163ec46a19531005a095c4248429116a228c45086f30de25844b0688148853119c118801f04161e143c58d432a621d4c7d8802d04ae21242d4878d0b6210a48e7858d1e5e41c28e7cafb161a2c0c5828afd1612575457f5071a0e216e4572507193c2277c6928a6f1de621948f44f9b99922d02797c231003e082c75d4ef5ac262d6275dcaf51d6f588c5724dc5971619dc5b74cc9abf62df2214c02f005a10a47de88b5066e332445083151cea0384848844288530c5c188833d0131095e423865d1e1e38c2105c8b320e1007e3a9801f04161a446a1878f0f0e095c579868b2aaa1a2c348852f0cc2119c61192f911b1095e00f820b0d22119c2148af30d22095a105c20b15e534e647a8fb6841734e41058771003e1dd46a186870ba2168c3bb91d70a5e19843a984671b8a473c81d950315f62aa45818b09158a3e6c2b78db914be1acc35f8d2515fe3aec2614dc58ee21ddc33094a9289534e61058771003e08c46e294cd0462007c8eb820b0eea350c6e287710b461a1c1a585d10eee14bc33087531a72213452c8a5f14c229ac6928a132aae00842338abf17162dcc59b8db50ade1acc80b8715114e4c545508175101a572c0208eb701d537169ff8803143934e62d18dc527ed0d2e46d88a311421bcc9d6420b8416007c297875306961e1c3c48d430ba234e45794e8ba5c6328a69cc6871a72473caaa4d398cc234e481d884d161a296453593b09a7319848f28317062a0e1418d884f14b229ac57a8d1d980e21e21a5c34b15e525266518d1d1bed0d2e105801f23ae14bc33087530462119c4a48d430f2e1a4c2e893470d0e081413088d106963bd420382cf1a720e147978b0d17262df45c58b73166e1f4c6dc856f0d861b144268a5f14ae290c62a8827226a3a2a797cc07191d34e6a1c843d067e0684797803d1a724eae25985f69deb3bd44268a5914ae29ac62a93b1161a2e4c5be8b8b16461f4c6fb4ef595ee531c8f28317252609dca1a8cbd287e29bc53e87af1b561f2caf1434b909a3bd452c8a5f2a6629ac6928ef3180e21e4aee834b15fe551c5664ef5909a296452f8a6b1a4a289c7798ef5281a4ec24a4c52f0cc21d4c23384830f1e25249d5951f1e9229645358adf1bba4de69bc8adca8973d344278a5914d6547c9d8cc0710f255445878ac5206e2be29d5c5a90a5e5514a424949a95a2524ab38e1318a64be68e7806b109a296462e85c115c9473e8f28c1c9c274ec44264c53962649c458a4949aac6330220ecb2d169e2dac5b68ab515a21d1c629420b95e608c400f91d7083a252424190d7268e174434986610ea6119c7098789109a082c52c8a5f14d6289c97c87cb0fea473c77a8b7d16b22cdc6828b84a39f0b4445c8441087a473c95093a383220d3297cc8b9091622942a794e2a54320049c151cf866a3cbc8be420b95ea213452f8a271a4a29645358ef5239e47a441c886515f62aa45828ac515f22bfc24a92a10416131a8f4c8792aa22b146aa8af8a39f0c5c18c82f12745384e118801f23ae10744a4848321ae174429784671c261e5a86bcd531d3a156c2594e138cc2384ca99884d14b2297c5358d25144e3bccaee90d706962bfc6ee8acc86970d2c1c9948ca1af255c43c881f10ca2bec58290d715fd) (ReplayFast.packedGroup 6 0x1dd4243852b2a621dc43a985b1108e08c472682eb289e204c4f886db0cb60dc40e1876d0ed610aa175c8471fa60e0c0e186510ed6229a112c7530b620bac1128c09001e007c2d195311026121c295802f005a16a425a884701ce08c46798d6f07aa233c61a86db290935be409884706fa3abc32892350e7620a42154cf38b4654c400f8e4d1026039c243852b0b5212d42c684670f2e08141b386db08561ceca2e87cb19d722eca2094cd109a296452f8cc7144e55946758b4317022cc45bb946316a62c746818073064257e2675d2c3271a1d1ca5e875e981316c400785a90b46039c11282eb2a62163400f84671c9a23c43c48c0928be313ca1893372c5e29744268a5914ae317462a96250fba10747278b3b1dea37f2604c847292523c6a66884d14b2297c62e8d252c4a3bcc9d788f116822d145108b2691e3213452c8c5d1bfa461c6e28cc914422cb2112c5a305d6121c29585a9096a54c43a985b1003e08949ae8c9f102610d63cb957d0d5610ac0078367908e539a112c5b1001e16a42d1801f110a0ec407382eb090e00b4a9887530b1a119c7268225134e1e241b386b315e651f452b8d0f07a358ac5734367804216a42d185b1013a196c0888371034602d407585a90b62211ca658e0e844b168ca98801f1c9a16a444283b1070a039c2d88487005a0274423823108ce1e5ca2794b51fa6068c1c181c30ca2079c1118225114e03cc3e58d6f109a296452f8c5d1a4a289c47894ab19d6527c5a08cf315310bae2d1801f09024d9c073801f04621e3c240878705d616c400785a908ce10d4a2f933706ce39341e8436788ce16a4a2f884709ca1954756837d07063ca41c2823504ee50c4a669597006221341d78a5906ce28b43a387a8886b211c21a864f0ca239341be8fd3070510d642388a31ca6236c756865b021600c41d6935485d716c4007878709021e3c26b88470ea6039c00f823128960bac36d86df18110bae26b8847003e08c439e873b286610d40cd82eaa897211c36e873d1146229c0ba88bb0f963ab4726865b021600c4124837b03860e140f3952d28923d344278a5f14c6289c47a924f0f6e527c5bc524f97022c749278ab89d5b211cae5865505b309541c140e7803e08c417680e705b214bc2e89347242e3ab4533525f96622ddc54d8ab924be522216cc01f01ce0b642e78e74a5c70bb41d594669ceb1d4c2428a6685b3007c07385a30462175404a808d05da1d4c2428ce1242e0b62175d35500610b66a6d837a81cf007c11880e70a5e350c90b8dd30226512a073c231003e4b8c1768ce9246e0b6426d84d5090e1d4c01692551d3639d43b987710c4618a440982eb11a6003c17680e70e821b6ca5440e781c2039c9d94e75803e0bb411892e305b2136c74d8ce91cea188c3c294d7287d39d616c8753003e08c4971923705da523442d861f1ce95236118801f25c648dc16c84db0ea61354233948d29ae53e400782ed2a1a18a4a8d88132a1e5302a8dc31701c60c42627cb8f17262df45ac8b85166e21343a38c4eaa1f1b6c3909484a9835434176865b06e2070c0f38d8315e6213452f8a2729822bbaa7cc6dd22f95236a86862919d212d491b82ed0f2e4a4c035957d001e204ca4686ab0856539e02081f52469523636e86570b1a5232a5fc677168552d608886f32c7952a617694f8a9372e3c55f8b7d16461f74a4d436797062c7455c832b06cd521602092351e5a0a6441b481382221b7c32d42d9803e08c4971923719d20b643c288129fa70dc4127963d28764cfa409d57d287d0d2e9f78af085b31d4c00f823125c648dc67482ed05b21dc43ba8487005a14ac92a834b037e52a423382ed25c61dd424392370ea600b492a834b2986204c42486b30b5253344268a5914ae317462a8fd32c49204e3ba94c3246e1d4c243852b05da119c32b865b0b1a16a45f48111299a213452c8a5718ba3154b1289f11026157c3b681c306e20c5c03594851a421f3c5a48b3f1c9e2cea409c2ed0ed6070c1b88813062d27c62d4875329ce27c2a54ce4d28df2fa442441bf8ea61dc4469801f246e571439d81bf0db6539c4f88848a46b52d402049f1ac4257f21a5c34b05d71b744f8865b262a483a16cc753003e08c4971923719d20bb423392350f0e1e24243802d005e14442959255292652fca6b82d90b52195c37582eb10363cb400742eb91aa5024a3788372952003a16cd43105da0be41a8862f28be58bc3598a5d27b2195c426858d17d2296452f8a57034e31745168a2718aa0b64b128d811b0e46643ee874703ce150c0ae83df1296070c5d8823513960bac3d4800309e1535e91b957ca97f007c176823125c648d491b87530f0e121c01694930a5600bc23394bf29ae1b6c36f800f29f3010412783830ca22122a6bd2370cae196c2c6964705da0c5c1b88af729972bcc57794cb03ce5482a65c84d14be289ca60cd8115d952fea158e3f2be61fdc0df8040a9370cac7c3525585da0eac5d79254a927526c00f823129262122a54c2990385524e5f4917d0de230263288c090081516e3fa942aa46b007c674875304624b8c91b82ed08ce512c3cb84871d4200b42959493246a55f474d9431299a530ca2d962f109a4a74a4bca5918ba1edcb12523591a6571439d8c410d661b6c949806b246a5294acb9431111e29f45129565292e)))) (q (q (q (ReplayFast.packedGroup 6 0x19740858f0f1f6a1bc4a8d80409f6b54cc0df845d0b5e19740858f0f29d64614110953b2a363ed2a5fd4bf16d93ed635980410aba1bac3c0c45b001a1e04a61943126b629f45408a1315d6119c23b93f716f23ed45a08cc91b6954ee23e81beaa6706fc22e918504620884a75847d04161b64359952d88ee1dcca95d3ad1e3229f4512956aaa430dec14b843caa371d4c23d94bda6d652f4018550f859a1102a7ccee71e2953ae3c28220844717e411185f0a9b34714ad74221844206fc22e85af0cad4dbe9b7873c8447181c0584221837e11742d7800b0442088c32e8f0f29b14d565c1964916f54afea668fb99a524d6a7b3ceeb14ae21349a94eeb98aa343ca738b3916b62dfc7198d5a940b1b7c20386d90e061acc3178eeb183657d45028b0b1ece581455e4a05abea213452f8a57144e31546878893140a5112111c1bf08ba46141118fb90dba1bb4233847d2c513ee611186f1037e16bc22e8f0f008200348c282210016197478a802b04ba08c4400800d0ee21e2445088332951088e11881bf044211748c282229dd7233c36d95b10881088e006800b08ba16bc32e8f15005609740998f0f238a1acc22d84670ea611dc23e92bf04461ddc7dc94c3299e3c3c77595c715e53ee632e8133005656d49aa950d11a211048488fb90edd4d56a6180211dd60c6419a862926aa5332775d52b2b723bacadb53559e32508c53e961d197a566a111d4cf0d661aac3cb93550082088ca6194eb2999088e165843b04460aaa95fc47d08ee0034005845d0b5e197478a802b04ba04cc78791c50d66119c3b8878926aa0104a4494f92a1a53ec5878b9117262d2c5ba8b2515820e3419592bea9f7533ca9f8b0b171e2d1c5908b710cee3a2aa7cd4cf0d662bdca4e94eb9a52539eaf6888ea9131e243b882cd088220a4a544221844206fc22e85af0cba3ab44424be1910a11e45f0544b91e22bbaa22d489166123c643395591f0d08860df845d230a16bc32e810b1e1e088437886ed0dba010422d84670ea611dc23e847b00620914a2288f11092203c1b7876f05330a6413f48f1a99a213452c8c5d2c4a23c467c87b7291d51161228753288908860df845d230a512c8978220a9b7485c1bd512f8d661d4c3bb847b225e0bb490b83110636530ca6694cb985e3c62897d4c3299a1acc8978f48a9832d143b6927116a952f6122952e844306fc22e918528961aac2d7865d02163c3c118846708ee11f423d879726aa00c402082c51d5a0882a5ac041295307fc1555493a6161f745be839d1635523659888f729132d0c5bb8b53290b163c6ad4221848a088413f544b837e11748c285af0cba3c3ca2554638a9e157441b545daaea3e1aa25c10b0b5e119c3a9847708fa1dc423d803126aa0104122944585923ab413f52c3a586223c5c18b3516f62d5c9f2ca7d0e8e289468151858b5e3c3c8c296089c072e1c5b68f951702565c701888ea567219c577522f96ee2e1c5988b5316da2e04acb922f1a05497e4588e6a9d5b0dbc4244bcba4be2d4a1b8c773103106fe95981bf003e08c45e583710462007c9598bcb28663ab49598231003e2f2c9f294339c9a194c16c4ea585e63a929f2c65317b60df21b8c3710a4e4c5e1b8865305b22f6c1c1824d04a600c40a0800f262e53aa9ccd4a50ca62f741be43718cba0dc43d942d985e60b6298bc16f00d12f2e95981bf003e08c45fb86570cb233c4283824d262e09340888bf7180a09f45e55317a62e0dea9c6cab70fba2ae29add597111d100640088b908014d5635994310dd61b6c98fd62f28bd4ace00f81bf25624aca175d595109e297c65e8a2705d6565c576949f15dd0bae5bf8add170e2e4c175949ea5873d347c352b3803e06fca7d900f1d5948de4338f869fa70bd44244ef397b62122756d237001d267e5d8859b133d271612481c2896b4c5c42441bf8b4606fc2d8801f0f1654c4abe81bf0b461d4c7d8852b0b521dcc3c584b52a621e14423858d003e119c756887d115222fc9cc89c516622ddc5a98b8716da3e54acb92b2938b2714088865b0d662bdc7638aed1b324fdc53e49c595ee565c4338aed27ee29f44478af10d66517491a81e708d628a44e296189d5b52e40df4dbbaaca36ecaf24d6f96622e0498f8b6c98bf522462f962499f33bcc67c956499e71e143b5c39d2a2513563a393e516f1088611082aa844b46a402041bf8b62003c112876b0ee2007c2d181bf09b65112175d4ff0f9e22341448b1e844b16c4007801f01ce1d4c0df84db0b461354a9885a90c46089425a8813090e00bc016884704623934175950f19e630d64678c3499e716a42d186231026211c1ea8eaf246a10ac3e58af3109a33ae52f8a2715da27c65778ae7086b341457142eb8b4654c400f8e4d01ce16a425a858d0462119c3cb820506ce1b6c215945d0f9633ac45142258b5212d440985b126ba327c21a41bf8b62003c07382250ed6168c3ba84870a5600b4a9887710ea616c42d48847003e08c42338e4d05d633cc40981bf13e21b6c39e819d15e6213452c8c5d2bca35bc5a18ad516a6329454d4d6f8f6e561a679d4310b52168c2c694cd109a296462e962529864edc67987cf168a1db46fe4cf3909a295c62a888f253a1afc604c7b716e51db66e28b4485d7211ca5a82eb1d5e4d6c91a476b8b62003c00f88850b46) (ReplayFast.packedGroup 6 0x33e4010813f028647441518a6d1142215c0759510853306fc14c869104ba05943b986b30f161a2c7169443275a119c5768af127ee29f49ad8d99107248ba14cc25d02ca06fc32286b30a5e1dcc3c582991ce238b43d687f30f02121a14cc1650f161dcc12e81bf0c8a1acc29786870db6121ca52952c84bb1e140b2c16505321bb411881bf0c8e09745f28f0f285a300c3fe868b0d6614bc33094d508b61d4c23b8bcb0eee35ac6c28d4f2a5136166118d312a5e23626b5c2a3053e1dba6a7d503207656e457d8db916052f2e5e58b7117122cd45c88db519ae4d6a5e5cbcb109a295c62a935b16ea36e459c4bcb9f722e3214cc7fd037e09743458be50fe60594787845b0d66198411884670ea611dc5e586f10de6010461e880f26ea1dbc43d829f053130f661e8b71168e2d5c5bd8b891bf62cd261ecc3d24e22d545a78db9165130f65a28b43164e2cfc59d92a916812f2e7878477037e097434587f30ffa059422d800d0d66198411884671796535461e88d9184655a43bb93ad1dd635aca4e4c3d82ca1ff40df825d0d1638b47da82310a5e3c3c006845b08ee2f2c12f875317ca31ac13f82cf27f61e5a5e5cbe50c8e300c7da93fb21251ff60b28bcb046206fc323825d17ca3c3c3fe942d1806535414082610d161fcc359866108ee1dc47868c3d16e22e0c5a38b9116f62cd459094e70e8e38ec5408a131eee476c8c9870e987b2f2c3b8825d02ca08c40df864717ca1ff4a168c0329aa1acca9f8bcb15ed300e1dc8c028ffb2f2c0df825d0d161a5c5f287f302ca3c3c32382310ff92f2e0df825d0d162f9437886f31156538c020880125fd1ff600586b308ce11dc3c487711e1a188c6f987fd29aa3d9a3fec0210772374c04e834901e6383caa68c3d11e22f2a12ec7f302ca3c3c0df86470d6614bc330823108ce1ff43588143027e051412e8a050dda50b4468943108b61d4ca618d4f1b561ddc6c283191e320c6c53e8cbd269936aea619431257d353e1bf8dd3053e0a5c151943d0ede11045cf95bb29992816a6694ad2982525c426425d8ffa281437594e302ca1bb4a188f0f285a06fc29787f30d62051409f802b001a191c359866104621dc46a7825d291253ec5878f1b1725353e376837f052e0a8c41b88d508760c6c57994310d66517457b4a05837e14bc3f987fd0d62051409f814302ca3c3c3598661140a1bc437994e30082100400584670ea611dc3c487710c460084a348dab299e353c18c8a6d01d60d3a6a7cd4f1e2b37bc8f44daba8d200843118a6714da0d240778c5f10c22bcc4268c5314b231745358d552bd12816a18846708ee1dc498f47fd88ce06fc33086d90dba1fcc3fe94690a5e1a34018871d0e363c3c97281650d6608c423b94cd140a559c6d587772a86384c62982c7183611026d5d567275a1e5cacb91431d160b1418d844318a528160df87fd02ca1b643f98f0f08ee533436e94310a5e1a3401892e50c8e1acc118824506fe546c1d9912f2b2a56ec9d647fd9e1e4b940df871b0e3214bc3468031059220dc3fe82a302ca1b74a1886d90e3a1fcc35986610462119c3a984770f1209fc78a8a0528d23bac5348daa9e2b06fc297868d00623c3c97282c90e361c6441b82a30ea609fc3c484770ffa1f2c0b286dd28621b64359951b07664b0c57b47f388fa3c3a0b2cf0f001a06fc32286b30a5e1984118846717562f148c195f30f964b94a1680410de605943f98f15264a00ac13b82730d623fec8e2c46710fe236421d831b238a56345c851c595e6450eab3886b1f0d3fee71f887e9e2b1bcc3598661049a2f94a2f946910be223c7fd8a7c8fe73c3c0df86452be6460c02086f302ca4b945d587cb178a1acc330823108ea17449a38691049a09dc13982750fe623442208f1506322bdc18d94c71e3a57ac5408b71166a48cc5c447f39e1e06fc32295f3230601043798691178a4d1c13a827304ee0934a1684750ba205945d587cb0d6619841188e3f0fe6110478a83190636450c5c795eb1725450e6039143161e3c6e5928f1b1945450e78e95eb14fa2cd45bd914316ad3c5678a8b8f15b62e4c59183212bd53c5660393b114de29a465e8c55109a223c5c84f0f837e007c321926899e708845ed8ca684430bcc1248382837f06fc00585af08ba0dbc110865686df221432e8f0f10920dbc8e24221a9d606fc22e9185044208c478a8cf2a95322d4220909111413c5610586ed08ce11dc3b991fb19f133ce67994eb0d6606fc22e9185044208c4a99803b08fa3c5422e85af0ea611eca9394a92986533c57a8adf07fe5504739838d2a2552a619b8c1b2a713c56a99845d0b5e0034005847708f600fc2c2878d0ee653e4355865d1e2a00ac12e82dd295153e632e88cd1e2a53e4099885b0e8954ce35992e51f6a11f43c0942d8dd650b27dac55d102d33cea9981bf08ba16bc32e810b1e1e53ac8c2822104623ed46f98cf30de21bb4020847d08ce1d4c23b87730f1a11ec424802100620dbc1bc8cf904fe0a74450885710b248b4a88d1f918bd135626a8f5c9c07544458e4cf39f6a54cc0df845d0b5e1974a7586b3230a0884118953b08fa50c400684770ee61e3442486ab298607fc176837905563c641568a7b1c0629ac57a8aeb260633cca9e553b8b5e1acc22e8f0f00821574375847d0f013ed60df845d0b5e)) (q (ReplayFast.packedGroup 6 0x343a987f30a5e19842338c53040e3584a5288d9187a53546118a5d1b86541a6b0c7f3037e0bac073801f0ea6003422e8be500161a5c2d781650cbe045401d8d611dae44845e24d618ea6097c2978e1729ea4e746114207837e039c00f845d05d61a5c2d781650cbe4b541034c539e1a31ac3cb94a5059e470a626c3ff15ed29b60109630905b21343ee924c85d7039c00f847708b611742d7800b0fe605940df852f0cc208c432f8139022a00c4358815f05d64cbc5369093178a09dc139882d11761102416c467105929b60b295b305d520b65798a6d28d10bae073801f08ba16bc0b2865f001606fc09c8115007a0baca52943e85d7039c00f845d0b5e059432f800b037e04e408a815f0fe614bc018847708b600343a986610462119c6268ed717562f143e5882d04ee1104175946914da2e4458589491641313632f8139022a00ec29780310cc2119c12f82eb189a0b4413f8c1b1c2d3136a34935314db559c7098c5285d704e4162d2d50bf1039e3a987f302ca06fc297823105d6039c3c58fb10416228ca9885af1152564a073c231037e039c5f28a0502ca29b432682c4940b211c3258ca6858b0b1423b82c982ca361432f42c581ce06fc5f283b904c20bac860868b10e60b243a987f302ca14bc330823108ce18bca9884870f2e111c2d7865f02220b14424482397122d14a478dfc858b229c17683790f9609fc15682c5008214cc1a88af1189a281441d8aeb10462d1c59a85b90ade38044f04823909a37f452f88231c0131365978b6b28ee15bc6264a0595e62134aca8a5914be298c62e8a2d1486289c47a88270a3a208c6fe85c1107e1d84502807b0256049420d8ac6940b242401489711466274414587c709e21ea2411cb3f0ade2c9a073c2eb05921fcc0b281bf0a5e08c4233882309b6133423b878f1aa6039c5028d610d62042c0a291d106fa229c42392f49ac31a3414c8030940b19846b0907314093586a34944918a651f452c8a6b260635544308bca90470bac16487530fe605940df852f0cc208c42339531090e1e5c00585af08b6197c09c80310d62563c4118d61242e0bb4a264d619ac222ec9b58ae5059e110421e819d063636eca6685bf275d3586a2094cd1ac20c846294d61a99a51a4629884f073a2964535917b1797383c5a948239daa1cac6a942eb85921d4c3f98165037e14bc330846705d61e343c58fb1004254c42d7845b0cbe04e408880312b1e50fc34593210772068c43f885710b240049168aed15e2208c57b8aeb27ee1afc53e8f1890472bb45ad8b4f16522c5454993f70ade06146f442eb85921d4c3f98165037e14bc11882eb17ca1a5c34583b910fe2364a5e8d61099a135c23b82990d562f2c23b8de310453586a9884870b16563c2d7845b0d56197c2af920e85d705940df852f04620bac018810b028a0df442382f305ea556a3b5c509001d0bae1648165037e08c417584cd09ae11dc14c86ab0ed62f2e2af8649122f1934536476b846206fc16482eb08ee0a64a1880e70f1e00ac3f9875302ca14bc33084671bc65964a34876b297a208e02081110442003a3b5d44910461daa175c7f3037e14bc01586b105920594330823108ce54c424387972b1e16bc3558a6d28623834088891705d65334a34944118a61dac1908d6085d708c40df81650fe614bc01586b12a62121c16487972b1e1aac2d78a6d0222245c22d8e0d0e06198431785dd05d5245e22d802b0a5e4daca8d82cf0082157c397873108810bae3cb8af505d6565c57b42eba8621aac3b58a7114d2290c62a8af71e322bc448b8041048a0b1415581e705d6533248bc89102ba14cc2af8561104e1b5489989168ed721e4981876b08550b260b282310f0a45f43a987f302ca06fc29787872a62121c2d7845b0cbe04e408880311c1a0b241dc887f106220a45e5939c85931fcc0df852f0f0e54c40b284870b5e197c09c86b10062563ca18811108b600343c487530cc208c4233862f03fe36ac16487cb105a2bd478d8879070a09fc7718b1b16fe40dc5694f1b94de32f4a3e8af29dc709842238235048a3b8c29980409e1f288c5138a6b14be51f457b8ad9206e2c82771caf31e92296462e8a6b145a21e42158747203e1ea427883cf15ca1704095890088572e1c56a903716390b262d7865f02220b242158ee300813bae5ab8f4d1c7538b67168a23144e317452f947d1b3e2d1a71dcb5716762b3458a884f10eb21d452c4e2d9c1e341459a9271164d383e5c19271168520d6a4f8765092a2cc2215c57b08550b2641a82c92b1136ae46782d126d6110421e819d0699361608984b49a9f299c176827529b533e65ac8b371a062df2679c7f51755317e7a48af285330a64ac74bcb848a5622536c65f0442329c17a94f68fe7168c23e9269003d0a663268cf284bb09dc3d9416582ca1e2c14c86eb0dda1b640b2825d037e191435986610ee652943f947fd9fde2cfa3f9caf715e23c645408a1309ab2b8c6da8aea88534dac1bf429982ca06fc321852f053213545f288a910fe0ee4214800b001a53d23c0cafb16062bf46fd8b0489ab06fc297823102ca0a6410587f30d62051409f814300561bcc378825d0c8a190c33084670ea61dcc3c6878b10923ec4a54800b001a0104af98781299e33e416f82f706320cf457293af0862317c2c784d48f03) (ReplayFast.packedGroup 6 0x19844268a5914d62bd443c82712b020f5c1c2837d02721ac428883d71e922964535866110f20e141bd89fd06fa044432681130b5208fc75792350a662bb47a48a5914ae315452f8a2715d62bbc1eb8a6b0cc221e41c2837b046a28b43ee87471b0e360444787a905221b1422884f0847f003c232848915da3d2452f8a27283d06be57b8071035e1e1c11f8b7b0e532d1c59a8b8316ae2974b22423f903a1e243c38071035e08fc176801f0e522fdc3f947298f121e1c03881af109a2964535881d047e0bb46279431003e198443c83850fe60bb40048113275208ba16dce7f281108fe62782db16962e445ba8add164a08fc42642db8e52313ca18933705b62e0c52e87dd25850b6e99b8f4d28fa295c62a82db086a22343ee948c886b393c20e42db9dea38ea0d7c7870f12007c2d482db17ee195c32c84e5021606bc1ea8754835f50c41a881af15ed08fe33b8874835f2bcc7a6947d086a296452f8aed145a289ca25888d02ba2bbc3a38ae31b0e36043d48493052206bc133901b047d0b6e2d480710f0e1e2400f8e0d0cc2207416d8b4b17222e4c56e8b2510ea213221acf4d28fa295c65e8c5508690b6e5798f010cc216a4a188f4d28fa296452f8a57197a29ac5138c5515ea10d4a25842b07ae2bb4446815d0e8e2b8c16d87bd1b021224249848f052213c41798bdd0eaa079423284fd25ad13c6516862f06f608d43d4906709e108c632f8529242e08be6e9838105420962111c465001d01c60388bf728621e1c3c4822f044630d42bf857b1cae042c018823103c64952411c48b006108be0388bf70f0e1e24111822f05da007c3f94817905a2bba3f9c8490eaa16bc0ed800e8e5350c46d98def1e9a51f452c8a5f14ae298c65e8c5d144e315468788f5086a51cc5bf8b871582360c59c8b9316b638cc592945924de1d1c61c81ed24d6356c0a8890d248a2402117d43115ee1ca45bd8b47166a2e3c5c18b211b662d5c2c783e107be08bc24a8a6f1a2649bc487472b99662f3a394d47d14ae31547a68cbd086a297c513944b15da22344f844dd8f7e2f3a21ad4fd11224c2c21a919905122df221ac28917090f560f181db00620bae27e800e844701c42d4865902221e1ca86928317ee088a0dfc27d07a901c6344868d006250c43c3878900e206fc11882ed03c648645d792550c52044c6f18ca7059315ec2124231919e36ac1eb83ed07de36cc57b8f47109e295c62a88910f96122c2bd8040837f1a2434680310b5206fc17681e3183a49540898de300ae44ac32f41bf8b521a2434680310f0e1e240df85f12506197c42483751b5506fe344868d00620b44467936b0e5a181ca6f40718d121a3401882610cc21c0ca1887870f1206fc5a48b7d170a2afc5c78b93166e2c8c3a387dd29360cac4278a5914be295c6278c5d144e31542ee8d87282643ac8cc848f092625ac1f088e1207a44a40388dae837f007c3c487870d121a34018881d037e4ea43308eeb045e29bc215943110f22bdc7879493086a2bb2117ccbd046251f45bd8495166906fe2d48e0d003e1e243c386890d1a00c43309431045e1224941823114de29f443c842b05920f5c0df42c9859250c4244823114de21e41c2842b0b52197c089837b05e61d5400781ff1e1e09e4254811505561f2c16d897d16fd0b6e6c38aec859316a432f81130492091400784a9022908c65128cbd28fa05945c8422f8b521a2434680310f12007c2f885f90e561ca4303822f02da398c201422f8eaa25bc4fe820784fa0dfa0dfc1bf15ba355459241bfa92638d20b2cb7b1b0e2e0a00fc0e70ee6007c0b2823101ce228c10388af037e21ec3488be527fe229cae5880d22fa4c543a987750eee350c16d800d238604562d780410222197a00fc1bf040e1a4434580e70592007c22d86970b5e059422e865f25aa002c08a8c8102be00ec01e800d17ca14bc330823108ce1dc43bb95691a624fec3e58817178a09cc8e2822f14b90b2611881bf040e2f9450283b90d221a2c34b80e702ca14bc3a987710eea1ddc43f858b2a62121c46c865f0016116ca8d9255022201042af87cb10920de413f82ad15e63d2452f8a4315e2209c575825f8ade2b8a103c165037e08c410385a3268e11f400f8917040e11f400f85a30591081e07387710eea05940df852f0cc2119ca988487001616bc22d865f02721ac410392d5022a32041178af2840f00c42d7865f2b1e0444103946917961edc41142078be2181c4ce40e782ca08c410382eb17b206fc175868b01ce007c23b81650b5e116c103869708ba197c96a85f90a5e1e14990878d0016045401d82db001a00f45f2875308ce529412f827f1a62501ca8142eb840e039c00f845d0b5e1fcc0b281bf0a5e08c4175820b2b250bae0df852f02ca1fcc073801f0b5e117422d8477040e1e14175800b0cc208c432f8139022a00c4358803d02be529426e88cd267a216c21f827b08851376a6a8af715ea10c4acb8a6f14d2289462a84dd1c050bae9749592840f039c00f847708b611742d7800b0fe605940df86610462119c17586970d16197c96a811502be081c99790c1153e58ec4114a9f88ee188c00584670f1233cc4558d8b0042229461183850f9602740758a9f15ce49c47168b40840f039c00f800b037e0bac34b845d0b5e059432f8115007600f43458be508ee))) (q (q (ReplayFast.packedGroup 6 0x27f410381e480e3036c0388789003e2efc176875503c6297477083b5242e50ac280882b0a62190c4244411866a10425dfc9f1047e287c5df4bcbaae256aa5dfcbc50f66194c020817105b22f6c1c140db81b62bca502c16d1409036e00f80db0eaa2a7e0ed82ed28dd29764f8823f008128160a1806882cb163c6f840db80e227c411f87870f12007c0b2884d0eaa27f43d787b30f960bac1eb804101b60444423838285d7295c62a8a5f144e2244784883919f1036e28089fd0082044406d865905d6474435849f18ff241323fbc6892a9105963c4801f109a295c62a87f702c925f630394188fef08fc3aa89fd0f5e1f2c3fc87f707ae3c2457a47f793fa483c1754165909a295c62a8789003e05943aa87f715e9256e2fc80ad0c591fde2d4823f13fa1ebc3d987cb0ff2140478483d70082044432c837f08523c0226ed2e703c905964268a5718aa059457a441da50617e211fc5070fee1eb20b2c5a90eaa27f43d787b30f96155c3fc8f0907ae010406dc111040e4c62038caf700e21acca1887870f12007c0b2897d01b627c20d7c3ed2a1d036e3599431035e168c20e8b7d156e2cbc5a8884d14b2295c5308a6b18aa284c06d8b6b047e10d206dc6b3109a295c62a888f0f96224c53089310b4616cc31787030d0e1b6c36f964d0ba617640208a9927a601ac1978013059a439406d80ce835f0be43598351035e1b6c36f841d16fa2adc5978b7716822d44a3b80410b1e296452f8a5714c20a046598c5d14d6258c62a8d0f126249ac4478893205e05646f5891b12b602dc26e8d9110f204ac022807c92b72d448178159120e266c488895b15320cbc00983e71f9a41ac15a8bce92fb059403886b328621e1c3c4897d13e32dec59a8b8316ae1f7470a8d0492fb007ca1886b312fa168c627884d083a296452b8a61156e2cbc5bb8ad316a229ac62a8a13111e224c14a83d713e22dac772823f02920f842e985d90e022c6c31580e30a9e1554070853126d6466a4f8c6b3109a295c62a888f0f96224c1928a611262168c2d9862f0e061a1c36d86df0ba61764020861327a601ac54c82cd002634f487280da883b213452f8a57144e3154687888f112633b43ee8b3116a62ae485e84951d0a10746ad497da6aa213452c8a5718ba29ac62a8d0f12fa223c449944516fa2cbc5a08ad316a20a543f1858f205e49ac0ac89f109bb1a0426e49f19b2221e403d83a3179d25f662a8d0f111e1f74a22416580e21acca1887870f12007c36c86eb0dde05941768e9a835f213452c8a5714c232f45358c551426223c44981af052a1f8c3ee8b7d165e2d045b58e3d19923ddc43c870f0f7e2f3c0be934a82cb2bcc0b285a912fa2df455b8b2f16ee2b4c5b58041064a0a044298f8714b2295c5308a6b18aa284c7728893047e05642e985d90c0201ac6618a9892fb05942d985a9109a296452f8a5714c232f45358d2518aa24c4509888f112633b414a930b0fba2e145988ab916da38f47eb823f0ba61764300806b1536330c0098d3d02b23f8c5d8870b179a0f561d18878847f224c44782950cc24d1c43c870f04c247f20b2c23f16f62d1c55e8b35171e2e0c56c8b710cee1f749c5888f03d629f453d8a8113be28945358a1317e205947678f77091e1efc5df423f909a296452b8a6114d63154509888f11260a5498581af0fba2df45a08b6b1dca332484b41af9126223c14a8b8516622d0c5b68677254901c657b823f00e2168c3c38789003e06bc1ea851b8a3610d62e985d9012618aa1eacc4f07aa2dec59a8b8316ae2dc43ee93e51c9d0f5662785a32862213452c8a5714c229ac62a8d0f14260f5455b8b7715a64f645a88b6b064a520c44783d70fca3b940ac90e707c217943308b1b1086174c2ec940b0c56038c1c280e123350f564268a571a1e315452f8a2707aa2cc45a98ab916da337435f8495233a3a146ad90bd083b056441f859b17a10f563df884d14ae315452f8a2714b229ac3ee8d871b0246643de841d086a223c1488acd1d9e30ea0d7c071003e0f540d7896b85da168c004811317ee0234118868f0fe7078c53341af8b46146c6a68657035e176228dd3a9268d0f5657980710f12007c576884d07aa2bba207cca7268d0b06486897305810f5652b8c5514be289c2d18d87233212241eb875513fa0bac957860118c10bae6a6837f04fa4d1a11fc0710b46007c3438c7717ee195c2e985d90c263cec0d7c75503c6076c1758b9481b7004c1978b77109a295c62a8a5f1a4a258c52c8a6b163605fc06d81af1bd627ec341851f0a3506bea3a888f07be103c368891112b63f3206dc87904e2102c4488cb726e101c63c38789003e01c40d780db07aa2bdc176823f0b621fca394c75503b62fa21eacaf7189e50c499b8729109a295c68783d516a62db435f944487ab213452b8c5514be289c52c8c5d0fba361c6c0841d086a223c2a18ef515622cec5948acd0d8a2fc42478fe481b706bc00f85a901b62bdc11fcaf315da08fc5fb86570cb2042c1ea9254847f213452b8c55047e0f5c48bd19915dd08fe52f8a271772044c085864d24aa076c00784650912507a06dcaf715e616a40d7807128621e1c3c4801f047e195c32c92831d3616a41ba8c050be217e431680db01ba466a43ac503001d20b62818040847f13c411f82f3258113c601792d6847f) (ReplayFast.packedGroup 6 0xe4440b8755180b078c0ed8be5264a22142808d30902f2bcc02880711e1a2b7c57683ff102d0e46028839100e2387a028c05115ed2f5e340867f120107c63e187c10eaa2f340ea81df02362f5c992405195e607c4038805101ce30143c78adf19562132661c08f063132aea63943f15ea57bc52b8c5514be289c448888f154e2bc457683e30f8643ac5768af10f8228143aa81e303b64c940078501008600c408d89051876239462fc7490ebd2e862d18ba0980b07c402880e71c6e1e5a0f8c07100a207c43c79536977f17e426885f2953f1f045e6457783aa1d52175ccc70aed07c60288797040a0bac03894c701ce2a7c5df884d0b5216345788aed15c62b9c6fa87d30da207c25dfd4c7109a296452b8a6b18aa2bd45788aed15861f4c6ee888f0cc21acc50287550cae19640ea81df0a02003c0848030953f01c456f42eba87e014657b80e705d601443aa81e300e2076c992850910e9226e2d1889a90eb2fa443a489b812a301243acdf9001d0bae1758af286eb23ac4ec83748aef2e9461342eb80e201443c480e70aed07c624a8a5f144e0bac681876507c60f940f8483187260b841ae4739864a0cbc543472583da41ba2bbd4c71e92295c62a8adf0aee192e4488aa704262b0a2bbc7cb143e1eba1bac4c7099214642ba405195ee014457a42098b461a1cb264051841201c43c3878901ce2bcc4268a5914be295c5138c5515be2a9c5768aef0fba361c6c0919915c63414249848f07ca2b9c7f282e922da1654025805115ca330c9f88a88841301c43c487870c5e08245bf8b91161e540c5c98b8715822b7417083930e060c9486a884f14b229ac663916d1bba40242da8913046d082657a8375299e08245bd8b83157a2b64585821320760e4c6d991990b521b6453d8659131a03d4a9142099e92295c65e8c5515be2b0c577820904262a9a1bac66115ea317c52c8a6b1df634721b5d5850bdd0b6e3e98aec85ab565c44842aba68e353212bc1b7045f06fc7cd41b7836e2cda0dfcd5b0b1e2b920dbcb270cee2cb206dc01f0eaa2a7c00f8755045e1e1c3c4807113fa036c0f2800905e6095c0db88b7117206fc085942f0706226c1fc8af5109235341a485a9016a1ce4579884d14b231745708ae515862bac8c88a88836f07944fe81b707ee0fc41b58c0105aa50ec3ff854b106d06de0db82f30706042c08881bf0556010437882da8557200416682aa84af0bcc00f8577070220c408588490062195429840db8f1227f4038827904fa076462981ff0abe300406d917d06ea05ac44b82568abf21d4a6e437581b645f40b594631cd6010216ecd5515c10a663789300845f01c400f875505320b740f181db045e0e143308af3109a2bbc52c8a6b22f62bd216ec8b9116e1e244fe82dd03ca4d1c1798f010abe0e0216ec78913fa22dc13e81d909e20b7462985a311360fdc1fc800f109201041ba85030cbd0b6e3ff88a48533007c3aa878900e20a640f181db045e485c1d5852d05b6192c1fb83f905aa4e0c41b464b85da0e0c323811125422292117c2ed045e157e325884885331e2403889fd0532157c0f2934705e615dc0a28f0100620fc429683830802191c0889383114915de179838106f6042c1fb83f1180200c416a87ff0aee20da2afc78913fa01c413c827d03b213c462982dd07ee0fe400780410ffe140c41b854d1f490b7606d864722f90a6636e87f704f245f41fb83f919560102038c01f00e20b743aa8c4f0846157c502829917ca22141dd80310a02535a14cc27d1dfa0a64442455f8f1220a480c4423884621f216ecaf715e601c400f87550abe0b740ea81df17ca21f4a278885077600c439288f1801e0bd42d888488e4b16bc5df84fd0e4a115a16ec071003e1d54627855f2b2e1aac3cb89fd11e207640db8be510fa513c44288c7070a0eec7a682dd0062213c2be8a5714c614c462a88f509f233cc1eb8e3529fa2e047ec8ab891e31d5462789fd0d56079413e888510fe314c34588d9001e27f40f2827d18a616bc25088f11b070fbc6b0c3ed008120ce01e84028abf2bdc5798789003e01c43aa8c4f13fa4d7478687870abe0bcc0ec81b717ca21f44428831105220cc1dd80310a6213e467983d706d6358432788489ac319642d4947d14ae33e662a948327b24664ac14cf385e60e0c155920e8abf1e24038801f0eaa313c7868f4d13fa079413e8c530abe1acca254c5385ea48fa627cce903c62f922afc01f00e21d549ae8f0d0f12079413e887f106220a4007947d14be289c7a6855f11e251f452b8c5507ae2f66959957a91e3079413c89fd01b60444a5a455f8a06157c24484a9283e2ddc9ec88f0940b16bc627407197b201c4502918318a652ec9084c53a3065294284864f0c8a140498b9398940b2f640388a050b5e16c4abe85070caa2fa412a82d90f5e52ec40c4a05803e01c45ec8755189e2814abe8c530a02141c12a81d90f5e33c4018881929764742502c2f50226190c5fb865f1dfa52ec2808507006228140204c53803e003c627c50908ca1eb461ec55b294930169a385d884630bb4089823117ed2f6e251846497b301c4a1f4bd18b5e2efe32c8657021613f40184a5d8cc2323a321c11317ee329c1be865f268e1fdc0a285290d61137e3fb84de8943128400744df8e82137c39f407180e22bda103c75501b7)) (q (ReplayFast.packedGroup 6 0x2d04664907280d3168c02880e70f121e1c3f088b9105201a4a6786dd0dda146e426851b14b229ac7a691e92b4e198443b940b158501a636e86ed0de61bc43d787ad2b7a1424327864522fa213452c8a57008229ac687824728b601a450f517d886a287a3f0c0e700a21f844d38d8b1ce72f9413e87548fc301443f0917c942b0e140208441274610f2415c1e3268e10d23f0caf500a21f849b890c701ce3c54a678a150f0e213452c8a5f14d6289c5718ae710561984739482b913e20ac40087412877058c1fd5371a87601443f093712891512e294865ea893039c78a94cf142a1e1c4268a5914d641bc9c58eb7109a297c5138a5914d639ce43c90731ce63654682543b80a21f840738d4d268e3c54a678af500a2039c4268a5914d64ea433091e926e30fd41f993709e2b1fd4a1747e195ea014407388b7117220a4a1d8787285e533c78a87e105023adca67884d14b229ac8378a571a1e297c5138c5d26aa41cc43c82711ce61ef43a3944a8fc350ec02880e7116e22e44148787285e213452c8a6b20de51249c58eb7299e213452f8a2714b229ac62e907310f209c473987bd0fc23412a25d44d2716340c0df87df0d82512c572544d8b52489442447e18fc21f7c1fd8ae50292512e83b8bcea89301442d493d307f53c5602888b7109a296445c878901ce3d3478a9441a95e0bac565867715a120c64328830a87720a4073942f299e50ec57a4f1580a222e478a543b80a2039c6a688b91bde50ea6a6cd4d21e205a4a40543b8cc24d1c9d491e8a85f52eca15c7af23761d52207c2f5081d48d64379234a83f0f5c4525407934e2f941dc8d8a881f191c2075405a97e2e12a00cb2716522b242c79234a7ef2c1457f8afb290e356a9fac83b10de56b29f2c82d0a1928562d48a14933f331c1708321070e40b44f79177133d28563768a15053245f4400804127a71bb40b681690cbe10765df841ca7931b74346939d83361d029ccc5a30cb252042ec518594d6552c8f4513f8a124612890c70d22413fbe7f787ae913700ac44d506f966e06dc8374a158dda227a044c5af142901a600780892c0e003c5f482f10cb201a435986ed013e4e2c81785e9227e2d029c5cb591dea2c546518afea70722ac8d75371853201029aacb1919462c0a9a9c085001d4d3645b889ea66f3d8481750cf8fae207c8678bb0a63f56d4878531790863eca97fc5a30d2243c4a2782170a0256d297bc58f1f2d4b4e96985870aa21eb2101c29f037a080a7cbc86b1f2e3de64358f78a5eb02ac00752e78c2e174a96bcbe30d2a21f2961cb1b06422b4a95fc8d910f93e36b2a8f8ca35f46bc43e52afa7e24abc23a91e4a55f4fc4936940528cd28062b088268d0b00a45008684a55309540e14e9f9d3e4792952c04b00fd49fe2ca807ca4db185c91552559fe2500446f525385ca23924e2c2f3138949361798380a47f0a841be523585c2252a6cbc6571b2e196a919c24506f5484679d90f0a4034dac1f68440851725a41454ea790ce3a9a8fed25117ee4716794800ea38703d4a85519b870e0c84209519395fe0b84566518f96060b84568518382be01028a9c5831cc5450e9b58ed69f373e6c32f512f8b46174a895c19329010aae9a382ab0cae14045ca90f0a25300349e447f980821fe4ade4c7d919e31f2890cb031bba2b420e8c1d1049609fa873c0150995425e0ca8731269e52da839cb0519462c6a837cafb19462c42835c5011c99190e17a864325ee0102823c509047e27c408a502b8c92563a4dcc9b90935406eabf87b09ff716a408982f50c8632741c186ef1fdf094c0204fe39c9a3a94280936a9f730bd43214fb590be29bc1448e0187be38027cdce4d1e953dde9a391529ecf092ca584bdb8a122f6a78dc087001d3c3e69888849df701e40c44eeb872e3e72771d21705da3b5e1be837b021638ea757c85f0d861b145d88bcd0cfa0e8443c4e3b849a00c2717cbc5001d38b653188f514b229ac1d0927f10f133c65f28cf09c2f14042984e15856a494a709c3a524d9383e5e683a920562ec2700d26f231d37e6340907710f137a60c187149b77233c69bc19d1a6d34e6099819e87ff4b145be4391960a1f74583408d8a02085a038c08d21e1014657b805101ce0e4403883ff140a1d546fc8b7b17122c2c3e98d390f1e07540ef8b35001e4c945f285b10a02221443e8217006223645908141026e37dc878865914fa2d1c35986d91a2252145ab4d3996162af469c89f91c1e40ea69ccb0b17122c846dd8df707ba37a45418d3915b137e6073805107fe1d541c88a0500e237e4102878f03c207540ef932517ca1404442887d042e23642808031026e141c5f2800f0b624c6432c86d9208e4fd26fcc0e700a20ffc3aa839100e237e47008e0f8782192a700c9f92aa937e66dd8385240237a613e81db1a62370e28093248c97078c5f2888487ff2bcc073864b1c6e0ffa6ddd59111090ffe325839100e2014407383fe9b670c6c6618f3487ff565c6798885070a0f0456f85eb07fe2a0c47a8dab95e22a9c7ec8ae099e74ea45f2464b80a20e44038864b2b2e039c67988851b560f14a9a878f1b6619642d48e2e9b674b543c78e2f0b52107432b4dabab2a361661785ea99e72f94655c1df0ea9192eacb94d51e922b7c52b8c550c95205e01e86df1cad0e4602880e700e2) (q (ReplayFast.packedGroup 6 0x1a1c308801f0ba5349e00580b0998b18142d48cc518df17c4941818c977f2d6c3ee8b52943f2d0c3ee8b4a92b728944ad498f8f0a017a49fc93f144e256e6818ae28e53202497e44b998de3642141c89f0506228a20ec57f18350a0e1759226831b195c996865e8137077c13f405f95e601a404d8a1f01ce017c0c684df17d209a45f2828312b6076cb0888148507026c0288a1f01ce017c0c68be904d22f942d790c106b600b427094d10cb509a60ec8754831b017c073872900a2017c45383d70b4601a404d8a1f0b524304073884d14b2295c5318cc711ea063420e8f4d110a1d541c281c504d2189c5ed8e51050510762d885af17ca1d540ec800e831b017c02880690136287c2d488a707ae430407382050f1e2efc0c6835b01ea00b41558e5680bf026c0348a1f00be137c20e84b90cb1189e5bc948f1702189c56b441d80d210743cb80510136287c073805f09be411c8608be50d2a1a5c4c793a915be3d34ad38ae715de500c437934915c92f6e55b8ab90e8e2abc5588ab9154a163c91a498f89be38e220ec09b00d2287c3c7898f083a424a4c7cbbf013513862ab850c80bf026c028805f09c1161e8788cad1109138632c88a7262212e65ed884887a70034ab7882c86b722143aa827d07950a0e7ec8ac684d32c245548fd915f109065b68185153506364268d2714b2297c0dd898f1346331c51394ab1c060b8419083871ace542c8cd826906b621bc0d58283039a09044b4894e80bf026c0738be527520144034809b143e3e3c1e98bbf0d221a5c34a90c106921e5c0738051114e0aac2c3805f288e197c70c850c80bf0144453800b00be143425c865f031a3acc0b493a5034613840764bbf97ca039c65543d387a6107632c865729a610721e9c0511f723a7486086950d2e2efc3cb82ab07a52efe44f887b17ca43040ef8bbea08f1a449cc4e3985d60f4a5edd6391109267e8ba899e977f2f9474e8fb917b50f4e5df83d30c1638e40584fb9a7a63a72602c8850cb209f409b8030943f026c7dc80512182039c3aa81c5180a51f456f8ae114b2331c50f4fb9813601440738cab21821d545f2912903c2075444283cb026e4df27c7c68b193d363e52c8c5d19fb2b945618d5d15113326a148f0e97b7562c1fd4a1f9ace2b0a50acb1f070e2b5a04dc09b15e9256e2d888470aae2fa432d81db29b119261708a6b131a555c82e8cfc8447156c2ab822289bf00f401d8814813701a404d91fa855700f47c741bb960a2c2457d8aff14422c1a057c8bb23e9026e57a80511b1e202c05780690c921e5c3f082ab01ce01040dd85af0b62003c3aa81db0b5e16c4007880b0f961d540e291bb03b21ecc3fb85010caa00c40c784df117622647a6947d079a05cc52c8a5f028e331c521806b0136035c39e95a70ac20c0c56b8aa518c62b1a0ddc84912b61d5413a82790376078c5e2800f021e552c7a4865914b219845358879143e22ec1fa8a14943f3d248c28a5892b71fdc98c86568c9302bc0738cab0fee494432485b10aee003a324c051015e039c65587f70c92195c98c960f19911926073803f101250aa155c0e7223e0aac3cb46278e8e48d2175c55b266102be0578069287d07c6251933480bf017c71c865f0a5219620c6c627270102be57a82eb03e21e3c50f8051101620240738069015e213452c8a6b0082552c3aa91bb27722f143d9850112b616c43248655001e07640ed80311e8e51048f4887907ea06341c281730876051c06a80b292b721249fe81bb001e079408784f10cb1255e92884f1225102be2d48bdb177e212402080af1c0e003a175caf501ce07c43c789570b464ff44268f4714b22b7c1758ac292af44a43aa82751789089ea788acc83e3287c57a80e700a2202440580690f2e0aac655895b096e02244268a5f144e296453587cb03e201043aa81e103aa003c2d8810f0cb219848f4805107ea039c03487971956255c1c292630eaa07541139325087614048ff41f183e20524020495b80a216a402093d3225212cc4ad90d68557168c65582aa83e320e44328aeb160a2c2457d884d0ade297c5218a27104e1d7c3b0828503e24ab250fca1f15e939760738cc89b1f039c0288cc9a85e229a5e5d3470eaa09d43d74a1f80a2039c03488a7285e47ea414c38721a91f864048ef68a37058c0b680f087a72efc6a992d50946363a12bc2cf0875036e40083f3114901a6579805100d2501c12b86f10de6036c4f8804081b70144a0380da84af014403480db0fea485482387af047e0954020822f87f206fe00781b78b623ee20d0cbf9008101a63c380510fc21bc437986dd00d222ac4d38d8b17ca1a5413d8cc880d301443f086dd0f0e1bb437986f10d661e24073806907a6213452b8d0f1796213452b8d0f27ee29645358865037e06dc72e804115ce095c1668879070a110421e8401066a160c01681a0836f213452b8d0f14c2284c52c8a6b143e06dc1178ef487a72bd441494cf0b461b7437686f30de21acc4268a5914c229ac509851b07a610d49a3868f05a233262c192a1106d0f4e2d18e5d143e198487885d30c56038c0708091088610fc16883d2943f448402085610801146e36e86ed0b46146a414c5a30dba1bb43fa87af143a45f2034c0510fc21b743c386ed0d6622e457a8069037f213452c8a5714d6343c837938b037e) (ReplayFast.packedGroup 6 0x21cc8d6d4af0d661e045844d1b95ca2b9c2c78f5d15d52f06005800d05ed1b5e2cc84971a59055e33087f70b762fc41308bc082a71d2c3a487470f8621941c382e102a619fca0986d712f60f7468d415390ca0e1c170858f1aaa29bc53489df1a22262c5f888e5127225b4ad4815301fe055c2f246d790ca0e1c170858f282623a4480897b12fe24ec4b488df1316343c53795a902a642c48d686d6a827240448288df12a601cc1808305063a073236bc8651946148c17086d702ae28261ed950a8daf1b5c5018a09179a23ac1ec90fca7ef01ec33c85baa7a71f4c7cb53c980f616ea772c7e51dc93c963e18f24a7772224a624119801204622c3ccf30b0d4ece38180a8a6e316449b8405585ca015272ec81d1cb93e0e6bb8f82a6af230c2efcd070bbd4b8643492e09c03217c700520d97c653d21b2c86506c93c96432920c9057168c41546438226190a218cf25086104669ab8118842722241094d138932344a9d2c55706e14e8e1f69520a743059ca64539f82864eea9c0c78b2839477633c91dc804b0be40124faf8e963eba250cbe9094136ce6d98f469a9f00bc6a7537d8ba24e7a9bcc7472825321e4348c86a6e3218c9d04d9b8cc6366a997c6ed265d01562ca80549d3f211c74f52af8b424aba8e2c80b238902be37480ae9cbb1d5c72e533185c256fa996c5fb2ba1107e20f9250a6372194a534bf382e22fca98cc8bb26fd4c362d0930ca2170c9488540db9172036a897c691225d4bde17793b2a5a300fc98d521d8ba2487295bc889298d48560af946aa413057c90451c788ba471a8c2cbcd12022ec47d788de9ebb0b8433b88651eba3772847c9012066237c360959ca0df14842374cbb87b605f465d499f9a5e298c47a8a5f144e2964190838716822d0ca4a886f1b7e11ac24c899ea0bb01ec33c9026a0471b04806c17d0e1d3ebe3eb81ef0ec13e363eb91750ec13a1e3ea8bb09d030f7c3f488949ce71afc7534e19808e56a270bd5a7129935fea488b6e8f031e2c3c04d398b3635fa637c49715cd260e3a08d390cb51e9e1ee8c6e855f0e1c170858f030a01e418f82af0f4e409c1ed83d912f6260c6638d0f1426268473c841b17620ae48054a77814e1d2c53b4d97abe646ec3d94d798556229a6b7c6590cbe14a428684e11c3131be1c682e118dd084687e821106bd33165c98b59284a4bda637c31f00f2408c1444c218b1e41fc7bc8a7a826b016409a809880bf337c8c8404d809a017c6108d7900be308402688a910fe039c7394a1595762c2456b8b1f142a0c74170921489c3002c2d884e10cbd308602f804d224a013402f878d0f16256c6378857235e55524add3210f0a1e343c5895b255a301ca8187d320762bfc5548afb16062be424a86bf0ade0aec88d8a3d104d256e3c593210f0a039c86b8af715da565ca6a8d6f0e8e256c53e8f191d0e3e32603d03b1609278e70b8f0e931f22fc5b7404d809a2bb24abc78d041d013657a898f23f6263c02f804d12ae039c4f185a30f1a21245618c07198a215c4518c2115bd33162d185d30bae4d1c02d875503b20bda610c3d71a9a19846ee943914e9301e2d188b5114635341f983f50d2640324f1caf5131e017c3c5804d0506255c3c68cc52b4e082c459889f05521f2c7d794cf23fe205426f8af1180e30842ab85512792365c3308ac315ce278c1c98ade93c73bbc57289e31d022a3a7d7c05f01ce2b7c3c6820b1166227c4048ac305521e2c83783fb02c61d5499e81c513fa187c3d985010b0a1d043308aa71f5e3bbe1918a88980f0a3c5568ab1180e2ae2740c58f20ba12549688a9a998b2bd44c7805f0f1601344ab95a70f1a46145788ac315be0e4c141805f0e522bac57286771bba29bc5398a7513be25fc50988f515c615bc38a8175154e114c5448021198a216442b80f300d636445734cc591460f5ca07404d809a017c3c58cc512ae017c4c0c78d2aa9013602f878d01ce255c0268c0f2aa9013602f878d12ae263ca8f895700be1e343c58021131e4adc4c08e8115ca2bdc956955d2a3201324c0d5a71dde2b7c66089812ab93bbe9bc8ac49d03233430f819d06864cf401e922c980f1d1c847404d8b1e301c5628add20da2a945638ac92aa23bbc1ee8949092a29f453d8e810f861f043408d11144a25344c689050bce43ac3a4835f009a23924c0c393041e392c59c8ac113022a8a847d08f1a054adea81903b255a557458194af0d7e1e02141c5a90506017a800c5a90cb2195c94190009ddf1f4c77752adab722e32950cb8b0fa62e4a917c03d2bbd48565aa8b4513c62a72894c201054e1eba4abc05f12ae168c0739129242a255c9a380e72751256e4ad8ae6a42b174c6a68857114547fe451889f0556489a8cdc3371c853976acb87cd170d303e2d186870c22174a4abcaf5230a44a402f878b01ce255c66288b3113e202460749579cba16a44ab93fc9cbb44a472e880900be039c3c58c0f896e022460787549a8b35143af512995ea44a48c2c98f23f545f62a585250b0935be9178b53107e35ba894c0e7131e435a890c2ef256d435e3aa8a05181f076c43a428398de215c4518283113e4f4c9668c0e84f309e413d8316a0df02bc0204729916a228c394889ea0bb260422950478c3e347a68ac4951a290a3e1478ab098df16a463785f29f7306140674e398b46))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4457841e9a28219dc1ce87c10f86163c18e82bb20ba409c413841b00e61c2479c8bcd120238847c688fb092e28ac00b88df12ce07a28d8cf9115e913ae5618ae514ee29f49508a7709d629f497e495f97264aec55144eb8f1a29dc57284eb22a91f1e50789a30cc21c2c4428385249113ae4398a7d1482283c3e391c5141e268c8ee8a89063e06142758fa30e263f9c05186610ace23e68ea91d28f8f02dc5538af7063a0aec35f8e732366223c74091b1104e477441e85670072243451987c71f9e257c47c52fd95ee393c57a52bb8cee450441e8d54a4af15bc92b52a195ee1afc95d8e22a4af47544134a7795c229dc5754c5f892e317a47cc8f91202005c0e5821e94ef2b9453b8d1112b652148e2c6bf15ed29de53b8ac29e2312547884a779096089c7c88af522aa212c1138f9115ca29dc8d7c7b722322db253bc9df0cee461c8c889df17e21e2c2c78d11144a58ac57186c11a063b642348a76a35b277c67e51558f0a2bc289fcc2115ad449637983f91145446672587e18fc23de280dce9700813e5e0c0870e9bd337a45e644eba32a13ac8174f919152108a7bcc0411ebb0fe474b4f0d98023a5c77ac0411c97392c17a811322a93a5e01d86f3022206dc16c800f1d23142408a4e4b9016094c8e285090f69385e37891810a0e2024664cc1117d2406a662c88f0f963ca2610d25f11620a6499f88b124be25eea3d88a292af2b7c5768785009a1acc4ab8ae515ce3a4453e8d11290a256e3c58ae292af013436e8af688b333243228f3f17c9089e5798459044d1e0692b804088b32bb402686b326421e1422c878115fd11669908af515ce116402687850d662b942c788650f16255c5788df515c5255ea388b8c88b34c8402686b30de21bcc4ab88b512b611649e28f0c88b31e2c57a8aeb0cee1164578495b916a01045a48b4507e622844058e9692af50e402644f58e961d2441c838d0cee21e45378a7313be344450991871b225214817870d008a41ec7bd422795da089c572895712b613d24abc4f5115246bc56144f5809a1e1435984f48f2b19dc2c78865194629bc53989df1a22253450991871b221dfc17482e723b61c3c46f8185123601f227acaf50f1613d45a78ef516522d549c587939b8e36d227acaeb15e23adc22ccdfb15c5114e15388a0844f2bcc0a9c04d044e114c0a98ade82af0e749378d550f86148ca0941538dba1b6c36f86b302a62bb40ab82118f0a255a0abd32115ca1d2c3a48747107e2d6c5c98041170e0e4c3c58b39290a27a462e8cc724d6055c3c5884105f257cc89f85011f6207143c68c5b0042392c18d819d0c3e48b20a9d125108220e436e86db0dbe1c0c359862f0422054c0208b7f16362df414094551d16224c33f868114f6263487e8831121225c476e41538c5e1acc38186dd08b21e144ab821110722d6c5c68b2517262ce4a42815313d229ac93744598dba1e4457b8795041d114e02682270dba1b7c359845916822d445828b7f0b1e3de453d84f518422d045a8858f160a2dfc43582e1129625ec1c98cc50f262a64229878d156d3316582839316fe21ac170894b14d23de453d8b791f2e347470987c31126148c3ec8f9c89eb41fc58d4459809a089c36e86db0dbe1acc6628aff290e2c3c020845926422bf457f82f9256e13d457d84952b4e446227ad2b7290e385a22ccb0f15fa18bc8928af905022c3495b8f5d15f61254a4291191a2627a468882e305ca317453e926b11263a9c1f088eb1762274447084f508d211627aed2b71c2f0be43c88b090fa6223c70b8a7c998b089c8928cc49a5b22fc43e4cc5809a089c57a886505f21b743598ae50f0a1e2c662878d2ab93316170858f1a5a1254a3693d316711e4e0ce83430c3e1e443c98021245908461708b1316962d241c3886b1d160f7483f852314f626341084227809a089c5768adf198a0be43c6903a998b1d1c35986f10de6331445a94391e1a4c847ae4f0d9e1a2d4a7aec8b51eba1d1c02083f31142202c5c0940516da37ec3c58b309ebb5254786d0df0081331637986f1198a22a43a3804115de202ca5d88a0998b331457286b31e1a46b457f4f0d95ce2bd4575883f10720be433b91e91eda29bc4ef8d111b1a178a662c6f30de21d1c0208aef2976346a113c22715d930869908b7c844f013435982f918423c347c88cc515fe2d6c5aa886b0fa6223c53d8a6b044e4c845ac4cc5998a2b7a3c0cb09295e1e02662cae51f223c3435993210b1e33147ae8b6f27a62dd2662d2a119893e4637986f11e1a3e445848041116a0fcc450880b26422c1c3db8b0c9f233c3437886f3288e22d43598f9125fa01041f988a110164c849db52fda64222d497e8b6f16e601041f988a11016524297ec58f068622d47ae92fd1c86228431087cb1c42125459b50df87e6495a7c8c6f30de21acc99082e1116a51045a78b591dea0104549839307e601e46ee90df114229bc0ba829d12fe3e442215447916a01041f988a110164c84a514f0d95be3c34a238ae4a893357c551544795ce51065758af51ebb163c7ae54398de21bcca0ec04107e6346e45888011141308656f804d15ca346c359941d12b63082a0ec04d0f0a2b9468d86b30de62b9c2c78af511521e2c5788ae3092a38843e587cd11422bbca5d83fa98432c8c5ac8c211725346e3c28d1b15fe) (ReplayFast.packedGroup 6 0x1964424873305da44c21b7c03d00762064606836f031e4c3c0184193807a07a430f819306de1e3401086090a3605b419e80eb273e02745fb86891bc518260f4861f007a064c99e811104b606dc0b98609108e329c3fb87591aa71cf429288168c13187c3c680210cb2212434682ed013a2164079436f807a00ec40c8c0d0b0a1cf498787f684b722fc21141e983d216a412d86ed009a0dbc3048d530be612942518f6f115222c4321804107ee06dc25a498187e2228a321c03d17f20fe474b84de86df07a412d86ed009a3e444c0425b8f0a096c1b79321287d096e3c5878503d20dbc321804d0d664c842d488490f1a096c17886fd0dd63e6c007425baa063304a8f92ad20764adc12d85ef0cee3f1c57d4e2f80f20c126b0ca1f1681190e7d186432971260680084f10b524ac442482ed01ce2fba321c1e906de3e8c4c08e2f0c1216a42f885f3094a128c95885a9001e53cc7fd83ed0c8526060f48fa30b524ac43c28c0d10920bd44c086ef0dd60dbc6b081e91f4616a49588785181a212417a89810dde1bac1b7936b0082094c007837f0a12191c6ea498183d216a44c090009f473c1c1b74e2f8dde1bac0208e2f07da50ca717c04107da094c7fd8e2e822b00f401d8111001e045412c852908512606358810b0ed6197a355d23f07010dbe3c2836e80bf017c81b43d3805226cc23743c98b5217c42f992831bc10dbe57b8af10f160dbc3c683c9009a1acc7d18a8311ea0f4c5b58b1b28aa2adc9c38a9887a70f241b7878d009a1acc7d18a7f14862b8c5408a130fa62bac570856f0e26459c0c28a8487931e2c57b836f0f1a01343598fa315c629fc52180210b1207a430683fd0dde16a44c08d1f067a235c07386fd21ae33cc57886ab2b2e2bac2b78827055a221478783c9078e14c40d183d301e653cc078498186de26027e2c94f03993e8e85c8ade9f371424a524f0584b20dfa492c65f25be19621b7c92506de50fa76bc8850a622f8a66bc71319ae3a9a759cac315c22bac8ca8a889c432bb47538aee942f154c32f436f86de215c211489595862b8454492dd1b6d0dbe0f4836f0f1622521b7c5a910920bd4179836f001d22560f485a910920bd41798a171c4250b435989250cc21a545f2920d0c8e09141bf83d715d63acc44a8af69d672a045098fc486df0dbc727c8851c4713f45f14e218b52003c2f885f31c42118405686570cbe1a5434b920d1d66068c43f8859270138862d485f10be611846f0c96f0cbd364e2d485f12506195a68ac87310be373c1b54925924a07a42d4884905ea0bcc606800f0a123754358810b193a5292492cc0d17c6249444244eb89d6563a0f4c1e915cd145628a887897d746b453e41e98f0a07a468a83371096089c17683ab06263c140f18ea117d622d48cd83f1295203848454beb83d2345419b884b044e0bb41d583131e0a078c0ed932117d6528c0f493211096089c68a8f0503b6078c19b82ed07560c4c5f58af5286201ac6bf86771b22276c62a95010d7e4d6a5f5c3ab05da303476b8031172a0fbc1f681430082141c5f54d158f0a07a4990943f03d24c84425822722322b945768af71a2a2baa606d06b181934567108de103d2101c42582271a2a0f5c7f181e9080e37847108d1507ae212c1138c0d26d6364c76b4d158d7e19dc2c793bb1a2a29f454089df1a22284c3c58d9120ca2b24599807b00f21f0c7b04d9385ea364a606cbe9181938866f0885f15ed364e6c9800e9bc307a49908af49b2714246f08e710f5907a60f48ae684832c74120924e98432fdc5e8800e912b565c44a4a2b86d62bda0f4c84b044e28ac61081e8845f1bcc11741e99456212c11381e9142e50fc50b91189ae30bb40ed92a894571e140f4884b044e285c5154c4f867a29da606c5012be652946ea944309ee3e6a53bc2ed242e486418981e3011e00c2515caf515ca2bb45758af715e2217c2c786bf1bea256a50bcc4f1347007c3aa492597ca0934ac78efd09d719341bf41e995ce07a457644178cc2364a0f4c84b044e07a43e584eb082e3ffc5ba892513462dba492d1af16e5105e425822703d213ac20b89251842446458f87cd163924968218b24882f212c11381e909d61f2c572892515ea105c50b86f10de6010492f8af0942f30345784417958619dc2c78a2b13be46445f88a2b1a221f543eb84170bce12544ad4417873a279c0be902302b2285c47a841694571f543eb8a0f2046207c3e187c11ae21c524d1d25f1162303414c933e924b2b940f4892515ee1f9c3f48ac30d7e19dc81b8fa314de29cc4ef8d1114262fc4832902313cd2496425822703d22bd4275c7cb0f0a3e444928b8d09d6565a492cf910f963974275c78b0f5a1ebca98824d04aa2fba0f4cae51096089c53b8a7d03d22c642758b231c9e2c9488c8b1d1842544a485ce4b2302406a275cb191f222c9435f888f10721e2c7118b1083d307a457541ef994e09620f4c84b044e13ac7c881e9227e2b6c40e9119260507a6425822709d63e4453b8a6f1482283c57281e9092a163c57a839d0cee21e48118839107a388c68191410d7a288c5148c5d12f24fdc935918717e236442f3925708d2029c8f0892512522f34470890704ce07bc48541e989d61e3453b8a6f1482283c4d18ae51096089c8d8839d0cee21e48118839107a2a9c0f4870995c6)) (q (ReplayFast.packedGroup 6 0xbda070c77101c1038e1fb840f001d038607385a301c2370c958877710920bd407186910d0e394c406800f040f168c42482ed256211f402083f90222081a071c5a310920bd46e186590abe483a070c6f10de601042d1884905da0bd407387770dba1bcc3788dcf0b120fdc9ba800f10ea11f487885d30c56038c0708ba111b64b041d682c708752e864428e231dad23fe91d85d290eb4d1c34786910c8e091421488da90b711f49344833873a4352403d36b06f51ed65c18b6d1b722cc20c6c18d0a1a249401692d481cf1dcc073478183061052329c2ed14ce0ecc13a8380853320346bc41a3834648b2105c31d1509039e10588a915ea039c10588a922320a620d1c1a3027604fc2ea442387ae3aaa073c0e700990f36005800d05ee29e2073c20b116222a445980e70d661bb437886f3112e0f3430c865315ea108c58f8b19158e1e2c57c85a3162215bc7b686610ba61754814845d010e579c9be442395d61e2c32986190b46108c4248a1d0baa021cade82f68847194c981839d0845194e30c801f1741108e30c85a315da2bc45718ae70ade12548fd878d1092287416f922b0ba61754561846700d63cba1e6c20b1166168c07388a90de21bcc44b8423143a212472481a52b7a1eb428086530de61bc40208875001e576c1e6805b2b81108e10588b1115250fa14cc20b116247ea105c7810416108c485829904151e06026820b0de21bcc3c080e70de6082c44e92cf07f50a6614c8bf3113d0a664048c008417168c10586f11146227c2ab94e105311e4630c8ff68533082c37880e7053247fa105c20b0f0a205499f889e84171ed410587911cd6200468d829b100e168c41b801f0b06176429295b4900f1a3c8a947b58b461a1c60786dd29d118562d188ff21e1082e6bb943e81cf22d4073820b09c31bc466d420b8416201c3da88b50082437ca1f420b916a35da073c7b5116a168c42480e700120bcc10580410de2227c2ab92d8841722d43da80e70b4621241778009132a0fcc10588a1053a20cc8dc809681cf168c42487b5116a039c032861510b61bc4704889f0d1e138242dc5a3116a1ed4073884900ca185402d800b132a010449283f30dba228414e88338b46007c2ec85d7236e37b230ad0df00821bc464d40e78f6a168c07386f1001e140c7b592d881cf168c3da8995116a01041f9800f0416228c45086ed053a185425b85a31f4a039c32285d90ba646e442d93e28c2b265423a861523364f82403c7b5116a0a64a0e47b5916a1bcc8fa422f900e1ed20f7c11107f21bcc01d803d045e07bc2d782ed0cb220cc2788f049b9f003402084b1101e3caa6e1c3f72629354e5f28f0099cf00ec00782f503dd303642f8dcf111d28de57394990bc528be5aa948f0bc507be0f783828aa315445a249838ee603924abcb4b28922d6a440c3e10071193e59987cf1661044e089864f17ed20ce7808e57102f00b477f481384920e023acc03f1065193ea258de28af33a9400745518f9e2d0a275d06116e907a634a8be317ca09342754153910a12045f140e582a607a436e804d04160fe4459889f182a3dac2a8861b10ba30042bc873b0e861a3400f819f01ca138a2a8c1e902a61b74026820b07f23dac459889f0c9e187c60085570aa2260c3fb94e10b5e2fa46a182688c9f1b7410583f71166227c3c680e7040230042a8873b0fee193c5f481d91389193e2ab92b10cbe044c111425b8a9a1d0a0a9c78503d2054c36c804d0b521b6497492b104b6128c779425b8b521b6412d92e90c0a364c94186550fed1826068873c8b6313f42984367807600fc5f481d506cd054e3c58152880b0bd4673418f90be4a220a9c785031e07a40a9895715860cdc466804d0dbe1b6c35993210eb244843c68ae5080a535457a93af275a163c763913b14fa1edc6888608880b16c420294bb087a0a7414b87ae880b101440c8a37087916c660d83bd1b85063e0f4818f0db61b7c2d888cd0c9e1c7434487f700821dae16392008c9f07a42d888cd257a063c359864f2a551d661a1819d0c3e506c916464f83d2063c3ac864f0a1249a23acc6db294916c60f485b10d161fdc0c786450cab563ca1f460996862ddca428b308b6307a430485b1287d182645f92d7110116c60f4818f0dbe16c442492b11baa0bd43b545b18b5e16c4328864f001e30448ab82d8831f07a40c78608832700bc5f7418f83d2063c32a87590a0e30340c988471b06450a3acd25117ee55f232acc0d0fee093477e958f0c9a10a2304c25b287d06fe3db842a831f07a412d943f03d2096c0c787f72056563c77e92b10a1206fa0c7cbf724a2064c0c786552af9063e0c98847181a4944243818f0c1252ec201472da2fe1052304c2d91dc6329c5f74193a4a22fdc25a418f83d2096c088803d0326063c3ac94310e5a0f5c0b18af715c2565c4488a7d14f6289453595650c1252cc40b85251fe91cb608881b7016605cc39688130cb2205ca9884fd108e003c478ca2f07051d6601e803b10320dbc79488f086df00ec01e8e90831f07a412d8193022200f41b7943115ee565c0c783d702c62b844488a7d14f6289453595650c12354ca5946098cc21a2434687f71aaa21e46f1809929560e14176851b83c60c5a0c7c25b022206dc0598173031e146c42385af0706329c00787f7006206e476988128a37) (ReplayFast.packedGroup 6 0x39e3bd8068810f50d4579405b80b61e1c043405b83b2021c241805a81c32c0c5458d7315f101c640587ae80b7038402d8071142e0134070805b00e2039c34887e0834300f428392d881cf038434880e71016326c453407180b603842d192510cae14040d0889b00e200c400781d70ea9068602d81a1010d016e02d8645268e038479f8bf480b72fd4070880b036e168c87895b50a121bcc378884900b6579a111d5f1158506de0db80e181c2076688f808681c7185456d40e181c2021c07187750099068e2a98461124906862d192e708e1038e07081a112d6068c20282ed268e0ecc071822303b20102202c0e10342021c24181a312d60bb42d186570cb20444202802f0766088c0ec93e4880b49e4610422387ee48ca0d0c087090603840d091fb0a35076601f8087090612840ec824905e6515a0d1c775010d06862d1865917ee042c0d040e387f2044465340e18446021c24180e1268e4ea407180e10d2219844268a5914d6555c57a40e381c2191c3479347010e120c07183f1085209d43aa40e381c24d1c04384830de61bc42d181a300820fdc122840527c2191404383f701c613447d241a381c21bcc3788041010e120c2d186170bae191437986ed01ce0fdc0718fa50f1e134c6e081a281c30384a1f80870906161a070d43f0b46021c24190f1216e185c79d865d0de221d40708e1b0a1921d62d18fd30b46021c85b8617090643c48ec888484431f3457640e38c8e4d1c11080e28a3f147c28c870c81c3038436bce77110906862d185d3239643c204bcaeb15123ee457040898fea4d32043c087012e0134043808903421a1c2d18bbb18ee392c9074089812e039c0348087012e022402644718b46484432c4089811206840438f7708e21b5c4048f788daf06840438f7708e2039c72944718d222ef2103c90d2151022604b80870342392c0264087812e039c044808700d22e22043c0e701122cd436e8b710ade025c5bd81a117ea392c58586ed16ae1254140808704ca2e3c35985a30b661b5c261847108ce2b6410384348daf26fc4de8d2514d6343c88d8a11215217a43ea8a190e2511c643282e10dae15bc7b6867d0cf6125426187c3120a26c423846d78e921b5a044c0e7012e01a40444265915e324a103d3470c8a3cfa044c6f30de2010437686dd0342025c40582071796068404b86ed0de212dc04486dd01ce202c37995bd04c9021e0738087012e01a2132c00f0b4623fc878408781ce2bcc36e86b3143a353457180870cc221d44268a5914d64d546dc8264810f1b7437680e7010e168c63984349a9b1bcc3788ef50341021e36e8a1d0d6606840db8ae3109a29645358d4d010e198443a93551b7257726a6c6ed0dba31ce04b8206810f039c37686dd0b46021c31585d2810f068404b86ed0de212dc04486f3036e31cc280960f010e43c2639c5a3263d2876348887d0dba1bb40738a1d0c56304e00f912e943b068404b86ed0dba225c0db8a1d0a02142410390f7010f021c0489030943b1a442d195b521ee081e2339602836f392c5fa41a18342025c2d181b70d0e195c941932d040d190e3098c728447039c57941b78342025c0268c1301ce287434882070d1e4d1c34981a1012e168c1f880691d3a06dc32192b1001e11f411180410f2e077ca5e4c138342025c02680e7143a1a4410381a1012e01a407385a311b6394c32188a3244e305499985570bf218046f0451b8d222bd2103c51b040d287604b80e700d2287230acb230c2a414c6974a1d812e168c0d086572506196410395091b2520ce1fb88a6840f039c103482d82fa47520d0c1a10a37025c0738068896b0c8441942f59836146a163c43f2ca2110a103c0972125068607380970dda424a070c8af1aed025e3b8809701c206843768de30d0e285a0d0c8030dda370c77b81a081c31dc404b80e1101a203c10386ed058e4d1c2d1801f0ed24cbc32693a91add0b1e2d188490cae1964ae58e0700ca4e649ed9040840f168c42492b105ea003c3bb820681c3168c4248097096a1bb4070882d0d261a443bb82c6905b3a743768d4c81c312d437680e71ca61a4407044b58dda168ca928c77265a059c25784ad182606346008e9c81c3168c37686590cae370c5fb8111105a12d204bc0971006038400f8bca81c3025c0708a1d1bc74ffc6a6c01f1a99287604b85a31092200c37886f3143a392425895fd003e016c8784a179006227c9ff80e70d223bdc6ea8e6511b520ae74692c6881f3d3486a4097881e038407385a30ee21ddc424801f012e1a4c3488687058e203434393470b4621243aa882b03b235bc03282f6858f039c6ea85a3114e378c74780411c62285c3b74097803e168c424840f01c2039c32b865900ca4e6487885d3020a381c00784fd00620b1c30993a9012d378e01e8169124a197c00684612245375640793151937227c1f988da881f1dc42074b0d917247c2207c0e70d661b7420786610d2203843bb86f10de6373c2d18849161a003c1788bf397422cd45b88b89171e2c2c7be8ad897433d2452c8a6114d6284caab8b8b20b22dca586c47d299a21d44268a5914d6555c415875490eb2e2c5b98db9166d103e37886f30082203c37886f31b9e1b7407080e70b46212443a84b1081e57f243ac5a3058d1856586950b1645103e02d80650c290b1e005847d086a))) (q (q (ReplayFast.packedGroup 6 0x2e626985a900aa00ec01f806500b64c5440791f3054a02e40c68925057e17cca4084a70c5a1ddc42493fd242a29b202ac05507ee0a744008e9d15cd0a76578829d1c963be214ec0651b8601a41fb8e4b007600fc26985a91d3a044c151829d2562003c0f88227077209fc28dc1df0f2d134e02a8ae6844f2f945e8405595e6089c0328055009912866518ade80ab01941fb80551002229a02ac055044e392c1b384a109a6392c57744d3909a296453583ff18ba163c1a893ef171637148b6917b1b2241dc17d87bd2695128602a806507ee101c9e04055844e01a402a90c115c10bde45788a280ab089c0328055009904062c7884d14ae343c5308a1314be289c52187470f9a28849a28dbf1872317c28685e523b6128202acaf307ee019441982a324421f2c1b38e4b06a2089c140862f109a296452f8a6318ba290c51382f709a6317c28d8b6f17022b5c36086bd0e8e527c6829113120e1d7c599893b0bc21e3c08080551fca2aea28dce4b15de213452f8a43144e317c2c78a571a1e0a043a38d0518722bac286c6c111d62ec44d9906f24e21c14a32900a89a70a045bb8b6b16f22b4c36086bd22261164597878f156e11c663187bb1e7111663dc925685ef392c5778af10bba0d9c4268a611426089c72583f714be2bac8ed8065080e20cc3e582a324422e5c5218cbd0502424c3c78aa718c61eec3e390231e71089e01f85dd101e019498a82a50076370c9bb80b980161dbc2d7846125b101965fa805b13061bb4573836700ca392c05c90c10d662bac203828115ea2b7c4328fdd037719dc52c8a5714c232f462e8d0f142638f46c88c29205e1c34387853709a502e602d86ed017206ec0328e4b044e2b8456f884d14b229ac57a8eb7194506ee1b380b915c206ec3768ae700b61acc376828100ca392c113884d14ae343c56f8a6311ea2964663880b15d62bb424c8459205e569c5cb8ac3070e07cc180902d2186279a0ddc05b0d661bb40328e4b044e06ec42640e3973a214205ccaf3109a0d9c3768ae700ca295c687880b0d6630a4244882a80cb016c03280b901ca22d48f840b980ca1bb402d80e30172089c2388069299902e607180690dda02e45a9806516aa43049ee40b981c601a4071805b00ca101c14086b305ee143405c8b6f17021db45c58b7910c21d1c2c7884d14b2297c52b8a61197a31745138d0f142638f46c88c39205e134c38740b9880e4fbc5b68b77280a213452c8a5714c231746878a131b2240bc614870f017212640a68f568a1b43040324471915e0fcc1d8847111050bde02d8b43168a430475c40e38dda019458691f3276e01948f98b0d299a1dd417b806523e62c3402d86ed0d6621340718b81280a1ed2071ca611426295c6878a5918ba143457a8677230e1edc071450d98122dba17bc05b00ca47cc58694a280cb016c03282f70ef2039227ac4f50f29134e0a680b920bd101624b88de85ef0194034877100cb0194157c05b1305019615786ed00b60bdc11383f7080a383403242f78dda2b9c57782af28061bb415783670b1e1acc4268a571a1e17945308a131852019417c8281212612ec5758aed15c2476c2508adf07ee0bda250c4970b1e213452c886f13de0ba417388df1a82246c4d680a300fa41bc69042f785da101442442af95e61bb4573806506ce213452b8d0f0d66203c61484891e562fa437986f10ede212400f8cd505e24dd4afe88db08ca33cc27e8f0e80cb2bcc578805b0d661bb403282f70942134c1578b51169e2d4c57f8acd162a21341708321070e4d1452c8a5714c243542ca8593198e284c2da90bb0e1a1e3c2b690b517b50abe25082f700b61bb4269858f2c7e1acc4268a571a1e30a456186b31a1e40bc140850d163a2ddc5838321070e126417082af1976435403989e68a1b1acc687902f0b1e14343a3923515bd14362c78b1b25862c141c38cbb05c248d415790d508aa1d3c0398f8a89a72cfc59d8b131596267c57e44a195de1bb4573806506ce213452b8d0f0d6630a424483f70f6e128457a44d191be12c63dc8fa8894310144248471080a2f7423b8e4f08c90d9e02d8ae485ef1dd403241bb94ae343c51b406580b61bb4359862306ce019411381bb109a297c52b8a611a4a289c68786271426380ca55944503ae4fd4190838705c2076417b90d503e636e42b7806b0b6e16d438984cb268a05d40088b511532499481742f7965e1d1ca00406586ce1acc032866105ee1ddc5f942f78cc21bc437686f31b9e2fa435986971be6212416f801f0eee0bdc3aa8b3517122dc456c8b0b16422af40e28db5070e0c747748a0e85ef016c37886ed0de6373c5f4884905be188c359801f0eee21343aa802114b229840e28cc714260d249168a15112a1ff2071cb331cde28ba032c6f10dda1bcc6e78be9101e0d9c02d86b300ca236ca6788a107ae0a943bb876f0962118432e80f501c65334a1b8aeb174229ac43b953c80cb1bc437686f31b9e2fa41b3801f06b6212401682f7001601946c443678dda0d9c407909286cf0fdc45088db06ce11c65f2864718051016423865118150d9e1fb836711b622821b3c6f30de21bb42028dcf05e61e5c1b38848880b16245f4801f26ce16c477941d996762d145938f0b1681075e5b58b3f165a52145a741b78882037c21e40e381c62e3a0d1c1a30cbd) (ReplayFast.packedGroup 6 0x194786406980b6007c45d8069007a00fc70b83fb230101a602d8069003e22b478680a480d3016c00f88b7117622b478686dd27fe0f5c57a8ae115be0e344268a6311ea1ddc6d5405b80d2016c00f80a58dba013202dc0ab00b6007c36e889f0ff647ea034caef014a02ac02d87b7020a01a2084c7bd0f7e2412082d12509c2010205cd5611da9029600f86dd00b602e4052804c8173016c00f86dd07ee229440091fb0157019457a40a5901e227a032cf8f003d016e00f88ad116e50fa02ac7870b05007e02d898315e6019408280a501720bac00f85a900b6015464e8bbb034204241b7405580ca02e402680a500ca16a408980b9003e533c08282eb113e02ac45c8e9d07ae01549fd86fd0eee4fa4a1e8f4914b2192457a411381720194052810505d6227c05588b9094a12bc14140b9803e0414032823f014a041400f80b907e23a743ff943e81730294032801f020a02e474e88a30ffe236a05cc5a900ca5384958850300aa019402d800f17ee13c412c82311aa6314a00fd0c1020a0294032801f01570bac1558e9c803f430408280a500ca00f42d4805b2562068c15f85f1013e007c05c860b266a53cc4b78112803f029403285a9020a068c15f80552562063408a80ab001e007c5da41a38b52156c2a994e11d390636257880d27f5045602d862d0791044ea1a8bf714c22f9434a89310ca6044a087c4670b8104160328055008204140878f5d009a04140328055014a16a4020810f1eba4ffc20f83f506ce4ff40f4410f820a019402a80a5022a043c02641139d662b92087c06500aa029408281150b52010402d93ff1006107c0b69311057e1a542538487285d0416032810502260132082c065014a0154020810f020a11c49e5943e821f16a40b6816903460afa082c055014a3a74032918b102a228c45781130b52010402d81ef031a249415f85f32306043c08284a727b618b40f8809d0eee29b20f8c2ef1d3507be02a80a51d3a01948c588150b52010402d84ad190217c405687750c5904562d48cf1049a0ee46298bc528f615e2089c0a50b520154032805b28f63a7445181f10226205445c8041022207bc00689248227029403280550b52044ca3d805b08e2010408889250cb20034278811483e3019402a80a51d3a010408888a30b52196432f95cb124a07c411344a181fe06ac1b143538f862f5c79241fd914e458445141e9972e214452c8a6b15ea2bac33b84a115c106f60de81fc814b029403281e906a6200c026450d83062f321a9c1e9014a015400f942a83d307a4052806506a608fe404823f1ca50d4e600835286df50a4358435383d2242c05241e9814a0154032835310123004020836f02220b6400781e917ed0d4e032805506a6229c02085071991126607f836288e3229c45187fb11b5029623880a500d301a45784471814a105e3b88af0814b3be486080a4875322bc64c42b9a0fa4baa14cc27504b102960528af28443078419c8310814b2bbc57380a505320d9c1108aed15e22b7c3a3938310de2e5cad3934884430294a038af0814b029457741018932161a052c29900b618bc0528ae715ca163c4268a5914be295c5168a271a1e2bac57687cd0e8e317c61c8ae115be21bc4f782e905ce23944e68d6d04760402052cae7014a0a6457083b705da2e6402d885514b2297c5138a571a1e2b94575858f14c623d45218c5d05f20d44439888915da1f343a38d0518be30e42d8907904420ea47c6422190aa296462e8a6311ea41e452f8a4314c2284c286822102fa1622110cfe708320ae470740a595c20a645cb806510a2297c5138a5706ce2bac6878a4306a2015444484710a6608842d88ac310a2296462e8a6311ea41e452f8533144e2bb43a38c5f014a1ee43dd91d5230a105c82a40a590a2296462e8a6311ea41e4299858f14c2284c52b8d0f00661b040be9023205e3f9c20c8661014a0ae45fb908f034e157a2d8caed1442317c23582910a1a40bc0ac83ea8b132ec43dc8f8484430a641104471903a2054020835387f2229a14cd0c105310a760e289a2853301947128af115e60a643bb8b9c85332b842c4836710a2298c47a8a5f1486019402a8e25053a0a6402081490b620b7c42195a710922bac577877717d22a9c0ed83531b560e1418b806b1d610d4e15d83d707b20d4c453841b0f96060c23845b18b12016c4288a5f1486295c5758aef293221bc4a58777154e1e6c8b385958eea2b8a2c4c29d15bd161e35e8c28853b0194712805500b60a741eb83f900821dd429987770b122bcc2c38af08b1338345f481db1345161e311834915ca2b84577947d14c623d452c8c5d172e0d444398589159a161c5524589972e51f453188f514be290c52c8c5d0042162401987d10566209c209841920fa1ee43dd838502ea22149168661179a250c2ca856f0b5f06145474595969e357c0c44589972e51f453188f515d62a9c15d8fd9083241f41cc817d17621ee45e64587a0f23f641d4c7b90f760ea2269c06b22dd0a7614e85af108e0194453880d00aa007c020811111e2339a14ec065114e20344518055256201040888ce70cb2197c113845d03e321ec3aa827506fd015602d898300a902e600581f080ab0154032804d0ee202e403280551baa0a7205cc06500aa013403280b910164b3c98a40b980aa02e414ec0650099)) (q (ReplayFast.packedGroup 6 0x67446784449b271c9c2004d91859a0fcc2214a5b909a296c67d4d898d9237326b9ce7b07864bea6b7c19d0c3a1d121c5c74b13de06c43b1438987b20f6c1c4838a8ef31d544d1877899870ce466140b9915218143c580b898e72b347af86bf003e2b72629cc5318e5354e35a8dfa880725844e084029a9b12b49fe409795da2ba404b8ae09847308c3aa4cf3812e2ba2678c30908f61d52673c6b91f7516be2d78b1099af05c41754cd59cf6327a3bcc7791109332600f88ad0d5132ee35c8d98993b31fc43e887f184605140524c218dce308264dc135062532062ae82ea982b30542fb4c798d72335a63bcba91c1904ee09d82d7887e111414d82d698e721fc43e8145006209f412e8fb098a721f4614cc190a5e4452610c6e90081020606680cf008a0202605cba910913026176838098071ebc2ab87b297ef0e748444403857624920b4c38106f605a42014bf5962237ec58d4bf39aba317450689dd28c12f9656b8a8715a22b1c7148ac8840f1b141034283805a205c8d1837c83af34444ef82af03ae0a0cb0d4bd78b2245a42dc926b00ee01bc8b94bd184aa49325e5c7e907c622425dec8cf27392eee3a48fe8976b24b49de4ba182c21cf234ec0950d3a17525c7c3c121012d9e35c8b3e961b0fbc1bd4b0b95d229e63318aea94db05c472c458786663cdc60d858694a7176c2ec85a10c5529369b583ef0881292e5a3866d16c928be45d91f084e709cc16b4a218c1e42da50ec8b70dc6229250cc6130ff9285e8c68c37232d28569a3926c93f721ac43889e3964a007c58b49cd803e1ebc3d69323005e4c724e3c88f052a224a169c33f05a5267e05788b321be263e02086e7259525ae45f920715be2bdc5768af10fa617ac54188f52a0a1e34a0681a28173481c9ca86e3017227e4155943b2679068e0d18ac2917b2bdc8e68ae68133208420d4085855622842ae88a280bb021463f82ed076e212402e88bc810b33a463f808505da0edc1b891b5013239f413a88590621026604c81431179026604c88bd90b20c4a1b8c691130502161db887f05da0edc19e8313011e482c4c1808512d60c440dc8275118222a44c7803b04b2003c018803d117a13fc1b887ac931f0bb408b86ab0806374a4b5c2ed076e4db4910496793a631548764925a53e245480b490b8d7241fa47fc6e3017123c628f85b89137004c1ba489590820b8c17288e51fca24443f48760834322b464f81a110fd220e01781e490eb21b4526486f98ba412a419c8f31be120ae4fd852312021a0c13790888bc7165c3648f750bc61144279481586420a22409d03f2029203e2cb88690d9237d2404c091033203aa3fec69b0ba91f86307869b216d1f1e30990ac8f6b1a6475447a1969619dc5c9479b96722b2458885b3151e260c59585910cc61e5635c89dc8ef701dc2dd47798a5e0c5c21085d10d5111769ac85d484bb05143aa852f08ba0974018404994d63174431859122d616e4138812b0a4224044748029124226cc51a80490ef601f417d877921c627ba3bdc00308dd012662e85910b72148443189d308d21f143bc807d0092011c4f787a126e11de662e85b90a422fc41b388de8ed3218c001804726e2152429f84f28ebb218c38247518d7e1ad4382caf70e03007c57446f38b42292c37e88491c1a003c23e80a50225025e571875715122bac2b78aa714ca025c36e90170cc2198c2338e1d15c9025e5448ae3002608145758aed137a271c69289c118aa24cc4b388f51422297c5208da515e61bec3798ae1057629940c28da921de459c36e8097250e07b487287d5250a04b45e746fb95da2bdc3e986b910d2223a379c9bf18ba207457586f123f62bd43798ae50b22198c0f48cfc8de722d42ff919b00ae12147c044e189c23c42378c8b50ddb437c96691f68dbb0aec2b78013030a1c545078a1112c227045218da909921d748b246c190be1f4c36086bf107e37d2360d2391a051af653c95528ca72e4c35c8b668ca33cc45c942bf857e1762324cb4f0b1e2cfa323ce33003e0aba322cae124462bd2313c38106f605a48ab462387ae0deca8242af8c460abc59d4623855e3a4a30acb230cda2c4a2f0c6e30e75177e42f88790a2e04849a545b78ab24caa2d8caeb15862a24570910d15bd169e433886916c1162617988128b0f574c018457996062bec6da8b088abf17fc2d08751182d156601e816f19de4e5a02bc5a10bae4f8402b800b182e15642fa44f1a61e4ed2270c9bd1a1e467a252c48f09262eca238c6691f2d107e224849a879322fc903436f8cc2198c4c7887c86cf0b8c3e2874f13dd0c2e47589bb0b1e40bc2f189e700061272175c6fb003e1c0215fc30b1091014600f805085070abc14185ba855f16442c78b4c85073af43318b66847f002c05a42319d7a2bd2036c32705ca01b2113c1db03e316942d3800e83df49e45d441e9878231e20d1c8bf0bbd068634f8d30831b4fcc2f94115822a156c3b48819250657ca08ac7ad0f5e118494195310eee1d540dc89fd27b616b49fe4113908e42b2082c39d0576456420940d38be217d437a86f700c2003c020880b14a502ae4048803096502963aa81e303b64c94294803080d3173c4f18f3a80cb1a4434d8b010d722c0a02dc0d30bed013657b801f855e2bcc02d801f0dba01a4965805b00d2007c36e8e47009a) (ReplayFast.packedGroup 6 0x317462a89a91266283431b863b0e1a1c3c6da853502962aec1918013019640ec4e38f531ee5029643486630d722a3c66589db18ba31545068b33207636642bc8cc5166101be0d38ad7150e2b3c5658ac915ba15bc43486630d7236d45078a0d1422277c4e98a430b7216ec31b846908da01dc0378097800e237c4e889010f7651943ec84f280bf1e1405885a10b52017c5638ad7150e2b3c5688acb159215bc3318e290f1a283c2018aa480bf16342d485a1045202c43c2834106de025c118805f049e2d2a02fc231265202941ad86b90ca62c5c02f8a9486b71b5c1ad8a8d17e62c7a1adc9dd1aaa1e4c54e40a584622c4c5b38b491a7e371c6aa40978452025c3b9885700ba1e1405882290b4216a42c68f6501490d060588aea85073af492c8d54849f2a8c592895f19be3572105ceef154d02c63c2820b13f2181410588cd049e21741a082290ee602c2127c03d032a1b9499e40b18b520c6c2d085ad0b56211c058824f0bee4a0c259854d084a1d0c39d842f241219846a1837d2b4e1d546cb81c515ca547caab835b14de25fc70b424f8b524ca42d085ad1752211c2c686b30dc2010412795a70506169c3e58f2d038a2ba4a8f8cc106b619b41f6863709ca365a1f6c9f713a625fc53d8db7111e2b72141c28315a62dfc1078b048507569c57b8fad2b6d093e12783ed07064d0c1bd420b8f1a181410588c90d3d082e14186e10dca18141148773012e08a402086b30b4216a45d488470b1a082c2f685a90b5a2ea42d393d105b24d0c75245ed8416093c105932929862bd4a8b8ae914f629ac4e985ed070a0e0407a863b0c2a19b41ce8aca8bdb2bd41a3d16b15c90a0e30282290b4216a42d685ab1752211c2c687730f1a0d1c42e88c9117e082c14185f7250612cc2a6803d007e156c3ac8201182217b40e186f902d117b64fe82490bda0df490481171baa1cf22f6c8171f610a0e058816d284e0a0c92e413f827e058e0b1933c85e3268486542a98b5216b42d58ba9108e095472687af18064a0c285881905520a0c2fb420b8416547c66085ed06b60bc49d88a6f14d2277c62a8d5d15ba2b148368df684171e54546820b150d1e563ca8323063e2aaa3cacac706522a9237cccb507050d6e5438aa3041e2a2a09fd33d027e067a178c66d159e2da43d38b00845316842d485ab17521634178877304520d6c37c860511fe1b8c99d92db05564eaa37cc7730b420bc42d4878519ea1e345708cf315e11a7e89e885c89bf1bd4980435b915222c4459889904621a7c5078a6f06b61be479484de8df329148f4469f916622a434f46f79b8e45aa34fc9df046233f2114c2f10b4216a42c682290dea228c9df88a9116222cc11891ad09bf08c45078a6f17ca0d6c79082dc86b72e2c5918aa116e638a459b42298ee60bc42d085a90b5a16ac5d4858d096608a445188a7115222c4459823110ae17dc058896f09be0b641ad8af48bdb2c4c5468ac717fe2c5a114c2f11752211c2f686f70082346c34f88a110ba3cb411483468d3f1b8c2d082f10b521bdc359858d1152225c11885a70dae4c0c778869f15d51b5e5c58aa115b62dcc5f98b488d3f3c8c4ee8ae08b4f56f45d4435b948a47a48d68a6e85e30bc445a85a10b522ea4423858d15d60d6c35985ed0dee1bd472180410636437c1f988a105463cb40e28ae915de2b0c572886d0cc633f44ed89e51352261454485491b6e03d41c195a686b716841788aeb116a16a444f88a313020fd41f995a700821ffc5788ae515d22a245618ae30ade01e466589e113ca34944c2878d154e0c8c80b891506050bc645a85ad015e264c30286e326324a2c60a40a595ee3f2cacb85a717d6223a04bcba90b4202942d58097117e34b443f869f21b239ea052d12103b6216461140978b4216a42d5858d00ba1e3404b887d10ba19846a1831b0eaa07140528f072b4e2b947fc8c65158502963b9878519ea02945b78a9716322cfc5968ad1156a01e468685bb18d22592052c78506de02941788b1f16262b1c58b8b250d722fca04bc5a10b5216343b9805d0f1a1e144608cf5012e0dbc05282f116262c7458b886d1c1d029654880a515350bc6178835a86df1e6c593435b8f0a2d8c5a28b8d15ae0dbc3ca42f1830a39742b782f115662b0463c8ab885e315bc15d9167148225844e08924812f16a404b8b6e814b2a7454a8aa30cc621b4673405d8f1a1e143b9805d01ca029462988a91182215c45f82f1022a2ea42d585ad0dae54c43aa89fd18061ebc2858819005a14a401d82a9022e0b641ad46d78b562ea488a8e4d256a350c36b42f1a506445447687ac822b17c42fa816f0df23c9c37f40a580ba1e1464e88a910b2215c08a9121175221242f885f505e247aa02ec7730f0a17fc2d08f83109222a47048e1d00ae293c02e80a49c131dcc23e855f00c2003c0e080b10f661ebc01d93a499eb2c6c54c8b5f16f22d045b58e09165e388c3318cf51c5138ce35c8ea69c472a645af8b6b1f822b4a70bcdb71585383e58c8663163e339c59244e989da13a25b3cb67167938265af85911681381e7d38ae69be709dc3d74ded95722ab4a3f8ab08b6316c457b4de3a34a30848c54de187ea11026eac13923a20df40e082589b9f2c3c1708adc9b8b4e3c583887116c10cee19d83129b8322d451d413fa67a00b409f92f09b53)))) (q (q (q (ReplayFast.packedGroup 6 0x43ac0ab4163aabe04fe38188b30bce1e1442e878b027e411c0b1805f1906036412d416382c6093c459813f0f0a2bc4823878b0ee62b9c44a834b15da569c44487cd0e8e24fc65093ee927f191c49f434b912a1e141a5489582c62bba3cdc6731209058e459813f0bce21741a1878b0f0a22543cd80852976058a12dc6e30be2096c99e413f827e267c4fc94b8827f179c3c588b30f0a288c44a879b055652ec610813e86970f241a54a2395de1e148fc8e0f1166179c89849bf8fae3a1a0b1cc21008200f40b147178cda2b9230dc8a1113e0fdc61045e78ee6181457388890c0a1844323861b0c3e22cc38b89bf13d2288cb1586b3003e2b945718ae915122bb424a86cb0d8e179c050878d154e004c26384691fca36543b247178c0a1c5c56f88890c22191c30d861f1166007c5358ae515c62ba45448aed1bd22bbc4cf8ae126122bd43c68c529bd3007c57488751bd2569c707c1a115e9314e64e8c528e2f1c5c704c3c915e91c5e38b83f907ee01044598c21113e1ffc7048af083b307645a14e09912a4fb26f9ceef15851c5e38b91550f364fb25ebc66d17ad1c5e57a88b30e2d37a63368c5d10ea0b9c3df8bd68e2f1c5c45145e58b2e1b2c05185e49bc30f847654dd58cc21cf2149c76305261d7a396c3e10e5922c6458925f09be396a1abc6b50cce296452b8a6114d6343c509887904e2274c2cb85e5025e1c3c4f7863b029a013c480835727cd371e3df8ea7233230ec6c34dc58ce63b325d6c597175935be45b8e6b1abb308444f482f832a233c417857f1499354e83384f29a5b214462b91cc809319b40244d1b8da649da67acc21114928ee45c87fb147533ce6798167001133cead18167022d33962fd84af0be1337e0ca8de099b31f5440f8de9219d052e0a580fc9983012c8684cb599da1f9c8ad4cb1a2fe062a646c84d191a384a63cc7e7188d31a636783e1112531960ce88cf05a530f60e284029847155466b4c158da232c2253c4a70b521b642f84c118cc6354a602cf6f272d2ffe57d919f15fd28165028dc497f71fd443e8e7b1be621fa5fbc86b15bd01a6435888929aa3d1495b85a30d222fdc58189f9110a21f403489a3090a301415287210ff901a634885a321ee44bc9ef86130e6a01a432c4bf79e8a4adc34885a311125354425870317f643dcada85010d222fda5fdc6911096221443e8fd511b12fde10b92be97e713fc021457388de3ad42b94227844e4dca5f6c68117d701dc6d74be58cfe2f2e29085be971749bc3de89011c0237ac4484a658fd229925b3c3e11d052c063ed8a6587be2242522c6c522fe1c3a50ac6c5248d012662e804922d1281600f94d493cb22ec6b749dd82de4f3a4e0c6130baa1dae04e8f1a8e3716142a686e118c1114e34c892d0e361c743b540b98172114c10049a183e221220abc85f02ad263e42f90028ea3217c3a8479d90ce1e72069c01f01a501a63488068881f0be4207431d803e2812082c31d020926164258212919316ac464496b90d62f2a18fc31f17ed1e9e17787a68dbb168c50a410790061eb204ec5a52159003e083800e8107020c007406780ce003a030c061001d016602c800e80c7018c00740438086003a005c00b0139045e00581168013002408b40b5801202d2194c3290db9259630a8b1692bf21d463649338cc64032335c5910cd611b46fe49258b2219ac28c8dfc922b24ac4e848ff80d645a2476cb170b222c4a464ce690be102ce5fd80b2912f2994570489591661e6c1fc83f7131d1e9e0ed81c28f3722cc45188a1101630823cac6c915cd1e4e35c8b5e8eb350845a0429b888a0a6c21f4751909a373452c8a570df31b0c5358c55226a081a36bc58f17da214234fc58f1965194e0ce861d0e7914d62ee87030d6a14d494e45ed8cc2513a14dc29b277106ee52b81bb18aa271a097c127025e1c3a2d6c535171915464668f588a6b007c5b141158d5a14a43d68c3d022910be00f88b316c6199c5b7442587e210fa201cce505fd0fb65b5906316e90dc60c1871286df2bac3a88ae684832c745328240854b050413e830f0795093e127801f28620a9442b824f003e50c4a6a83711306168c1adc5d3090a4d9a1a0cb1d10ce2c92154cad510ce2b72152cd771305093e577886d15d108a69b0887c819721a47dd40b9854a080204bc2551805017e02f80971eb2233457540b19806010204bd1551f561d5c40e878d15d62a9c058809712d502c65708ac3063a16a457485a115ca017c3068af510c619b408283d7016222cc76a40b18b422b942d48ae915ea19b45708ac3073a20743ab8af72a0a34548fd86b30551025e3c280b880df1b8c44f405f81622bac1148af70b5216843c2805f016201bc04b87cb0aa2032c59e886916ce163469f8a0d014b274c9304097967a21a45b380cb19b234fa037c58d175216a42d082290f0a01bc02f80b1012e2a5405280cb8cc23d0c11840a58b522cac5b1858d0bba02943c68ab2814b15bc6ae8c5d141a1c540c0870d0d861b144f08d251486276c61283230026132480b844908ce11b405289bb093e22545d28c64814b00a447587db28c9025e2c68ba90b521684114878500de02c43c686b90cc621a40d380a501962a746da856f141e283450889df13a6290c9fb85b917e218dc234846d012d032e35c866310d201e466589db13ca) (ReplayFast.packedGroup 6 0x181447789ee8bc336446104161880217840b08a6b10ca0e4c43c8523103a263466382e10642359c4f78301122616640d6890523be1d343d18363008e23922f0c16114d621941c988790a4610bc45b801f131a0b8458b89ef0bc2181458e87af046a187ca0f835c8c3f0b841c98865131a10bc45b8a6b02c202e459085e110f2148c00f8b1713de181458e861f10e6259433086e70dd256f48e381f10f3d1816432874f0f7e18122f0c7f50ff62c748b68b1a82c329ac432839310f2198421788b7003e263443982e10e32259458b85970c662c541af86e30bf632141eb85e10e7e28742bd816118e91c665358865072621e4291842f0e06007c05c898d198e0b8438c8a4b0642359c180891304de16d4393471994d621941c988790cc210bc45b85b30e321b8c2fd8c850e7e05849898d688e3310bc381801f01721c645358865072621e4291898d198e0c846b3891304de1c9e87088ef12091c665b2859716ad100605c8af287eb0be41fa895715dd0fd621788b708020fd41f9804118424c02200c42f116e228c3b8842f116e1b8c3738c211002100416685810e321c7c393844306361d54217801f01722634432839305c2119c8e3861f17062d845a98b771662165c8a6885292af1fd43d7878913f918164c68feb0f461812477c6330b3a06ac99847b18ade3b42217c42f0e011e7e5cf940a8c3f1ec411a88ef06b918167c98362824f09bc9e68034817302e400f821115ed02e65748393042202e4093813f085f273c0e1c66715d5049e5358c5d10e62da409386110c0a187c5a5866d12ad02e605c8211131a331c5358865072621cc17087850f1a2bdc0268879027e148c0e1842f0f6e1f0c721830125ba1e7c58c4e4390ca21e478f88730462198404e835100d604b42ed85d5121223a424281f112e224ec49f81a72b5208d4023835d15d6055462480fe83870844026887315ee04fc5358865072602e43c28879046216cc291898d198e0b8417c885d22620c6c57880b70602244c3db87c3121223a44b8892107ed02e6663839305c208443c68af71c860c6c180806b184e071445a8773027e007c4c68a6b10ca21cc1a8887904de198429182311226242447485d512aa24ec2c6884703e227bc05c8035038608d41ae836302aa011c07f8c492c022daa724c03301fd39065359037131a0f7498d81230a46219417080a913de1c0c319868298e324246384e2389061d52226c44d20ad38663398c909c2f231c6494e0f859a233c0ce8e63088537a6017802b0d5d37762e885cb0805371e17d8e409b871df40284d958ace1adc3864a23908e496c5d445158c2e145200ec1f10bfa4fc484f85d7149e0074a7680310946288a693d2f52a9d33be62e8a6b1c2620ec9fb4cad8eea0142443c2270906096c2ec8cad110d24ce35d893299070b9c4a54c7192aa073261ec87f0eaa21f412e878f1a852e9e16f8ba68ca323a4482893b11ca112c8874127a652194443c8b92819f049c09580ce97df003449f4be18f7a371a5d6c98326512e5e5b186b916dd28c65b0866d1685288e29684e293c716942ea85d301222f824d1c04913d1267e049840292f70654526493f8f5e1ecc2ab850a8147028c0508bb2917f00fc01d82eb1b8522ce57887cf15dd22563b98aed0e662bc2075cf1b01d5206630890048f3f2c5c3338b228e671f34577471d965e1f34598465595e22bbc6df8aec8bcf18142d592e90bea1b946934599874609bc62d455191ee356a2a6c3c10a770a6c1884515866a28c2262cc69121a37ac29d448d8bfe1dcc3c5805688070c540f184c50bae0c4c23e91e4862b0d2c18a43d58d6a1afc4f1429d85c2213452c8cc714d616cc6ee87b70f861f041ea812d0ce60c1414e8b1687ab0b844fd884d14ae343c52f8d2514b226346638901120a25a448f895308060fdc1ea859901764272201c2e113f6213452c8cc706020c1419281c5039a268c0d68b170b2e42721fbc07f000238621eac2e113f60c9c2b582ff11be07140d689a3175a2c5a05dc48d089e1e7c05d84c6879321a43ec86cd1f0d0f1e2d0922b172d096e73e83c71cfa078c12d831706972e8c8f2425b9cfa078c2e88754837f31c418341938cce0f520b1caa715c6459c5704157805e4b02089c89f11420fdc73440d9984225ea005c6050016347c19e80d90b4248ac04987332701036600586051a3e22fc2a88af1027e1dcc07280d915ee0b6c57a85eb14f629ac572864522d62ba206cc7730c0a347c45f813f287e0bb44248ba903b609547948f2d18062062005c78d15e2002c45f88cd0e06017c06c813f1c722b0c3028ae115ea557c994839d25ba49a4424811308fa0b7c3308c3d0ea9036609f877315ea1c0c02f955f24d2212422382df15861f0409f80e526522b845538ae915ca0e7496e866d0a2a100c03d80732165002e3b986050f1a0084381805f027e3d6406c85f30bea1acc370928319de12cc006815700161c743aa8bef04fa221c32a955e80172bc409f80eb0e8a19840a1800b0d3624b4aaf87732b1e2bd4a618e2114f629ac0df41578326161206cc60510ba1c0c02f80d902ae1acc99e87430a9a4ba20abcac3027e3d6457886050f1a217406a816307921c0c02f877315c22a9c5768af515ee1f4c1ce836b1a2a29f453d884924d219844bf8a2514d60b7c2238e5f15ca)) (q (ReplayFast.packedGroup 6 0x21e405482050a46012c137898d198e0b8454a8b5d064e3b242b58bc711d20fd448243f7864602e46e180a887eb295c4a9893b18aa073484684a087c712546a2432381722bcc3818cc714d621941c98879036a57c4182c91304cf2194170804b14d60e4c43c8523024e27bc1378703198e0c042da810921c106d60258a6b04de21941c988790a46014c4c68cc705c22614192931b0602244c8ef83230b6a06d2084c04b14d609bc432839310f2148c084879a836b18cc870404b998e0b841c983051ca2014c4c68a6b10ca21e4291812d0096099c47491df12762484200832713de1e8c1ae836302aa011c0da80fe864702e44c6886505c227bc10987a31061099e66382e107260c14535886510f204b472880bb0172263413390fd06c6055402383e30cda38bc07f8939130e0fd45c883dd06450fd666382e1072629ac4328879131a43f41f1867707ae06cc7288d67078f0be41e38f4687c7331c1708393060a21944c68a6b04ce0d8c02390fd02aa0f5c43c812d0366394417c83510802359c1938f4700fe246c49a80ff18920f1e5758ae118ca57c2191c2130661012e66382e107260c14535886510f204b472880b9131a16d402583c704ce43f41b181550c6603fc49c891f06450f1e02585b5025a148c4748921064701fc1938af2836b45ac03f41b395e2014e05d80b9131a331c535886507260b8443c87b70f86148c02985b3036a18bc33983c71ca20c140358bcd11d22424490897107ee0c9c05e832317223cf455e878f07ea2cd45ab8597036643ec50b43c7836a26345358393017620743db88650f8621e42918673121225c422a863312aa0b844f78035004a2bda0dac0530b6629ac4328393017621e429187c3198e0be420081b5040a0c9481d8913053b1c0c87041b588020f8c5358865072621e43e187b7131a1262029ca6b0172187c05d881d168e0d4c4b4893510ca384c5c881b5072621e44c68cc705c2009402983050b6a01cc14e89ef078e0d7a30fc1b514d602ec40e88650f860e4c3db8879131a0f8c30f8b4b004a12660298123266211540d5902512d9014e5358865072621e429187c30f6e263417088e91212049c49d895512e227bc0e6845500a6126230fc3e314d621941c988790a461f0c3db898d198e0b847098353121224d44b4895508aa0a741808325039a000424cc1ab29410a7653588651c260e4c43c898d05c216d403989ef01fe055414e43e394d621941c980bb10f2148c3e187b7131a331c1708e51060a0c9c09688e9121224ec490897107ee16d403989ef053a2bdc1e3c3e307ca3b7424c429d90624c6c7248edc836b29ac4328393017202ec40e88790a461f0c3db898d198e0b84317916b0ce6292c5a588e9121224144908971004a04247288305064e0fda084ca6b10ca0e4c43c86730a46263417088ef0c3d02ee4c68cc714d621941c9887305c2007c2178109017621e42918401053a309c180891304de23a4484893b12e20f1c4b286e70f6e115402381b5068e03fa0dac03307b606d441846e796c645ac5a243c7998e29ac00f842f021202ec200829d10ca0e4c43c89130a46309c1378029146a1c0c2d990e1078e05843e243c794d621941c98109017621e4663801f085e100414e89130a46309c137890912e226343db83c708ab21941c982e106be4cc414681b4878f219453581090176331c00f842f08020a74613826f072621e448982e10a4616cc38190e10c6627bc0d68f930726331c535801f085e042405d8401053a2194613826f10f2244c4c682e10a4623a4490890912e20c042d987b707ee15ac1e38955006a214453188f514be34944b18bcd12b207143a4844d215e115415d8fb708360f640628fcc88ab388c58843c794d6042405d8cc7003e10bc200829d184e09bc432839310f2244c291890912aa00d422a90b4853b21941c988790cc221cc17c83211e9a0c9c58f8965151a184c1e3878f162a0a74588461f824e27ba302c8bb21be1b9a1fac6611ad2292a1b3c8bb10064dfa05dc0b915e610bc45d810914d621941c983670c0a187c61080bb1c8e0fd457846e791764dfc0578bd287eb007c5748393198e219453587c310f2244c4c682e10a4623a44908301121225c48b583f70ad6241461388ef13de06b4472874915d902ee217861f1842331c1c982e110ca29ac08483670c0a0c040358c27038a22ec00f898d17022d8443c87c30a4619844898a3107ea2414711856b11de35a459889ef16a621440d68a5f14ae23946928d0f0175187e663839305c22194535842f02120d9c3028301184e071400f898d0502187c5c08b6110f21f0c8b58523122628c44748909120a388c490897111de2cc40da83f713de0d8c0d6812710a23e4c0098a5f08aa11344e1461f885e22ec86f460591760be418d8f4710f2181461083f30596110c0ce95f08c0b198445d801f2be22ba4321834687eb1984518864315350d9e08491f882c329ac432839310f219cc30f4109803e331c535886507260b8440e88790a4605841fa87bf08021ba46138301122604240148a350dce0d9c43282e10c0a2cf42da8073219227ba1b3c7bf0a4621941b386050b6a2cf2373c42f02c20fd420086e70dd30be43c48f468dcf29ac2d987bf0726219443c85230e06331c613891321c2187e08486058a462634432839305c2) (ReplayFast.packedGroup 6 0x2d630f819d0c3a153c05a94670f6a306a05ac54f0b6a02d44678af10c3e18741338af509422bdc42f8335033a101c572830b041a2ba42538c1b08e62b9c42686d10da6296452f8a5714d6290c62a84550ca615847cf8907121a266c1a98adf07ce22448a787cb23fa2bba22ac4550fed11ce0ce861d094e306c23944a78afa1a2439e420d86162b9430f861d04ce2bd42508af70cda1b3436486cf15ce153c2da80b5119e2bc430f861d04ce2bd42508af710be1c0c25d8473070a306c1d588790a222b7c5378a7114d21dd45128a4318aa262c576896b0fa623ac01c8bb121d61f0c4ec8971179a15c407b88270f6e08346eb95a888e718740ce833506220c4c0f181db26a610445d48473094615f423285290e790c2e57280b5119e2bc430f861d04ce2bd42508af710be02dc25d823f094e0c2c57444a78c3a212c253805086170c2c578454f816a233c578861f0c3a099c57a84a115ee217c05b84bb0d66018c572823f0db22ba4185c66d06160e1460687d309331dd4576430b866a0c4418981e303b610445d493530902128c23284ff23f508fe5728ae7293221346e68a5718aa343c34f89c71a360c2a05ac61f0c3a099c57a84a115ee217c19a819d016e1784359806315ca126457891e3016a111421f82d107ae1fdc4498ae9009229ea05ac66110be0e146474063833a4abc04994670a2a0ef40b7823f276a02d40314499903a17842508af7066a187c30e826715ea06743c7854f18360eac2be8adf0e8a1a2424c8ae88a9f0a6c16b843f2b1605c4020854f0db637a43a245e18c3e18740ce878f066a1d0c69b857d183614ea250c61f0c3a099c57a819d0f1e0cd400f88bb0bc21b9c982873f0afa306ca3384a08dcf007c574886311760cd40ce8c2107e610fc1c28c1b0afa29744f245e1917606742f08d368c3f048c57291e5088e0bb456f84bb0c3e1b9c5758eb7109a15ac52c8a5714c21644a4c8a6b18aa284c574860b1d3e43fc38cc01f0d66263c57b46e78c3e048c5728335016e1b9c40e8581119e34dc70792e515d21ba60248d2a8dcf0bb456f861f0eea2bc40ce91e50f1e0cd442584770eaa0c2414d805111762ba424c8af68c3f2bd41e0861f21022baa091d1e5108e185c091461f95ea0bb456f8c2b15ee1dd44268a5718aa21ac381884b0f0e01447e585ee8b6b1e3c553456b8cee21944268dfd14b229ac87f88790a4209c41e9454da3ca211c091c093024512866f482d689332644426445583c60c42133c19d0f1e0cd446382670a9910069c489e887ef078c6ee875487eb036c02043c7913e2284a5d8e6887030eac1768981274639a21aac5fd19990cc6431866710f218dc31d82710a2e04848ef410386aa224a080c3f906f609341be810300621444752810d088e0c8c07a8ee127fe007c0a487990f5a21fc3e587f5115222b44578331110a198473e852f109216345d4884d14b2295c53089d31a1e284c0808b6b16f22d7c5a88d9d1b2a1ad4684849d0c723d444db410195ca3a944248ba9109a295c6878a5f144e296462e858d06fa03d42dc85bb00d604048b78313070207841a7438180d60c4c4248ba929ca498c25d846f135a2bac55390eb11be0114573918915d104064268a5918ba16ec52b8d0f13a61e641c080b715d62ba457381010d6a462431c90c3014e245427943819b1e21321b1cc7315a10cc643f88a915e50c8e12a824d021a040c27f8030860b0dbc51b42d387ae4ffa00cd0d300310b1e34c863081b322dc6b78e6b0ffe036215ec00118d90776007803083a7074c0ee429d8cc237640c741d3a52a074c0f841dd81264a540ee93b484cf35cc8f142138d724d6a0dac4750ba506ce42686630b22355a0b0c2771cf5048e23a85d6821312b43b785f113ba17d207fd133057902ee19a8da880a709341c0404b806224b465f400181762bdc000805314d621941c980ff10f2331c17c93b31e9a02a40da8304800329ac4328393017203fc43c8cc7040a00045cf8912800329ac432839310f2148c025826f131a0b84474893b0001014e53580b901fe21941c988790a46012c1378053131a0b8459083dd10624c6c0d58123121223a44808a3313fe04244f78ff105a60814720410984de1e8c3e240ff80a603fc191804b131a29ac432839310f209bc2918109036620c40d582d3040a477c3d1804b14d621941c988790a4609bc48080bb05c20be40b089ef20763fc414e41b3809629ac432839310f2148c137832301fe04244748989124202e405b8407198e0b84109812706620c044f785b52549042605c8053171226346638865072621cc17082f906a2046c33e812312262dc41af831b119e06741eb82c681ff101c4c68cc714d621941c982e110f206cc07f867d0246244c1af83d7078d03fe5358865072621e4291804b04de263417088e91276099c054820500030424169800103560d741b183e501fd0b4e0258a6b04de21941c988790a4631c2133c04b14d621941c988790a4609bc48081b30646263417082f90e06233c0ce81b5024e099c4f78f4705a60f5c418931b035618cc7f890e08647012c02980b9131a331c535886507260b841918b89153a009443c8109064e07cc764856b04de148c474890521c224ec4a98bc7039a295c0d58c5506c6423407f432386461004054820507ee042453588650726))) (q (q (ReplayFast.packedGroup 6 0x472470b8b71166a2d946738b7a80cb3dc47a28b0e80b72e245b78b631b962e3200dcc9304ca385c8e48601003603bc73e86a30d2221ec02d808d2a0656e4330903b2a522bec58180651b71016e126958f127e4c7428286ff18c1006e649860104ca385c8e4801b289e0ec473e86a30d22255c126805b17ba3c6c97a837b085a109c076405b8c02168423a84a3080243cc96986ff00b6138a00dc60100362b7a077c2651c2e4724a279555011b168404688850ba6175463584790a4e3c6c3d981c1109102360468e7d0d46255c07783cd1e3510062548e9481df0cfc2d08401079a4bd449f824700824b242f9401b86a2023470b8959067e006c0778885071e31aa077c6a312ae4b4c2e690f301de11d497a45cd9e36128c2e6495984ca385c81d408d8d22023481445c784d201ac2e38755110a07141c281be82331a8c73e869117c604642c449578d4639f4348824b17dd249e493891088e726fc6314381866e22d409f8c8913020e042398dc0922b52dc2bd857f12f60102489cf291341231e3ec8bb091431f2c450455f9c3a157c72f448d88c2231a08ac5a10ee63834934809d08fa04540a190f3091913764fe84dc91df228461187ac918f12a4a524097812e2ea2432c2ed21350bae01f803b05d51cd639a87370535161e71b84850b0d067e620819f24ce234a2dbcc6b28a5157e2db855e9097186419e879e8573491415c46ffa0221bfa2acc78b0bfe168402b88490abe15646a4483182c62bc2409cc05182d1fde0c1817d08b11ed60f885d88deb1bd498647a38b42420a3cfc093133e4bdc0f8479b910a09fc73e45358a6a2d523c0c1411109176eac592328baf11f45ee42698bb6175c73e826903e11d7634d88848e8712b47d2472f81260ce40f083148a8b17cc9cf85448e4f02847f24719812a4ea401846e7a4f207c236ecd970ea9194e4869126854b0a943aa464b89061e3c88a461f8122051a30ec16f1a91182e8f28c1e8bc3485c35545df849a10a22d1c5a310b515f642484ad17b915c63df87bd120115ae7a38af28a9f076c5d74123941e048a29ec9d314d608c43db88790c7618dc3e187c10242114429e8f7e8a9b13fc3d6453b87361e0228ad21302d113665588ab3156e2aec4078aac87ab2c641ea8b148973467c57144a787562c32250c92d1ad111ce0b58c8088ab21ac2f744259e8a3f2c4474401832202b407643f59172137c1fa429799e617d211fc8b9003e0cd41d582ed19120fc411f8ee70322045c0049353062509ce14b8272847f0eac212420993761272091c9c71c7a204a081c6170411039e0069324816b0a5c21d4063816a1e3c19a8407154e039c57a884f14ae31546878267024618740318c91070a0824081801f15ee100435986d91f0e224c4e38ae7293208fc2a38d1b1a151006081801f15ee048c30e80e715ea099c19a80b500c632441c2820915ca213c52c8c5d0f1e2a9c17c84070c3e36ec57884730f822b9c11f830ba0ee4d2a11fc26719220e5c572884f04e20e1452b8d0f18aa297c4b18ae7293212e434f8be51a3601ac7ce8bcd063222445d881c520b5040e574823f024618740738af504ce02d40318c91070a08245728591109e295c62a8a5913a629ac17c84070d661b9c31b863b15ee040c2ef423f95d2048c30e80e715ea099c19a80b500c632441c2820915ca213c52c819d18ba1e3c17c8407047e37a41859419260a2bc457b87c113224d2c09591688617160439782d6847f048c30e819d01ce2bd405a8335109e478c39f865315e222ec2be8af7132229dc56f42098a9a519a031c1230c3a06740738af5066a19841048ae90cda2b94049854d00c637442ed84d90ca50826091861d0cc202d40738af5109e297c521878f154e007c1048af715ca1a0433f823f0db23a7c239423f8c3a06748f18af104ce02dc25d8ae7047e1b4436986b30ca615847cf90868247039c57a8aeb024619843338ebb24da08362d18ae882472bac0738af504ce02d44278a611426295c62a8a5914d612ec6488385041a0bb48f2812315be111c57283970ad61644a4c8ae90c161c6474f426790be1d72106c33501ce2bd405a884b28ce2b944288a5918ba10046568ae881cf0f0405a833501ce2ba41068d3528ce01ac572939b15d61874133420d81ce02d4091884f14b2295c53089d318aa284c5c78aeb15d22b942c882ed15be0f0405b84070cc6083464b8af6841b1c0c57488711f96423481f870f138e440c82f40e7909632b205ac4070c3e02d457580e70c2e182c572830b15ce0dbc2538ae9003e2bdc42681bb09422bd20ddc85f0375039e05a861f0f1e083422a84a715d2145442580e68a2b007c19a884b0942234429d44a1866a1282253c0b515d6187ca338ae5066a198c2c8884d14b231742dd840115ea01ac69a44558c3e0cd422a8af51a6a01ac05a8aeb041a519c572884d14b231742538fbf15d1129e30f820d066a115457a84a18c960c4222ac175016a2bac30f820d28ce2b9419a884b1d6e213452c8a6118ba284c38786b306de100457485a9176e0142200d2b922d1083605a8aeb070a306c1d583c1077a2bd418592af012611fc36e820d06de176c57481750cc24314624430b87822bd41d58adf10ca02d41c28ebb191d08361e08af5077a0eac1c280b515d64abc28a86dd15ce027c57484012311) (ReplayFast.packedGroup 6 0x7be63b8255225235c2077caeb0662007c57488630b2219dc07781ef09760a0c6d38185141e28346e489df13a60e841cf83d30b710a0e105833105ba0e0457041ef81de02dc10582dd05da0cc41c08aeb03ae1e1400f8ae90b6607bc58895150b9a21241c28ba9144604d45e841ef95d603bc10582dd05da0cc43b9801f15d2218c2c886771b4e06145078dc913be0e142dd806b06762bb4553832915c503be10582dd05da0cc41c08aeb03ae1e1400f8ae90b2219dc0778a8d0f1a2a1415d878b151e3c8c424828303dd03be10581d7067a183416e82ed06620e04575801f15d21e343c58c4f01de00840168fd126a6076c18883850b9a2b8a16ec1d70f0a0cc416e84798de247ea16ecadf15d61e14198801f15d2218c2c8867705ba36d4386856d08f229bc53489df135216e431b91030896138a23ccadf0662007c574930915c10b764318591141e28344ef8a6b13a616e4218863708ce139436e41d78f160b745758331003e2ba43b9820b0f0a0dbc0eb8af115be0be45738479165e2c6c1c685cc88f319dc6fd84f516210b76573820b0662466c16e862115d6007c57487730f0a2bc43c6847915c630449624479916a1ca44778c81113a06442f642dd84160cc48cd85b30c49075e3c28af10f16082c198838106de1dcc575867703ae2fd458a41d78ee62bb43c587730b6621cc198836f003e2ba4431859115d619dc4ad85cd1b6a0e7c5078a0d144a075c29e838b08f1082e1058ac2850716cc23395310b721eb44f087cb14864592105c54106620a0c37891fb06620a0c3c68541134a082c00f8ae911622b7c8538a8885073eac2a08331050617bc37b42839f560cc400f8ae910c6164457586770f162bc437b82dd15c22b8c17282e305c229bc53489df13524fdc14185b924d61f0c32846f78662007c57488630b222bac33b82dd15c229bc5388a73073a1e143c689df12fe290c5098af125ba2a9c17f81cb0f162b8c0b1926b19b117be4588e608a832b9c7d586ff15d617bc05b836f0662007c57486f70e1202dc198801f15d22bac3c988630b2219dc2a08c5d13a633bc2dc87c307a71f0431b844b07a5150643185910cee27a450685410b76277c71e87c3266d150633b8a0d13d201ec99b83a30a811e4e1ce85408dff17bc05b87730662007c5748aeb15a61bdc3c58ac88def467c60889a28bdf2b0c544877306de0cc400f8ae915d6332c4ed8d0f15ce007c57485910f1658aa2f6c343088610fc13d90908b9b19dc37b8db48a83218c2c8867722d629bc5348a7313be26a450985b90c6e365428f8db5089611bc4d683cf0f6e13ca198c5b30662260c57443318ee62bac33b8af70a8229ec53588730b662eb435c859113a618dc28b887904e218ec0908a81142629f451287850b9a112c01489b308de36d47378b791b0e0cc22e6c54114fa277c575859128f115065758af70d7221cc3b987851455047e023811f01f90556138863b024218dc28b8893111e271c0aa8541179d14d603c804885bb0b74561451b97720eac17681352409138e23789b30f8600a2141c5b305062ba223cc59118ba29ac4e9926b0b7221e43db84690256241448088e5079e1da2216ca7d13be2894108d0eb0f862f5a09dd21b005604ea0d1caf50346382409f8af704222b7a212cd112c550c7663489c71761003e007954e822b16844248bdd08fa1dcc2ff831d02290a7e3d781bd853e06f2200c00d09564fea077c5ab1c1903b6177925a811b14d45b7406587ae0d72028c0510782016e12d888480a309948e48e171a96019402883b11a02016c9938b7117122cd45bd8b650d7217b47dd405b9c2e2bac6a591c91c2e0994077806500a20ec4680884d14ae31545308a13011a198473e826100b6093452f8a4301da2cac5af856f0fa6209c156851b0f3503b6702840080b72ccc5b78a9d16f22e5c5b1805b1fc228544f584710fd22f3a046cd4b1c2e014413291c9289d014603291c91c2e352c3cc8051084a0234568906d1b962b3a046c7991a96472470b80ef00ca01442128f45109a295c5308c55142602345998b6f153a2de45cb8b0916c6321c94b84711fc23e741308e7d01d902363cc8d4b2392385c0328051084a3d140768661011910967a2887316e22e2459a8b7b16ca1ae42b787d31f76223c334866514fe290ca32911088032cb459787d31b9501961328d4b171a014403291c904ca352c70b944f1cfa1a8c126879703be16da028d1c900a103be1328e172392352c00d8af101de2e445ba8b3916fe2d6c4268a5f14ae34946878dff233e119c97f8b6881df352c00d8e17239203bc56c8ad115922b4c8368acd18e658ca077cd4b0036385c8e480ef0fa6100459a8b2d1b9601445954401884a47242008b57101e01445b2442584ca385c8e480511e8110063e98d4b1b9a58cc0348869076234045a640ef84ca385c8e48d4b16d62dec59793d91b721984a2780eda392352c4428797070a31ac2428755038a365c0ea84ff03e217640358f1b044606fa032c2652392385c6a58b9116ea2ce45b48dcf15ba2dfc4268a571a1e467c9ac8b5b00362a8c19380650cc222141c28c6b090a502a032c26500ca0236077808d01da099470b8d4b04462b8c00d8f411b9a36e45b540ef84ca2bda076c26515ee385c6a5808d109e295c62a85ef084a376c3e98792811b)) (q (ReplayFast.packedGroup 6 0x1d543cb81c510061dbc0f38c308197002c5798aeb040a0dbc47b801f1c0e2b9c5748d0907a21224401829f0edd02e60058af3040a185c241860f0bfa2a2479a8aeb15ce0dbc42a8a5f14ae29844b18d0f142617948c48d0908e202843ba875515da071461984971fca086410d82b1056e02fc7d0405d91560cc202bc00b1fb901360f890a0801745543b9800b00ba032c3c58ae3009a2b9c57b8af515da203c3608ae91c722baa026c77301962bdc02e800b15da1e34553804d0b421e1457887d300ae383405c8ae1112e17ac32295050576487a05cc00b0ee6168402b805d15ea1e14578804d01961e2c2af866115c62bdc1338aed066e20641fb8aeb268e02e202bc7850ee6002c026878d01961e2c2d085ff15ee015c42d95368197256c02e87850f1a2a9c3b98aed15ea04fc575801f15d2199c0268a8915e213841948ae708f22b8202ec00b0ee62bb4026878d154e2a24439878503462bc4575878b15c6017400f8ae909c22b9c2af825b0ab101763c28af10ee62bb457b87d30f1a2a9c43981a315d6002c0268a8915c6004c2b7805d019603942af883f07c62b9a02ec87303462bac3c28af115c615bc0268a890f1a2a9c009877315da2bdc3e98839049e351402e849515cd039643981a3009a2b8c3c28af115ee002c3b98aed0196157c573836f1be9032e43981a315d61e145788af70ee6002c57686610d2202e67e58fba80171dcc3c68ae500162bd405c8ae111822a9c0268a89034603945858ae90b2207a47838ac31be6569c03c8d19179102e6572804d1512002c0d18aeb0f0a2bc43b980e516162bb43c68aa70652256a026c78d0ee6032c0778ac301722b842678aeb009a232c578899515ee216430c8c6715ea2bb43c5820f15c62b7c3608ae7022a013442c80cb01de2b0c05c8ae111961864633943e81df212c06540b98f1a101c02680cb0c321e2c3c2877315e22bb40778aeb020a22a457b87d302c628f462a80b8820b2bc457592dd080e2bd446b8267073a007c57486671aaa29c453a8a4311ea20c43e1809905ba1f0428640b98df6304c574404d92b60cf457580cb1f12186468f8ac30f22217418d804d15ea35dc5748773154e2b843c28af1057612ec5768f8315de2254127874702c6290451f8a3d149234444e98a2d18aa23d48cf86fb15ce08a44098adf0d66503c1c383d907b6106c0c1887d0cc239f413084e90f520d6431e404d89760cf457580cb0c32347c5618791154e3e2457088730ee62bb43c28af10f6e2bbc02688890d8202e4573811515bd01363c28af104ce2a9c5708af7009a2ba43338d55020a29c41eb8a43114220c219ec0cb0c32347c5618f8915c21dcc07740cb95ca002c57a878b15c60cf4454877315ee2b94005878515e2068c5758aed01ca2ba45858fcb01950cf619e878b15c62b940058af50f0a068c42e87730f1a314c3068aed15de22541b7964315cd0cf6572800b15ea1e1457881a315d60c6c19e8343068a2b0c5708aa70576260c5748b0b0b220f4c454878b18a62b8c44a88310ee629045238aed13be25845098bf10b724fdc4998d9508da11a48598fe504310f4e57289830016068c1a18af5068a2bdc7e5895b15ee21cc0d185b307a6260c58543d389761e14578887303462bac6da8a1114863ff4418438190be283c5378a7d1c7a1c3443c898f0a3a4d2a19dc4df1cd90cc63fa83c685e3164443a42ef9566007c56042dd904226fc16dc413029e106a157c7c30ec224140d49024854f0e84b254283865e4082077c0ef034508464058e6884170fc467a87ff008206544178741125a1a64100c2d1149907fe5308a1314ae315452241ef98ba20fca4a85b90b7611342368bc30e9e1d2c5bb40ef8f1a03ba0aac85f14de29f481b813b0ce615c205cc0b905e103be0778785027e2bdc1078adf02aa168c6074155827e2bdc0778785041e2b7c1ce861115d205543308699125a345435986c915ce318498e958f23f5055657b820f15be0be4439809d17ba2bc43db8aef134209545f787af102e189a09dcc6913d62432077cae500171e14005878b01de04fc57b85b303de473c803878d0ee6039426c8ae9055e04ec53789df1a2228940aa86c92c5505565aa8b5116522a4c3e98210827716cc00581ef066e03bc466877301ca2ba409f8af710e61e348e790070f0a1e2c26c8bad22d60e14138813b03c60a6c0cd80310a2205545aa8b5116522a4c3e9842d13d622441eb8eeb0a362b7a0aac5b3001603bc0f790070ee603941578ae9027e1e2c57b86c9084a055209dc319062204ec8f241ef8ee62b8443980ef027e2bdc3c587850b66039457481ff15e203bc09f85b301ca2ba4336800b0f0a1e3457b91fb03de2b7c16d894883ff164457386c92c5630dc1b5405f808215ec370897c80171e343b980ef0e061e2c0ff805f027e2bdc3c2800b2a6e47ec3c2813f24d212342f341558cda164443985b301de04fc5d68af713ee29f40aa41ff83fe2ba433685910f1621cc2d980ef027e2eb457b877315ce1b24b1589e91a2229ac4e98a7d02aa45aa0ffc5b31305075e0ff8201054e3ca2077c78515e21e340eb833127da1e2c07786b304161dcc2d988730de207bc1418ba91092479416e85f90be2183442b8d4914da228a16ed28308b61b72141c00d03b60bbc37e8fb1005a3ef4408833d0621) (q (ReplayFast.packedGroup 6 0x39340f8417b9c7624fa0b8d3790e8e32d48cc8ea702ba342a0b7c253049a0c8c02084fb25a2077206dc8cf0af615fc0208c1b01b60fcc166904e82c709ac16040af917628bc0578d3326fd040e0ce8613058e374460d8c7d0206008209fd135121a0d4a098cc2111b504be09583a68247209c137851d179904563a588e4818f19fc1908bca8187214452b885f19662f945e740c185e64aa205ecb49168e358c589408b82de2e82043c1f10ba6175423f808a80cb298450981ff207e342a026ccbd03fe048a007c00b15e6003c02686170c1e17f4544806514ae36942da406586de2bac3c38af1003e381c5738aef27de2bc4544800b15e6007c5748d0f0bca01944578ae1272250d40c28cd314c2298c33086690cca284c47a8e7911f1019600f8ae915de21b4032894b0452221cad3406595de1d1c24c404d803e2ba40078aef10da22240058af315c6015c38186130bf62a245738e070172207402680651a1e179405e80c11a1e151c612803914721fbc24a80870ec503063e588b70502357205ec7470229021e4a581b112ba3694622889a80cb2a240058af314ae36943c48aa6809b02e402b85fb15ce184c571800f15de01344f68d0f144e04fc6828aec809b015c05c88b7003e17ec7038ae70c262a24571800f15de2ba42f28065018e030c0438c25131626a46828aed0ff6036456f804d01ee21b433983970c7e18ec27784ed0d6622941eb835f06ca0ba4173823b1765021e45b801f1c0e2b9c5448ae315d2002c5798a57027e2bb4b158df1178e34143598ac314524d5c57a80870ce6214c06d820b018202f456f80f7072e04c2063cca10f7a2bd2032c01f15d221b4097898b01b22b7c11c87bf15ea490c0638de3070a0192097ca8900162bcc52b8bc715864d5c3df8af48187007c57480570c262a240058af30bf62b9c05c881d1c0e1c0c571802913b204bc52b89bd027e2bb424a8df1186615d426480c310a504fe52b8a8900162bcc6d2877d154d021e0058086825f02e40078aef15c6015c2fd8ae7184a341457687fb116e4dfc45b87fb192a036444f817107f61c7c73140b9801e2bbc57880b927dd04163e88bb08173328402bcae3001e2bbc00f8ae900162bcc5758057151202e4578856f025e2b849c8818510aa297c5308a631486284c47a8e2719f619a433286b30d6e1aec22c91d5020904be3db826515e902e600580570c562b8c05c81158ee22bb205cc00f15d62a2405c8af5003e2ba4333800b15e62bbc436884d14b229ac43c878900162bcc4268a61142624c452f8a271a4a2a245538f3500264de42b180cf017f05ec48740b980162bcc45591bf1a960cec5618ae115be2f1c53188f51e060f5c45191a51cd1015e0078aef0c020dbc00f8e0715ce2bac02b8a571a1e0f4405f80b8819751945e640bf95c6007c5748a6114263f8452b8d0f017e4622063d1bf11564d8cad340bf95c6007c5748a571a1e34242488a611426297c52180bf082e2b8c1028163221233ec3e887bb143502fe5308a1314b2331c05b801f15d2002c579840700ba2bd44578d4b237a08a45788ac315be442467d90090eb5017652c89d310da199c7e18356801f002c579805d154e003c30986170c022bac1b780bf15ea099457080c712f22984697872f1585031e571801f15d2031c50780bf15ea381c5738d0907a2122440181f9258e1df40fb8af103e236744248661110a41d43d740c7803e381c688877707a102fe00f8e0715c61e64574800b15e6099c07d8af1017e283c688877d07a102fe7f08def01f6199c43c8271025e477a007c05d00162a2400780bf15da032c57180c70c5504162118418818f002c5798aeb154e007c57492a7018e1e24578856f01f62bd41328ae1272206149eb885481df4a9c45387af06e603ba07dc6671b7103be2d087af0f5a50bc0e0928308fa01842fc40c785be2a9c06380e58f122bc2063c01f15d21aec35b800b15e61e642d9856f01ca101c1328af504ce199c4268a5914be29845358cc713a62eec6928a27142621e438a87c30f8206044848029120a24044aa89b313a2243476884f31f5e031c062859d11ca0734181863f01f64d2a072c56f0d761adc0058af315c24e440c2885514c2298c50988f51c4e198433386690cca23e457a40cb80ba16d205fc05d01731ddc553400f80ba2a9c00780898eee2bb2007c00f009b328457a400f8bf62b9c3078ae3092a1d5c544800b15e60174302939115c2007c7038aa704ce50d44198a5914be295c531809f14d6331c6928d0f11ea58ac359808915860e746aa80010cc22b7c05c800f0eaa07140ea804d037d003e2e185cf090a11f449f824d04aa003c01840b98bae2e9a044c00b15e62b849c8860f15c6017455381e101122bc41a581e10eaa119c2e784c3098e573405f838522e1017605c87f50f5e1dc4576878715c6007c02e8ae71c0e032c1b78d5b12f2298402b40cb916e4dfc44f871f281101760058af301721fd400f8ae90bf6017495383c715d62bd445c866704ce2b8464792251ac62b0a05cc01f15d22bc405c800b15e60814065861315123cd44288a5f12c61e5c5718af1040a007c1b38803020e2b843d78d0d037a07143b78755090a4c72065c01f15d22bc405c8ae300162bcc1028aeb0ade032c3008a891e6a004c4298a5f1a4a405c26484670912) (ReplayFast.packedGroup 6 0x15bc41382b328ca318c26484c30a42457467d87150d761adc3348bce8cbb15bc3898fe108b1196627688bb07e60b2c32c465b9932569a32cc31b203a088a02ec5970f7a017232bcb9b098d0b0e28e8826833306642eb873c81ff03fc161448d895a12320ddc6bf037519364359178849f3ca4127433d844e0cf201fc80d007d156637085588c5f18bc356463d8c5e1aba316c62f0d5100263178008822f18bc08b450f8c5e143a285c62f0a1518ae32e8ae88c53195c57446278cb22ba2312cf4b15d11886b038ae88a07140c574461d8d1e2ba230cc69315d1184634b8ae88c1b1934574410b82162ba2088c11115d117fe3488ae889fb13f457445f58d2a2ba22f7c6ef15d117b636f8ae88bcf1b6c57445e38db22ba22ebc68d15d117363458ae88b871a2457445b78d0e2ba2283c50715d116d63758ae889f313e457445098a122ba2280c50115d116be5f48ae88b5316a457445ab90e6099c76745a790e6099c43c45a590e6099c6aa452d90d2178a14ec52d05390d5e43183568643218419044c590ce13122d1c66d0ed1034e42380d28b172814a73431d90d20c722b9c3951dd504ee434813a817b099c05e419390c6064a2b5c71b0b1514666d584c6836b2ea40da404b8c1e012a19ec25b0679100628c8572865f0cbc69d403f807e10022b4c02f0b6d04262d581088ac721a46344103866a040a253c2ed094d157e45d8cde8ab3168467245478c2620222a0c5a50f8d14f61ef888086ab16841aa416f84aa05ba179c6a3071d04661798118806b09bc01a447f9e8e11fa28fc84d1b72296c52b8a610cfa19ec62a8a130f86271c8bf90be830f196c57440cb8ade061c4a1894511fa00542b184cb20be147c3eb80ca8a37197c574450d909a125452b8d0f223642943f387e9124d11ce4358892836b4bd4239400b801606d205ec00b017913d6005959489db002c2b544e98016294a0cfc00b033d07f600581fc886b002c21a44e3801630d2270c00b26bd1366005944e869f002c1a744cf8016234a23fc00b1579118e0058b20885f002c46c434980160d221a6c00b0699106600588d087f7002c46a43c78016236a1bbc00b0c550dce005862886d3002c31642ab80161e5a150d2830f59013e7a78597009e42c442289ab0c75069624b81a518bd08c65618d1715d5007e535801f15d239146248b03085e2b420d2c2930fd90486005939315e501be3fa8121116e4dfc09088b70fea1eb488b801f281215ec8e3806f297601041fc8f1480df002c09088b70fea445ca04857b0f5a007c2bf84630a1601bc3c3877109ca229467a8bfb0d661c7c12384190f122bcc444864704ce007c5748b9d10a6296452b89d31a1e18dc5718ae71ab61d62090c01f0f0e1dc4263812115d2213452b8d0f15c62bac576919f15cd048626387f50f5a139488b801f04760f1c455812102f6069401f803b0542471c2d388a70d6608c430083fa8463099c00f8ae90462213452c8a6b13a62b7c31b859111da328c5a441a58fea445c3d6817b003e39a445381a5238e3c520d2c7f5114e445c3d6817b04760aaa0bdcbf91e52094c0208ba91cd211fa090c7f5078e22ac11d87ad222e007c09088a72976133c1fc8f2906ee0da41b98041034a2ea495385050aa613ec2fc86a702f64cac0a344cf8fea048445394bb0f5a445c8dd87550ee21e1c077953082431fd41e388ab0476131c3d69117003e2ba43cc86b31cd2094c3c384e5103a213452c8a6114d6274c509812115422a2c54681c31945048657a82670386323c31e9355099e09c4090870d162215a48ef44cf99a64d52263c00b15e511fe282855308f34bd42fc416797aa0fe440587cb1072213c52f8a270ebe122423293a70f56059c1bf424f849e1eba239c0832a9d11c69e393fa8263002c8d3813127fd099e1338af4840f1b0c1034459830620b2216c5f10c3a17d214cc1b905310a2e1458766884b1c34387856f0b5d108e589866316310a5e126837b06fe2f74ac78bc508c20a5a20cc7ad175613fc527803087f7174c52885290f590fde5ea9156863b27ac18e43f582fa0f8420a40879cfa021a0d8c1b108b90f8e15d8f8d08360b6c0c18f3908e50cf62ec84851e1d0c861908d6310a219f433d8a57197a1efc62a8289179a37841ef833c87a71ebc3c387ad0f4a50220d1cd4105ca068a1e8cf6921490e9e3c48156873738f47f3890087134a14480436587ba30bc383907e86b34bd4645434599e24792196c185065a3c4c1c283891d850d0e442838528150abe44287af049a39f2093c127055d0cf619886c317610cde1f893fe8663296452b8a6b18aa3b944474329887e10ec4628272864722bc8f98cdb1ccd0b9e3b087650e92126a160c7b912010ade1488d0a856319ec82f8714853f1f54867426b825636ba127c16f0f5908ee45c823b1cd220048f7423b917247d41fa41198d4a046211cc321109e298c47a8a59198e008c1cd8fb300f606fc42182e305ca34846d784690252237c20d894f0576073210dc7d3107a210417182e5160212943af420b849a39ea0fcd3f90be107763e98a5718aa297c51395d903b907a690b84850eaa076c18787b483cf17ec5da41dd8fa6305424a9350836b0c5c18980ed03c207c4b1b408783e206d404341b193c63c6a0d1c59b13dd0606017802d0c2624b439e8525176a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc423b953082d718ac314816b1c611e5e1d583e92352360c02081111ba51e4e3c68f290c491e3628487ac82f71ebc0bd87ac8ee71404a52460d98061832052c3e90a024c94315862902d60292306c24d2b1e360c306842883ef141c6c1407184a601c2060c1d503ee030204dc2cf075a093404d4083833a1bc43b4850126d6020c0184769abe6393402085af0bda18a23acc5072b1e39343c94705806e1b5232cc7db118d0fa64028768845f08bc3d642518f5a4c3c117c501006106367ed818c81cb0ec4065c5ff110902960208251045d020e0858bd1028e16bc04185090c55022627680e50eb22b8c2638ac3064e13d4203881d014a0224575884d14ae31540658af705622bd41f48db908e6198426c8ade87d313d42038ac3098e0c9c3ac8ae3014a0224575881d01962bdc1588af5109a295c62a914f15de321c5308a1314be290c52c8c5d0ade088c27686b306de16a400d8ae50aee198430885f50e2a0fa40188125021e32aa2bbc8850c52140463543e98d8a338c8a7856f0e2a417c3ed889128ca4444290883b1bf90ac6263884d14ae31546718a6114262964535856f10be06042d587c31e121b143ed82b1217d032e263875915c62b0c0448aeb109a29845098a5914d615bc19384f5080e1c040658af50cce03ec2d587c30e2a1aec3e08f6281971c04263875915c62b0c0448aeb109a29845098a5f1486296462e856f064e13d42038c3f04ca22bc3308ae51b6a1c5433585910d661aec9fb889f1ec61f2ca324089898e088c27a819d15860c6c0448af70cb227e41338af5109a308445d8a5914be29ac0008a4315be0fc421f844319ea0ab43c687cb1401022605284ed0ee62bd40658f090fa6022217bc0310216189a065cd29098d029627a80a513f202943ac8ae3098e2b0c19384ed040a13d42038aeb109a15bc52f8a5714c2290c6928c5514260bdc6dc8cfb0252053c065808885ef2bac1eb84070d661e2c17b8af6814b1d6457184c715860c9c276820509ea101c1338af5014a2bac426856f14b2297c52b8a6b0002290c62a85ab0f8606040ae878b07d22a7c4cc4181898e03ec28f8704814b131c57a826707ae2b0c11184f5080e13b418d819d0302213452c8a5714d6000462a8d0f15be15dc21f8257087622ec1658af70f6e223c4e38aef0f961f647528d0b029205640208793014a465c5728ae726b2184c25047938de216bc3c8c5070d5b179c3144577898e2bd4133881d044613b427a838526d647ec2bb8ae522d61c042808af71b7a1eb22bbd36b0c261594242857703e106062638181109912865da8091094115961d683af176906060ae84c7044613d40ce8af504ce0f5c56184070636296453580010f862b7c0c08af707d21c0445d89991b8a10fc5e6851126d506061338af5158629643e18a5718aa00040ae84ed040a13d42038181226603fc1f3899712e506064468af5158629640008adf14be290c535815d0d66131c11184f5033a099c1eb875915c62074203831b104e47ec2b28d0b05221e4421d838526d621e40c0866115ca45ac2808e4d0d591e462b08af5158629640008adf14be289c53584c7044613d40ce82670eb22b8c276878d1d4a1ddc5768765091212545738607175217c23c6c3850866368443c478b8d8a1b0c445888d104e51948998e8901fd1e1652b8c550d72199c026477d8a0218a23bdd299211a44d482f477393f213d23b4c5070f591d6e0008ade8eb31e3c276474d8bfe13623a0c5b7041a2882192c2f9064a11fa394cd8306f91c7ea76869d0f4e090c5da471b8cc242142e647098c4a189a383c3df22891bfe64192548def00342568ba908c91bc62e185d700611bbe467857b0aae2ef441142a3859a0a8c41b46eb8af6179c3a046e1869a10fa36cc74d0db11b7e2e68ce88db31d3c5e1462f915a21fc66a827d005e1dd43aa86d9090d06d69f8847d23ca168430093f1245614bc31784210272076c0da46db86260c5c0f0834e8db3117c70d46c184521c0435281190d4621ec0f89269007e2e8c23e8c010a1e27f41bf8ddf022e05ac45346af8a52143a356c5af0c511aa644486a70f1210ba1bcc8490eaa0de43c795310a351a9e43e887f0bea2f8a34bc5a11fbd1a2e288868b203d1a5633085b88cbf184432f46938c4a553a348c31306221a3e09a8640803b16842fe8483213e49e4527825b003a00bc317468d8b522122345c23517c60dea33ccba329d9199635c83808cbf17d4018464198121aac14c463b8bde16d40204513918a44da24ec6790ef5126e30085f91e7612b483843718c52567c3154361a01e395497c862686bf19b47784263837a4b1a053c5370b2e12744db89bb139624ac05390b10c7618e4436851309e508f6332865e820b1eec3dc81830fee2f34082417d90aa29845098cfb02fa379c330856f06e21c047f08a6311ea295c6878a5f14862224684849124ae1fc414a924082ef126c4db89bb11c23ebc475415187b603e4436836106be104c20a8263047a210c174817702a2272432046898e8e45d4a0846878e8e1f7c62340979752025c6008ea48cfb17ec2f89269013a1184ac7892c8cbb37bc8b540a58cda164405245518eaa1e3c4fe44c98b2e154222cc56f18c6209c15984c90926197435d891111fa19f422c81850a42439a33ec715250a197e33491d48993) (ReplayFast.packedGroup 6 0x96012878706e20274012805b00d201fc162805b09ea30b403483d50d7221a482243d596061e24054407f86e2009402d806909ea214403f82c58f12540a03fc05b00d201fc04e83710bfe08340128885070a0ee41ea8e7714ae298c62a88f5058a1acc2f7863b0b164d3c3d78247093618042d842c5841a189c314813725060b121eac4f510a2296452f8a5714c6331c4c68a2718aa343c47a83d507ea41fc5828afb15fe3a0474284951ab6447485e883f0b361f9c3b189e722ee028a1b8caf700b613d401283710772214452b8c5510d21ae4449888f0c6a0f5c3e58415198a1ebc98783bb06da137231ac63507720dc47198aee8c6b01fc57644dd99c21e2426e46338c120d0a307cb531c162cc2304c2e324a514ee93d8b4e86e3027402d84f50bfe08340d5c885070a2f8c24285d900d61f5203fc771004b016c03484f50b662bdc2178f830452281430483dd0c1e0b841c380250c660dc453e8a7b150625fc65e898d11ea359c18091631b5a542c1ae853b035607340238955124601fa319cc2f09d5183e02d806909ea2b4461783708c132c0c5838b090f9e1f5c2ff887c847b0614714823d083503e643880f9141116161ec8cd087c7238446f83e31f8903de1c382e110e2331c4c68bbb13de359c180950b06ba167c31a80f70c6606ac66988e712424a922c0c183198102164558c951c4a021466b417d8d6a05f22bec60106b217c41088baa89472f542f884a31d81139e399845889931c3c3868d950ada4aaa248d36515e105f6380884f14c2284c52b8d0f2312342452f8a43099205f223ac1830cd2348a0beccfb02fa12440a6810487ab595c43586b306c60f54b2b862707ba470a20ac88f0f960aba001c00308a23dd21adc5ff045210bc1ad8884877301a4575435b82f22f8a113c57d0be105e6280862b02831e4c088934e812301a43e34087901246344348c5916a101a634d8c9f098e02440438068813b016c56140878c26016c04487e10906021a048c4e7098e01a4309869b00b602742ee85a10f4602440bc8885028239dc1e582770a821ecc601850b0b0a178c39e912b0c4d05e6034869b013a1e8c035805b011205e4ad3822715ba2c944148b0e844f01a434d81792a0a016c04e86970f4602242428c2f140a16843098f1d05aa1acc2ac85850c1217ca0bcc69b00d202742d0861306b5027657b869b00d2184c04e81792a0a016c0448227041a4ce49ac422780b61a6c4428e770a82184c0448a1909363c6c12587af03631f2c6c24179910a016c044835b17c6121404341418d36184c9ac92b10361027603486130d362bdc02d8089013a0d6c3f88360813b02243f8820c80d31a6c04e860f00d2230c2c08c410e8a04f46be4069898e027434d90a300d1021e2e38ac280d32bdc02d943514ae01a453188f518aa05e404e860f01121a6c043950515e217ac8c692411629021e43480870baa11740f886c91989021e442814107724a6c043406998aa05e404e860f0d36016c10685d30ffa11d479d862b0c4e141c35985ed0082089c57b80691e39089e1138bdd0d5505e604e860f00b605e4390943482f31a6c10685d30ffa3cec3ff409d8d3632a4263869b082a1d740bc85a1225a17ec2e98885013a12140a0803104ee1ecc363cc030a1505e63ae84150d36221457b838500b602244288a5718aa29644c6817910d2569ca8285eb231a1f2c8838afe82f302244288a6311ea295c6878c5514b2274c1c28be30a2205e457886c715ce14441a888690f32165c8e686c91a361f2c14a8659198a272c2968bf30f5905e6434817f231a202465b817916291d7620a805b01121a6c3fd85a1225a17ec03585d3090a1d741c28be32b4e2814a82943521aa295c56e8c550bf6168416a8f190ab21acc2a247fb80b60224428872194ae31543fd441580b6022434d820d10a2295c62a8415110a089c57b80691e3a17ac35987cb0c4e1ebc09b82770795105602d808910a2295c3ae82272a0a315457b8af1229e2bba113c69b17c61c84667405b80b634c43518226814f1dfc053433d8d4608341b0833d0ba905e62098179082905fe549918d154505e60bc817e8d8f215452b8d0f07922ce45ad84910d8e3afa404cb8d231a2d521b0c20d06c217522abc2ed02022f54987432d96362de45b58b05156e0cb454c450f8e02143c2aa85571af120168e6888f0d722d3a3ffc62b201e189a3fdc65715ed0dc60658af686c308341b883610ba51fde1fc8116807b1bdc287803d0aaa26723fac5972c551ab681c8dcb163113ae58184eb1bed140e28186ac8fe321543f7ca5718aa195e57386c91e310a96643918d169d089e69883b7044e121415285d8867b14041b8425b84b63c3c19e8885005a00bc1878ce088c7195c5ce84628fdb067430982c68fbf057493a417f82fe4752390c20d0e423cec31586270a4e4f7a390c20d0baa176439085270c511f5e43486b91f0d1f563aa81c5037d1e0635d8bb0893700c473e87810ba90f16017888507620292065cc87041a17fc3ea80cb18d60ec41e280691126224466e86b30c52189c293850125aa174c2ec959709361f5a065cc8701951f5e046914f16a51f562ff88890f8f10bc43e47b58a0e18a23d3c5c30de2306c168909708891e968f2938529d9161e28087b2869707841a585868f370c4442391e50eaa)) (q (ReplayFast.packedGroup 6 0x64572407b81522962034c4c715ee0064034884d14be295c5138c5501c2173403d81d92956380cacb84f52b32034c5948b5316a21ee4433874718f201fa069d597109a297c51381d901a620e44338b311a062dda069ca5718aa565c8d98a5f144e566452c8cc7160230544428be30a2203bc5988b770472086c06981dc81df30548d98b0112222ec43dd807f179a2cbc7d98c5f0c1103863f7884c81a73f3c5e7407b8032213452c8cc700d21c0c43985cd00f620f41548867068213d45988b8116862d4c11c8885070a2f8c63d8511038a1d5423387770b7e2ae47e7868480f72bbc57385cd003221345788a5718aa36648a7888517c614441c2815d00d22b942c78c1501a62b2458884f50f762c045d88bcd2bfe01ec23387d481a700644268a5718aa2bc42e6888517c614440348ae5182a02ae5618ae100ff36648a7815d00fd01a62638019109a01a452c8b4b0153317404e4069909a1b7c52b8c5514b2317400c8069013b33a473d871b03c6134a03fcb0104723e62034cb43168a468459d405b8b5e1c22027c07110060464012cbf91e5211c200cc4c715c2016c0128ac3111201a427a801900fe120c3ba8787009e1d543c78551038a1ebc42787cb17aa296452f8a630292331c521896311ea359c5828b0316122aa415d8c630432159c0f683eb0571013e02d806909ea00943808ac3003201fc3c3804f013a1e3c50287750906214452c8a5f14c2298c6638a43144e284c47a8adf05c20e1c6b3830100d609a430b82411fd60cb4235874726f61eec8bb859f07c5013e3c7877517022c245bc82e1070e213c2078a5900d621d41aa804e813b1e3c502877509ea463c5818b6d16d60e1c207937b00d6165c1aa8b4e80ff006402d8025158613d404e83b901ee02a44278a5914ae331c68780e100fe4a9c0778387174e11f4242800f01a602ac15040efa54e16844278a611426297c6928a430e022c1457d84590f961ebc3d680ef03824a0c3598de719f619840c283430afa2a2a03fc84f14b2331c53188f514ae343c4c6806f0e0205f41c388711ace03e42c290d5038a1d541558467040a01fc5978b290d6a165c68490c32c8227ba03fc84f14c623d45308a1314be3494380856f00fe132c2618b51092608f4625417d97fe2c12070cac30e020b7c17092a7160a2bec8cf919281530274012801900b62b0c27a95a701c20e1c08c85a110920f346368cc7131a2e9c24280a88233200c3d7810722921ddc13140e180b613d40128019013a0ee407b95a710061ebc083870115f6213403f935915fe21240708bc1038239f435182470a1604162a993fa81ef0274012806f15e102a638088711006041c3d7850b046a1554169835c813b016c012870100d213d404e8aeb01522b8c4278a611426297c6928a4309ce2bb2054c05b00d2009400c809d15d62814561870109ea16cc054810516f22c245c08b33109a0b841c3874721aa296452f8a63177627bc07b8cc7144e23d42cf83db07b2359c3438bb10072247447089770b0207240e38286820b168445589a71b16137c73e86a304fa09ec2c18ba3106e12cc4008e69008229b48c540a980b6009403484f510a2295c687809d15d61c0457386b50fe9027600c805b004a01a427a83b9020a1684054809c820b0ee402d802509ea105c0548ae3004a212416f805b158601a427a884d0ade296452f8cc71a4a04141c38301174e01ac23384c309961ddc24480110692046435285cb1fa210b208cc00f0ba90416012884d14c2284c52f8a430ade00643808b0701c2198408240e194c623d452c8cc70032016c561806909ea22141c2830100d61e8c3bb80e105762aa2054cae700fe2b8a04ec08515e101fe0be87008033016c0128ac309ea006424180a909061d540e28ac3109e2964663884905be0c0c035800f1999013e2cb8b54803308a402d802515861c0427a83b90032013c4018bd5113202742c6884703e24d642e2810104aa1ecc16c8d2f0d6a07141c284e501ea296463d9100809f3ca498781f11cfa06aa00cc02526ca01fc00c81f10b8a0754155401980b613d401283b900fe4d94561870106b62cbc5998b311a5e1c74436874714be295c5308a271a1e24c450982c50f76198408c804f165236fc24487010032132421282810c0223241ac40199b7e122435986bb0be217e4300809f151e06146ba80cd0e2a15b479c93790031013e35a84751866317c811870d009e15b48c2435b80b613d4012807f07722144162866126ca297c5218a6114263494380835b09ce12421adc85114c2284c52f8a430e022de45bb856f020b36e46ca87150d760412162c88517c6121400785d280ff009402d8ac309ea01fc2e287530153003c2e3409da6ca2b0c0d582ab0e0239f4351824d2b1e32ac601847d0a1502463bb901880ff2b0c424926905be11f41a187770d810096012806900b62c9403f8af913f62c6427a885114ae315484c802500fe2be40348b2500b62b1c05487890bfe024203fc069004a08a4217807f0f0e2c4203fc02500d208a4217877116362c64592805b09ea213452b8c5500fe1f5c71987cb163a3ca41578be3090a0e9a03fc02500d208a4217877116362c644268a5718aa297c5138b2500b62b1c27a85ff041a0d6c4428341163a53f45f192971b023a9c6c3829102ba1214488848f0c65) (ReplayFast.packedGroup 6 0x84e33a88f0823f274c43685910c6e047c27786091271082e33186b910d2321c18e8563126e047c5068a590e1e1034428411f8b22317408f419995d61ae4a28401795de2bdc00b886d0412295c62a800303322bac35c95168413048c428878908c5005e57780170e8e066457641b990a21ddc23141a796322c547398b1a802f2bdc570800303322bac43381a709ea214452b8c552a2e1b143618a6311ea297c513896314b2331c62e807f15862bb40b087dd14ca17ac48886a911fa2a9c6c390eb20660e647e781cb056a0b9410f8a07094a005a0d3cae10332219c4268a5718aa545c426800303322bac3618867024620744398a59145a2bb43ee91990bd60f5c29e82ed19d21a2c51986110bea00c413087c883331dc4091411f93a616ec08f854882fb17d43be4123898e048c001842f15ee006464e887f10fa13d40a2817d0f96066458c8ac70fae1a9c57c83cb276609f461e4199800610bc091817d0f96327427a884f14ae315457b8aeb0fae37dc3538ade82fb21f443f81450f5e1eb413b8c190061058698b93f682a71ebc3d689fd2a621d52091c4c7109a295c62a800315ee048cacb842f02a6055c35385ea82af21a4109415380062baa091c12302a634a457b90390bd5054e4268af10246000c57b8a5718aa13ac0a987cf0bd5054e0918003085e2bdc5f38b07190e21f42fa861100621ddc683903a827b21fc43e85f51a61048e001842f15ee00641a8887d18fe198427a86a710fe21a41c28be30a2214bc09187550eea069c95881c510a22bc41e4858d14b2295c62e8cc713a6315409e87d505fe0b945728dfd01f21944356856316022ec43dd88e108d22cc209ecad519762b4209bc46d08d21bfc48040f98b2219bc9e440878bce206a034c575093d000e0018069010e4d5c461935d10fe21f409b8e7701f239ea09bc8c310fa058443f406995ee000c09b808700d22814a82801915ca2bbc57685910e8e466453e894d26ae569a09bc771000503e613e8c030f66097428540d3822217b431340878b9a32a2034d35d0007131c03480030eea54143c7846315ee2bc45fb8c5915d90016acb8c428007000c0348005041205f40a9922f07ee1e3c0698603010e22147528e7b0d422ea414b408797c60eec240815700120b62002c069010e2bdc002820900d212ec3818af115c2565c576884f14be295c5218a2718aa38845778aa70caa4de48a78c630576150c1f082c30ca5001657b8ae115e2082410280f900061774381801915ca2bb44278a5f14ae289c62a8e2115de1954433846b229e150c58083e1228a25742c88005041503e603480030bba12ec1db86df05da1dd457b8ae110d2565c5788aed109e316452c8a5f07922bbc31183e107be28b451387471b7e08d448887a908a226e2059cfe50ec102ae83d8a0a800701a400180878f1e118a001c4c715ee30bc0018bf707fa541410c80690bd63c743e586b301561dd404340ab8f5e1eb42e680ab0a02141c13b8d31006203e42a8813d026e56f40b980b309ae136c0cc400380062bda0a9d30f0f5e39ec0a985508007086410480d310d2000c0dc8b1e80070864069835100d212ec00c8ae515e22b9c2c8886910a21b246e68a5914ae1b5c4e98c550d3e2d9c4498b0100050866570821915ee30bc45985ea84332bdc00c820904321fc436f4219ab2e2b945768af1109e297c52b8a2718aa2b9c8d98e210b1e317c36892b30417213c52b8c5516022bbc56189110c124dea104c77500d107e62d485e30be107ce0c4928683ab14dc29c86d681df0b0c07741bf8b1e224468d82b6800723ac001820883732c546c48b1a82fb0bb41db8ce904161452091c77702ad03de42381f880d301a4263409da3ca49e4605406995ee2b8407b9505037201a407b8af101a605f443483df07c21c0c00c8ae515c6213452c8a5718ba315444786cd120e2ec44868947013a213453188f514be290c3358089158608e448091d502460e640df41c9a3523ca49fd8ba9091a49a20bec7cb1e521ebc9878e7b02fa22120dcc06901ee2bc44268a5914ae274c62a8d0f2a0a00641ef83dd07c2034c0dc88bc837f106c77d81be8373034c1eb87990f961f4c3ec86591e521eb4127930f139654c46578e7b0eaa22140f28be30eee14442a68b51008614b20d5c5ed008103de5788069003203dc6948df7112221a40698ade81ef1f2c3e987ad0f5e54c43aa81c504ea06e473d888501ee05f40d58b05055621340f08a5920da331c6b341ab98161ddc18481e482fb0db460540f78f961ebc3d695310eaa09d473d8885070a06e43e9884d14ae298c62a88f51fb203dc5fb88930d6603e48c68b510eee2ac207cc78d045e16bc310862681ef39ec0698ce9231a07943bb8b5081df282c41340e195be21ac5b340d38eb2173405587690a022f8a034caef00d22bda055c5cd110902a63378bea80d3131c03488dd15e101a603484c680f716a4314406980d21c0c00c8af100f62e1c58e8b311686213452c8a5714c6317462a88f501521644335856310d22c0404e8ad509ea08e41e48907122247545e789470732106c0c4961f03e611a4304407b80f62bda054c5e3015101ee578807b00d200645728ae3109a295c62a8d990d6602a44268a5718aa366436687b910ce02aa054c5cd0b522214756862680f701fc03d884c80ff))) (q (q (ReplayFast.packedGroup 6 0x297c52b8a4318aa032c5778d990417097c3c542098112214452b8c550d723c5a0dcc1990eee022456181b9038a077c0eac08910a2295c62a81d52b4e1bec08d41d590a2295c62a8a59198e0bfc1c288850df6197a0dcc1b9008e1d543c783692a6252943d687cb0aba156c3eb85f70b5204920dcc0030f1e01420d9c86b16762c9c35f8cfb22121dea0d0c5ff067a085a0ccc04715d505f607e85ff0c020d820bdc56f0f1505de331806482cf16a431d814c827b000c1d882ed027a040430885f50062093476d8c09084e326a0b0c5090a3505363da8627022201020a5c00307820bb467f868f1a690516435864d08aa22349dd412592de146a08fc5a90c52189c941948a8237040400186110bea00c408ac24d0c190406947800281fb011c8f640f9878a085a072cfc91e3102760728002812f011c26c40918e7211fa03fc00307824a42039c2910505011e4fc80028033164476f40078ab217ec2d08de50a89000e2638ae1000e000c6c589a7028a19841c2806f0122011c56184f50e02222400c80f90e0618b442885111cee296452b8a6106a2027462e8cc71a1e284c3238ae502c224cc82a8aed00e621d417f878916a62ae46848497216501ce577836f023d001e570804700062b0c27a80f910a2296462e870100fe164433185b908ce4e6c0398a61142624cc6658cc702c2040452b8d0f14be289c5218091022a1d540e28d6705fe0e145788d9515da001c4f780fd15122b7c573809724d2059c0bd411590a229642c88aed10ea2bba080c04700062b0c27a80f910a2298c47a8a611426297c5138a59198e317404887011112210417082e300fe05849cd82fb1266198c5788aed1b2a3e3408a40f995d601fc00187010b2222b443f8385240e011cad38ac309ea214452c8c5d198e0bfc0e28755193e119c34a40918ee22b840018701008e2b0c27a885114b2317403f80f90b2204049cd866300e616e4233809115e22bbc436811b1fd627bc3a784d08237000c380886d008e2b0c27a885114c2284c3318d9514b231742c885b9273601cc49980f914c623d451689d311120b7c42095a705c20b8c6e3811505661f4420983d70d161eec3284115a0660fac9834091808e000c40180910ea904065758003115a481c02380190c5d03f63318d950b2216e435a91891ab61dfc10989e71f5e3dea003c7490e96238400389bf1366148492b846e814f2eec08a89ee813b22ac19d40718d6e1e02033c2ed069e1a42023c4c700061c0400c806700de021403f859100e202744268a5913a6066433181b31bfa119c93c86dd0eaa2ea427281e110920aac16f91e50976111c56f88710c7e27bc02385211ef61d2c576407180061c0403f85910032019c04281a100de01c44268a5914ae29844e98d0f14262bac33181b31bfa119c36e875509ca07841558ae7097634248c48d9b0d6a348c224814d008a249431b8639024a11bc43880fd127a26ca038c0030e0201fc2c8806703420be41a883b705da33a4038855702022e643bc866117aa010442881db1b5e1eb428284fb14b22984021806b09ca00c44e98a130db6046c05b807d123624d4575836f0e1e052c31c409d876e025c70640859006041c3bb87af037a4b1c3ba84612a6202748a44067909a029c042800300ce1774380807f0b2205f40d08a5914be298462e8a431a4a289c50985b908ce49e45d48aeb02ee362c6988345109105de5778ae10b2231742dc893315e22b7c57687cd1b2a36fc43a845908920ba40bb40a78006019c380807f0b2205f41db82ed173236bc0358a2310910216033807f02fa021462e81b8810b082c00187010b2216e423392791816479437b850f0a520d14442406795c202140cc806700061c0403f859102fa06844268a5914ae298462e8d0f142616e4053881d0f12118c57386b51a12366c737877f03aa1002053c59114b231742dc8a611426295c6878a0515de2bc456f836f15ce2bb43a391db0efe1bfc2584085833201fc0be80030e020edc1768b99273621440358a5922de274c32080f515de21b467b8ae680cf2b8400181a100fe0664033808502fa1c0400c80a7037329640dc40a78eae164462e89d30b721ddc0718a5714c2343c509893315e20dbc1828ae719a636d438680a71e9d019e0018701076e0bb40338b9900d64e6a033c1a1076e0bb445f884922de03b4320829900ce0824910420b800600641db82ed18fe21246748c0b1446050c93c852f1991082601f8c0082fb05f40018701003229e4572419995d605f60d080028247198c00bc6b90b2221a452c8a5714c207fc62e89d318aa4b8450982130b7218dc4e389eb0896354a001c4c715ee2b840cc801702fa048c3cc881d00060064044885114ae315457285630b222bac35c866325c2242c1054199898e2bdc0be80030032066410c8b131632108c57c859104120edc1768a5912ce295a0ccc17d10d2000c62681988433048c00b878908c605f43cc881d000600644288a5718aa2b942b1859115d61ae4331820b25c105f600c8123002e05f410c80031c3d086664e87871c7e1404a988f0f275208620bec123002e086c00b812302822f8c5e885af02fa087ca5d8cb8843f2f8c1bf824d043222120bec14117c605f428d824d0a122f7a10dc5f50a0205e472685ae82fb05f431382198c2200c200bc017098d) (ReplayFast.packedGroup 6 0x372a04ecc990005011e3c48046812f08ec00140518a26000a023c4c7000b000c0028c2b003700145618047064a214452c8cc7013a00145618047064a006c00188af10fe032c1554047800a000c04e82651112011c323808900361c044288a59198e014404b409d800622bc32d409795de257c57640518112000c1328ac3115e21fc1d48c3d070a569c75140478006001445786ed0112006c132870110a2296402389812b4e28147f689ef28062bba023c003000a22bc4fc8c3f1cd20fcc32d82cb0d661bb400d866104ca1c047f68a611426296462e8003008e1c3c0ba8443067e33f2023cb6b10ea2db200dcaf1000a000c4fc8c3f0cc20c8c3598aeb1b72165200bc335032e023c079401188fa1882002caf7000a0044023800300c6005c00d884d14ae31540728f190d662bac35f8ae7055616a40018335078221246a680f70bf2035c442831903c6197a00dc005000600441e081e1282e1cbc035884d15ca2964442875518ba014200bc005000600440318335078202dc02384070f32221412d86610036213452c8a5714c2317462a8a13002e046c32f93a903c60aac23395311a86116c5d583190f66117c9e7806b15e206442e08329167e2bf453681b2802f21345308a1314ae315452c89d310d22bac35c81ff1a7e271c3878549023a005c6ca905e8037096c00183c1110a4a443bb81e11d42211c8f28cc30eaa54c423d8bab294a18b4917855d1c62146a008caf1011230bc023801b20762b7c04e8199008e006c81d80110006101c04b866101122bbc4288867229e297c5138aa700ca4de424c409d808e006c81d8adf0006101c023801b033202244288a5f1486295c62a801114c2284c04b8661013a2bbc8a780fd10ce40ec12f8a5718aa297c5218f9f00c903f60bd8aac813b36646da8b3080371e3c0cc820500220224001840710a2297c52b8a4318aa006c3bb8f19140a2b8c0bd82d48037022404e885114ae315400180110036025c32f81df0ad2092457785af1b321acc1bc401195e2006c08d8089000a011c00895548197000c1c28c6b05fe12045d2401180060cfc3c7811b000644dc428877714be34945718aeb0ade004407e88850cbe077c16781d12af248f2008c01104564124265409d8036027402380050e9a0224617817c813b17fc00180cb110a31ac24285012229006e578809d003604040cc81090eea06e2084c1530f96372a080c109000a000c0448199080e02dc43486b90f1e04047c341098f1e066435c8089003621a44288a5718aa223c3e587ad2a621d546558777038a0754836401b95e2022400d8199000a02dc001840702121dd4acb87d682131ae443481010fad006e0848869000a011c001801b1e92295c62a8805054a1f2c44687af13fa1d54242848318d62214157866115d640ec6dc8afa8213032c0238089185e0392080c7db0fb2193c52d8de728a2053c094905e81fb000c63583c30866161c2808ff31b2e08ca03fc47d21d100160028af080a319840874005808e001479a805110a2296452f8a5718ba289c62a807f01fa03945758101140a3c6457292990d8a47b4084959715be0b5489a8aa721f624345448aed15de43ac3dd903d093a0b02080c003078231fc0a582ed084e0402084c5a90d1a35340a1410186fa04d426c8d4f0cbd03f6001807f0782011c02880051e6a214452b8c55110a03f409e865f2752078c3bc957923ca3a3c3c684770f960da415581090c9a2b7a07ec00300fe0f04442866110d2066435c8dcd1b721654576407f808e001479a885114ae315403f8f1706de06640238051000a3cd44288a5718aa40ec03f8f170d861b1407e959715be04043308ae515863cd44288a5f144e296462e8bf119fa2bb45778aa70b263f94a4f40fd81fa16a40288005008e40ec3468adf17ba12b40a1c77506d210b207ec07f013b011c1048aea80ff0014023903b000601fc04e865f0bea045456f409d82022b7a03fc051000a011c81d8f3510a2295c62a886900fe1ae444787cb02a61dd437d407f808e2a5c5688b3f160601e42c8923109b1014612d80051e6a214462b807f00a203f203fc005008e01fc2ff8aeb02022b7c9d98ac280ff01fc02880051e6a011c617815715d501fe2d08051000a3cd4023877510a2295c62a807f0bfe3c6435986270c523cec4b784e90bf212bc72a407f808e001479a885114ae31540728051800a011c001807f1e92295c62a809d00a2120c2a887af0f9639c407c820d0bfe15da07cc8691009027600180471e92295c62a877506ee03e404e81a081f321a440287cb0f5e1eb40de91490edd01fe001807f00a2428c241835505e6192c2ff86a50aa24a34363407f800a06642d08003008e40ec03f85ff01f101fe79a87d70f96072456f4005800600141e0807f03c2505c8f28ba3243600b40a18f0e800b0514002808910a2295c62a80fc828b011c00280890332214452b8c550eee06e408d814515bd06e643486b91b9a2bb2065c0030f1e1ddc0284005958606e40cc80cb0eee02244288a5718aa055c52c8cc7000a07140ef865f0202569c5728db7151100160dc81990196084c35987770112214452b8c5502ae297c52182050006101c10b8a05000a1e2c2b7878f15c5085e2d480030202197c1bc856884270224a6540cb837206640448205008e000c203878f10a2)) (q (ReplayFast.packedGroup 6 0x71e739832115990586123816103e240d4174419995d61e2481d817915be21442d0824714ae31540b0805114ae31547108aef15da296453587bd14ae315452f8a270e8e1f748cc875f1586527c2d587bf052230ea0b0c3d30f96099c35986b902820584934417995ee08244288a5718aa101c3c4903b04ea06641158179059506663c4903b04121e1c575840710a209d452b8c55103a05e467c8199159a4c2c776419990a2295c52f8a27049e296453585ab14c2284c52b8d0f18aa297c4b193d9165e2d445bb8ab706523f5c3df833112022f340cc829502b234e44ba87130bd2071c25f9094849f31540fb817116622d4c24a810f0d7e3da428641f7957239cc5584179849e08340fb8179022a0f8e30c803084eb295c62a9657160a2bfc12e832904ea1e1c57d810f1a1508261048af6817f199c05f42098f1240ec10443db909e297c52b8a2718aa05c2104c851080e2b7c1048a5f14ae289c62a8aed07b32bbc0b88aa680cb295c62a86b90cce321c1948064841308245758c2f049f1ae4643826703cb0ba41eb87cb261e093c0f28ba319c22f741d7837c87ab1f2c1e943cb86de3882165c22f05963a9c12f41a7834e2c721e3c6190c3a00c21e2c85107871d6c52c43ad925a06743f6936b0062151ca11861e842316dc0fb401b919e24b416883ad003507f6367847282274b340898c01042207f2053c667037d001600280a6826f001409b43c1800a1bfa1ddc0050f0906fe0028cf6830300140c041b5800a06fa001c00303690ee60028dc4876f000c31e43b1800a147a1d4c003276d0e9e0029450846300141184131800604c20d1c00503450e6e002839a8663001419841ff800a07fa026c0050099019600280648733001460a4171800a05c205ec0030179067e001819e8717001422640ff800a03fa1c3c0051bf10de60028c8c86ef00148a54371800a32d21b6c005252d0dae0028d1a86c300146f0435d800a29921adc005191d0d660028b66869300145804345800a1a7a1a1c00517150d060028bba867b00141c5432d800a3242194c005138d0c9e0018614864b00146e643238006191218ec0030f410c260018eba860b000c1ff42f3800a358a0fec00303f90ba60028cc485c3001471642d5800a35b2169c0051c250b3e001836a8597000ca1242c580061db2161c003295d0b060028f86857300149bd42b7800a443a15ac00525310ace0029348855f00147ba42a9800a49ba152c00519650a860029132852f00148f34295800a45fa143c00523390a0e0028d1284fb001465b427b800a40fa13bc0051c7909d60028cec84d3001462c4267800a223a132c0051121098e00184ce84c3001431b425f80062e1212ec0051125096e0018418848f000c1fd424180062c8a11ec00315b508e600183c6846b000c550423380062d22117c00316f908ae0018b728453000c5c9422580062cda10fc00316b1086e00186b0843300143d4421380062afa104c5a1042605046c185b50411085e75281f10bfa1bd40f78211094507be5fc8fee829b16dc10b814d0a12140412981ee842f08342db86288047001453585a50a4600044e98cc714ae298c65e8c551a1e23d440a919d16ce29945d8890d139627cc4fa89410f8a008c943826f0d060624036852c83bf233c0ef41f7841a050410981f70c55075646781d4842705e40a0936b08520df41268bdd0062142430c862a834b00144f78c39034a1822104c5070a3505e630e817883df2f7440341dfa09a24520eac5fb0b6e178c3219203023d0746002884f14ae315409d8901074238620e4c005250106e62db820d0367034c0d0c3e90449011e4288a59197a000402340d181a24dba0ccc0051a1e315468d872a82fb2d540bbc0051a1e31542cb86c9239a32cc68d89c71aa1054e6878c550b2e054c3ef918c82cb158c2628deb07be3c220abc01302ad054e62a81531bd647320abca611262295c62a8bcd120a250c48f813d0101054e0028d0f18aa165c8c691cd1a36454414a8d50829f0014396414ba2ca0b9a0a2c53514b100de0028f0902ba00dc8998291104e1d843b284951b1a19b436a4143800a00dc89980ee827b001465840ab800a214452f8a4314b2317452b858f0d3e02ac7cf80d6823b3d8c38a411b9b0e36048cc82911a81043e00286d328a205647424109800a0e9486d8c9082030014193884d14b2331c62e8c8d24d63564b0f909d08d20b8c172860911be24141d1882a81fb16648ef40f3800a213452c8c5d0b1e49ac52b8d0f02ca125452f8a27198e3234193961f014211a446f80a31202166414940e5800a163c84e82e505c6213452c81a313ce368a06bc00510a2295c6878c551a36030a065cae7000a2f9434f8fb515c102762f185a90be5025e28486f680a3000c57a4047902a2be2002c2670007000c4fc80048037425c2204005898e000c00d91050009006e26380470036035c00188c5013a025c132877115d6014497680cb15ed025e561801b01ae000c462809d140a569c0288089008e039404b8c3f1b161dc400c8661070a31ac28880f30f0e214c52c8a57198e27bc5ed9009060252540f786d9166103ce583895f1609039657b8aeb0006006c462809d00a20224023840727662bf435c886910a2295c62a89c702ee321a06bc003118a011c43f887d185231aa065d3b30722) (ReplayFast.packedGroup 6 0xe143188661065905d640e814515c903962ee80bd119e4d642fd85650f1206d449682d1109e295c62a81b702ea1cc4a5b87cb1e120f5c07241b7919e06746d481af088201047ed82c8836b17749ac85fb0aca233c48c845d0082360c16681b701c9063e4298a611262296466380792c3e36dc180846d04da2f34484894312aa062c89c81cc82eb0d34222411b909e0cb452f8a57072e289c62a896b17c1043e117821f044a03ce479927a808f1dc402340e5869a10f2023c4c715ee2b0c02d8351008e02f408780e501e6046c1178b7716362d045a88be510a2296452b8cbd0f7e29ac1a28e011029046e0ba82410466087c12f88510e8e297c52b82b3144e315417182e506b2046a0bac703103a063c0da8851073a296452f8a5714c629ac6638a2718aa23d416985a506ba053c2918be116a6477c0ba8345250e02dc80941b5962a2c742c78be510a21d1c3ee828314b2297c52b82b314d6289c62a8d0f05c60b9416987bf036a24042028766831f1c0c5898b3b168621441ce8a5914be295c5358cc7144e31542d287bf06b2148c870812d06020b8c172811a81e72bb4079805082eb2a6c8ef826f063d03ce42880bd008e016c08780e515ca17741a8870314b229ac1698a6311ea295c62a8a5f144e28b47108ae1073a0d740a78377228a2bbc446853f0a861d1c3df857105160862072c10f00b602f40a0875913e20104072822f163621441798cbd0cc2205406983d705b216ba072c0bd00b6043c0c7804700a21d644f880410bda1e6440e81d50f0e214452c8a5f14ae298c5358a2711ea0b4c072837301e60bcc330867f23be4dbc0ba928681e72c4458a8a8d092a163c1a2833d01e50756381881d16262cec011885081cb21443cc80b714b2295c5318a6b198e315447a82d315c20e742d2835d029e2b9c29191df068a16640724023804629620c7c1410bc616a4313851b0cc2175c378850904a209345ee87cb0a2a0e0c1c283d7031e0142087caed017a016c087878901a30d4420380d0822b2abc1ed8b42821f05043ac8d8303ee0b649a785af01a6170c08a86f081a3214452b8c5514be289c1ec405b80b6131a03fd2371c6a25ac1f2914480b72b0c1e28050808f131c08780bd0f0e16cc381804716fe08a456e8b2516720e74196884f14b2297c52b8a630002289c68788f5161e148c06881d516b62e1c34486870f7e438408482e110861f7c1f54047817a011c4288a5718aa07542db820d1c424ac435989c10c4e01fc02d41d58b6e0834069934f0f1a49a2068c5b70f0e08342fd8d690bc6071c314928301a217da0e3c5b70bf6178c08f4047821e5414561804700a1043e08784c6837717b49a7410f80a202f40ea8789038e2b0c3c3885114b20004587810f0375071e46785b7041a034c0e38041059a360c95889c1069a110c21e856526d61cdc39184850a6213f402d41c78b6e08342f3862909f21bba087c8cf0b6e1e1c1068703103a08443c8810f0c26190c2a085d50bda1fe478d410f90a2296452f8a570002258c6928c55160a2bec57f8aa915160a1c24a810f0026226c3f487251e1106ee52c8a5f0002289c5828afb15fe0e446828b06833319b4179417983762c520a2c66d0b2221440a28dae817b1dc405e412390a20f0c56140bd898e05e40cc80bd04522dd418e8add05e62c9205ecaeb103a05e43c48199017a40ec028812315bd02f605e8b3e83331e240bc881d080e071c5bf8b4b04522dd418e8add1582540c428837914b2297c530832d18ba258c5138a1304e20e146e38199170e1ef48b693790ae22f347f88d7b12ea08520e3caeb00a205e43c4903b15ca214452b8c5514be289c52c8a6b197a101c40e86770376169c1c2824f03ca2b4c5528381159a05c435986b915aa16a40e341e594b229ac33b85a7070a09c462e8a61142616ac0cc8aed14b2317453586770b4e371c20381e505e22bba127c85114b229ac33b85a704e2295c62a8a61142609ec0ff8c5d14be289c4b1903b1552301c56281710b56477c29092850b72170441f807905fa46ac82f4199903a1e648ef851d0a421c342dc86b30b1a16440e3412390a229845098a5718aa29645358c5d103a19dc0ff85a704f609c40918ad3158e0aa41ae8343121a477c48d8521250a16e42e0818524fd048e52c8a6b0cee169c1c2827114ae31545308a1304f607fc62e8a2d06a2457c6778dc7163606ec58a8123085653f43a387dd1c660662091ca611426296462e881d0f32048c8ef81410b5214742908bd10e1a1704359806b00f2146c546850917ba349a05ec85114c623d452b8c5514b2331c5358acb04662d0458980bd0b560db41ce832106ba0d8433d890d23be246c943826f030a4a8a115c23300022bf2104cc5d0cda357c02441f782820b643d787ad04a21e341298507075e3b120f2ca5914d619dc2d38a5718aa2984509827b03fe31745168dc715da2bbc3a387dd233206668b681991a16164c1e7828d05a9071e0a081a78a3614242838bdd0e5105e60bc84c68347099c0f2825c833316ac2b8417995ee05e43c4903b0b66207456f819910a2296452f8a57144e31540d38b6b15a208ac5a78b19156a0d741ac80230e8e1f746c390eb0345069e62a8161034e0b2c1b0820903ee0db41ae890712521e1c0e38d0f16622d4c24a86bf07a10826569832116ed)))) (q (q (q (ReplayFast.packedGroup 6 0x1b200acaeb1586101c087801501221c04333813b0446213c3e0832d14b2295c53087c30f6e0e141d2839313a6343c5098d95005223a44e8893b031605c456f8ae707e205d2048c13b15ee40ec0488aec802b0054575406d839a01b4472401595da04ec09c87010cce2b0c102810f0446101c42787c1065a296452f8a610f861edc1d28393198e290c6928a27142636545e68901121200a447d8975053e24d41e78955136605c43c78ae30ade45947aa87b10e2a0a147d780150ec20734062922882732b0c5758af7040a043c111840702720d444288a5914d616ac09d87c315da054c134418f8a2219ec9b5851d01361c3401886b30216069a0c5c1bf23123dcc691414b83ca2d12048c0910fa63bb40a541778b521df20a5c091109e1f4c1348a5914be295c1608a6b1486289c62a86c50d861f0c2d587c10296342a0a9c85114ae315415a8a5f144e290c3e983250f823bb4362817b179a342c4db829105cd043e0288aeb080e043c05b8153158604ec380866709da213c1968a5714c21f0c1d28d0f142605dc0b98ae682ef043c276884f14c2284c20380b702a62b0c380866702760cb41c983a5070a1f0c3db87c115be0fc46ca802911d2274449d817102eb006c5778ae5042e0aaa0a9caf715d62b0c276813b15da1f4c77684ed109e1f4c1348a5914be295c53082c114d6290c5138c5514261b1436185ab0f861f0485f814b80520a8414889bb0295043e028810f15d505163b587a2821f043c1a8814515861c040448205016e199c09d885114b2297c5308a6b1a4a284c1dc81930b4e1edc6ca87c1005223a448289b313a224ec47e801502e2054a0b9c6b51ec246220b8c85114b2274c62e85912736371c2dc82b702ab0e2c27941538f1e1ec4571414595d6006c57b8407011208143c78af115da214452b8c5514be290c134820b064904ee00d8af082730144087c0890245006e044801a81cb14ec596401b898e1dc400d8050807329ac8b580388037039400d80d9021e006c561806f0e021e1c3c4885114b2297c52b8a6b0002289c68783b9160a2c1c57d8aff155215c424a8c331d7e4de4365890c821f014400d80e5116e0cec09140e581ca014207ec667167d0396072801b0e02214452c8a6b04622b82072c0e5098d016e24a805a81cb0394863801a81cb014407e801b158601bc380810f14760392087c81d00361c040378ac301fa043c09c8b5116d60174429413995d6214c3a387bd06ae2b9a087cb6d16a6199c35a859710a2296465e8a6b13a609dc0c982610a2e477a07ec4c700a2006c56188b906760f1205fc013017d03ce1618afd151616446d840e590a229640008b03160e2bfc02ec6b500b902f61948d0a808f19b46d8403984562b2a00dc7710035008e1c283468037131c02380bd0e06207400d81390f0e03940798039028a21441798a590cda063c0118b4a81e72b745698ac901e62b32072c10f045100e640e80e516fe2c945ad8b39073a165c24a884d065a296452f8a5714c619c43398cc7144e343c47a8c331ab61b2c07e8911176200e44868bcd147215c42cc81a481fb0e7434480fd0525039640e817101ca2d44597885105e6295c339815302ed03960b885b30e062074011c39d10a20bcc52c8a5f14ae298c65e81730ce219cc6638d2518aa23d44f5835d027605544d689d51202008c2ba826f250e0394594417394b2295c5318a6b18aa23d41dc85a50ac60d7409d8671128207cc480417196362c540798b10828b0514589413995ee006c023878702e205cc11e8ad3158e2b24565866d10a219ac1968a57073e04e20b9c171008e05d4028417195862bb405e85fb0bba006c023881d0f1201444278a5914ae32f45358cc718aa0ee4570839d0b4a0d74330867102aa11748ef8aa700d6072c183413998aa0d740e84115997a0a22072c307018a3b4202dc89b002607b487c876480372bdc02d804700362b4c0728acd01e61e1c56440e5847a101c1a880bd0f0e2b244278a5914d603941f781d502720452072c23d017a1e1c564884f14b229ac203835101ca06d408acacb150e16448b5866b17da4d2a00dc05b008e02f440e8787022a043c0c5885114b2295c687801b031e05c493d8209164d05c60f28b3a8037043c3c4885114b229ac1dc8a571a1e315452f8a270042101c1a8881d036e05c41f78789032a233c0d1801b02e635920dbc195119e1fb410083ac8317011c3c38115021e062c0ba418f968208245a8418b808e1e1c08a810f00b602f43c4840706a220744288a5914be295c5358a2718aa343c1dc818b02e305c45a88b2f16ee054e0a9857082e337b40b88b530d92183a0c5d34f034606dc98787ad0d6624b427d86ee822b1e1c203805b008e02f4381818f02921e241f786e503aa04e408a8235044a084c1198bc700f2164452c8a611ab2587c66389310cde11a4885818b227104563c48195119e101c1a8881d10a2296452f8a6b1a4a0ee40f28b41022a1e640ef81731b41079662e853522d1077e5938aaf15220cb41d191df0a42147480b417387de0654467857f26d61b8209cc6e5032a233c30380ad12fa1cfc0b9857f02720eda0eac6e5032a233c2fd82c70e7e24bc526418f83aa01420c5c18b031e18244a241d580b6011c0728174836f4d3c02082cd03bd06d64678607033a017c16681af2402) (ReplayFast.packedGroup 6 0x11c4278ae514b2295c53087c10eea17ec2d08a6b18aa24c457187c30772004c5e68943027a34f4066806b013e35a42f984531fb501963bb8014807b2b0c00a8033009e001c09d85dd15ee00cc381885114b229ac2038ae502ea214452b8c5514b229ac1698943027a280c0008a6112622a2403c80c9007a068c0ad827d0da9013e09d80150066101c032804f15ba213c3e08a59132229ac562807115961644336916b04d64d2a027c0650276013c57b40718ab201c46c1809a809f006c00a808d0eee083c42787c10792296453583b90f8623a449d802913a2274c62e8ae50b2219b48b58daf0b721edc027408d8066005400d877700e25462032cac3006600544278a59011a00040328b0e811b006c01980150c0e02743bb80ad041e006c56f81a123f501c6303819d0eea15642d084a10aca00846c1818d0056091401d837f0012045cad180ea80cb178c2d48607044d018687283a6809f0adc17d8154807b250c4278a611262295c62a813d05820e9c06481590cb1001e2f1801b0b6e001c6b4403380a200540328701158602243ba885100660234059817080670194561808900e200543ba885114b20004380803316062a5c023803d167d00ce00d808900e200540328ac30eea21445308a1314b200045358c5d0e02013c07983f114aa052c01987b719962d0c40181ee809f006c38086670b4200f4aab857910060f343d788490d66070403093ff139a17e201ec5a10e0249a4958804f0eee11f45d18883007902ce4288a5914d61f0c38083b914c2284c52b8d0f0002274c33387b70f8202cc4808935031501c60328ac30e02005420380b7029a02240388851011a054c0b8c7b702322db2046c01b14b229ac1dc8a6114262dbc599808d16aa064c7f0805d23bd01c60a680b700ca04ec5758033803602244288a5914d62b0c3e18701077229845098001002a101c33387b70f822f340388281006639a47b187150ade3e5419b8afa80e301c407d8ae282a71c044288a5914d60ee45308a1314ae343c000866703261edc0b980b396a6013c57f40658112019400d8af7002a214452b8a61197a315450980b315a22b5c1b1827706521dd45648cfb052a048e3e180ee8167019400a840701662bac4288a5718aa2bdc3ba813b0f860ad40918a611426295c62a836f15c60ca48344123951e2a4c35f83b08167005457b8407016e02cc091885082871f2c776406581122b0c428814300ca2bdc52c8a5f14ae29845358a4318aa284c0a6813b15d60ad43e18a89154e2b8c2b78f9f01fe1b14834414d8eea00520a1c06515ee214405b8015080e048e52c8a5f14ae29ac5218c550eea04ec5758aa715c615bc0c082b11f3e057407f406581122b0c57b80b310a2019409d40ff8f8616ac077c2b517f9019652c8a6b0f8629845098a5718aa297c5218001002a101c5758adf151216ac15a80650b521e0c571856f040a101c0e490690d8a05ec5d8914f179a063c57740b395ee214400a840714be295c5218c5502761e0c05b8205016503161e48bfc81672bac571856f03021e2c158409b8c0e16842b281a6802b01440448ac3002a2bb201bc5091f49005604d813b002a213c52c8a5f14ae29ac5138c550f8600dc3e083b9120a02cc573859718be182415c88bd0c0a2bba059c037002a048c203870302760d4405987cb15ee22ec30d40b3909e296453583b90f821f0c52b8c5514be289c4b18a4313a6331c3db87d304d20f24133815d179a2404484890513322ec449a83cf12aa3ebc14881530b3a1d840e688410e920bfc18184f310ee0ada01bc70115ee00dc09d884f0136048c00a82690fa61edc52f8a2714b2331c53583510e06101c06280ef14ae31543e9826702ba297c5138a5914d603fc169810916762104172828718be02ca07fca5718aa1f0c52f8a2714862a7c3e9826702ba26640b883e7052243740a140ef8f862abc55882d30f82317c07740c594ae31543e9826702ba1acc1eb8d0f14be289c062820d0b6e06940a68a2116a62cc454d8835050e317c3938ed8806f1c0409d809b0246005401b8af681df242448289550c120acc3a58bc3039a0c0a01bc84f04d2295c62a87d304ce05743db820514b229ac3e18a5f144e290c62e83510e06101c0d28ae502ea25d44cc8a0302e203fc1f386d1006e0e1c07741a594ae31543e9826702ba1acc1eb8a5f144e08342db814d14422d4c59888350522077204dcaed002a048c0da81a506a204ec381840701362bdc4278a5914d60ee43e187c1109e295c62a8a5f144e258c5218aa7179a26640a9409b836a026c57b41b587e2264a04dc205109e296453583b90f86295c62a8a5f144e290c6638c5d0f820d4438184070f6e1f4c13483c904ce1acc3678aef1a1606d45e681c9028606743038a030ac200dc39e809b125a2b920daca891a163ebc148806d0e921d820d3c5fb0b42067419f825709410696576801502461c0409d8af70bba0d4438184070f6e09a41eb81a7034a2b920d3c2690fa60b044278a5914d6068a0d2c5e30b52053457741a382ea05c2023c591008d05d63e187c105a62f320b8c15d1332280c38283e682a71f4c13482c10d9e0f9c0e481ed02861c9425f87648273034c3c88040821f16842db8a21038d031610685b725622702048c6d307ca11ca00ac01500a101b6484890512aa)) (q (ReplayFast.packedGroup 6 0xcd404f80af015600ac047841125ee47942849324813f213c52b8c5512d629645358aeb21fe027a057c001005e16a428095f3264a18ec00692791a8618a2055c001183600c410d81e300021e6c18c409fa11a0db45d8890315dd007e4278adf003e009c046809d909e026e4c88af081330004241871906a9023600085a10bf61a745da802f077a078c46782d1174609fc8f28203183a1c7c38c8fdb0ba22464979936e810300740004027997a101c5758015800e005200fc079003e071c576801f00f216cc56f84070102020c5448ae3004e1d445754027804e2dba041c34b0001020603c801f0b66101c40e878915122b8c5758027800e213c52b8c5512d629844988a5f1a4a258c52c8a6b21fe42341b68bb1121a24744a889af12e62a9c00990f5010207ac0418027072a3b44385832c8107001c0e7909480f3000419a86010f3d007e000848306aa007c38c406d84d2213c7088a5714c6011c62a88f52332491429191de808f0f7417040458d020e5c2d3403f969e2cfc32480468073001c8b5812f22d100d600085e3119e067419a86070f4e1cfa012c3970659007e30e838e80373abc486839a802b199c332400785f2000600084c6800b1bc431340019586014400d808d000e007c002839d002a13d4000884f065a29643db80250e0219b401c8b431006041c8d48034804b007c57b4005800a16b200fc01f000e01b400a84f50f86214452b8cbd01962b9200fc01f02760004003808d073a005427a884f065a29643db8af70e0219b401c8b43100646a4012401f810604ec003808d073a005427a80010036213c196807914b219842d48a6b15ca457c00f91fa800f00fc00080070eea006c08c91fa807f2bdc041813b011a0e7400a84f50002213c196807914b2295c5318661041a29ac62a88f50f6e053c1a48aef01fe007e0d98aea800f005427a808d073a00042d0801f000e0264022884924d20b7c01f409981322bda01fc03f08fa1d0c357940a803f023400a84f501322bdcad3839d109e0cb400f90d48133020c003801b00f22bc2003c5a1002a13d40008775011a0e74003884905be2f7419690d508fa1984035869709d1020e00a88892a0a023427a8115109d01e6046839d002a13d4427832d14ae298c3398c5511ea1f0c0a7807586920312036c08d073a005427a801b168a2d5442880c708120bcc52c8a5714c632f43408cc718aa0d1447a8289029e3ed41ef8082806b04c47948105180100062638051006a2b0c046839d0002005427a87010e2e0cb2000c05115da04ec01a8ac3011a0e7400a84f50e0234bc3e0832d14b2297c53186670ce6331c51388f50f862f34482808912860004036834105fe049c15d90b308360b6c9a0818880db21043048c6f0ebd0006000803502761edc0228aee80032bb403695a7006a2b0c046839d002a13d40008d2f065a12d400fca590cc201ac6b4801e80db005427a806d158501162d080450dc619f2022c015003608e4089400583322d12000c03515860e7400a84f50e0234bc3e0832d14b2297c5318673198e000451388f50f862bfc04489050b2e317c30484b505fe00140e280451c4620cc57d4035898e2bdc00a8ae10276014456180750e062bb41ce801509ea1f4c69787c304d201e4160832d14b2297c1ef867f0d02331c5218a27120a2f3461d89530fd61d7c631803518b501e61ce801509ea34bc3e1832d14be295c5318a2718aa23d43e08078811b0054570408981320b740948bcc81074a1c137890d063e492a03cc39d029e0d243e981d100f2438415d82a680f30744870810910820b8c3b0837112b901d6263805100362bdc00a84f515862bc44278a5914ae29ac62a87c3059e2bac2d586c501de01c61a48ae0800f16a42db85fb000e4ac40a2403d8b8614043ac8768806716a42f186f102ee0bda00ac4c7002a00f4057803280db006c15e8b08807b0144044803c80cb0f940fe403d95ee020c0328015007a006c0368ad7159a2a1c55280610eea2b22030c85114c224c452c8a6b0f86004c03080cf0b4e04a4096832e80db01c403640739a1e31545aa8a9d1012165c36485e5054a02f2036c01500661c0c01e8065010601d403c885114b231745358cc702761f0c573809b06e601b40468073070e2b9204dc7c30976026a039ca5718aa297c4b18a4314b231740308a910b1e035c3ed83290542072478486b30f6e15841488a9b043a068426081951baa367a030ca5718aa0e6400987c100c22f34039408d811a2c9a036ca85155a2abc1478101194a2f941bc8841089e36dc0d6806c80eb1dd403a40798106019400a803d003600cc3ba807900eb2144530893114ae315452c8a6b0036083cadc951d15522a2c57d87c30732004c03087c100e62f341d280750b4e04a4197407394ae315452f89630cb22ec478482a100e501864288a6112621b4c030408395862bdc0418071807a01c409d408395862bdc032803d0276006c4278a5914d6295c6878c55041e00540198ae715be01e4a4c8ae506d605d432c8f0923f60f5c3ac81a10106044401785de81372b9c5538ae5011b0de40554079837247ea038c84f0f82296452b8ae714d6315468785970f860ee445e836b179a1962027c99115bd011e1c380d6807b0224561803d009e04ec57b80150066006c032820f0e06101c5448aa715be) (ReplayFast.packedGroup 6 0x2bac00e800f109e296453580050e0231241c282ab0002505c0f0833317461e9200ec00f000a00744288a5914be29845138a1315d6274c5358c5d0976101c3808667189209c404690ff15e21edc8548d950f8226d41e78bcd120a26c4576829f0102317c2cb86b509e60982040cd95053e2b942c885b9083e11bc3a48c50803b007457540778f1e020200ec85114b2000400287010cce003c53589d3189209c43c7801d10a2295c6878adf15e21f0457385970d6a34240df835704c22bb4228874b1f25012e02880770095027600084830126185c3738ccc80ef02dc00780050e02101c015884f14b2298462e8a6b142601dc04c87c10f860234575866721fe2b8c2b780fb0e2a1aec7b140998dd22d12046cb0915fa021e3e0803880ef0004007802b066a001405c879e80db31241c2941700d64e6c572400f80a2003c002806f0e021e1c4298a5914be298c4c689d3144e23d45768adf15de2b8c57086871c220e3434487bf0ce219cc0a88bce80cb2bac25c8ae680b70014380885314b229ac191834680970014380884f14b229ac575803586463122015c0630001003e5768789000a01bc40e8701001e00d4381878700962bbc4298a5f14ae258c6928a271a1e2b8c3438a89154e00ac573404b8f0e001401a800f00de1c04046885314b2295c62e8adf15122b945778ae30cda16442dc85bb0e8e11a403b83c10ae100d6002806f006a2bac42980050e022bbc02e8ae6808f1a1c9bc80be806b08ec002400f80020cd405b8005006a003c3cf4035800a207401a87008057179402d400580a22bdc576802b000a011c56f4005800a2b82023c85107ba296452b8a63008e29ac62a88f5194627ac032896b248a42aa015caf715da00ac002950504d22bc2015caf715da0014a82804b005600140d8806980021e343d691e5109216bc93c87872a61012e6168c55122d00de4839369250d00ae57b8001005608342db964d0e82071c2d9881d0f1200144288a6311ea29645358703006e2c1458d9455156e41cc0238e15046d00de4288a5718aa297c6928703006e25ac0258b1515562a3458882870122125444d404b87ba01b201bc70315f22aa45458afb15fe03841ae8013092a0a1c1ba402b95ee00140159505048e213c52b8c55233209943e583d3072201b458e402b960a2c6ca2a8b6b071a0d9414b8e8a800b00140284027800216842fd869d002202641554005800a2bda006c001033a0cd430380f0800b2b7c006809d000900460008485005e009c373804a800b2b7c002800d002200ac4288a5914ae29ac62a8ae715ca02441a2813f15e100ae3a080372b2e33ac427402780021d540f082aa80230034002885114ae31541b782ce801b001456f881d001a009c008801910a2296452b8c5d14d6315403288bd15ca19b4022916b0b720e5429091df0fc6007a008c0010022121423e91e50ea630742e4884880230004373875503c624b415f400d8002001456f884f14b2295c5358c5500d22b9c3c3801115ca01142c78345010e0034016802b018e49e42d780cc813f14248f2400d8002027c00692792a62121c295852f0f5a06ec271409f800216bc0598849006247940f1886f0a1219840b540878b1e2f940488aef013e1efc3f280c28023000446785b7006e004405e800d24f2076c8f2848519c2307c60d82d104fe090c043857b008217b49774087919e122c043873a817b02f4064c001090a11f43a99414817b00042db820d0eaa176438c94ed0afe13f422b4011800216dc106819b077e02540a385d901da004201bc0010b6e083437e87912aa612dc01b409f9e123e743df8aee80d30004002884f14ae315456f864d0f962bb43ee878715de1e343d687af23ca140442485af041a49e412580c6804f009c428401f872a24048ef85731bd63c22002cadf109e001404d8005003e213c52f8d2514b229ac2ee8adf103a1e24013870315ca0114336916b0b220e543c38dfd0dd214848ef8bcd02361e744db89d7165e2adc366806880ff2074021c0b7006b1ba457240058002007c4278a5718aa297c5138a4314b229ac56f85a9013e178c01a82cf15da2bc4572896b0fa61edc13487c30f820d4c0228aef179a3e743f5853306e2209c3a4874b055a237ca5285090a02010c60d80ed1ece2e5400240358002213c52b8adf0bba027c38185e30b52007c62a8a5f144e34943c4878715da2a9c571896b006a2a2403f8aef015e02f460d802b0bae039c99286270a12188203fc7dd0d0e01fa05ec0010bba02bc01893a908ce121c5d590af0f964d3c24982c10292451201ac8cf0bc6067430380350e7e2bbc330811a813f00042d4801f109e295c62a8adf013e0b3c35980bd019603241df80cf01cf000400681db01da479421081350c4d033e000802b0b520336992850927f9032606480af06d2086c08f40cb95d60c143a88af081930004064848124f202ca064c0010b5200c410d93a90c4e133426d948a817b000412d833500c647ec05e802b077e023c0cb941705ad02f605780aa816700bc2809324813f2bb43c3801f15be1e2440e884f14c2284c52b8c5514be258c203896b15c602cc544809f017a02bc01580c70eaa07145538eb715d63ccc0ff827b02c5031ea9880e7090d02f60008369015e306c018821b03c655e431d811e816700043c3801f15be))) (q (q (ReplayFast.packedGroup 6 0x23fa00bc005002e3cd40288017001a1c04002831b003e2b942c8866d004a22ec0ce80211bfa0d6c233838505361d52010c01f15ca003405b8020804b000400f8ae500c62b8c00687010cda2b7c05b840715d60084578884d01f615bc1ad866b14c21aec3e1839714260472010c701103a1ba200fc001001a001418d809d0f3e031c02b401780020034380808300a22b942c8866d03c241246fe400d800a00345ce8777001a2bdc00f8af115da1f4c828400d800a011479a800100aa011400f8005063602dc56f8af700a2018c03c8af1004a2b944268a5914ae02245358c55001a2b9c1a2806c801b00040108607001a005c2e180808113026c02840818002306c01881e30622211c07b8d4d1fb635aca97402580a22bdc2038aeb109a296452b86f9004901e60008045003e018c155406d812204fa02ac045000a015479a40698b42079a02ac051000a0c6c022801f0056008402a8af7109a296452b8a6b18aa2b7c575908d15e243fc89a812280ab00040ce927c808b1ddc1028407003e020c0288af715da2b944268a5914be295c5358a4318aa0b3c56f804512d62bc43e987c30f8209945e688e30fd6209a024c04915c9007e3b8801e809b012400a8b3e803f001400f8789173900d63d687af0a02141c02a9408803f0144000881d000a007c01a8789009a3cd457b80b700c6040c02dc84d14ae343c3748b41167649ec593404d80021e2401a801f119e001418d8f3515ee018c0ce8021009a36a4221838518360f5c14e857f1aca0e9a026c00102060b34168804b0de2023c20e84e28097179c0d540358002007c467800506361e2479a8af700c6181c0ce802101e202b402f82cd088a110c1c28c1b07ae0a74318401f8002101c00280350f123cd457b80630096207401a8789000a3cd44268a5914d62bac5308a1315ee02dc2038adf14ae315484690ff15da25ac1b6905f250a19343e5831b009a01a400f404d80020834049831503c60f1c05f404b909a295c687804b01ca2daa025ccbd0029007e52c8a5718aa29ac87f908d00961afc3619613003d012e52b8c55009a099c33b8d60806b101c00287891e6a02dc4268af715d60eec0008789000a3cd4031884d14b229ac03c8adf21fe295c62a80b7080e207484680250d661b0c01a8711003e1ef4577401f803e347201ac001000a3cd418d80af0156306c6d981db1b2e16a4284928308f1009652b8c550612013200ec7e504c900160288005004a00d40448035000a009400e80a2804b00d4012804a809f158c062402580da00d4002804f004900360ce85e30c0e003439e917d030d00960128035080e213c52c8c5d14d6020402d916b04e202344278af113222bda040c03523f600d4002806d15e21f043e1808101160e5c04b803515e22bdc012884f14ae315489a8ae5013e2b9a04bc0010b52178c3468d4d012e47942fc85090249027e2c780d6812f00042d48d4d0c0e07e2045c00110ee213c52c8c5d004a101c0028afd017202cc3468467012e4792040c035109e295c5788a5914d601b40128d1d0cc2022c56f8af718aa2b9c0488080811700042d485e30d1a027c314406d804a00d4002806d011347ec042c085000101b601a802510a22bdc52c8a6b15e201b443b8adf003a21445308a1314ae315452c8a6b226a13541038aea80db0c2468e40258112001401a8025009f0d9c8fd4025800e02240638005003a00d43bb885300da1c0c2d984070eae013c05d950127d626445998b8115762a743df81570ce60092027c001018e02f423e848523ca013c496921d05e9013e000848508fa4794233879914be258c52b80c7019235a460e808b009e07145608b39154653bc4128f32819300042428c1b08fa479404a85cf29da00c40ed8f67062210e421b9146817b000493c87550dce4ea449685d90ba653b438c830d061e13fc05e40c780020cd4309879e817f00042ec85d50ea611f430540bd8e6a115a044c089003a00d400280a38eee028c8fd40bb8f821ef45c040a3820e200c3d780a3037a4524963408980da213c01a8407011101b601a800523f60004106806d01761bf406440bb800208349d4871907c6176205cc00715fa0c2c57f40b3800e213c52c8c5d065a04bc2e0408f8002233c19a80bb033a0b3416886eb087e01040b685ed01d2138c04784bc814b19b407e40a38002168437e87af2aa606f49ea400d80020cd4303819d27420032025d5050096214453188f506461462045c17d1719016e5a5805b15f9022665e8af7002a2c0c4c88b6e81030e6409f8ae480db0834017861d0149016e4c88b4480971ddc00240358ee2001200ec775000b014401a800500b5003e0248b44800b007400780050e0200d4025884f14b2297c52b8a6314d6289c68788f500da2bc43e0808115da2b7c3e18ae315c238441c680890b0a2a245738d031db2317c619874b0145020600085fb190a168434e8bb5005e15ac04084310cc2022c0cf40818de60002036c001001e012c39782aa8097000400e8483009600049d4892c80971b9c5104035800a0074302800f23f5007602880050e022bac00e885114b229ac01a401d8096003c0028701003a213c52c8a5718ba02040368b6b16de2c0c54b8b2d167e1f0c336859117da37f409b874b17ad01b6007801d055600044278a5914d60014380806d0103) (ReplayFast.packedGroup 6 0x2e74071804115ca1f0c52c8c5d14ae31545358043070e01c404f404380562b9a01bc777003300ac006803700ba2e740718a5913a6017c00c80430e2e1edc3e087c3065a00a402e8ae480bf0174006803701c62e7438080410f862bdc0158a5918ba295c62a8a6b001a000c1678ae515ce0e1c369858f00e2030a02ec037000a01043db805b15dd01060018af0806f00ac00180050112018c078806d0f1e03a405c875500d6119c23d9531109a033452c8a5f1c9a317451381d923ae16f2015c0b7000a0034001800f005600dc04c87c10f6e01045ce884f14b2274c38b832d04e22b942c88028809f213c52b8c55009d015e2b18074808300140068003001e00ac01b80b70112018c03680f70f1e03a405c838501321d543db847b2a620334726865d168500ae30380890e02178c131802b0b861bc405580e900f6176c05a816901aa09242fb875508b60332015c5a90bc6181c044802b0c4e034c39f873b021614942a580ab01d200c402080df00f60914064827e801f00340078777173a213c52c89d300ae0174052832d04e22b9402185910f821edc014405d801e00343808af700ae1ddc02f405781220014044805706b60e1407589a080af070c048800500ae187430c80b500f600c202bc20d012202242ea85d901e611f405180eb01ba1a4a024c089041a2122007c00d000602dc032804900ae029400c805d173a038c52c8a6b13a6003c2d387c10f6e1f0c5728029816e36bc0958029120a274448f85a300f9015e024800d0e022bdc02b805f80be038a02bc70100ca2bdc002806300da03a4063884d0b5e295c3aa80570a4e3932032c00d000608e4002806515ee044c8fd406580ba00345ce804910a2017e52b8c5514b229ac006800315c22bac5788ae5061207fc3e18349055203ba02ec04900060014044806301ee01b43c780e9070a02e41ad82c50eaa1edca98847b297e39340664049800603c404e82aa80070144002800301b2000c0068789173a1c0440e80b710a229640248771001a000c0378789173a017c428870115de01945a8805d16d5019604e8789001a000c5ce805f10a2295c68780650e010006033800081ff190400040fda4f2000207dc6e7000103e636d800081ef088400040f383d20002005c00b0001036e06d800081e31cbc00040ed90ca0002075c0ed0001001e003830a81d329dc00040e783a60002072c4a700010386201800081af322400040cfa9da0002066d3530001032e34e8000819309e400040c79c1a0002062cd71000102fe21a80008177353c00040b9a526000205aca67000102ce2708000815f448400040ad800e4d2a055d2170001028e6a380008137486400040979d42000204acdd30001024e04a80008123024c000408f97720002046c007039d022e18b800081130bb4000407d800e01f2041c3b3000102061da800080ff0eac000407b83c6000203cc1db000101b60f0800080c70ce4000405f8002000c380800505da4a9c03f400380a2000c57b4033800216a412382ed028227c401a85150c761eac28d40038ee200cc0028789001a20740018b9d109e295c62a8043006e016c3ca8e2080b7000417681d71ae21af201bc0010c0e024c9f885a1094212143f94003800200cc3c4800d103a091c5ce884f14ae3154021800300ae0f5407c40338ee21e1c0028789001a02dc019805b0e0601344268a5718aa2b840108aef006e466457640218042000202acb5100aa163c1b54037909a296452f8a2714d6295c1f080551bda0cac01b405598aa2d445a08b770b1e0a9402a403787c20f7c4268a5914c623d452f8a2714d6295c02f82a9006e2ca45df8b5305821a1c8a2405f964e2cec50f94951a05016e0008033000a213452b8057004300842d78e0c80af31541e54033800a1e1c3c4800d173a213c52b8c5500ae016c13287cb17b24c3c019405b8e062e744278a5718aa297c51385dd000a0f5c576805b15de38845708ae30d0e0574383405b80020bb40a08ca70065015e0068789173a213c53188f514ae315452c8a6b048e015c02d827d04ca1f2c01a8d6129fa0fb49c683611c2a0d0c577405b973a213c5308a1314ae315452c8a6b15ca2b841ef83e105522bac184827b065a2434138840b0711015e0008005012639d49f840558f7e0d0a016c6f1005900de1a28037013d013600085b7041a5932016c00105da0504010802c808b05e458c402d8b5e18ac09c85010bc100ae2f1807a804300040a0825517a2161c90b400d8002001417683ab066a29dc2a78221062600b49a9800d0e0208fc64483f1022e21940c88273087500360288001066a001417683ab062601ac971800d0042213452c8c5d004b45a4572402180020cd400282ed07560c4c2a7935314ee16bc010819d0b86034c2818d83008202d4432402180020cd400282ed07560c4c2a7935314ee13f4110802f062211ec2d7846515ee096c16b93a300c606449dc884d008210f452b84ab09ee12a41eb8cf8801b000419a800507564b8c20380b7103a00ac3b88021001a067446781af087e0fbc02f805b15ed00364268a59197a0032010c001000a0bb42a785af1091005e3cb8000801b1ba40268b4a800b001400b800d0241007e33c8000801b005c0028b9d00a2000439781e115ca000400687010cda001418d835b109a0e1452c831918ba)) (q (ReplayFast.packedGroup 6 0x12143c3866101f602fa005c00f000e000c002808900de006400d80f901260044018807b049a00bc13f822d0015006e055808100210066007800700de001404492a70e02000c4268a5914ae29844e98d0f142604845788ae10f861f0400688e91276004c1b78017800e1c049e18aea8027000c002835115262a5c333818a801f0054007884f14b229ac62e80070e02101c00980270f8200141a887c300722b9200ac005012e001c1f880ed002609cc06b807f0e02005445d855f088204cc004811703e2033c05d892d238200c200ac0210006001404b80071e6a035c07a8701109e29644e98ae7014e2baa009c005000e0fc407680d700fe000c044806f047622e4009813501d6022c05d8e7f053222940d78d9305d5004e00388b900de00141f880ed01ae1c0400180130266057c74c8009022e036c1518259019e02ea009c07f011211040d782d10532022c0498ce0800f0144003800f00060482007c0050006025c79a4007802a005c0038003109e006452f89630eea1dc43bb9515001a003c5518ac1171a2ce415d8d0d0f821f0c009821d035224144a9808c801f00344278a5718aa003c5c081650ae1005600b8007080e006c00e80270f6e0052013c02d168900564278a5914d6000c002835117022a6c5a187c10029007600d8407002e20740168ae480370064003801d00321dd40028777080e005c0038003109e295c1a88771004201cc3db80031536006c5a94021800a168406340178032005c003801d970e1dc4a7f401780320014044868d0eee001c3ba877115e20ea400b87b700372ae40308b30802f001c0018f22802b45ac00e80ac800f001c57b400f909e295c62a8020800f213c00c800f000e295c62a8ae1001a1dc400d8af0800f009c00180050ee200543bb834f015e00bc2d78007007a1bc405580310216005a003ca611426295c62a8a5914d6317465e8af100520d243e1803f056a0d84003818301dd00a60228b12802b0124002400f803200144278a5914d631741a884070ee2003c57887c1005600640078027109e295c0028407000632f400a8aeb0ee22bc41e487c10eee315452f8d250b661dd401483d702fe3c2412e918d0fb61b3c5588b2911d6004c4d9881f1da100a6044807f06f6023c0b78ea50eee02f43d6847d021a4f3a013c0050006022460592a7018202bc062825503f60d3c07280b0803300648fd8af70032213c52b8c55000a0224013884900521e54167402b95ca45ac1388038805302242d780c504aa075c0fa8587012e02ac0b44027805200644278a5718aa009c578802115c1009e014884f14b229ac62e800506a2101c0138ae522d609c4043802c804f001404b80290032009c03b82aa805300644278a5718aa00142d482cf0d662bc4015802907ae09a4576402b8a021dcc726851b09ee1892014c0ab011202541bd810b1c750086006801b8f86015a00cc029005600640108af7109e29642d98a571a1e31545358ae100aa2bbc4278a5718aa006c52c8a6b0552297c513874723320dc41f0890e804300ac0018029109e29645358c5d000a02240198020803300ac014884f00322bdc4278a5718aa29645358ae105522bbc00d8aed14ae315452f8a2717c1006652c8a6b18ba000c00280890f12075c0628ba9003200ce8b5838511fe03e200cc9f10282006401981670c76146c29480aa80572b9401a802b15ce2bdc4278a5718aa001471086c9009100d60158029109e2984509893114be289c001800515ca1e24020834f005e010c3c380370069010e2d085fb019601a2017c02f00f6026a020c0290006043c57b803795c22bac5768003109e298453188f51426295c62a8a5914d632f4544835d06da06141b09287000d00d65bf8aa315822e1c5ba8b2516720034023402b8052213c52b8d0f18aa29644e980050f1200ac02d8003000a2d045a58a9116262cec1ae8287006e00641238b3f028600d201bc00506a234b499c91970b2e1b243e580a11eb60aba015cae50f1200a44278a5718aa000c002834f03ae0314015803715ed00ae2d085fb019600ac0704037800a0584575402b803e01ec0344029805600a40028407103a0084016c84f14b229ac62e800506a219b42c8916b0dd243345f68521015900a6014802b95ee2bb4002809701a100a65728005012e016a00ec5910151006e1ef801c803300b404180890282014c016401781121aac0258626801f005c002400d8ce60e84196400b811202ca003d2850035000e0288037003200ac007800d0006001402087b70f821f0c00380430b2e1ddc5ce884f14b229ac4e9800b009e02145a1835f0051013e0068b9d006e0014001802b0032010c2cb87c30f821edc5a58717005300a48b5400b8122002c017807b0169002e044800b125a03ca021c3a916b60134042400780821f0c01b8019001a017400380430d921ddc5ce80e30582296457287db14d60aa4027405d806e00ac007800d00060014044809101ce2e744278a5718aa195c57386c9239a0ba43e581f109e1001e02087c1006e00ac006800506a20c9c58a8b1306b649cc003404d8112200c48940378082003c0268003001a00dc0718a5914c623d45358b9d000a1c0400c8703016e1f043e18ae500ba2c94177950105520aec01e81a111d202ac0a48111128e02540c48e2a80bb0034007804d006e) (q (ReplayFast.packedGroup 3 0x296462e800b01f201ac012400b801e001c001943514b229ac00480230e0100260068005000e002c00780030e02022400980f90032024c036801b07f2007c0048589002d006e005800f000a000c0068013003201b404480f901260dec101801f138a005e018848501f9004e055869901e50036003800b001e000c008943514c2284c52b8d0f14b2274c01081210e022b84578800d0f861f0457388e91276004c00b86b52921004600280070f12006406c8003024200840084019800a001c001834f005e1c0404480f90166024c03c801901fe1fdc02c40198e0202241bd837d04b2016401d8116802300141c280ab065a) (ReplayFast.packedGroup 2 0x2638051000e001400480030e020034008800f0242214c52c8a6b0026002c1c287770001004e3b880088023003400380850011003600380050012000c3808777009a3cd400a801900220e1419680130cce35fa004c00900a1002e1af85a6801300240078005000e1c040018089286a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h44 h54 h58 h59 h64 h91 h113 h114 h116 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2841,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z949 u67 67) u91 91),Z3749,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1584,Z2253⟩,⟨⟨(R Z446 u2 2),(R (R Z3207 u122 122) u125 125),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨Z1110,Z3885,Z1110,Z1110⟩,(R u114 Z1731 114),Z2348⟩,⟨⟨(R Z604 u5 5),Z3372,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1292 u58 58),Z4081,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1886,Z2433⟩,⟨⟨Z752,Z3568,Z752,Z752⟩,⟨(R Z1479 u125 125),Z4158,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2054,(R u116 Z2682 116)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u54 Z2863 54),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u116 Z981 116),Z3784,(R u116 Z981 116),(R u116 Z981 116)⟩,Z1617,Z2269⟩,⟨⟨Z478,(R (R Z3259 u123 123) u125 125),Z478,Z478⟩,⟨(R u71 Z1150 71),Z4030,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1773,Z2371⟩,⟨⟨(R u6 Z641 6),Z3417,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1388,Z4099,Z1388,Z1388⟩,(R u54 (R u6 Z1924 6) 54),Z2467⟩,⟨⟨(R Z787 u72 72),Z3615,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1497,(R u121 Z2093 121),(R u54 Z2706 54)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u57 Z2927 57),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1027 u5 5),Z3828,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1637,Z2302⟩,⟨⟨Z533,Z3303,Z533,Z533⟩,⟨(R Z1187 u8 8),Z4047,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1812,Z2389⟩,⟨⟨(R u70 Z676 70),Z3469,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1419,Z4117,Z1419,Z1419⟩,(R u7 Z1974 7),Z2485⟩,⟨⟨(R u65 Z835 65),Z3654,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1520,(R (R Z2143 u44 44) u58 58),(R u54 Z2767 54)⟩⟩,⟨⟨⟨(R u65 Z408 65),(R u57 Z3110 57),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1057,Z3863,Z1057,Z1057⟩,(R u65 Z1679 65),Z2329⟩,⟨⟨Z566,Z3319,Z566,Z566⟩,⟨(R u57 Z1223 57),(R (R Z4064 u27 27) u91 91),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u116 Z1845 116),Z2413⟩,⟨⟨(R u71 Z717 71),Z3510,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1452,Z4135,Z1452,Z1452⟩,Z2011,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u114 Z886 114),Z3712,(R u114 Z886 114),(R u114 Z886 114)⟩,Z1544,Z2188,Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2846,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z953,Z3757,Z953,Z953⟩,Z1588,Z2257⟩,⟨⟨Z453,Z3211,Z453,Z453⟩,⟨(R u7 Z1120 7),(R (R Z4017 u27 27) u91 91),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1746,Z2357⟩,⟨⟨Z613,Z3378,Z613,Z613⟩,⟨Z1300,Z4086,Z1300,Z1300⟩,Z1895,Z2444⟩,⟨⟨(R Z761 u8 8),Z3585,(R Z761 u8 8),(R Z761 u8 8)⟩,⟨Z1483,Z4162,Z1483,Z1483⟩,(R Z2062 u72 72),(R u116 (R u114 Z2686 114) 116)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u116 Z2890 116),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u116 Z992 116),Z3791,(R u116 Z992 116),(R u116 Z992 116)⟩,Z1621,Z2273⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3291,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u71 Z1156 71),Z4034,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1783,Z2377⟩,⟨⟨(R u6 Z648 6),Z3427,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1392,Z4103,Z1392,Z1392⟩,(R u70 Z1940 70),Z2472⟩,⟨⟨(R u1 Z795 1),Z3620,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1506,(R u121 Z2102 121),Z2726⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1035,Z3832,Z1035,Z1035⟩,(R u1 Z1644 1),Z2307⟩,⟨⟨(R Z550 u44 44),Z3307,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1193,Z4051,Z1193,Z1193⟩,(R (R Z1824 u44 44) u52 52),Z2394⟩,⟨⟨Z686,Z3475,Z686,Z686⟩,⟨(R Z1423 u91 91),Z4121,(R Z1423 u91 91),(R Z1423 u91 91)⟩,Z1979,(R u57 Z2502 57)⟩,⟨⟨Z850,Z3661,Z850,Z850⟩,Z1526,Z2152,(R u54 (R Z2779 u50 50) 54)⟩⟩,⟨⟨⟨Z417,(R u57 Z3117 57),Z417,Z417⟩,⟨(R u6 Z1069 6),Z3873,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1695,Z2333⟩,⟨⟨Z574,Z3327,Z574,Z574⟩,⟨(R u57 Z1235 57),(R (R Z4068 u27 27) u91 91),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1860,Z2418⟩,⟨⟨(R u71 Z726 71),Z3517,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1456,Z4139,Z1456,Z1456⟩,Z2022,(R u116 Z2626 116)⟩,⟨⟨Z899,Z3718,Z899,Z899⟩,(R Z1557 u27 27),(R (R Z2195 u44 44) u59 59),Z2824⟩⟩⟩,⟨⟨⟨⟨Z141,Z2853,Z141,Z141⟩,⟨Z962,Z3761,Z962,Z962⟩,Z1599,Z2261⟩,⟨⟨Z460,(R (R Z3233 u59 59) u64 64),Z460,Z460⟩,⟨(R u7 Z1127 7),Z4021,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1751,Z2361⟩,⟨⟨Z622,Z3385,Z622,Z622⟩,⟨(R Z1317 u122 122),Z4090,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1905,(R Z2459 u64 64)⟩,⟨⟨Z771,Z3595,Z771,Z771⟩,⟨Z1487,Z4166,Z1487,Z1487⟩,(R u57 Z2070 57),(R u116 Z2690 116)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u116 Z2902 116),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u116 Z997 116),Z3811,(R u116 Z997 116),(R u116 Z997 116)⟩,Z1626,Z2280⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3295,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨Z1170,Z4038,Z1170,Z1170⟩,(R Z1794 u67 67),Z2381⟩,⟨⟨Z656,Z3437,Z656,Z656⟩,⟨(R Z1400 u27 27),Z4108,(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R Z1952 u118 118),Z2476⟩,⟨⟨(R u1 Z806 1),Z3635,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1511,(R u121 Z2109 121),(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1043,Z3839,Z1043,Z1043⟩,(R u1 Z1653 1),Z2315⟩,⟨⟨Z554,Z3311,Z554,Z554⟩,⟨Z1204,Z4055,Z1204,Z1204⟩,(R u116 Z1833 116),Z2399⟩,⟨⟨(R u7 Z695 7),Z3489,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1428,Z4126,Z1428,Z1428⟩,(R u71 Z1994 71),(R Z2511 u50 50)⟩,⟨⟨Z872,Z3670,Z872,Z872⟩,Z1531,Z2161,Z2810⟩⟩,⟨⟨⟨Z428,(R u57 Z3124 57),Z428,Z428⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3877,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R (R Z1718 u2 2) u50 50),Z2337⟩,⟨⟨Z578,Z3335,Z578,Z578⟩,⟨(R u121 Z1252 121),(R (R Z4073 u27 27) u91 91),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1874 u5 5),Z2422⟩,⟨⟨(R u71 Z732 71),Z3524,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1462,Z4144,Z1462,Z1462⟩,(R Z2033 u8 8),(R u116 (R u114 Z2674 114) 116)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3724,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1564,(R Z2217 u123 123),Z2832⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2857,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R Z973 u52 52),Z3765,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1612 u64 64),Z2265⟩,⟨⟨(R Z469 u66 66),Z3246,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1142 71),Z4026,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1763,Z2366⟩,⟨⟨(R Z631 u69 69),Z3410,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1321 u122 122),Z4094,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1918 6),Z2463⟩,⟨⟨Z778,Z3608,Z778,Z778⟩,Z1492,(R u57 Z2078 57),Z2700⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u57 Z2923 57),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1013,Z3824,Z1013,Z1013⟩,Z1631,Z2298⟩,⟨⟨Z528,Z3299,Z528,Z528⟩,⟨Z1178,Z4043,Z1178,Z1178⟩,(R Z1798 u67 67),Z2385⟩,⟨⟨(R u70 Z668 70),Z3445,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1415,Z4112,Z1415,Z1415⟩,(R u7 Z1967 7),Z2480⟩,⟨⟨(R u65 Z824 65),Z3645,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1516,(R (R Z2138 u44 44) u58 58),(R u54 Z2756 54)⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u116 Z3096 116),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1053 u69 69),Z3859,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1661,(R Z2325 u125 125)⟩,⟨⟨Z559,Z3315,Z559,Z559⟩,⟨(R Z1213 u72 72),Z4060,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1838,Z2409⟩,⟨⟨(R u7 Z703 7),Z3500,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1442,Z4130,Z1442,Z1442⟩,(R u71 Z2002 71),Z2606⟩,⟨⟨(R u114 Z878 114),Z3696,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1536,(R Z2168 u122 122),Z2814⟩⟩,⟨⟨⟨Z437,(R (R Z3181 u58 58) u64 64),Z437,Z437⟩,⟨(R u70 Z1095 70),Z3881,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1724,Z2342⟩,⟨⟨Z596,Z3351,Z596,Z596⟩,⟨Z1269,Z4077,Z1269,Z1269⟩,Z1880,Z2429⟩,⟨⟨Z745,Z3555,Z745,Z745⟩,⟨Z1471,Z4154,Z1471,Z1471⟩,Z2042,(R u116 Z2678 116)⟩,⟨⟨Z931,Z3739,Z931,Z931⟩,Z1576,(R Z2222 u123 123),Z2836⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2843,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z950 u67 67) u91 91),Z3752,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R Z1585 u91 91),Z2254⟩,⟨⟨Z448,(R (R Z3208 u118 118) u125 125),Z448,Z448⟩,⟨(R u7 Z1113 7),Z3886,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u114 Z1733 114),Z2351⟩,⟨⟨Z609,Z3373,Z609,Z609⟩,⟨(R Z1293 u58 58),Z4082,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1889,Z2435⟩,⟨⟨Z755,Z3569,Z755,Z755⟩,⟨(R Z1480 u125 125),Z4159,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R Z2059 u72 72),(R u116 Z2683 116)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2869,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u116 Z986 116),Z3786,(R u116 Z986 116),(R u116 Z986 116)⟩,Z1618,Z2270⟩,⟨⟨Z481,(R (R Z3260 u123 123) u125 125),Z481,Z481⟩,⟨(R u71 Z1152 71),Z4031,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1774,Z2372⟩,⟨⟨(R u6 Z642 6),Z3418,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1389,Z4100,Z1389,Z1389⟩,(R u54 (R u6 Z1925 6) 54),Z2468⟩,⟨⟨(R Z789 u72 72),Z3616,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1499,(R u121 Z2096 121),(R u54 Z2707 54)⟩⟩,⟨⟨⟨Z368,(R u57 Z2928 57),Z368,Z368⟩,⟨Z1031,Z3829,Z1031,Z1031⟩,Z1638,Z2303⟩,⟨⟨Z535,Z3304,Z535,Z535⟩,⟨(R Z1189 u8 8),(R (R Z4048 u27 27) u91 91),(R Z1189 u8 8),(R Z1189 u8 8)⟩,(R (R Z1820 u44 44) u52 52),Z2390⟩,⟨⟨(R u70 Z677 70),Z3470,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1420,Z4118,Z1420,Z1420⟩,(R u7 Z1976 7),Z2486⟩,⟨⟨(R Z840 u113 113),Z3656,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1522,Z2145,(R u54 Z2768 54)⟩⟩,⟨⟨⟨(R u65 Z409 65),(R u57 Z3111 57),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1060 6),Z3864,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1684 65),Z2330⟩,⟨⟨Z569,Z3320,Z569,Z569⟩,⟨(R u57 Z1225 57),(R (R Z4065 u27 27) u91 91),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1847,Z2414⟩,⟨⟨(R u71 Z720 71),Z3512,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1453,Z4136,Z1453,Z1453⟩,Z2016,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u114 Z889 114),Z3713,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1549,(R (R Z2191 u44 44) u59 59),Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2847,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z954,Z3758,Z954,Z954⟩,Z1590,Z2258⟩,⟨⟨Z454,Z3227,Z454,Z454⟩,⟨(R u7 Z1122 7),Z4018,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1747,Z2358⟩,⟨⟨Z616,Z3380,Z616,Z616⟩,⟨Z1303,Z4087,Z1303,Z1303⟩,(R Z1900 u69 69),Z2450⟩,⟨⟨(R Z763 u8 8),Z3589,(R Z763 u8 8),(R Z763 u8 8)⟩,⟨Z1484,Z4163,Z1484,Z1484⟩,(R Z2063 u72 72),(R u116 (R u114 Z2687 114) 116)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u116 Z2891 116),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u116 Z993 116),Z3792,(R u116 Z993 116),(R u116 Z993 116)⟩,Z1622,Z2274⟩,⟨⟨Z504,Z3292,Z504,Z504⟩,⟨Z1158,Z4035,Z1158,Z1158⟩,Z1784,Z2378⟩,⟨⟨(R u6 Z650 6),Z3430,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1393,Z4104,Z1393,Z1393⟩,(R u70 Z1944 70),Z2473⟩,⟨⟨(R u1 Z798 1),Z3623,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1508,(R u121 Z2104 121),Z2742⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3052,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1037,Z3833,Z1037,Z1037⟩,(R u1 Z1647 1),Z2309⟩,⟨⟨(R Z551 u44 44),Z3308,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1194,Z4052,Z1194,Z1194⟩,(R (R Z1825 u44 44) u52 52),Z2395⟩,⟨⟨(R u7 Z688 7),Z3479,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1424 u91 91),Z4122,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R u71 Z1988 71),(R u57 Z2503 57)⟩,⟨⟨Z856,Z3663,Z856,Z856⟩,Z1528,Z2154,Z2806⟩⟩,⟨⟨⟨Z421,(R u57 Z3118 57),Z421,Z421⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3874,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1698,Z2334⟩,⟨⟨Z575,Z3328,Z575,Z575⟩,⟨(R Z1237 u27 27),(R (R Z4069 u27 27) u91 91),(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1863,Z2419⟩,⟨⟨(R u71 Z727 71),Z3519,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1457,Z4141,Z1457,Z1457⟩,Z2023,(R u116 Z2627 116)⟩,⟨⟨Z902,Z3719,Z902,Z902⟩,(R Z1560 u27 27),(R Z2196 u59 59),Z2829⟩⟩⟩,⟨⟨⟨⟨Z161,Z2854,Z161,Z161⟩,⟨Z963,Z3762,Z963,Z963⟩,(R Z1609 u64 64),Z2262⟩,⟨⟨Z463,(R (R Z3234 u59 59) u64 64),Z463,Z463⟩,⟨(R u7 Z1129 7),Z4022,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1752,Z2362⟩,⟨⟨Z625,Z3386,Z625,Z625⟩,⟨(R Z1318 u122 122),Z4091,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1909 6),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z772,Z3596,Z772,Z772⟩,⟨Z1488,Z4167,Z1488,Z1488⟩,(R u57 Z2072 57),(R u116 Z2691 116)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u116 Z2903 116),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z3816,Z998,Z998⟩,Z1628,Z2283⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3296,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨Z1172,Z4039,Z1172,Z1172⟩,(R Z1795 u67 67),Z2382⟩,⟨⟨(R u70 Z661 70),Z3439,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1412,Z4109,Z1412,Z1412⟩,Z1958,Z2477⟩,⟨⟨(R u1 Z811 1),Z3641,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1512,Z2117,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1045,Z3840,Z1045,Z1045⟩,(R u1 Z1655 1),Z2317⟩,⟨⟨Z555,Z3312,Z555,Z555⟩,⟨Z1207,Z4057,Z1207,Z1207⟩,(R u116 Z1835 116),Z2401⟩,⟨⟨(R u7 Z697 7),Z3491,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1429,Z4127,Z1429,Z1429⟩,(R u71 Z1997 71),(R u116 (R u114 Z2583 114) 116)⟩,⟨⟨Z873,Z3684,Z873,Z873⟩,Z1532,(R Z2164 u122 122),Z2811⟩⟩,⟨⟨⟨Z431,Z3158,Z431,Z431⟩,⟨(R u70 Z1086 70),Z3878,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1720,Z2339⟩,⟨⟨Z579,Z3337,Z579,Z579⟩,⟨(R u121 Z1260 121),(R (R Z4074 u27 27) u91 91),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1875 u5 5),Z2424⟩,⟨⟨Z735,Z3545,Z735,Z735⟩,⟨Z1465,Z4145,Z1465,Z1465⟩,(R Z2034 u8 8),(R u116 (R u114 Z2675 114) 116)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3733,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1569,(R Z2219 u123 123),Z2833⟩⟩⟩,⟨⟨⟨⟨Z187,Z2858,Z187,Z187⟩,⟨(R Z975 u52 52),Z3767,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1613 u64 64),Z2266⟩,⟨⟨(R Z471 u66 66),Z3247,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u71 Z1144 71),Z4027,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1768 u3 3),Z2367⟩,⟨⟨Z633,Z3412,Z633,Z633⟩,⟨Z1375,Z4096,Z1375,Z1375⟩,(R u6 Z1920 6),Z2464⟩,⟨⟨Z781,Z3610,Z781,Z781⟩,Z1493,(R u57 Z2080 57),(R u54 Z2701 54)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z2924 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1019,Z3825,Z1019,Z1019⟩,Z1634,Z2299⟩,⟨⟨Z529,Z3300,Z529,Z529⟩,⟨Z1181,Z4044,Z1181,Z1181⟩,Z1799,Z2386⟩,⟨⟨(R u70 Z670 70),Z3446,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1416,Z4113,Z1416,Z1416⟩,(R u7 Z1968 7),Z2482⟩,⟨⟨(R u65 Z826 65),Z3651,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1517,(R (R Z2140 u44 44) u58 58),(R u54 Z2757 54)⟩⟩,⟨⟨⟨(R u65 Z402 65),(R u116 Z3098 116),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1054 u69 69),Z3860,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1670 65),(R Z2326 u125 125)⟩,⟨⟨Z560,Z3316,Z560,Z560⟩,⟨(R Z1214 u72 72),Z4061,(R Z1214 u72 72),(R Z1214 u72 72)⟩,(R u116 Z1839 116),Z2410⟩,⟨⟨(R u7 Z704 7),Z3501,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1449,Z4131,Z1449,Z1449⟩,(R u71 Z2003 71),Z2607⟩,⟨⟨(R u114 Z880 114),Z3707,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1537,(R Z2169 u122 122),Z2815⟩⟩,⟨⟨⟨Z440,Z3200,Z440,Z440⟩,⟨(R u70 Z1097 70),Z3882,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u114 Z1725 114),Z2343⟩,⟨⟨Z599,Z3352,Z599,Z599⟩,⟨Z1275,Z4078,Z1275,Z1275⟩,Z1881,Z2430⟩,⟨⟨Z746,Z3563,Z746,Z746⟩,⟨(R Z1476 u125 125),Z4155,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2045,(R u116 Z2679 116)⟩,⟨⟨Z937,Z3742,Z937,Z937⟩,(R Z1581 u91 91),Z2250,Z2837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2844,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z951,Z3754,Z951,Z951⟩,(R Z1586 u91 91),Z2255⟩,⟨⟨Z450,(R (R (R Z3209 u118 118) u122 122) u125 125),Z450,Z450⟩,⟨(R u7 Z1116 7),Z4015,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u114 Z1736 114),Z2353⟩,⟨⟨Z610,Z3375,Z610,Z610⟩,⟨(R Z1294 u58 58),Z4084,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1890,Z2437⟩,⟨⟨Z758,Z3570,Z758,Z758⟩,⟨Z1481,Z4160,Z1481,Z1481⟩,(R Z2060 u72 72),(R u116 (R u114 Z2684 114) 116)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u54 Z2875 54),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u116 Z987 116),Z3787,(R u116 Z987 116),(R u116 Z987 116)⟩,Z1619,Z2271⟩,⟨⟨Z487,(R Z3261 u125 125),Z487,Z487⟩,⟨(R u71 Z1153 71),Z4032,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1777,Z2374⟩,⟨⟨(R u6 Z644 6),Z3424,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1390,Z4101,Z1390,Z1390⟩,(R u70 Z1935 70),Z2469⟩,⟨⟨(R Z790 u72 72),Z3617,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1500,(R u121 Z2098 121),Z2712⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1032,Z3830,Z1032,Z1032⟩,Z1639,Z2304⟩,⟨⟨Z538,Z3305,Z538,Z538⟩,⟨Z1190,Z4049,Z1190,Z1190⟩,(R Z1821 u44 44),Z2392⟩,⟨⟨(R u70 Z679 70),Z3471,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1421,Z4119,Z1421,Z1421⟩,(R u7 Z1977 7),Z2487⟩,⟨⟨Z845,Z3658,Z845,Z845⟩,Z1523,Z2148,(R u54 (R Z2776 u50 50) 54)⟩⟩,⟨⟨⟨(R u65 Z411 65),(R u57 Z3112 57),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1063 6),Z3866,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1687 u113 113),Z2331⟩,⟨⟨Z570,Z3321,Z570,Z570⟩,⟨(R u57 Z1226 57),(R (R Z4066 u27 27) u91 91),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1852,Z2415⟩,⟨⟨(R u71 Z721 71),Z3514,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1454,Z4137,Z1454,Z1454⟩,Z2017,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z892 u66 66),Z3715,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1550,(R (R Z2193 u44 44) u59 59),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2849,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z956,Z3759,Z956,Z956⟩,Z1593,Z2259⟩,⟨⟨Z457,Z3231,Z457,Z457⟩,⟨(R u7 Z1124 7),Z4019,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1748,Z2359⟩,⟨⟨Z618,Z3382,Z618,Z618⟩,⟨Z1309,Z4088,Z1309,Z1309⟩,(R Z1901 u69 69),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z768,Z3591,Z768,Z768⟩,⟨Z1485,Z4164,Z1485,Z1485⟩,Z2064,(R u116 (R u114 Z2688 114) 116)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u116 Z2892 116),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u116 Z995 116),Z3803,(R u116 Z995 116),(R u116 Z995 116)⟩,Z1623,Z2275⟩,⟨⟨Z507,Z3293,Z507,Z507⟩,⟨Z1163,Z4036,Z1163,Z1163⟩,Z1786,Z2379⟩,⟨⟨(R u6 Z651 6),Z3433,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1394,Z4105,Z1394,Z1394⟩,(R u70 Z1946 70),Z2474⟩,⟨⟨(R u1 Z802 1),Z3632,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1509,(R u121 Z2106 121),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1039,Z3835,Z1039,Z1039⟩,(R u1 Z1649 1),Z2311⟩,⟨⟨(R Z552 u44 44),Z3309,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1198,Z4053,Z1198,Z1198⟩,(R u116 Z1828 116),Z2396⟩,⟨⟨(R u7 Z691 7),Z3483,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1425 u91 91),Z4123,(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R u71 Z1991 71),(R u57 Z2505 57)⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z3665,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,Z1529,Z2156,Z2807⟩⟩,⟨⟨⟨Z424,(R u57 Z3122 57),Z424,Z424⟩,⟨(R u6 Z1074 6),Z3875,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1704,Z2335⟩,⟨⟨Z576,Z3331,Z576,Z576⟩,⟨(R u121 Z1249 121),(R (R Z4071 u27 27) u91 91),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1866,Z2420⟩,⟨⟨(R u71 Z729 71),Z3521,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1459,Z4142,Z1459,Z1459⟩,Z2025,(R u116 Z2630 116)⟩,⟨⟨Z905,Z3721,Z905,Z905⟩,Z1562,Z2197,Z2830⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2855,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z965,Z3763,Z965,Z965⟩,(R Z1610 u64 64),Z2263⟩,⟨⟨Z466,(R (R Z3236 u59 59) u64 64),Z466,Z466⟩,⟨(R u7 Z1130 7),Z4023,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1754,Z2363⟩,⟨⟨(R Z627 u69 69),Z3388,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1319 u122 122),Z4092,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1912 6),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z775,Z3602,Z775,Z775⟩,Z1490,(R u57 Z2074 57),(R u116 Z2693 116)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u116 Z2904 116),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z3817,Z1004,Z1004⟩,Z1629,Z2289⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3297,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1174,Z4040,Z1174,Z1174⟩,(R Z1796 u67 67),Z2383⟩,⟨⟨(R u70 Z664 70),Z3441,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1413,Z4110,Z1413,Z1413⟩,(R u7 Z1962 7),Z2478⟩,⟨⟨Z814,Z3642,Z814,Z814⟩,Z1513,Z2124,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z391,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z391,Z391⟩,⟨Z1048,Z3854,Z1048,Z1048⟩,(R u1 Z1656 1),Z2320⟩,⟨⟨Z556,Z3313,Z556,Z556⟩,⟨(R Z1210 u72 72),Z4058,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1836,Z2404⟩,⟨⟨(R u7 Z700 7),Z3495,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1431,Z4128,Z1431,Z1431⟩,(R u71 Z1999 71),(R (R (R u114 (R Z2592 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R u114 Z875 114),Z3689,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1533,(R Z2166 u122 122),Z2812⟩⟩,⟨⟨⟨Z433,(R u54 Z3166 54),Z433,Z433⟩,⟨(R u70 Z1089 70),Z3879,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1721,Z2340⟩,⟨⟨Z580,Z3339,Z580,Z580⟩,⟨(R u121 Z1261 121),(R (R Z4075 u27 27) u91 91),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1876 u5 5),Z2425⟩,⟨⟨Z739,Z3546,Z739,Z739⟩,⟨Z1466,Z4146,Z1466,Z1466⟩,(R Z2035 u8 8),(R u116 (R u114 Z2676 114) 116)⟩,⟨⟨Z925,Z3735,Z925,Z925⟩,Z1570,(R Z2220 u123 123),Z2834⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2859,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R Z976 u52 52),Z3769,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1614,Z2267⟩,⟨⟨(R Z472 u66 66),Z3257,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1146 71),Z4028,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1769 u3 3),Z2368⟩,⟨⟨(R u6 Z635 6),Z3413,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1386,Z4097,Z1386,Z1386⟩,(R u54 (R u6 Z1921 6) 54),Z2465⟩,⟨⟨Z784,Z3613,Z784,Z784⟩,Z1494,(R u57 Z2081 57),(R u54 Z2703 54)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u57 Z2925 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1022,Z3826,Z1022,Z1022⟩,Z1635,Z2300⟩,⟨⟨Z530,Z3301,Z530,Z530⟩,⟨(R Z1184 u8 8),Z4045,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1800,Z2387⟩,⟨⟨(R u70 Z673 70),Z3449,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1417,Z4114,Z1417,Z1417⟩,(R u7 Z1971 7),Z2483⟩,⟨⟨(R u65 Z830 65),Z3652,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1518,(R (R Z2141 u44 44) u58 58),(R u54 Z2761 54)⟩⟩,⟨⟨⟨(R u65 Z403 65),(R (R Z3101 u122 122) u123 123),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1055 u69 69),Z3861,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1673 65),(R Z2327 u125 125)⟩,⟨⟨Z563,Z3317,Z563,Z563⟩,⟨(R Z1215 u72 72),Z4062,(R Z1215 u72 72),(R Z1215 u72 72)⟩,(R u116 Z1841 116),Z2411⟩,⟨⟨(R u7 Z706 7),Z3505,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1450,Z4132,Z1450,Z1450⟩,(R u71 Z2004 71),Z2613⟩,⟨⟨Z882,Z3708,Z882,Z882⟩,Z1538,Z2170,Z2817⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R (R Z3205 u118 118) u122 122) u125 125),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1100 70),Z3883,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u114 Z1727 114),Z2345⟩,⟨⟨(R Z601 u5 5),Z3353,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1286,Z4079,Z1286,Z1286⟩,Z1883,Z2431⟩,⟨⟨Z749,Z3564,Z749,Z749⟩,⟨(R Z1477 u125 125),Z4156,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2048,(R u116 Z2680 116)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3743,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R Z1582 u91 91),Z2251,Z2839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2845,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z952,Z3756,Z952,Z952⟩,Z1587,Z2256⟩,⟨⟨Z451,(R (R Z3210 u118 118) u122 122),Z451,Z451⟩,⟨(R u7 Z1118 7),Z4016,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1741 u66 66),Z2356⟩,⟨⟨Z612,Z3376,Z612,Z612⟩,⟨(R Z1295 u58 58),Z4085,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1892,Z2439⟩,⟨⟨(R Z760 u8 8),Z3583,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨Z1482,Z4161,Z1482,Z1482⟩,(R Z2061 u72 72),(R u116 (R u114 Z2685 114) 116)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z2884 u52 52) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u116 Z990 116),Z3789,(R u116 Z990 116),(R u116 Z990 116)⟩,Z1620,Z2272⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R (R Z3263 u123 123) u125 125),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u71 Z1155 71),(R (R Z4033 u27 27) u91 91),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1780,Z2376⟩,⟨⟨(R u6 Z647 6),Z3425,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1391,Z4102,Z1391,Z1391⟩,(R u70 Z1938 70),Z2470⟩,⟨⟨Z792,Z3619,Z792,Z792⟩,Z1502,(R u121 Z2100 121),Z2713⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u121 Z2944 121),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1034,Z3831,Z1034,Z1034⟩,Z1640,Z2306⟩,⟨⟨Z544,Z3306,Z544,Z544⟩,⟨Z1191,Z4050,Z1191,Z1191⟩,(R (R Z1823 u44 44) u52 52),Z2393⟩,⟨⟨Z682,Z3472,Z682,Z682⟩,⟨(R Z1422 u91 91),Z4120,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u7 Z1978 7),(R u57 Z2499 57)⟩,⟨⟨Z847,Z3660,Z847,Z847⟩,Z1525,Z2150,(R u54 (R Z2778 u50 50) 54)⟩⟩,⟨⟨⟨(R u65 Z412 65),(R u57 Z3116 57),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3868,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1693,Z2332⟩,⟨⟨Z572,Z3323,Z572,Z572⟩,⟨(R u57 Z1234 57),(R (R Z4067 u27 27) u91 91),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1857,Z2416⟩,⟨⟨(R u71 Z723 71),Z3515,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1455,Z4138,Z1455,Z1455⟩,Z2019,(R Z2620 u59 59)⟩,⟨⟨Z898,Z3716,Z898,Z898⟩,(R Z1555 u27 27),(R (R Z2194 u44 44) u59 59),Z2823⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2850,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z957,Z3760,Z957,Z957⟩,Z1595,Z2260⟩,⟨⟨Z459,(R (R Z3232 u59 59) u64 64),Z459,Z459⟩,⟨(R u7 Z1126 7),Z4020,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1749,Z2360⟩,⟨⟨Z619,Z3384,Z619,Z619⟩,⟨Z1312,Z4089,Z1312,Z1312⟩,(R Z1902 u69 69),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z769,Z3593,Z769,Z769⟩,⟨Z1486,Z4165,Z1486,Z1486⟩,(R u57 Z2067 57),(R u116 (R u114 Z2689 114) 116)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2895,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u116 Z996 116),Z3810,(R u116 Z996 116),(R u116 Z996 116)⟩,Z1625,Z2276⟩,⟨⟨Z513,Z3294,Z513,Z513⟩,⟨Z1168,Z4037,Z1168,Z1168⟩,Z1789,Z2380⟩,⟨⟨(R u6 Z653 6),Z3434,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1395,Z4107,Z1395,Z1395⟩,(R u70 Z1949 70),Z2475⟩,⟨⟨(R u1 Z804 1),Z3633,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1510,(R u121 Z2107 121),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1041,Z3837,Z1041,Z1041⟩,(R u1 Z1650 1),Z2313⟩,⟨⟨(R Z553 u44 44),Z3310,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1200,Z4054,Z1200,Z1200⟩,(R u116 Z1831 116),Z2398⟩,⟨⟨(R u7 Z694 7),Z3488,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1426 u91 91),Z4124,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R u71 Z1993 71),(R u57 Z2506 57)⟩,⟨⟨(R (R Z870 u2 2) u50 50),Z3666,(R (R Z870 u2 2) u50 50),(R (R Z870 u2 2) u50 50)⟩,Z1530,Z2158,Z2808⟩⟩,⟨⟨⟨Z425,(R u57 Z3123 57),Z425,Z425⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3876,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R (R Z1716 u2 2) u50 50),Z2336⟩,⟨⟨Z577,Z3333,Z577,Z577⟩,⟨(R u121 Z1251 121),(R (R Z4072 u27 27) u91 91),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1869,Z2421⟩,⟨⟨(R u71 Z730 71),Z3522,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1460,Z4143,Z1460,Z1460⟩,Z2028,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z911,Z3722,Z911,Z911⟩,Z1563,Z2201,Z2831⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2856,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z972,Z3764,Z972,Z972⟩,(R Z1611 u64 64),Z2264⟩,⟨⟨(R Z468 u66 66),Z3245,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1139 71),Z4024,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1760,Z2365⟩,⟨⟨(R Z628 u69 69),Z3390,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1320 u122 122),Z4093,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u54 (R u6 Z1915 6) 54),Z2462⟩,⟨⟨Z777,Z3606,Z777,Z777⟩,Z1491,(R u57 Z2076 57),(R u116 Z2698 116)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z2909 u118 118),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1009,Z3823,Z1009,Z1009⟩,Z1630,Z2297⟩,⟨⟨Z527,Z3298,Z527,Z527⟩,⟨Z1176,Z4042,Z1176,Z1176⟩,(R Z1797 u67 67),Z2384⟩,⟨⟨(R u70 Z667 70),Z3443,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1414,Z4111,Z1414,Z1414⟩,(R u7 Z1965 7),Z2479⟩,⟨⟨(R u65 Z821 65),Z3644,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1514,Z2135,(R u54 Z2755 54)⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u116 Z3095 116),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1051 u69 69),Z3858,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1659 1),(R Z2323 u125 125)⟩,⟨⟨Z557,Z3314,Z557,Z557⟩,⟨(R Z1212 u72 72),Z4059,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u116 Z1837 116),Z2406⟩,⟨⟨(R u7 Z701 7),Z3498,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1434,Z4129,Z1434,Z1434⟩,(R u71 Z2000 71),Z2594⟩,⟨⟨Z876,Z3690,Z876,Z876⟩,Z1534,(R Z2167 u122 122),Z2813⟩⟩,⟨⟨⟨Z434,(R u54 Z3178 54),Z434,Z434⟩,⟨(R u70 Z1091 70),Z3880,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u114 Z1722 114),Z2341⟩,⟨⟨Z590,Z3341,Z590,Z590⟩,⟨(R Z1263 u91 91),(R (R Z4076 u27 27) u91 91),(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1879,Z2427⟩,⟨⟨Z742,Z3550,Z742,Z742⟩,⟨Z1468,Z4153,Z1468,Z1468⟩,Z2040,(R u116 (R u114 Z2677 114) 116)⟩,⟨⟨Z928,Z3737,Z928,Z928⟩,Z1575,(R Z2221 u123 123),Z2835⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u54 Z2862 54),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z977 u52 52),Z3773,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1616,Z2268⟩,⟨⟨Z474,(R (R Z3258 u123 123) u125 125),Z474,Z474⟩,⟨(R u71 Z1148 71),Z4029,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1772 u3 3),Z2369⟩,⟨⟨(R u6 Z638 6),Z3415,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1387,Z4098,Z1387,Z1387⟩,(R u6 Z1923 6),Z2466⟩,⟨⟨(R Z786 u72 72),Z3614,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1496,(R u57 Z2083 57),(R u54 Z2704 54)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u57 Z2926 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1025 u5 5),Z3827,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1636,Z2301⟩,⟨⟨Z532,Z3302,Z532,Z532⟩,⟨(R Z1186 u8 8),Z4046,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1806,Z2388⟩,⟨⟨(R u70 Z674 70),Z3456,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1418,Z4115,Z1418,Z1418⟩,(R u7 Z1973 7),Z2484⟩,⟨⟨(R u65 Z832 65),Z3653,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1519,(R Z2142 u58 58),(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u57 Z3106 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1056 u69 69),Z3862,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1675 65),(R Z2328 u125 125)⟩,⟨⟨Z565,Z3318,Z565,Z565⟩,⟨Z1216,(R (R Z4063 u27 27) u91 91),Z1216,Z1216⟩,(R u116 Z1842 116),Z2412⟩,⟨⟨(R u71 Z714 71),Z3509,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1451,Z4134,Z1451,Z1451⟩,Z2005,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u114 Z884 114),Z3710,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1543,Z2183,Z2818⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R (R Z3206 u118 118) u122 122) u125 125),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R Z1105 u118 118),Z3884,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1730,Z2346⟩,⟨⟨(R Z602 u5 5),Z3355,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1291 u58 58),Z4080,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1884,Z2432⟩,⟨⟨Z751,Z3566,Z751,Z751⟩,⟨(R Z1478 u125 125),Z4157,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2051,(R u116 Z2681 116)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3746,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R Z1583 u91 91),Z2252,Z2840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
