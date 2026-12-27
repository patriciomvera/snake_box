import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2438848 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309873) (lf 155653) (lf 155653)) (node (lf 12148088997) (lf 131952670539816) (lf 12148088997) (lf 12148088997)) (lf 11953832472922519257092) (lf 1144036915530088606)) (node (node (lf 647215) (lf 3408215) (lf 647215) (lf 647215)) (node (lf 401453) (lf 136355548954736) (lf 401453) (lf 401453)) (lf 1679437) (lf 62129856929839)) (node (node (lf 47830836371475) (lf 3441021) (lf 47830836371475) (lf 47830836371475)) (lf 103916265447589) (lf 1744981) (lf 8523833435)) (node (node (lf 6241361947) (lf 14362402902) (lf 6241361947) (lf 6241361947)) (lf 33539064504349) (lf 122610245001371) (lf 3195149))) (node (node (node (lf 565253) (lf 3522875) (lf 565253) (lf 565253)) (node (lf 57727649128487) (lf 116560715481146) (lf 57727649128487) (lf 57727649128487)) (lf 98530627489893313900199942) (lf 15570862244)) (node (node (lf 663569) (lf 3408225) (lf 663569) (lf 663569)) (lf 3154468903) (lf 990906280989769924) (lf 140203907735727)) (node (node (lf 18143619768329) (lf 1187845) (lf 18143619768329) (lf 18143619768329)) (lf 8120639541) (lf 120960574849172) (lf 69827243663455)) (node (node (lf 14832345237) (lf 10201735192) (lf 14832345237) (lf 14832345237)) (lf 139100906021021) (lf 68725718605853) (lf 3293461))) (node (node (node (lf 79790579942186610048679940) (lf 3178821) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289447) (lf 138551887888456) (lf 128104984289447) (lf 128104984289447)) (lf 12101424440460528091144) (lf 66528037642281)) (node (node (lf 10134659219) (lf 3441003) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 13893198023) (lf 141303419314385)) (node (node (lf 6789122479188201341064) (lf 14362386518) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614280873) (lf 118761685827734) (lf 1153061708313116862)) (node (node (lf 12819112095) (lf 1187942) (lf 12819112095) (lf 12819112095)) (lf 11732696719070832476190) (lf 1135028616763703500) (lf 3277083))) (node (node (node (lf 9887797121271134814212) (lf 3195211) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831894059) (lf 139652339056726) (lf 58827831894059) (lf 58827831894059)) (lf 7969930299079227113608) (lf 7449960491)) (node (node (lf 99516071190675) (lf 3424627) (lf 99516071190675) (lf 99516071190675)) (lf 1080961229026295952) (lf 132505178595529) (lf 206716307046456)) (node (node (lf 10404369013426501156891) (lf 1187847) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 94905178115550791936065562) (lf 9150562459341049888920) (lf 3260675)) (node (node (lf 270361) (lf 117657945423896) (lf 270361) (lf 270361)) (lf 3825606689) (lf 69825364451415) (lf 3227943)))) (node (node (node (node (lf 548871) (lf 3309875) (lf 548871) (lf 548871)) (node (lf 25841275035683) (lf 102266661453876) (lf 25841275035683) (lf 25841275035683)) (lf 14295834821) (lf 6376103969)) (node (node (lf 1695889) (lf 3539287) (lf 1695889) (lf 1695889)) (node (lf 11879686315) (lf 139654620758136) (lf 11879686315) (lf 11879686315)) (lf 5436448837) (lf 69826572574799)) (node (node (lf 10268893331) (lf 3359103) (lf 10268893331) (lf 10268893331)) (lf 103366442524820) (lf 51132995510293) (lf 8255135803)) (node (node (lf 4093878293) (lf 1106022) (lf 4093878293) (lf 4093878293)) (lf 4094074925) (lf 999920078253801626) (lf 3326221))) (node (node (node (lf 1613957) (lf 3277119) (lf 1613957) (lf 1613957)) (node (lf 57727649128457) (lf 12483117114) (lf 57727649128457) (lf 57727649128457)) (lf 113263121064070) (lf 1612349146718330918)) (node (node (lf 1712273) (lf 3514795) (lf 1712273) (lf 1712273)) (lf 7449468967) (lf 6376005711) (lf 139654017433774)) (node (node (lf 84626873552489231146975240) (lf 10201636888) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 3825541145) (lf 47834326425623) (lf 1720444884832075838)) (node (node (lf 2214846487) (lf 12080783412) (lf 2214846487) (lf 2214846487)) (lf 1135011022429913260) (lf 8389369933) (lf 3227927))) (node (node (node (lf 6198790635083801870468) (lf 3342661) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121808009) (lf 14227914836) (lf 97318121808009) (lf 97318121808009)) (lf 114912455614661) (lf 16712081641)) (node (node (lf 1220629) (lf 3342701) (lf 1220629) (lf 1220629)) (lf 62125695688745) (lf 16040714439) (lf 1085498367650955440)) (node (node (lf 7969822190145161576584) (lf 1089638) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1531963) (lf 136903762043093) (lf 141304358969585)) (node (node (lf 14966579355) (lf 16107315312) (lf 14966579355) (lf 14966579355)) (lf 140200551866543) (lf 1135028616360984732) (lf 3490079))) (node (node (node (lf 1286277) (lf 3178833) (lf 1286277) (lf 1286277)) (node (lf 10994736881380318609451) (lf 136354072559706) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 8560262142083443753096) (lf 7584178253)) (node (node (lf 117110136283283) (lf 3375481) (lf 117110136283283) (lf 117110136283283)) (lf 3959840803) (lf 1080978823360086160) (lf 141303956054201)) (node (node (lf 120409073885339) (lf 10201653272) (lf 120409073885339) (lf 120409073885339)) (lf 105015911211163) (lf 52233044189259) (lf 3416479)) (node (node (lf 2885984291) (lf 131951596797976) (lf 2885984291) (lf 2885984291)) (lf 1441185969377509408) (lf 69825364418639) (lf 3424553)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473717) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10846892702916925472774) (lf 119858847760436) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 47833655337027) (lf 1585318752055590944)) (node (node (lf 1433759) (lf 3490139) (lf 1433759) (lf 1433759)) (lf 12685025453) (lf 630853) (lf 61030076833839)) (node (node (lf 14429659287) (lf 3473791) (lf 14429659287) (lf 14429659287)) (lf 12752191654) (lf 12544200348022960848916) (lf 1711436586065559612)) (node (node (lf 10805813403) (lf 16107233392) (lf 10805813403) (lf 10805813403)) (lf 8389107741) (lf 6241869909) (lf 3260687))) (node (node (node (lf 319495) (lf 3408193) (lf 319495) (lf 319495)) (node (lf 89464347826474012186542088) (lf 139650460008506) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1646665) (lf 1908841)) (node (node (lf 3422724115) (lf 3424615) (lf 3422724115) (lf 3422724115)) (lf 11879702695) (lf 7449731147) (lf 7584210993)) (node (node (lf 10330428900450345598984) (lf 12080685108) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11511308765289616048152) (lf 1540278906820018198) (lf 14093884496544365527102)) (node (node (lf 4228112411) (lf 13422960712) (lf 4228112411) (lf 4228112411)) (lf 1564735) (lf 105181121517887267174711324) (lf 3408153))) (node (node (node (lf 368657) (lf 3342663) (lf 368657) (lf 368657)) (node (lf 6789194545579406164104) (lf 138552693194836) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 128107668906183) (lf 16712016041)) (node (node (lf 46732801122323) (lf 3408241) (lf 46732801122323) (lf 46732801122323)) (lf 7583703085) (lf 5436465229) (lf 1007699)) (node (node (lf 32437539397651) (lf 16107217008) (lf 32437539397651) (lf 32437539397651)) (lf 33539064487979) (lf 136903762043033) (lf 141304291852528)) (node (node (lf 8191210140627843104918) (lf 16912621692) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1144019321196232862) (lf 8523604059) (lf 3457315))) (node (node (node (lf 1679517) (lf 3227987) (lf 1679517) (lf 1679517)) (node (lf 12483674283) (lf 16107044966) (lf 12483674283) (lf 12483674283)) (lf 58829979639883) (lf 8389533773)) (node (node (lf 117110136348821) (lf 3473785) (lf 117110136348821) (lf 117110136348821)) (lf 33538930286643) (lf 5704933443) (lf 140754200232120)) (node (node (lf 120409073868947) (lf 12080701492) (lf 120409073868947) (lf 120409073868947)) (lf 103366643761306) (lf 52232909905947) (lf 3547567)) (node (node (lf 10699336765825203077155) (lf 98967321215016) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 5570601027) (lf 140202699612375) (lf 3162411)))) (node (node (node (node (lf 1089541) (lf 3326265) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 136351522422836) (lf 1384489) (lf 1384489)) (lf 56630687899719) (lf 193520221159456)) (node (node (lf 1187857) (lf 3244383) (lf 1187857) (lf 1187857)) (lf 3288719403) (lf 14832738507) (lf 69826438291503)) (node (node (lf 7895918115861830975622) (lf 1105925) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12752044182) (lf 121510330671253) (lf 140754468700348)) (node (node (lf 10805813397) (lf 16912539772) (lf 10805813397) (lf 10805813397)) (lf 103916399665325) (lf 51133398294605) (lf 3178773))) (node (node (node (lf 1368199) (lf 3522881) (lf 1368199) (lf 1368199)) (node (lf 101716168335525) (lf 13422608456) (lf 101716168335525) (lf 101716168335525)) (lf 44535120453641) (lf 66527500755017)) (node (node (lf 5570224147) (lf 3211625) (lf 5570224147) (lf 5570224147)) (lf 12819226795) (lf 14027448523) (lf 7583965233)) (node (node (lf 119309428007063) (lf 13422862408) (lf 119309428007063) (lf 119309428007063)) (lf 12416524441) (lf 122610110881943) (lf 140203773386943)) (node (node (lf 6375858207) (lf 14362484822) (lf 6375858207) (lf 6375858207)) (lf 8523341871) (lf 139103053766861) (lf 3522841))) (node (node (node (lf 630789) (lf 3457353) (lf 630789) (lf 630789)) (node (lf 8560118009301034123400) (lf 14362165334) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 128107668906181) (lf 132506789159081)) (node (node (lf 46732801187861) (lf 3506545) (lf 46732801187861) (lf 46732801187861)) (lf 132503030849705) (lf 7583965261) (lf 2039929)) (node (node (lf 50031738740763) (lf 16912523388) (lf 50031738740763) (lf 50031738740763)) (lf 94902964506261946789871642) (lf 136903761928345) (lf 3195139)) (node (node (lf 270367) (lf 98966247473176) (lf 270367) (lf 270367)) (lf 4228325409) (lf 6376054815) (lf 3227941))) (node (node (node (lf 385041) (lf 3473749) (lf 385041) (lf 385041)) (node (lf 4094009387) (lf 16107044970) (lf 4094009387) (lf 4094009387)) (lf 120410416455883) (lf 1639378441600598060)) (node (node (lf 7822230220957885309060) (lf 3219847) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11363464596172608782356) (lf 5839151123) (lf 8389615723)) (node (node (lf 1286173) (lf 13422878792) (lf 1286173) (lf 1286173)) (lf 4094124077) (lf 104576584816600607743361050) (lf 3227913)) (node (node (lf 29140078370853) (lf 117659019165736) (lf 29140078370853) (lf 29140078370853)) (lf 1613893) (lf 140202699579599) (lf 3309867))))) (node (node (node (node (node (lf 286725) (lf 3162419) (lf 286725) (lf 286725)) (node (lf 12148121765) (lf 136350717116456) (lf 12148121765) (lf 12148121765)) (lf 11953868503918561476612) (lf 1144036915530023070)) (node (node (lf 9961593105864873607174) (lf 3424599) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009381) (lf 138554572243056) (lf 4094009381) (lf 4094009381)) (lf 5436448843) (lf 69826572574823)) (node (node (lf 10256524826167014998022) (lf 3473789) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 103916265447573) (lf 51132995625029) (lf 8523833403)) (node (node (lf 2214830101) (lf 14630469639) (lf 2214830101) (lf 2214830101)) (lf 68723570860085) (lf 122060556427466) (lf 3244301))) (node (node (node (lf 1122437) (lf 3178813) (lf 1122437) (lf 1122437)) (node (lf 26940786647049) (lf 117660227125306) (lf 26940786647049) (lf 26940786647049)) (lf 98531217785703672605851654) (lf 61029942616135)) (node (node (lf 1187977) (lf 3440993) (lf 1187977) (lf 1187977)) (lf 4228243499) (lf 1695823) (lf 139654084813006)) (node (node (lf 31338296188951) (lf 1089553) (lf 31338296188951) (lf 31338296188951)) (lf 31339638497305) (lf 990910679573102740) (lf 69827243532351)) (node (node (lf 14832607389) (lf 11274616849) (lf 14832607389) (lf 14832607389)) (lf 139100905971885) (lf 6241820749) (lf 3326229))) (node (node (node (lf 79791760533807327459983364) (lf 3195205) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160359) (lf 139651399532616) (lf 128105521160359) (lf 128105521160359)) (lf 12101532526851584983048) (lf 62129453998121)) (node (node (lf 10403094675) (lf 3178861) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715651750) (lf 14966972619) (lf 141303419314353)) (node (node (lf 7969714099905612644488) (lf 14630469637) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614280857) (lf 999917878962077846) (lf 140203706269886)) (node (node (lf 14966595743) (lf 868369) (lf 14966595743) (lf 14966595743)) (lf 12819325103) (lf 995415378645057692) (lf 3522845))) (node (node (node (lf 1286289) (lf 3244363) (lf 1286289) (lf 1286289)) (node (lf 58827831861283) (lf 14630568026) (lf 58827831861283) (lf 58827831861283)) (lf 8560226109437932765320) (lf 7181262891)) (node (node (lf 117108257235091) (lf 3473779) (lf 117108257235091) (lf 117108257235091)) (lf 3959857203) (lf 132505178579145) (lf 206716307046456)) (node (node (lf 10404369013426501148690) (lf 1105937) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 94905178124557991190806554) (lf 1117012018962432152) (lf 3293443)) (node (node (lf 88521290514576) (lf 119856968712216) (lf 88521290514576) (lf 88521290514576)) (lf 1441185969646010416) (lf 52232909938719) (lf 3309863)))) (node (node (node (node (lf 286739) (lf 3375413) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 109963242962996) (lf 56627600613411) (lf 56627600613411)) (lf 14295867589) (lf 6376005665)) (node (node (lf 1302663) (lf 3359067) (lf 1302663) (lf 1302663)) (node (lf 11611234469) (lf 139654889193596) (lf 11611234469) (lf 11611234469)) (lf 6241787981) (lf 69826572574767)) (node (node (lf 118207768879251) (lf 3383707) (lf 118207768879251) (lf 118207768879251)) (lf 101167217803412) (lf 1531274456545771588) (lf 2072701)) (node (node (lf 6241361941) (lf 868359) (lf 6241361941) (lf 6241361941)) (lf 4094074909) (lf 120960977551514) (lf 3162383))) (node (node (node (lf 1105927) (lf 3309887) (lf 1105927) (lf 1105927)) (node (lf 89462576903014139050622984) (lf 131953878499386) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 117661167575174) (lf 1612345848116068390)) (node (node (lf 1204243) (lf 3539297) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 7449747535) (lf 1974385)) (node (node (lf 10330320810210796666888) (lf 11274616837) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 8120639529) (lf 52232641372183) (lf 1720444884831944766)) (node (node (lf 4228128799) (lf 12482723857) (lf 4228128799) (lf 4228128799)) (lf 1135011022429913244) (lf 8389369885) (lf 3277079))) (node (node (node (lf 7379382255801213173892) (lf 3162439) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168319113) (lf 14227947604) (lf 101716168319113) (lf 101716168319113)) (lf 119310502125765) (lf 16175145161)) (node (node (lf 29138736029715) (lf 3285391) (lf 29138736029715) (lf 29138736029715)) (lf 7583703087) (lf 16040845519) (lf 1153054011731607728)) (node (node (lf 7969822190145161560200) (lf 868357) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638710399027) (lf 119311441764505) (lf 141304224751857)) (node (node (lf 12819095703) (lf 16643981329) (lf 12819095703) (lf 12819095703)) (lf 140200551866527) (lf 1826911) (lf 3522847))) (node (node (node (lf 1417349) (lf 3211601) (lf 1417349) (lf 1417349)) (node (lf 102816082665643) (lf 138553095848026) (lf 102816082665643) (lf 102816082665643)) (lf 1663051) (lf 7584178221)) (node (node (lf 99516339658901) (lf 3408249) (lf 99516339658901) (lf 99516339658901)) (lf 3959840787) (lf 1080978823225868432) (lf 136904835801273)) (node (node (lf 102815008776339) (lf 11274616839) (lf 102815008776339) (lf 102815008776339)) (lf 104466222637226) (lf 52233044189211) (lf 3449251)) (node (node (lf 3422855203) (lf 136349643374616) (lf 3422855203) (lf 3422855203)) (lf 1441184869865881632) (lf 69825364418591) (lf 3457321)))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 12080431156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 56629748359235) (lf 193520355475488)) (node (node (lf 1695903) (lf 3277149) (lf 1695903) (lf 1695903)) (lf 12684992677) (lf 761933) (lf 69826438324303)) (node (node (lf 10671546515) (lf 3506559) (lf 10671546515) (lf 10671546515)) (lf 12752191638) (lf 1531274456545656852) (lf 141304224522429)) (node (node (lf 10537361557) (lf 16643981319) (lf 10537361557) (lf 10537361557)) (lf 68723570810925) (lf 6241869901) (lf 3293455))) (node (node (node (lf 581639) (lf 3440961) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582280) (lf 116561655005256) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 44535120453701) (lf 66528037642343)) (node (node (lf 5570207763) (lf 3457383) (lf 5570207763) (lf 5570207763)) (lf 12819243183) (lf 6375989319) (lf 62129856716849)) (node (node (lf 10330428900450345582600) (lf 12482723845) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12416622761) (lf 1540282755446259734) (lf 141304358887647)) (node (node (lf 6375596059) (lf 14227767313) (lf 6375596059) (lf 6375596059)) (lf 4228341807) (lf 121510733455565) (lf 3424537))) (node (node (node (lf 630801) (lf 3375433) (lf 630801) (lf 630801)) (node (lf 8560118009301034123428) (lf 139652204838996) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 119310502125705) (lf 15638012073)) (node (node (lf 29139004497941) (lf 3441009) (lf 29139004497941) (lf 29139004497941)) (lf 7583703081) (lf 5436465225) (lf 1007667)) (node (node (lf 50029725442067) (lf 16643981317) (lf 50029725442067) (lf 50029725442067)) (lf 33539064487963) (lf 136903762026697) (lf 141304157634800)) (node (node (lf 1318945) (lf 17046683665) (lf 1318945) (lf 1318945)) (lf 4228358201) (lf 6376087583) (lf 3522851))) (node (node (node (lf 1679533) (lf 3375445) (lf 1679533) (lf 1679533)) (node (lf 1417261) (lf 16643981414) (lf 1417261) (lf 1417261)) (lf 58829979607107) (lf 8389533741)) (node (node (lf 6641530511650192507012) (lf 3506553) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 31339638579221) (lf 5704933395) (lf 136904768684216)) (node (node (lf 837756402579759250) (lf 12482723847) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466155389082) (lf 104576584825608357357961290) (lf 3383707)) (node (node (lf 1351717) (lf 102265856147496) (lf 1351717) (lf 1351717)) (lf 5033746499) (lf 122610245099679) (lf 3195179)))) (node (node (node (node (lf 73733) (lf 3359035) (lf 73733) (lf 73733)) (node (lf 26940786663461) (lf 138550545711156) (lf 26940786663461) (lf 26940786663461)) (lf 47834057990211) (lf 1908933)) (node (node (lf 139273) (lf 3318163) (lf 139273) (lf 139273)) (lf 3288719399) (lf 14027432133) (lf 110620845065368920025317422)) (node (node (lf 1253401) (lf 1089543) (lf 1253401) (lf 1253401)) (lf 1515577) (lf 120960776315076) (lf 16980345020)) (node (node (lf 12684894365) (lf 17046683655) (lf 12684894365) (lf 12684894365)) (lf 103916399665309) (lf 68725718605909) (lf 3195157))) (node (node (node (lf 1630343) (lf 3547567) (lf 1630343) (lf 1630343)) (node (lf 92919941079177) (lf 13422641224) (lf 92919941079177) (lf 92919941079177)) (lf 57729796874309) (lf 66527500754985)) (node (node (lf 3422773267) (lf 3309929) (lf 3422773267) (lf 3422773267)) (lf 16040452267) (lf 14027448519) (lf 62129454063665)) (node (node (lf 101715094446217) (lf 14227767301) (lf 101715094446217) (lf 101715094446217)) (lf 16711622825) (lf 119311441649815) (lf 140754603065566)) (node (node (lf 86441664369572614550798358) (lf 14630469649) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8523341855) (lf 139103053766813) (lf 3162395))) (node (node (node (lf 368669) (lf 3490121) (lf 368669) (lf 368669)) (node (lf 8560118009301034107016) (lf 131955757547606) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 119310502109321) (lf 136904835670185)) (node (node (lf 83417800140907063963435012) (lf 3539313) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132503030833321) (lf 7583965257) (lf 25233924200)) (node (node (lf 50031738707987) (lf 17046683653) (lf 50031738707987) (lf 50031738707987)) (lf 94905178124558541550665770) (lf 1117012018962530504) (lf 3219847)) (node (node (lf 2214830105) (lf 102264782405656) (lf 2214830105) (lf 2214830105)) (lf 4228259873) (lf 8523604047) (lf 3309861))) (node (node (node (lf 647185) (lf 3490133) (lf 647185) (lf 647185)) (node (lf 368683) (lf 16643981418) (lf 368683) (lf 368683)) (lf 13826097355) (lf 1957999)) (node (node (lf 1237015) (lf 3375485) (lf 1237015) (lf 1237015)) (lf 11363446580124630417428) (lf 6107586627) (lf 8389615707)) (node (node (lf 2214830107) (lf 14227767303) (lf 2214830107) (lf 2214830107)) (lf 4094124061) (lf 104576584825607806998102042) (lf 3293449)) (node (node (lf 10773096719422698307588) (lf 119858042454056) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 46734143692867) (lf 140202699579551) (lf 3522863))))) (node (node (node (node (node (lf 155655) (lf 3227955) (lf 155655) (lf 155655)) (node (lf 810742502202318980) (lf 138549740404776) (lf 810742502202318980) (lf 810742502202318980)) (lf 117111747322053) (lf 1144036915261587614)) (node (node (lf 1302673) (lf 3473751) (lf 1302673) (lf 1302673)) (node (lf 368677) (lf 139654083887216) (lf 368677) (lf 368677)) (lf 5167996997) (lf 62129856897103)) (node (node (lf 10256777027746147745798) (lf 3506557) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 103915996881045) (lf 51132995624981) (lf 8255266907)) (node (node (lf 4093911069) (lf 14630838362) (lf 4093911069) (lf 4093911069)) (lf 68723570860077) (lf 999920078253801626) (lf 3260685))) (node (node (node (lf 1220741) (lf 3277117) (lf 1220741) (lf 1220741)) (node (lf 57727649128485) (lf 119859250413626) (lf 57727649128485) (lf 57727649128485)) (lf 98531217821735768159698950) (lf 61029808136231)) (node (node (lf 1319057) (lf 3473761) (lf 1319057) (lf 1319057)) (lf 7449468971) (lf 5436465227) (lf 139654084812974)) (node (node (lf 18143619751945) (lf 1187973) (lf 18143619751945) (lf 18143619751945)) (lf 66524279119913) (lf 1761367) (lf 69826438225983)) (node (node (lf 1302559) (lf 11275477032) (lf 1302559) (lf 1302559)) (lf 139100905971869) (lf 8389369941) (lf 3162391))) (node (node (node (lf 79791760605864921497911300) (lf 3227973) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402121) (lf 117661971955796) (lf 128104447402121) (lf 128104447402121)) (lf 12101532530700077023240) (lf 66527500509225)) (node (node (lf 10403111059) (lf 3195245) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 16040714443) (lf 1153054011731804368)) (node (node (lf 7969822190145161576596) (lf 14630821978) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614182553) (lf 122060220711062) (lf 141304359002361)) (node (node (lf 10671579287) (lf 1187946) (lf 10671579287) (lf 10671579287)) (lf 12819325087) (lf 1135028616763703452) (lf 3408159))) (node (node (node (lf 1417361) (lf 3260747) (lf 1417361) (lf 1417361)) (node (lf 10994520702001000833058) (lf 14630600794) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8560262138234951729288) (lf 13355992209000575352874)) (node (node (lf 99516339626131) (lf 3506547) (lf 99516339626131) (lf 99516339626131)) (lf 3557187619) (lf 941365585509941392) (lf 141303956185305)) (node (node (lf 102814874558611) (lf 1187975) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559963) (lf 1117012018828214424) (lf 3326211)) (node (node (lf 88521290481808) (lf 10201382936) (lf 88521290481808) (lf 88521290481808)) (lf 1441185969646010400) (lf 69825364451407) (lf 3375401)))) (node (node (node (node (lf 548883) (lf 3391797) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 116560312827956) (lf 56628003282983) (lf 56628003282983)) (lf 954875284611965060) (lf 6241787937)) (node (node (lf 1433735) (lf 3391835) (lf 1433735) (lf 1433735)) (lf 12684992683) (lf 663629) (lf 69826438324327)) (node (node (lf 10671562903) (lf 3408255) (lf 10671562903) (lf 10671562903)) (lf 103366241058964) (lf 1531274456545771540) (lf 8389615709)) (node (node (lf 6241624093) (lf 1106026) (lf 6241624093) (lf 6241624093)) (lf 8389107765) (lf 122060489179290) (lf 3211535))) (node (node (node (lf 73735) (lf 3350935) (lf 73735) (lf 73735)) (node (lf 89464347826477860678582308) (lf 136351925076026) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 963883583378350214) (lf 13208364209916567142438)) (node (node (lf 1543675923) (lf 3359079) (lf 1543675923) (lf 1543675923)) (lf 91277957943850287122169894) (lf 5302214727) (lf 7584211049)) (node (node (lf 10330428900450345598996) (lf 11275378728) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 8120639513) (lf 1540282755446358086) (lf 14093884496544365527102)) (node (node (lf 6375612447) (lf 12483436602) (lf 6375612447) (lf 6375612447)) (lf 1135011022429847708) (lf 68725718556749) (lf 3326231))) (node (node (node (lf 7379454313395251101828) (lf 3211591) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160357) (lf 131955623329876) (lf 128105521160357) (lf 128105521160357)) (lf 128106595147973) (lf 16175145129)) (node (node (lf 46730922074131) (lf 3342703) (lf 46730922074131) (lf 46730922074131)) (lf 3288703017) (lf 8781650092566125297862) (lf 9445818464106941382832)) (node (node (lf 1269787) (lf 1089642) (lf 1269787) (lf 1269787)) (lf 34638710399019) (lf 136903762043081) (lf 141304291885304)) (node (node (lf 14966579351) (lf 16644186232) (lf 14966579351) (lf 14966579351)) (lf 17114325167) (lf 6376087639) (lf 3359011))) (node (node (node (lf 1679493) (lf 3342673) (lf 1679493) (lf 1679493)) (node (lf 11678351531) (lf 139652607492186) (lf 11678351531) (lf 11678351531)) (lf 58829979623499) (lf 8389484621)) (node (node (lf 117108525703317) (lf 3424633) (lf 117108525703317) (lf 117108525703317)) (lf 11289668610479358230546) (lf 5839167571) (lf 140754200363224)) (node (node (lf 120407194820755) (lf 11275395112) (lf 120407194820755) (lf 120407194820755)) (lf 104466222637210) (lf 51133398278171) (lf 3482023)) (node (node (lf 2886000675) (lf 138548666662936) (lf 2886000675) (lf 2886000675)) (lf 4765294659) (lf 105785658223678075989245982) (lf 3506473)))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 11745435815) (lf 12080463924) (lf 11745435815) (lf 11745435815)) (lf 47834058006599) (lf 1585318752055590944)) (node (node (lf 1695919) (lf 3342685) (lf 1695919) (lf 1695919)) (lf 846773498580123812) (lf 14027432139) (lf 69826438324271)) (node (node (lf 14429642899) (lf 3539327) (lf 14429642899) (lf 14429642899)) (lf 12349390998) (lf 121510599237829) (lf 17181941980)) (node (node (lf 12684861595) (lf 16644104312) (lf 12684861595) (lf 12684861595)) (lf 68723570810909) (lf 8389369947) (lf 3326223))) (node (node (node (lf 1122439) (lf 3473729) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678565896) (lf 117661166649416) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 40136939708425) (lf 62129454243913)) (node (node (lf 1812127763) (lf 3506535) (lf 1812127763) (lf 1812127763)) (lf 16040468655) (lf 7449731143) (lf 7584161873)) (node (node (lf 101715094462613) (lf 12483338298) (lf 101715094462613) (lf 101715094462613)) (lf 12416622745) (lf 12617996332616565440534) (lf 141304358887615)) (node (node (lf 4228112407) (lf 14228267092) (lf 4228112407) (lf 4228112407)) (lf 4228341791) (lf 139103053766869) (lf 3473689))) (node (node (node (lf 237573) (lf 3408201) (lf 237573) (lf 237573)) (node (lf 8560081976655523119240) (lf 119861129461846) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 128106595147913) (lf 136905372803273)) (node (node (lf 46731190542357) (lf 3457393) (lf 46731190542357) (lf 46731190542357)) (lf 91882494582086001678942224) (lf 7583965263) (lf 679987)) (node (node (lf 50031738724379) (lf 16644087928) (lf 50031738724379) (lf 50031738724379)) (lf 67624059232283) (lf 119311307448473) (lf 3162371)) (node (node (lf 2214846489) (lf 17046839422) (lf 2214846489) (lf 2214846489)) (lf 4228358193) (lf 6376054863) (lf 3178789))) (node (node (node (lf 918828892453732484) (lf 3391829) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288703019) (lf 16912449638) (lf 3288703019) (lf 3288703019)) (lf 12175256455500821782594) (lf 1639371844128178220)) (node (node (lf 7822122132367603810436) (lf 3539321) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 33538661834773) (lf 6107619411) (lf 1153058409375531192)) (node (node (lf 981871590655615122) (lf 12483354682) (lf 981871590655615122) (lf 981871590655615122)) (lf 1548349) (lf 104575551798932480008470554) (lf 3178761)) (node (node (lf 29139809902627) (lf 109962437656616) (lf 29139809902627) (lf 29139809902627)) (lf 5570617411) (lf 140202699612367) (lf 3244331)))) (node (node (node (node (lf 172037) (lf 3391803) (lf 172037) (lf 172037)) (node (lf 22542605918217) (lf 139650057355316) (lf 22542605918217) (lf 22542605918217)) (lf 56630687883331) (lf 1908901)) (node (node (lf 270353) (lf 3342687) (lf 270353) (lf 270353)) (lf 4228259887) (lf 14832771277) (lf 110621361574202983892762670)) (node (node (lf 18143619768341) (lf 1106053) (lf 18143619768341) (lf 18143619768341)) (lf 3825639465) (lf 120960776315028) (lf 140754468700348)) (node (node (lf 14832378013) (lf 17046757502) (lf 14832378013) (lf 14832378013)) (lf 139100906021045) (lf 51133398294557) (lf 3227925))) (node (node (node (lf 1122313) (lf 3391811) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 131954818023496) (lf 128104447402149) (lf 128104447402149)) (lf 44535120437257) (lf 57731273269289)) (node (node (lf 5570256915) (lf 3359083) (lf 5570256915) (lf 5570256915)) (lf 12819226791) (lf 14966989007) (lf 13577312605488242360368)) (node (node (lf 119309428007061) (lf 14228168788) (lf 119309428007061) (lf 119309428007061)) (lf 16711622809) (lf 122060287959238) (lf 140754603065534)) (node (node (lf 10805829787) (lf 14630920282) (lf 10805829787) (lf 10805829787)) (lf 69823216705583) (lf 139103053717709) (lf 3195163))) (node (node (node (lf 630813) (lf 3539273) (lf 630813) (lf 630813)) (node (lf 1400875) (lf 136353804124246) (lf 1400875) (lf 1400875)) (lf 128106595131529) (lf 1117024664621220008)) (node (node (lf 83418980732527781374738436) (lf 3359091) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 797232803100295312) (lf 101553901283135817486237712) (lf 206716307046456)) (node (node (lf 10404224882845128286226) (lf 17046741118) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 94905178124558541550665754) (lf 977398781112287384) (lf 3227907)) (node (node (lf 2214830105) (lf 109961363914776) (lf 2214830105) (lf 2214830105)) (lf 4094107681) (lf 8523603999) (lf 3162407))) (node (node (node (lf 385055) (lf 3539285) (lf 385055) (lf 385055)) (node (lf 3288703013) (lf 16912449642) (lf 3288703013) (lf 3288703013)) (lf 14631403723) (lf 62129856929895)) (node (node (lf 47830433718291) (lf 3391869) (lf 47830433718291) (lf 47830433718291)) (lf 11363464594523139899412) (lf 6107586579) (lf 8389615675)) (node (node (lf 1946378261) (lf 14228185172) (lf 1946378261) (lf 1946378261)) (lf 8389107771) (lf 122610379350219) (lf 3326217)) (node (node (lf 99517413531813) (lf 11275124776) (lf 99517413531813) (lf 99517413531813)) (lf 46734412128323) (lf 1144036915530088654) (lf 3178801))))) (node (node (node (node (node (lf 286727) (lf 3277107) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 139649252048936) (lf 1368103) (lf 1368103)) (lf 13758963909) (lf 6376104017)) (node (node (lf 1433745) (lf 3490135) (lf 1433745) (lf 1433745)) (node (lf 499757) (lf 138555109113976) (lf 499757) (lf 499757)) (lf 630859) (lf 62129856897071)) (node (node (lf 10256777031044682629126) (lf 3539325) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 103366442524836) (lf 46734814781461) (lf 8255266875)) (node (node (lf 6241394717) (lf 835591) (lf 6241394717) (lf 6241394717)) (lf 68723570860061) (lf 122060556427418) (lf 3293453))) (node (node (node (lf 1351813) (lf 3162431) (lf 1351813) (lf 1351813)) (node (lf 57727112224777) (lf 12483084346) (lf 57727112224777) (lf 57727112224777)) (lf 118211393167559) (lf 1612349146718330950)) (node (node (lf 1450129) (lf 3490145) (lf 1450129) (lf 1450129)) (lf 4228243495) (lf 5436465223) (lf 131957436039342)) (node (node (lf 31338296188949) (lf 10200743941) (lf 31338296188949) (lf 31338296188949)) (lf 66524279119897) (lf 52232641470535) (lf 1720444884832075870)) (node (node (lf 2214846491) (lf 12080021521) (lf 2214846491) (lf 2214846491)) (lf 851282596235411612) (lf 6241820701) (lf 3211543))) (node (node (node (lf 110512261243017) (lf 3293509) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222821) (lf 119860995244116) (lf 101716705222821) (lf 101716705222821)) (lf 12101532530700077006856) (lf 13282196226605859799080)) (node (node (lf 84672462880915) (lf 3309933) (lf 84672462880915) (lf 84672462880915)) (lf 3288719401) (lf 14966972615) (lf 1153054011731804336)) (node (node (lf 7969822186296669536392) (lf 835589) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1116994424494424216) (lf 119311441764553) (lf 141304359002353)) (node (node (lf 12819095707) (lf 16107044881) (lf 12819095707) (lf 12819095707)) (lf 17114325179) (lf 1135028616763637916) (lf 3440927))) (node (node (node (lf 1679505) (lf 3342667) (lf 1679505) (lf 1679505)) (node (lf 10994736874783114616866) (lf 131956025983066) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8560262142083443769480) (lf 8389533803)) (node (node (lf 117108525670547) (lf 3252619) (lf 117108525670547) (lf 117108525670547)) (lf 3557187603) (lf 1080978823360118928) (lf 141303956185273)) (node (node (lf 120407060603027) (lf 10200743943) (lf 120407060603027) (lf 120407060603027)) (lf 103916399583387) (lf 1794139) (lf 3350935)) (node (node (lf 2617548835) (lf 10201415704) (lf 2617548835) (lf 2617548835)) (lf 1441185969645944864) (lf 69825364451359) (lf 3408169)))) (node (node (node (node (lf 548899) (lf 3424565) (lf 548899) (lf 548899)) (node (lf 56628003266595) (lf 117659824472116) (lf 56628003266595) (lf 56628003266595)) (lf 1630279) (lf 193520355475536)) (node (node (lf 1695879) (lf 3440987) (lf 1695879) (lf 1695879)) (lf 11879686309) (lf 6241755205) (lf 61030076833871)) (node (node (lf 118208171548823) (lf 3441023) (lf 118208171548823) (lf 118208171548823)) (lf 12819308695) (lf 1531270608053633044) (lf 8389369917)) (node (node (lf 85837127663781805736280084) (lf 16107044871) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8389107757) (lf 1810525) (lf 3244303))) (node (node (node (lf 188423) (lf 3375425) (lf 188423) (lf 188423)) (node (lf 89464347790445215167578120) (lf 138550948364346) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 117661570228358) (lf 1612349146650951718)) (node (node (lf 1812111379) (lf 3408231) (lf 1812111379) (lf 1812111379)) (lf 11879702699) (lf 6375989323) (lf 7584211025)) (node (node (lf 10330428896601853558792) (lf 12080021509) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 66524279021593) (lf 1540282755446358038) (lf 1720444884026638398)) (node (node (lf 2080595991) (lf 13422362641) (lf 2080595991) (lf 2080595991)) (lf 1135011022027194524) (lf 68725718556701) (lf 3375385))) (node (node (node (lf 237585) (lf 3227975) (lf 237585) (lf 237585)) (node (lf 128105521225897) (lf 136353669906516) (lf 128105521225897) (lf 128105521225897)) (lf 119311039013063) (lf 16712016073)) (node (node (lf 29139004465171) (lf 3375473) (lf 29139004465171) (lf 29139004465171)) (lf 62125695672361) (lf 1712209) (lf 1153054011328954544)) (node (node (lf 32437673631771) (lf 16107044869) (lf 32437673631771) (lf 32437673631771)) (lf 34638710399003) (lf 119311441666201) (lf 141304291885296)) (node (node (lf 14966841503) (lf 16912449553) (lf 14966841503) (lf 14966841503)) (lf 17114325151) (lf 6376087631) (lf 3391779))) (node (node (node (lf 1417373) (lf 3162451) (lf 1417373) (lf 1417373)) (node (lf 12483657899) (lf 868454) (lf 12483657899) (lf 12483657899)) (lf 58829174300739) (lf 8389484589)) (node (node (lf 117110136316053) (lf 3449251) (lf 117110136316053) (lf 117110136316053)) (lf 1482805) (lf 6107603027) (lf 140754200363192)) (node (node (lf 120409073901723) (lf 12080021511) (lf 120409073901723) (lf 120409073901723)) (lf 855787295844155546) (lf 52232909905995) (lf 3514795)) (node (node (lf 3422871587) (lf 139648178307096) (lf 3422871587) (lf 3422871587)) (lf 5033730115) (lf 122610245099727) (lf 3522857)))) (node (node (node (node (lf 9798992004) (lf 3178809) (lf 9798992004) (lf 9798992004)) (node (lf 95668787273862) (lf 131953475846196) (lf 95668787273862) (lf 95668787273862)) (lf 56630151028807) (lf 193520355377184)) (node (node (lf 927837191354318982) (lf 3211615) (lf 927837191354318982) (lf 927837191354318982)) (lf 1433647) (lf 13758980293) (lf 69826438291535)) (node (node (lf 14429708439) (lf 57349) (lf 14429708439) (lf 14429708439)) (lf 104465954029718) (lf 121510599237781) (lf 17181941948)) (node (node (lf 14832345243) (lf 16912449543) (lf 14832345243) (lf 14832345243)) (lf 95509714816837451367415836) (lf 6241869853) (lf 3522835))) (node (node (node (lf 1237127) (lf 3506497) (lf 1237127) (lf 1237127)) (node (lf 97318121824421) (lf 119860189937736) (lf 97318121824421) (lf 97318121824421)) (lf 57729796874311) (lf 62129454243881)) (node (node (lf 3422740499) (lf 3539303) (lf 3422740499) (lf 3422740499)) (lf 11745452199) (lf 7449862223) (lf 7584161841)) (node (node (lf 119307280507029) (lf 13422362629) (lf 119307280507029) (lf 119307280507029)) (lf 16711622837) (lf 122610110881991) (lf 141304358756543)) (node (node (lf 6375596055) (lf 14362001425) (lf 6375596055) (lf 6375596055)) (lf 8523341883) (lf 121510733455517) (lf 3490073))) (node (node (node (lf 368645) (lf 3424585) (lf 368645) (lf 368645)) (node (lf 8560118005452542083208) (lf 14362132566) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 119311039013061) (lf 136905372803241)) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (lf 132503030849709) (lf 5436448841) (lf 203417839091762)) (node (node (lf 32437673615379) (lf 16912449541) (lf 32437673615379) (lf 32437673615379)) (lf 34638576115739) (lf 136903762026649) (lf 3187075)) (node (node (lf 2214846489) (lf 92369177608216) (lf 2214846489) (lf 2214846489)) (lf 4228358177) (lf 8523604055) (lf 3195173))) (node (node (node (lf 253969) (lf 3424597) (lf 253969) (lf 253969)) (node (lf 3020251173) (lf 17046683750) (lf 3020251173) (lf 3020251173)) (lf 12175328513094859710530) (lf 1639378441197944876)) (node (node (lf 7822230220957683957892) (lf 3187075) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464596172608782372) (lf 5839151171) (lf 8523849851)) (node (node (lf 981886983952629915) (lf 13422362631) (lf 981886983952629915) (lf 981886983952629915)) (lf 4094124085) (lf 104576584825608357357961242) (lf 3211529)) (node (node (lf 29140078338083) (lf 116559507521576) (lf 29140078338083) (lf 29140078338083)) (lf 11880072519325024026691) (lf 140202699612319) (lf 3260715)))) (node (node (node (node (lf 303109) (lf 3440955) (lf 303109) (lf 303109)) (node (lf 26940786663433) (lf 109963645616186) (lf 26940786663433) (lf 26940786663433)) (lf 56630687948871) (lf 1613989)) (node (node (lf 401425) (lf 3375457) (lf 401425) (lf 401425)) (lf 7449485359) (lf 14832738501) (lf 140203907735759)) (node (node (lf 13745439023113) (lf 139269) (lf 13745439023113) (lf 13745439023113)) (lf 3825639449) (lf 118761551593620) (lf 2089087)) (node (node (lf 12684861589) (lf 10200743953) (lf 12684861589) (lf 12684861589)) (lf 139100906021037) (lf 68725718605901) (lf 3277077))) (node (node (node (lf 40134926082057) (lf 3490115) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222823) (lf 136352864600136) (lf 101716705222823) (lf 101716705222823)) (lf 12101532530700077023300) (lf 66528037642313)) (node (node (lf 82814444134824463330082835) (lf 3391851) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040452263) (lf 16040730831) (lf 141303419363561)) (node (node (lf 119309428072601) (lf 14362001413) (lf 119309428072601) (lf 119309428072601)) (lf 101716973658265) (lf 122060287959190) (lf 140754602934462)) (node (node (lf 10805829783) (lf 835601) (lf 10805829783) (lf 10805829783)) (lf 69823216705567) (lf 139103053717661) (lf 3244315))) (node (node (node (lf 630829) (lf 3162443) (lf 630829) (lf 630829)) (node (lf 58827831877675) (lf 138552827412566) (lf 58827831877675) (lf 58827831877675)) (lf 8560262142083443769540) (lf 7449960523)) (node (node (lf 83418980840616371454885892) (lf 3391859) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1080961229026328720) (lf 132505178595533) (lf 25233924152)) (node (node (lf 10404368998033204142098) (lf 139271) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 94905178124558541550600218) (lf 1117012018962530456) (lf 3252619)) (node (node (lf 270365) (lf 116558433779736) (lf 270365) (lf 270365)) (lf 4094042145) (lf 52232909938767) (lf 3211559))) (node (node (node (lf 647199) (lf 3359063) (lf 647199) (lf 647199)) (node (lf 4094042157) (lf 17046683754) (lf 4094042157) (lf 4094042157)) (lf 14631420107) (lf 69826572574827)) (node (node (lf 47830836387863) (lf 3416479) (lf 47830836387863) (lf 47830836387863)) (lf 11363464596172608667668) (lf 102157552558725185994768402) (lf 8523833451)) (node (node (lf 4093878299) (lf 14362001415) (lf 4093878299) (lf 4093878299)) (lf 33539064504365) (lf 122610379350171) (lf 3178765)) (node (node (lf 11611218085) (lf 11275157544) (lf 11611218085) (lf 11611218085)) (lf 46734412161093) (lf 1004422578034032798) (lf 3211569))))))
set_option maxRecDepth 524288 in
private def p2438848 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x804593830b033e0eb4148825b08b618825a4c055123e000448b882f113e0f9c16580830f1a1d6c3de815f0b9a2f1a599c0fb035e078457c8b7d16922cca5f4c32317cf24ac5f2c6510ddd2cce18d802100360ca449586ef128e18c432d8657126e253c20c86831666110a5f1c55317c3193c3794b4996fa0c7c194892f12562bcc5ef8947040e24bc18d8909121e1dcc3b5882f113e22c45c983e71692255c3a5894f0bae1a0c30b86bb0c512d264a3820716912f765bd893a96931c2c487876b116224243b9889f0e3e0154000874f0bae195c3098b310b4a165449d815f0aa61ef449b875b08321e345a44059921e1dac45889090ee6227c417805900aa247c00089171266057458687bb0f7a128c3ab875b10d21e340418bdd07ce0b2c2eb861709ba10645a44bdd925e0c6c5c9c375164d2df608d801d003604cc3d787b30f6a1dcc3b5876d121220cc3f5885917262ddc4978bd117ba2f844ad4b778042006c5798337040e1bbc3188b7d16ee24da5f0c525029a0dd4565893306fa0ddc4ab892f15e60cdc5e18719040e1bbc184851716fa15725eec01b003a04cc3d7877312121ecc3b5883317ba0fa25efc5d70e552e4e0a683e507d22f744ad874512ae2e4c1be83c712652f7602a891f0002245c39587290bd2178414f8b9097b7193c3764af983c22be45ecc32d003a006c5da4af980aa06bc0008917020e1e9c3ad87bd02ba078407d895315f20ec41a78b6d125e0c7c5e84bd78e4e2f56594889e97a3007c00e801b02660bfc5a3cbbb0f612c1639e8b470e7d2be64a98055035e000448b81070f4e1d6c3de815f02ba24fc0f080fb15f22c145e84bd3857a025a5e8c31b0042007418f8329125e24ac5e186ef0a92153432b893b126e253c2c88bcf8a26136c5e6c877179718645e4c76b11452c1657c8021003a0c7c194892f12562db4582895b0e8a1cdc4ab8ae506fa165449d8513178b21ec388876f12092c16010801d160a24ec2e885910e56144c55ecabd12112be6010801d003604cc3d887b30ed21dac40688751066228c585892f15e62db415e8bc51786152457c893a978f16543094bc586920f941be89570e8a256c1e881cf0ba22b94309859112752f0e19b86f097832eec4184bbd8f6e1dbc5de4bbf8bb6185c255c4ab0e4d2df600f801b0c62196c5be4bbd91e61b7a5ddc8ff10192e7e5cf87269773136c4a74bb78c721b825dac6df02662ece4798bb191521eda5d7c6af0c312c16010801b0a922b9459885410b9618c432d840f0e5624dc5828912975b2a543418b2c9693247c48b8b490c5d2eae575889e97532e6436e4ba78caa1bb25d2c68d0c5d2e8e202851a97431dac4764b9f96562a525cec7fd173723dc3dd4b9991da23bc4194b978cb62cc25cac72b096e1ca25c9c37506fa2dca5c8c08302be1e345c7c8f90f792c4602a800116212e3636f8b2b0e552e2e29684b50e4d2e263448726970b2e144ad4b878dfa1bdc49983c712b52e1637f894a97070cec115892a97030e741b64b7f86760c4a5bec23112552dee010801d16e12de61ba871696ef110c20c894696eb102c03a4b7386da24ca5b8c4ed0a1d2dbe287893a96db0cdc1894b6b86fa1c425b4c76d0fd52d9e2d2851296cb2d7c36f4b63898211ea5b0c6e116bf1c445aec8eb16b723fc47e4b598a921bca5abc5490de12d2634b8b4896ab008400e8af896a7172c3954b518ba21caa57acaf504612d3e1ce8716969b2d1417b4b4b86760c525a4c699010520563b88814968f17ec350809696872d0c43a4b45901a2d0e3b48b4191d61b7a59fc33306292cf63b7887a967721ec59cc8a910252cde47f8874966b1a0c2238b338e522ca44294b3186821bca597c4090c412cb63948b2b91d22ca64858908964f08041834b258dc62c8e3138b2195d623a258fc8ed11de234a58ec5f10a892c6e2ca87109633105c3134b1790b2235c4784b1592661bf44ab4b1392121dcc109c8e90dbd000e48f8003122e020c109878f0fc3239c3f04b1182ba1c240af4b0f86b6206e3b9881a961b248448c83c50786025a585c2e31613007c00e82fa95eb2bd43f54b07881211a2582c44316071dbc42d4b018aa61bb257fc41f0a5a12dc3134afd910623bc487484f91ce213a46ec77311ba1b5a2efc4f50bbe107c2964afb881e189a57cc4ef0a1d2bde2a3854095eb1db447886e095a32b444064af3866e0c52578c41f0d1e189a577c7c10fef232c3fb4aed85c60e0c17b4aeb921622b2574c49f00e92b9e07783430e260c22572c5490a7d2b8e2648ae2917b242c45e4ae38582025a570c7490e752b7e063801695bb22b448587e495b713142c14ad984d60dba56bc3cb0792025a56ac3f90a152b4e34f87470e752b4647f88ea959f235c4594acd81921432565c3c706d92b260d1836c958f05c42c34ac58a5e1434561cabd10fd2b061e38742957f03442864abd8ee621ca55dc77310fe14b255cc6310dd92ade314820706312ad62dc807495671e34558c0610eb61e02557c67d0c512ab63ab80d115571d540084aa9802201843aa8aa791ee1dfa552c773083222b43134aa38022020c3ac88f90f192a863c68082953f03240634a9d8ed6240254dc8dd121623a254cc33902912a5e0888540952b18cc36e4a9381de147a548c6330db52a3e5098633142d2a3652486331499) (ReplayFast.packedGroup 6 0x51c291845d0099300e00189270686008400d8c0312b61d143a48957129e1bcc2ab8559127624dc5bd85a509b621d43b4885511421104295860e9807000c493834301f62fe43798c018aae24ec5bd8abd17bd2ffe00f801b0c6e2ff259ac30905260c2a0a2c93f0006249c1a185510de618c437880fb1242007c00d8b3512b61d143a4814512ae253c49d822b10ea1da43f3865112562ff61698234966b24fc00189270686154437886f301f62db41d8864f126e2ff43a5894f166a251a5fec71f17e319243a74145868615440778ae5028a14742fd819d03c52fa60e9814890531e444658828978f081c3164b8787461c5a5bbc63316cf10643134b4982e2031a3cac5b50e351d9e346894a8007000c4a9832d003a006c5de8b48895712a4255423d8042006c31f8b7c8457008400e8b668247020c3b38794800703ec115800302462ddc497823d06362fa211ecb77125e1b4c00f801d003608f25bbc123178e007400d8bf10fd71fac42c8b7682471b4c00f801d0036048c497831f047b0bec5fe880c82472db45c389570e8a2e12001c0fb0456000c091823d178d2fce1c1835c847b08f418f892e96a7136c30b423d847a2db457982070636046c194892b128e0ec45a989570e961d144a7895b17be2cd448489370ee6154c4398bdc96a70ec43728921123200645a9893306fa2f1449d8553009624dc20c8bf30ee622b44848bdf12b618ac3a48635129d2fce4178bcf87ce0b145c1c20104b52d4e1d883c712b62f7c484890f0ee61dac43988b116f624ec2a9893708322e944a5423d86361bcc328832912550156456890b10a5000e07d822b00aa03fc00181e10042007400d81330f5e1ec43da87730ed21db444588750fd621645bb892f17a208f41ba89570e32163c289893b0b6a250c27a85cd0aed0f56010801b0fca1fb43b9876f1212216c395852b088508f61c68bd08007000c37481e10036007409987b30ed620cc3d7877312120c4c1d883e517be256c3a283c712ae0df4499400383c2006c00e81330f6a1db43f587b30ed6228c41987af0ee6242400f823d125e2f441c689570e961d144a7895b0bae1cac30b872707620ee41ea84d50d060c4c0018b82847b007c00d8b6d15e60cdc1d882070de60f94318837504620c1c11e892a845703ec49f822b17e6048c5e38bf316a615242a6893b126e2f3c5c24bfd8ed21ec45a44bf38da61b4448c8021003e007400d801903c204cc3d887b30ed21dac406887511460bec287892f1276152457285cb0c26163c28e80e9002d08ae49f80fb0456048c5f98bc697f70c6c3784bf3863e2fcc4978bf987622db25f9cb530a9224ec2a68937179e256c372831b063e0ca4497892b15e62fcc4a34bcf804200743a2874912ae253c2d28bce979b2f342894bf790ea23fc4504bf38042007459a894f0e96255c2d2851310e621d443b87730ed21dac48488a112021ca430c87110cf6133c1ba86c9046e0c1a59ac0210036136c31a8b3496a7248448c831f065224bc4958b6d15e608542a0853f098e073c04b422b927e03ec1158b530a9224ec5f983b10042007c00e801b03c204cc3d88b6d0ed224bc5fac80d10ea0bec36a850e97e715245f94b5381f624fc1158b5297e724ec010801d0036078409987b10f661da43b588751066144c1f2858f0b4a0dd438c895696a7007400d8b5317e31db43da8b4896a71bb43188541081e008400d885908862f6c49b422b81f62d4c11586e90ebf0ec4189422b927e03ec010801d003608ac4ad874512ae078409987b10f661da43b5887511461d7c5728b6712751d7e2e585f10c2616544a1422b96a606d41d8893f01f6247c00089170772041c5b683130f520c64497833b0ebe081c495878f0456020c3b987bb1212251c5f7c6970e4d2d4e49f80fb0042007400d8b530a92153449d893703c204cc3d887b30f6a1da43b5876d10ea228c42c85130b4a255c3a5894f09b6185c22085cb081e15125a9c021003a006c5a9895b0e8a1d244ab894f03c204cc3d987b50ed61db4419885907d20f94169838d125624bc5988b970c622f6649b8b7d89b6111a5a9c93f01f62d4a5b9c3370de52d4e00e801b03c204cc3d7877312122d4c29f4b4983c204ca599c4090a352c561ce871a962305c41b94af98c621b3a3f7c7710fdd1fa632586c88f7b23bc3f447bb8b9614fa115c01f003a006c3f2880b04560f5417f475b85fe0d5654e871080b32f0417f405581f6007400d81af03c22be43ad80551666254a02acb110f761d5c4118055063e0ca45e3892f12562bcc5b68207128e01644ad83c70e8a2c5202cc3b10e061bdc02c89570e96253c34185d70e5d01560a686d300ae015400f801d003604cc3d887b30ed21dac406883305f624bc5b683b107ca0dd41aa8933072e2b2c37b895a8eb706bc57c8b110f7a1d6c3d38001122e041a57cc1e115f22f644a94b33865a2ed257cc1e101f62be41d88b6d166624ba54eca9d101d2cce1d8814d063e2f441ba834f16e52be657c81e1035e03ec5be8b3312b62d245e34be78ca224aa5e3c31b06522f9a5a4cb7d0636248448c87450e92255c4a7831f065224bc4958af316da081c10a83cf078e251c04b893309460df45a48773115a19445988bc7178a24ec2a9893717db10643154bc58b4a2f145bd4beb953a21da5e3c635126e)) (q (ReplayFast.packedGroup 6 0x14bc43f877310e623a428583f9193a04244d08ca7195226c41858201134a0cbc6504ca98152028c0448965085e1182653c0a901460c6c19986e1134a18c432284691361327605280a3010a259464e8118994b03ec4dc80c9158b13b45624ca38fd623a2650c6450dc1327e06480d7061226a20a2c145110d327619a814a993703ec5b64c9989da142a64bc4db192b17343074c938cfe1c9a648c40f08c5323e2da8582991b0dd438d4c8b86821bba644c4ed0a19321e0eb8616990b2d9c4e04a9b8dae2a6c3704c8180ce018c6404c8383c22d4a640c5170b8531fe23d858c98fb0edc5a84c7b8e8e1c5a63cc7470e2931de19686e0907324541f287718ee220e263ac68d0c4d31ce1ba80c906360c0c17f89a898e3175c3934c6f866e0c1a636c6310db531ae346862898d30c6c36f4c678b1e1482632c21b07c5318e27b875698c303bc1854c5f8b96184a62ec58f0e35316e2c783f90a41316627884f31551315e064830a98ab242c3d74c5392c2248404c80cd01aa2aa2628c7450e29313e2da8714989b076c069812c989700443ef875991f21d62624c1df15672acc0414aa780c22a9c3ee4c47850609f41f54c4580aa10fa621c665090e11d2620c8ad187f1dcc47486da987b034c17c4b7181ae2dc261dc1e10c2d30e61bb83e4986f081c3144c3586420b8c1bb82f698671d1c365477f8efe0182618c5f1137130be31389c09557172c2e88aaa985b18cc36489c896cb0e341908b6498572d7436f4c298cce2722613c4ed184b035c2864c23864e1b7a555c58313791d5e3ab8aaa984310642964c1f8db6035c4798b3d0a1930761c687109837035c17c4c1988c626c242fc25f04c615dc2b9815502b611cc2368aa88e5b0edc39643ab91ee217a1d4c3ab00de0ea260bc49f0819305601b803b0a8a2602609c323181b00fc0994c0b94c215245294c038b1a160c2a280c50b7605ca227c53f089e151255ac5bb15692f665ec880c9803152c2a04bff8dfe1c9a5fdc55515252fd6103823097cf1c043954bdd86421b7a5e2c7691773228430949199232006400b4b85921e2df65d086da8edf235c42c475b965a1b6a291c5cd0c25091659b88ea845f21ec0a2c6dd0ede23ca000c003124e254c000831b028a1bbc3ad86f0828b254c000822f125e0c744958651028908be4a980010636000c49380fb1242246400c822f0dca193c5b686511771000600089530006249c12285230eb62dbe19e86f0961b0d0c37845238da61b44010801f003a245c49782fb10261dbc376887b0a45245e1a186ee848b254c00086d3003e00740a28245125e0bec48b880c848b254c0008145161a1b9c37286d10006249c07d89211232008400e80190c9e143c49d80ef028e01341228af2961b21d448bc7690fce19244a78651128e2ffc4954145828a08ba291c55716dd08be4a980010de62e1400086d100420074001892712a6155c49d850f10ea1da442a8551127e156449b801b0e8a1d244ab894f0a46136c2958440828b302c4a9400192a605140008003124e08bc3ad8bfa90b718ac40bc20706291d6e31880210036155c2ac8551127624dc49f8b0d16f508be18d86ee800305144a98001045e0c745f3422f8636000c493822f127e1bcc2ab85590eb624ec49b88750ed2228440b89570e961d144a7895b09b630042eb83d90c2d205e1c68bc487ab2ca447d422f8006249c082c5510de50006497814512a6000418d83d50dca18c4001892701f6248448c801f003600645b68af3040e04144a7865112560b4c11787e70ed221d4327804d028e03bc5ee41058cae2fd2000c953028a0c6c49783d50c62000c07d801f0036000448b810516da2bcc3d282070eae205c198821917ea253c169822f0fda1dbc42d864f126e253c010801b16f92fd63728003124e03ec4908919003219545dcc04d0292051c0cc81c103c50f5600189270de61544601893e828b254c0a28003124e0f5449f833d0042006c37786310de215643ad8937161b21d43b488551772111a3adc55717b90f5600189270aa2302c378414592a62c340a2892f0006249c00f801d07aa155c2ac893b126e2dec5fa8c0d10f61da44ab876f11421d2c3a28813129e256c17f84db1802175c1eb861687ab302c0a2892f0eb624ec60689570e8a0f54379475b9816051449786f30eb61d141eac3d512b530463b9890917bd0f5631880fb003e006c18983150762081c328864f125624dc1ea82308eb7255c1c6875b0b1e303e30d851a97b323fc3f34b0d92a605144978003124e03ec49f855118162c3449d8bd9181a255a5eccb0d12762fd43b488550042006c3a586f3129e18c43278bd897eb008400f801d17e930361c685a50eb52c36010801b15ca1504379840f098e18c43278937088621543b4880d16192ee63248bb8961b2c2c4998b0d06251d6e00f801d0eb5302e001833d124d30262eb8bdf180f2bf42964c0591de220a573cac30a591fae485887e8a47155c2ac893b126e2dec2d284db10ee11765e4860e828b05140018927068603ec22e86f10aae24ec5bd88790eda1faa22ec1450006249c1a180fb1242246400c8c030dca11744ad8b6d079e1944327804d0292051c0cc81e288bb051460180fb17f21c7c3728003124e0d0c07d8921123200645ef89090ee621cc5bd864912761d3c0778ae70ca2) (ReplayFast.packedGroup 6 0x34943a386e3139223b426d81e117951ede69289a101f61cec33d81e10dc623c447688f311ae23bc45488b311461edc3138619087204c2693c1e10c2633365e486e298c326e427a85cd137203ec297887f1216227c4748c61199a15542ab89b1139a1b8c692c6391381318644f8ccd063623a42ab89cd17ba0cac4d489a504023182691c6191a4322a44534769878e1da2688c08700ca09b23b4c7691a21347e4758a948ed31c4c03280630ed20eba689c17118fd2e0e04480870d4d1da638989d106ea1b342c787431a2627343a986bf138a1be438888fd0ed223ac63480a70146021c4b283111706085a689c089010e1d243534d11810e0194659c26d06d5327618e82f896d71b44297445d89b611744414ac5865a32cc4d0810901de3272366cd1313a21b343b9cd0113911dae37e8b6a8d9b172c6898d110d9a1d244e6858f0ed632c44d08085011217fc2bf8ac50e661cdc3b989d100ca018c18d83350dbe26a41d788eb15961da44d688fd1a3b1bf460e477393a226e465889a100ca018c68c88e911d61dcc3b4887f11fa34744d483af183a2b2c37e89ac9a3b03bc189830901f60dd429786d10e21346605480a718da1b22366c76b13722b142e5858f1a32273432480a9014e1bb437786cd0aae154c19d867b134226c44d289c103c2106431e86131756189a68cc0a9014e335c33d89c11a321b3a68dc3c70e7934663188c6d11d21dcc45686270832345268bc7eb113d345632589b09a271dac5628089010a16d42ff4d118ed6343e04480850c09343634187269a1733143164d09871a32ea683c9090edb242c467476b958a1dac4e68ceb0ed932ee1ea87108edb1db43b586df13991db668389c90eda32ec4e8876b13aa1bdc2e580a9014e23a43b989090e4e19ec3a686ca9a0f1db465d8d059a022742681c6830c6633f65c287268ed71db44ea8cbb13a22b142e5858f0a9233cc4d08cfd0de61bc43b5874e9a03199c4e24cff8c3a0c1a3b5c6f70cae19544d289b1007e0ca40f08613113e228445187730ed21dac48488fd0f661cac388813107620e3407d8b6d135133f63b689d51976274437b85cb0b1e0224042806500c60cdc1d789a9071a1c4447d877312121cac1d883b7135a180c2bf836c99f7184c3888cf996b62282679c0a501460444671c33d029132ee5628089010a16d4301476d99c6272403180670be2171c56285cb0b1e1db44e68cd11362151c67980a5014632c465d4cf3958a163c2e58ce31392018c03385f10b8e1db44e68cd11362151c05480a3063633cc31886dd11d21dcc4568cf90812118267cc631139233de20789c1138a33d633e862699e72b1405480a30a8e2c1a3b6c7450a921bc466387450a921bb44e485cb1382193c4d884db0c620b4c67988d50eda22943074cdd87621cf2406c8a111461da43b5880d10ae0bec22380c919b933ce35e867d138933c6074830c99df021c042896500ca018c492826d002e03a408a80c702ee0f1c676c39d06d533ae05280a306360cb44d081110a960522671c06300ce17c42e38ac50b96163c05480a70e8e1b3c365867b19c62702674c1111801338e6718cb11342152c65889a10c621b6c4748773115a189c2078a9699cf0f5c3094ce583c2268266ec3f90a3d335e05480a70d952b160338063158a335c2f885c299af2b7c2e58cd719ba2722671c64913992c362a88b0c99bb27144ea86ff19ba1c9c34689c099c302a405386c899bb02a405389090ee623a466e89cd19bf1d2c32486ce99bb1b6c31880a9014e02240438cdb8d521b2266bcac513aa172c2c78cd51362335c4e689c5192624243b988e91522270266cc67b0e4d335e4ea85cb0a9a27044e286830dfe1c9c487876b1162193c05480a308ce1bcc207833b0c4e18dc4d24cd59992227c3b9890919a72714649c6ff1925334631f8cc917921b6a667c54d0de5333665089a09997035c17d4cc989b6183a663c33b134933164878cc391de22c2660c0d716872d0c2864cbf8d06270265ec111134132ee4d08cb98222052265bc32d0dbd32d603189250222045407a4adf80ce018c2e44ac5810a02242ff857f158a172c2c78ade994f04f409c80c6978b220447f88de95bf2b7c4e689b5137213b40448965124a27042178017178a26c42ae84190a5a21fc3b988731912032408480c6978b02a405185590c9e268423181e107f2142c43acbc510e92b7e4da89b9014e028c56f8bdd0dbe1b6c4d4831b065618c46534adf89da259449288e911d61dcc3b4887f10ea14bc64480fb01922b7a659c0a501460c6c19681491341329e5c189a4958b26d44dc8ca7139a2b142e5858f014a028c65889a10292050c18d80c90dbe09146444cb1865a078436f861317932f244764ca7811202140338063194e18143a285c8994f329c3784caf86ea1c42573cae7191132b61698232994f26e42e5858f0112021403380630c0a17243a28ca7178626a2655c87f0ee6227c3094ca7936a329419e89a0994b035c64488750ed22284650c1e10c252b164dc89b50b96163c044808500ce018c07d86050b922b144e68745194a1bc44d48ca70636268406b8c8910ea07843b487b102592b164dc80fb09da2b1429780c910fe32843b989a9195323a45ee4ca7814a028c031892502120cf407b814a994b32946508bc31399328607d89b909da))) (q (q (ReplayFast.packedGroup 6 0x172466c8ae49ac305cc63f4ce18c921bca562c8ef10ad1da64dc8ce10ed22b1436c874c958b1da456289c90152029c04380890d521b2a6acc1850c2533864dc86cd1ab2151429f8965011233842a7842899c32b144e48769028a16d436c80870112159422886a919c135664dc8cd9924a259466c48b3959e189a3b4cac51392051436680850112019c3b487471a521cfc39d89c10cf61b6c47888d71166189c20783c708f6300a3b4c1450d9a018c04480670b92356436d88f111ae22cc3b4867b1382189c20785451abf356c6aec92512ca005a6adc0c518fd1da636689d100c6019c2e48d590db623ac47f88fd0b1e1cec3b587689ab3270431c89b10a8e10da65fccbf1aaf1bfc3944ac5958a1b342c789c1152223c447688d711de22cc41988a3138218cc49289651aae33642a24d5793822594044840f0a7618ac3138429040e153c18a831913420c6c1d881e10c321acc1f44b17962e10fa67bc6d118391da63b489ac958b1b3456286db11e2235c4598cf70a7933f63808cfc9aab10646a9c52d0c4e354656788849a9f10bc2334d4d96561c9a6a5cbcb0e55352669b88349a8f270434689c49a8733143934d4197421b8a0a2c06300ce05142e34cd78ed62d7436e4b3991fe23f460e44378c6218e421b48b186ea2d7a42cc8ef110614b221bcb071361051621b89bd0d9a2ce442c89cd11621c4c0a289c919c2192c32687470c6227044d889a513aa174419587010dc623b447488ef1216243c43f872b19ae26e465ec4f518412f2e59586dc958b18cc4e04145958a26c442c89cd086e26f436680a90146018c492896500ce170c2048b0708c218c4329840f134a0cac5e589b909ea17340a2852c9797102429f851f0182005a562c859139a22c421b89bd0d9a018c033858f1a82170c5628ceb0a7e2f2c65e4d4190b21aac3a888b099af0ec40428063076e26b41b68175018a14fa458c859139a2ce421b89bd0d9a018c033858f0b86335c4e488b1160e26c439d89d50ba23342583c0a901462c1a458c63113821cec4ea86830152028c38085d10e4e243c48488ef121622c444f8cc91362102457d846090b32ce44de86cd190a27244e2870510b218c43278651136227044d2867d09b6350c39d89c90c9e26c426d8651134a18c46a04d4585a61af26a1c7451a8327542e887271a7f0b4c69ec9111a771af469bc8d711a921664e28c85139210dc4de86cd00c6019c2c786ed0e8a27542e185d110b210244b28089138210a429e8c931a6e26e242cc6ed0e8a321405480a312ca022423489b1085214f442c89b89a7318d45b34d37921e0fe420488ef1362215c31a8d358832136c21f4b3996722e0a697c63f1a4b1b6c57cc2450a152b1669289b909ea173457c86e317ba2b144d44d2d8832332466fcd170a59321605480a719bd2ce633d84370d9a02a4053808700c6022403389c10d521d1c36785c30c621924325864d139a26c44d28b3913520c9437088f111ae22cc6428627137233be207853c967302a405387470d9e19244e6864b136219344d2863106561b8c47888d71166321467789b890f721ec59c82f89a570edc3944cd9822a005a66ac8eb0dc133363418419180e1c9a663c20106151e3e3c78082990b19ec6424c81883214c23dbcb230db518465ae86da886f26f436680a50146018c033858f0b86171c64087b70c2205042a585550aae0c6c4dc89b1139a13d42e6843713aa34943708af991da23bc4518cc913921d1c57c873a886f155c4e6854b137217342aa89b10236163c6958437139230e631f8ccd199110de380858f09ea173421b8bdf036a1c9c155867b12c2026467086310dc623ac47488ff1216223443f85730aee14b425680b5185f020c3c888cb0f56040a21bc90f121223bc485888311da227c29686e3086e183a308c7b70d9a163c4d08c2f139a154c2a489b1137213d42e6861113aa1c0442c874b0152029c4e084190a5a221c45489130d9633644ea485993aa173466a89c88c2315244dc855313621d1439d873f15f2272426d8cc70c221bbc4e084190a5a221446b8859088a00fc32889a48c230c6c2a989b109b60ec40f08611114e22a41e38337106e26b461c89a8998f154c4d886310c86331c3774af98cf602a405389c1083214b444288d711662be43134d298152029c57c4c2f934214542c78c2f139234d46948547137213d42e68d2d11de34ba69ac8ed1a6a23bc4dc88a30a8e26c4698c4db1a33078430c4c2f9a3227544d086cd0b1e1d1c69888f111ae22cc69a89b90a8e26c42a2873b1a4a103c33d8c2e9a6b23b447788a31a6717346504d318e8e02a40538d290c961b3a694c6d91362158c6928ceb0dc534664d085150b1e174469485471362328445388a9122617443808d3111de23b42c787270cf6346466889c89a63163c697c8a3194134a62e886d9134226e42b184f51a5a23bc4518d289a5b02a4051888311da14b42078c6d08c534a62e88ca08f6f03ec3db89d51a5234ae38085d10b1e152c2aa8557137226c44e684f50a5e21fc443890b1152227c47489131992184c5ef8727139219ec670863107b21b8a694c7b713aa174407d858f134234a44dc84f50a5e21fc485889f194134a64d0858f0a9232c44e64c6197aa184a3dbc6cd0b1e31842a3854b0a9226c44d089cd19d62f2c3db89c09797) (ReplayFast.packedGroup 6 0x63a05fc83b017d201641d88208f7320ec3dc47cd91521f323c9c8a90f25200e45488908ff722a444341f191ae07c236bc8e50dad1f4e47086d68fa3238c36b44ff90de13fa3e7c87109fd0fde41e83f68f9b20fc1fb42ed900e0bb23e5c80305d91f2640282ec8f8f202417642ad8ff60ab20f8c7d103e11f163e781f08f871f4c0f847978f9a07c20ddc7cb03751e4e3e481ba8f231f140dd47898f8e06ea0c7c7c3031d02fe3cb80be81071e4c04147858f22020a030c78900c11e0e3c180608ecb1e1403040118eca00423b1c76300211d863b080108ebb1d74008485f8e0e217a626c31f18991cb6381872c96ef19f45bb46f5868a1bd26d1c3451b4534a63a38d2885ab027c16a40dd803a037206fc01d01bd07ee00f81fa820f00bc0834103805e040a108c031042110860198420884b00cc21244238066108a200c0210801100e01084028087006c02140418036010226ec0a109b9011600d804481b7007406d4ddb8dee1ca26ecc64f199d33ce2a88cf2982f00a460b44e9815213a2217c03b085d10ae01d842a885b00ec2164429807610a2026c035009913ae05484ea89cb02a427244e78152139a079c02501e503d601280f481ef009407b42dd814e0b72170c0a705c1079605281e4809300d4024404b806a012a571c03b15c5046601b8118881b00a420640f9804a03e216fc0a705bd078e05281e2842f00e410b4205804e08126ebc49708f51d5600881fb0eaa23dc3ea4dd583c20c7c1f24dd3834617246e8c073075d237e47f88de9b9f1b1c25f86ce9b9b22b45264dcb97421b7a6e4c1ff04b5371e5898c70901f23bc40748bf8bc2291a3c6c8ff117d1e0637b8dc10d26020c3c688f90f0219bc33680609b8b07241b6478b8f16020a6e1c445088e0fb42014dc18b560e543884dbf8bba1caa6dec0d3072a0be26cbcd970c4136ee0c582f89b73317430c478780c2226c3c34db78b2a291a6dac61711ab235446b88a49b671c446d8cb5b1101215e4778857088936be3338a50905320a404147598eb20042423c89b108d2dae5b586169b5b103c3938dab8b961512422c8e7108936a6435884391f2210a6d3c65b0ddd1bd632d85590de9369662e86129b47011c2ac81489b43163c3094d9f90fe1b6a6cec2b706e5366e20386209b331a343934cfd8ba233f26cbc1f305ed36560f982529b2717c43a14d9183a6185a0e8c16f03a122b63338a4a8edb1db44564d8f8ca21bca6c6c65b199d362e32d86f29b1313843644d8789ea291a5b5c4cf08cd23b627186c890ff23a4485887f11da23bc4878b6b0e4d3616041878b0ee9212e47b884a9b07072c0e78ae49b0318e420c86db194614ca6acc901114616ac6ac87109aff17ac3954d7d857609b25a6c6d3169935ee2df85bd00e935e62c8824d8ba232c2125c24d049611a26bbc5d50c2e129c2964d7580e201cc1d34d71839e0f426b7c6dd19b32c843154c9f86160c1c0cf80f4960b0df45144ad795ae2c1401b803915e625c260ac65719152c166b88c9f0e922c1460a82b30d421d2464f8d71174e336436548df91be1b5a6b4c4330c1d305664f8d711ad12b5e6b88749193e149456b85f10e7e1cec60a86a11ad30f3c04b4ad785de1d245d38ad7123a192437786ed0e2a31ec2a481a3182e35a41cf85c31ace127410282470d9d2b5e6b88c9f0e922c146b88c9f15ae35ba5e9c03917a535ce35083c90e7935c62fc8ad29adf1d245d38d6918f535b601280290a3d2e9e2a68ba69ad7071c63f4d6998f21d246b4806b052619246b386ed0a2a305a6b4cc7903460bbc1d34d678c9218826b2c291074d353e15986c6968f2d1c17c4d0585661b2a66fc5490a393366272849d0e29327e292876918f132164ca8096987f072c2a2478b91ee1e2a5fcca690aa628da5e2c6d7178a14b24b2c02500521482484c7530e7523f661f887e914f0b8c17b4883878e0c6243bc87711fa1da40a288a70b6a26d427689c10a4a02a405189650112163c66c89b10832220c4ea8c9f0bae337a441c8fd114e1b3404380890d4e2b7a43bc58f0d9a1da445381450b6a26d447e89c909da27040438089138a1a9c33e8adf13aa1bfc2eb8727121e2424477890b10ee220c44f852f193e184c4d88559134204746444adf8e8a1cea47ecc85114f34144e48adf0ed227042c78d4f0aae154c4d089b10c9210644e88d6513aa1bdc2eb81e10c26228c45088a711de23fc454888311fa244c2998c1d17be03ec5fc89a89acb02a405387490d9d353e68289c90c92353c4ea8d5f8e921bb26a7cd051392192405480a7010e022438f8cda98e31bdc6384d11840e18aa66cc64f1a9d32fe1d88318996b23bc43b4c9f939227542eb8cc898ab199c4e8476993721b340a287690a8a02240338d5e8ed326e43b489cd18aa15344b28089085131563b489cd19b226e4366853f18aa1d1439f830f0de131560a289b90d9a1da44e6853d081e14fc07d8cd90b6a26d44ea8cf31342271464f89c10de21bb45e1868d063618c44d4862701ae22b40f08c550259327e4dc86cd0ed227340a2853f022a33644e285b5136a33cc4d08cb513aa03ec389874b1392078468883b1061e0c2464f89a9063e32fc096890f0f6723bc3d94d11810a018c04480671a2231fc1b58172916722cc4884d638daa143266cc9b90ed22734366806300ce)) (q (ReplayFast.packedGroup 6 0x29fc6618d370cfa18a435e821b043e2032706c2e30a921bb432786490de237ac702890f1226203c6908e0d0b1e183c7078a6709b628da707c31b05c6203c5848cc30c9e192431885010c1e184c71a87d309fa13ec72d8c6b00620ddc0f081df05f2229c06e81e71c1d396e53c84db147538d63248e3509b629c2706c5490de20c6c66f8c118192383417c411d9bd62654608811d14a2286c52f8a8b05c638ee7028dfd89da37a208ecdeb023a38ec5448a0714c2294c6fe8a1c9c7704744ca8deb1c7629744fc8e1f141d38ee08e89951bd638ec72cc9f1143238144878ba11caf0cac36f4abb957623a272acd210c1d38fe6fb86da823b26546f5811d14c2294c5368a1d09da38fc1718a6114a613b42c886ef067a27bc06b8c891ca723744394e39903e223c42f835a823b26546f5811d148a295450784ef1c7139463418bd7199104764ca8deb1c7628545068a1109da1644702890f121a244c65a8c05103a3484286850b0a5a14bc2b985770c1e184c05683ed08da0554219811d0f47100406d87a3109138ee17189951bd638ec1718a4714ca13b4727ce2d14c539360d185c29c971d843d54e498dde0cf42ae4e3985c638e2721cafd0e4d38a606b85910a1930464ca8deb182238a45358a1b14be2a2c27a8e430dda155c1db837713da391e5ef8dd51c8b1dc448a4e438c92193c5418a75199a2902714c9951bd638a45308a6d143a0b8c27a8e3f14ee2f1420c8b01148539060f083771066228c6ea88e10c26185c1d983b5059a165c2c984d3156538fe324864f150a29dc52184190a5a1fac44f8de7199138a64ca8deb1c5227c45088a0f09ea0edc5ef890f122624546028d210ee214b42978e3d134e25bc49786ed0dde155c2a9831b13b2282c0f080ff082a184c1f483e50b2e164c13f82c7156538f63278a130832282a71dc4f51c730edc6f4872a9c6f0b4c18e83e29c6b193c51c4e29932a37ac71489f91c0a24543b883b7063a0ddc6ea83e313c20b4c2ab8a5b0c921bb2714c2e30a0237ac71489fb076e0c741bb8bdf1c67243c4868915101e20243b88e3185f20d746ea83e502f602bc0d38e2f82be03743ce87be9c5b1a3446f8e2b921a1c9a714c4f505c60edc6f48bde9c371e6406e4c119bd6386c50e8a19141e37746084e1b9bd60b8c70d8a89140e2984536832509ea37e2713c4091485386e4ca8deb1c36297470f89f89c4b243c5d08bdc9c37265470d4e238cd61dfa710cdeb1c09386e1718deb1c36280c4fd84f5178a237c475890d0db61c9c31189fc9c370b8c6f58e1b11be13d45348e1f864a1b7c4748e1d9652381270dc90d1c09386625d84e49c2f0b2435e4e15877e0ef45594e13864a1b7a608c6df076e30444744e11823a184a707c7610f3d38361ba871c9c17155c5b74e0981f60c4a703c15b155138161db872a9c071e743c14e0189b611126ffc0a1013a185a4dec9bd002a20fa6fec32505c637ee2768df98dbe37de46f88ea9beb10046f9c011109137c62ac8b6e9bdf0b8c46f4de19bc205726f6c33d0ddd37ae381870914d937a646f890c9bcf163c38a4de5942217345074de3948e17345224de1971e2a826efc4f50a5d3776195832113e126763818701144926564ca89998ba2175c52a499594c2173453649918b2a29a24c6c4bd098e119a4c4c4d909aa2aca22cc45708b21b224c2c59514d9260637e86f9145101b603680690b8e25924bec03b006e15024bcc66713d113a625e84e892eb078430a4971898e10ba4b6c6fb0df229924b4c59514c9258e4f78a071486256626d803f0889251604886048c03009c012830a8bfb180404985fc924b023c0458604923b1bf437b8a309217073408c48ff8146013247cc51f0342146a47bc115062523be37d86fd1449239e2ca883e91cb190436e48e3867a2762470c1e106520faa46bc28b0409005e4a880169197250446548c5927a2312454c9591151226e4aa889a91232574448488d929a2232445c9391115221e498888690e324a4438486f929221ba432c92d10c9218649a8860907f251441f4097924a025a416c923105900d601180348057246c015404d80460132024c0230091012e011804a8087026c021404181360102022c09b0089010e0168042808300b40204045805a011204bc91d012d005600a8096802f264400b48cb9302005a462c97d002d22a64cc80169137265400b4891933a005a446c98d002d222e4bc8016910f25c400b487192d2005a437c989002d21964b6801690c325d400b483f930a005a416c963002d023604680168117022c00b403b8076005a01cc039002d00d601a8016805700ac00b408f811e005a01bc037002d01864168060802320b40084819905a20623d6c82d0f591df6416877c8f4720b43d140839136020a3b1c89b0ec51dee44d877a8f43226c3d0478591961e123b2c8cb0ec91d864658760907b232c43247cf91ce1f3a3e4c8e70f911d76473875c8fb3239c3ec47a991ce1ea23cec8e70f391de64738778907723e4462482791f221823f9c8f90fe51f5e47c87d68f3723e43cd44ff91ee13fa3e5c8f70f95208647b88268fe323dc3f847dd91ee1f723d2c8f70f491f4e47787d287ef23fc1fb47c591fe1f1240ec8ff1119202647f881c8f2f242c3cb48079216222a156c83b05591f0e41d87c2837720ec0dd418f9076) (ReplayFast.packedGroup 6 0x2a2a757c01500713a865028ea1150d3ab617c817d06b93aae24386649d532a1c50285671d413a9e5c787f304ce0d84752c0af02bd3a8e01f84469d430c944e78997076e38c4394872b096e177474d86dd0c7629d2710ce2f189e293c4fb832512f626cc71085dd0bb63a7e36f8e9b91d623d45dd88090ee238ce17183b706ee38ca70cc11d0ace38645288a0515160c7474d85d714be39ec7188649150629d43418d2a9d3b0cf44f64e9b940a0c747028e31922a1dc44868809121e203c17183b706ee38c274cc061112a16c270cce191c5f313c5294e1985c6159c62789b5127a27dc4d9897b1c42172c2ee85db0bae291438a85b9156a38bc1db83771d32386439488331062203c40482f906ba0d6c057817d17230a945c84e9986ee0b8c487890d122a203c40487711c670be41ae83e31baa0f94057817b058e03743ce878e9c5f0c6c19186f10aa2277a70cc71706ea0a441db83e31baa1ca416989df0cf629342a88ba70d96386429e4e2185c6159c1db8377063a38cc3954df9815e38ba0f8c4c31bad04766f581f1023a28744f88df914323884749c6db1d0b18ec5094e21941a28442c884ef0ba223ac474881d165215dc395835711bd37e65068a110b22174470f89131a42184c6fc86ef03c2238a70fcc7d142137e632786491416332450b4503900a245208ec2e303e204746f58503140e294c53684ef1c3e2a241928df89c3f294c2c884ef140e0b8c74189ef0646035c74c450385c607c408e8deb1d0a140c1928e1f0ba217742ed898313761b7c47588e917762ca4749878f1c42237a74bc5a70b462ac2727c3251c6b0b8c71a4e21948e260c4a184f109e61d740fa8c349c3f387c742450385c637ac2818e210ba217742ed8a471286260c4dd8a691d262a843c7878b0f523a0c4f1832301ae393c74b8e99984a21f440a8e409d2f035c19182e30b4e168c3bf837f03f20bfc74ac8dd1015393e2ed85dd0ba2172c27884f31306250c3ac81f505c6149419180d705f6393c409854d176228dc01f8107025d3a4e1de87290d2a2992727c9bb1306250c376853f0a7a18c432780fb081e28dc531803f1cb218ac09787b9116d31660fa81f918b1217e3b787b48a07243c1718503149e3a345344503922234dc48785030ba2291c42f86310c92193c5318a67146e1a0c6a2c4db1a89217e4dd89831286203c3d98cb505c61bb437785510a9a0c6c4f18a3701ae0bec17c8c1303ea07e41c08609184a144c74883ff0efd140e42f8a4714ca26ec4c1894312263484487880f05c6140c2a8854d13c628dc19180d705f60be40fa81f907023a3c3bf8e4f1d2313c427987569d1f168c7324503922634844878ac505c61bb437886310c92193c19e8a6314ce28dc4f18e2d09b6332401f8503088d217e42f89150ee22434404890f101e0b8c1db8377063a37541ae88a705f20d6c1f1815502b607d40fc82c704ce1fe43d080dd1d1b13bc3e94e8b999227a242fc9150ee2243440e8809121e330c40782e3076e0ddc18e8dd506b60f8c4538b09013e0894169821b18d63a2c2a889df12ce13bc2c8885e9d171bb43248a709d13243c4078b79114d3a1e6648a329d0b0b8c4fb89fb09de17444ff8e2d13f93a0e2a88b6e9d0313f43ae4d4b876e0cac6a54e7f87da109273ec2670fee1e7a73dc5490dd939e64df8987156539de4708cef867a27ba608c54b101b044429f41f19822172c406811d1bd607c42e885dd0bb627ec5088a69064a299473b854714c618ec34686dd11e22b3c67786269cef29941928a370c8a1b7c47588f111e62b3c5d88a6317760b8c4dd898312861a34635862711be0834105840f08261e3c3ae80b9016614f417d854b043a04bc4f141f1982220346f58a8912b6266c4e98a0714da287419285cf0ba629fc53b863b0dba23ac0f888f09ceb13ec46f41f1959e0b8c46f84fd09f6396431486910f1e1d7413181f503e13966106820b15453046406811d1bd639645448a07151629b450e832505c629dc31d86dd11d6237c27e84fb182139061bb82f898232a24503832514ee18ec36e88eb17760b8c60884090a8e147c0648b7905f130465448a07064a29dc31d86dd11e634844758bbb1742290c171832513a6266c4ad850106ee30d472082f903ea27bc3ab854b0f32304406e858f1ce7077c3094e7183ae39be3c588409cdb152c28d4e5f9a9a1b7272cc80d1bd6397c72c4e6b921e399e5d08e689cbf37ac72f8e05121e24544078cc317421dc47348a03076e0ddc733831d07c6089445345938b263992734cddd0dbd399e1bb83b714060c7453d83e3114e086c6354e6589ae183a72fcdeb076e1cac4878915101e2e843b8837714e627f472f8321186a08941f14e63940638dc5404e6185a60f8a72fca7313fa0c9436e4c119822147272ec111062538d61bf8e0f83f20bda406c11d1bd6152437686f10c9220345358a1b140a2a2c5418a750ba21a0c393833d122a27b43b883771a7f0b4c470480d8a921bb432786490c6237ac40685cb0a7a103c69f8a07150a29dc52184db14fe19f4706c62715d6233c6a24d3f8ba2299c53186830c4e2b3c4888d2a901b1524376864f0c9218c46f5880d143a27c450b8a131416381434184db1a7d203617185490de20c6c376864f0c9218c47068a07150a29dc52184db0e2a163c30788a3114a)))) (q (q (q (ReplayFast.packedGroup 6 0x2d8e4d489310e2e35d41ba85cb0bae283c5b1871513b22ad40f0829107ca20bc59487290cf63af477aca171de719fc50a4e3d865227646f68e83141e175c2768bdf1c7a301a5b1c7150b762d8a778c4c908513bae38183b71dd53bbe0f089d89ddb153c4064eeb9bba1b7c4748b291dd31ca4773ca130d1a2852772c78b15423a5c7728ee316853b9606a80cd1d9b1dfc1fe87589c33175c75f417b85c6047470c817b140a2a2c76689ed06460edc7254ee389e213cc3ac4ed78f162a843c7875d0efe3a5c1fe4ecd940a0c743818a050ace3b5c54383b71d06297c5ef890f121a245440487711d723b32770c5cb1db315444064ed78e06273c4cb86df11d62eec1db841b9dae30d20bdce19023a05ec381821d8e0e29fa0bdc17b140e0c74171841b043a27bc725c3771d8934462768a608837281c20d8a8913a6266c4ad82e31a222984276821d13de035c1bb83b3076a078417c880b10262eec3f58b3d1a4220c46448d7711c2169c2d1878b059a1dfa10eca0708362a246888a6109da0b8c19e86f10dde15643188a431c9619245428a7709b6106410e4e9590f6322210ec8df10aa22bc222821d0c55392e1bb82e31d2a229a688c2e306ee3a0c4f780d703c20be44098bbb176220c460988e114860b4c5d38a848837274c4cd895b05c6159c19286df11d623d459b8bbb10121dc47598e3506ee30d417c81f501a2387420d8eb902be0d7220dc3250dbe23ac5dd82e313a6266c4ad837705f2035c0688c3503ea38d475988e90fd60ecc1da8d111da229842ea84ed0a5e14b4081841b1c9538763df87c10eba1d942d183fc9a230c9436f88eb17760b8c4e9899b12b60ddc17c80d713de30d40fa8e351d6623cc69088f1159e1dbc1d883b3076a3b440888e1d1a22290c7478ed89a2304442a78a770a8218ec2078d110631387606b89ef13a6266c2e584b30a7e153c521850711bd05ee70e817b1dc237745014ee1863a05ea76fc09b013e08d276ec14d0b0d3b6e1528ab29da31b7c4758b371da13b5e36f88e916521cac2ed85dd0e5223ac5dd8eb3101207d400f82e31dae007c17185a31db3316446f4ed79cc63b5c27888de9daf1d843ae87c10f1e057c15283629da31e2c3c78aa10efe3a5c1fe875d1cc713cc0688b4287fb13c41fe850a86ff2e8440f417b85c60edc1bb8ec50ace38741bf8ea90e5219ec76885d70bb617742e58e63114e202c40a8bbb103623d4418835d06b60f941f1814d02f60a9404e82c505a60b3436f8a8112a6264c4f58a5d0d961e2c3bf858d0222120425c844f09c9398e2b38e1d06fe3b442ee85db0bae0edc754872903f2172c1a487170e2a35d42dd8d6505c60edc1bb8ec51dae205447a86df1cc627aa76bc2e3076e0ddc76285671d660be40688e6313d6267c4b386df11d620241ae8b9106b5398e33d8377076e0b8c76b880b102a2eec40d88f510620d7436f814d1cc61b1c365858d0c9612e42724ed783ea0ddc1db82e30ace3acc17c80d11daa207c419835d06b60f940af82a5013a1f043fb878504ce1a344c34ed5958a2e8436f89931396297408885450a7e103c2a78a3f0fa6141e00f8c590a0e135c2208227087d3b462b38ea91c093aee255860e9d53243c4078eb305c62c2448a8771121a20245d083b706ee3ae41f1835d06b6229c17c822503d2034436d815f13263a263df8ec30eb90dfe1718567134625ac50183b706ee0dfc36f87290e5623ac2ee85db1776202475982f906ba0d6c0688b909c3b3aa418e8e1c99e7268467989b89c3b3aa47448ebb1c3a172c2eb8725069219ec38b871506ea35d42dd88a7074e2eec1488ed09c3b3aa475d871706ea229c70e880a9d773aec70285dd06921c5c38a8d750b760e9c38b82910e2a16ec1ba87250bae172c33d83491daa2eec768c8311baa0f8c1698ebd1da13b5638b82910e2a16ec1ba81f903ea19ec171856706923acc17c80d101ae3af476882d30cfe1a2c1f1883110120d741ad8aef82be2bbc1334ed193d22d8c52d4ebd8c921b1a75dcebd077e3aea75ec5671da13a2675e8e891a552f6e2a68bda9d7b34ac7548ebd0bb617741db890f101e3acc486880903f207d417185670e2e0dd417c835d06b603440af87c1171e1fdc48a8771121e330c1f283e3013a0b1c10d822515423b4e1338c6b130d3af675e85671d521c9c768c90f121a202448a87711d993b3e2a684689d9b203c75982e316120edc1bb8dd507c6229c17c835d05a607d4068815f0f7e3b0c3ae8967131e3b2e19e8ec98c921bba761c4f10fa53aa676185d713f23aa418d86f10aa23b1e18f89d69d533b0c2e585d713f21c542dd85b905c60d24754872506ee2d8c4eb8ec581ae37545e082f896c7154429f853d021e042c0b98b630b193aa64d2892d1d861c5455a82730bba159c1db8ea90e513b0e17183b706ee1cac48789150ee237544eb837f06361bc42a88eb513f10dfe48a8771121a2024487880f06ee0edc2b388a71d720dfc7544ec1876e3aa43954ebf89da14ba75ec3bf0e4e3aee48a87711d730ddc75bc1d907c90dfe1bf82e304ee0edc1ad4ea9921e203c759890d10120b8c1db837706ba0d6c45382f9015e3aa2739c5a71ce53ad627687d29d670b8c1c08eb181b20be2754c1e91c5f057c3df8e218fb207ea70cc11d1c321c0c7178a8a9c33047470c8e211d52) (ReplayFast.packedGroup 6 0x1024521803f09ae1f32220ca53140e3c84544856707060d2448e8d1d1b8216a433188111016204c3b787eb176211043378a7e8883294c4e9899b12b62ac43c188451c1627bc55c8c0b0aa6290c01f8f3507660fc67968aa1082a110429683f108053cd60da81ab02611106269841508813cb60dc85d515412ae62c7851d0a362ccc06483f9148600fc609860d0f9b2ae422346638b1e274c4cd895b05c6229c71a82f903ea1e1c06487f919be14742908a610aae154c1fc89ef1486032c01f8f0d09ee104433187cd06c23c9e40f8ac5180a1104303852c8f9b06c478346638546099c33187cd0dad3c866158349123a34746e0858f0b522d141c18a5305c6274c4cd895b0692247471a82f90f0603243ce852107f2102436f8a4311d623c4322876f1e420374786803f08860fd446f4f218166237a78ccb8f02bd3be6407881e9d8f07e471a828117b208d25a3cb4505f1002675d856705c604741c18349123a0edc00489f7134624ac5a3831b1e321cac487890d101e2d6c4048d1d1b820d741ad85a904f61e0c3ce87d91df2280c76385570de13be6193827b1e42037477c4f21801602bc0fd82fc9e330c6c2eb89f91e322d5c5014f19864e3c3e79089d6968f24ac4d182e307063ab45a3872b121e24344078b5b1012229c68e835b04ee07a42d48edb9c421e0a5a3cead12d6268c17183830bba176c5a3890111f6203c40d8b2905f20d741ad8729015e2e425a3c5d713f2176c2ee85cb1d5a25ac49589a305c60e0c68e858f0b52181c5a386df1406152466f8e7b0a3614f4064863107f2103c22682f913ea20445e8c76f087d2d1e17188eb11d22eec4048b29114e0d6c39482851db500261a4891d063a0022587c0af01b91f3e78c89ea80133c9c2b382e307063ab43e78009000b3ab417183831a3a16a458780050e56243c48689130f66203c4048d211612229c17c835d06b607d40578dff15621e0c3c38f0e800b347430485d70b96163c171838317a2001404d89b71822337c572899f019203ec5a38130800b347430485d70bba172c1c18b0f0b523ab41718f2d0eca0014017802d12fe1f04608815f12ce0d7409887b3103d3ab617183831d593c3e783886b0f3a1fe479b47cf8ace0b8c1c18f0f0013240447d87b3101e206c5948b0905f20d745ef872b015e17740af87bf0f3a1ea406e81070fa61f3c0048f31013a026c0984f0f8ace0b8c1c18d1d0b1e16a45878f0f1e6a1cac487890d12261ecc40788091a422c2445382f906ba0d6c558877f0eca07d40578f0710d61fc43cf8f3780fa01fc0d781a701ba099c3338617026200fc26e4f359a3a0e0c2e585d70c123cd45e8cbd1127e30444934f359e4a3cb4795c6df13253c9e793831d1e553ab66e0890111f6203c40d8eac9e5725ec4d9893b0ace0b8c7958f331e623ca2799cdc1153a36f2798c5db0bba0b8c1c18f2d120223ec407881b16520be41ae835b0e523cbe0658b909e5b176c2ee82e3070634742d48b0f15621e1c55088c71e5a1ca4487890d101e2024783835c9e5b1a543458674961f0b8c5874f2b936624ec17183831e56175c5ef890f121a203c6028b5b1c6a0be468e8dc11e3e16a470180dc9e57159c78885cb1e5338c43954f27936624ec2b38a4f064a1b7c792c2e3070623ac4748b5b177620245948d1d1b820d7439585a90bba3c1a791c9051a42184a732c5a91cc902e6299852d0172040a790c5cb0bae30444fc4f1f815a13e42974f1d8d1a29ca78dc4d30c2d3c662e585d71822297278bc5490aae278278ac01d0036000c0974f138f0e231c33a4f1193be3b645224f0f85c60e0c4e589b30136028436f88eb11e22eec3b782f9019214841fc8409135e19142234f0d914e38d4785c1f515513c2627c80b50a5d3c1e1718e3505f21d9405787c102bd3c165a28e4e9d77047475d8a071e030c747804f038356184a780c5a51a3a24045d0880f05c60e0c1a4891d0dbe0be454480d713de3a0c75a8a609d7704741a4891d076e3aea77fc2e31dfb1f4c4804efb85c60e0c3c2878b0f823b3468e85ad0b5e1dfc587ce3504f62c3c4054ecd85c6240447d880f10363bdc1ae4ebb85c60e0c2d28d1d11f6206c594835d06b61ca439582a51d76169468e88fb16521cac2ed85dd0e520e0c171881b06b60a941ae89051a4224044078cb50ace08ac55f8ecd134625ac3c28aa10f82057c06c82fd0a1a07a47714ecd863a3b32775c0d905f93b3665a8abf0e5617742e58729054a2f7c40782e3114e3acc71a82f903ea035c7668ed91dd53aee2ed85dd0b4a3474480880f196a159c17183831d76268c4b5878b15421f545c78abf02be016c06c8ef985fa07a40fd4ebb8ace3aea77bc2e31d660be4068815e9d77169468e8901101e32d4171838304563aec192899313962a845c78abf02be036417e850d03ea3b8a55fc4f3157d3aee2d28d1d120232d411589051a4223ec5948ba1101e0b8c1c186df114e3acc71a82f91326272c0fa80d11d751f4656787d0971717a45c544b5896a14b2603c5e9180e2fba775c97f136e3aea766c99f12ce3aea75ec50511b93aee0bd8b638bb63aea0bdc78b1d9a2a8208ec11d02f6287450d8b63189e28325b1ca1b13e23bac50c83b716c538f606a813296c71c0c1a4871706ea38f45b1872b122a1dc41f283e303c20b4c4ec8ecb142d)) (q (ReplayFast.packedGroup 6 0x27ec2da8587029a0edc20d4e01826a0c9c36f88eb0bb617742e880070a021c0c1db8e01130626ec74d4e41807e111473f84469c0320242e5870305c616d42c3814d083536ee019802d1c0225da5c8c5b50a3a032464682f8826b175c2e58007172204d42e885cb1cce175c2e58f0f1b76267c60889b69b77175c2e58dbb064a384c4758bbb07022c2c404811d0b96163c2c3814d0bb61c0c1718e4108350e0617183809ccf265470bcc1113c52e464f68c1114bd04d65c880a1013a04d44d14b918bae172c5c889f91822275a5c8c5d70b962e446ddc967182225fa5c8c3251c26176c2ee85010e063a6a20dcc8d06b909e617182f906ba0d6c06881b31721001e38180071c0a17444c189bb13f6291c53483b70835001e381800704f238121c0c3811b7509e62c782e30b96385c50189f70b0e05344b5892b1346176c2ee8703076e1ca413c8e67103d09e61b1835d04f20a94725ce97154139067a18e1f89262ac270bc6090b96163c38182e30b0e05341db837706ba206c417831d07c9217e1bb835c88370c9470988eb17761c0c20d40078e06001c70282e310be280c4fb83271846035c4758bbb1c81217e2ed85dd0e060c8c42f89b312f6293c74d8c2297930b8c1c08c3c90bf0c8c3fbc3b7089b0b8c72543858142027404d861902661ecc45140078e06001c50189f71c0a25ac49589a30e060b8c2ee85db076e1ca46ee83771cc61b7c4758b371776202461a8eb306b607a413b82a502f5001e3818e050e0617742ed8007136625ec52783251d3d001e1db8007014202744e581358c322f247094007800e203c09a831d1d6504d60038ba11c2627ac40785d70b961c0c1718377063a229c76a82f8800f175c2e5870305c6207c003838102560d744f58a5d029a04442c6853f0a8a13042a78428800f20cc40f85db0bba159c38182e306ee0c741f1835b06ba0b1c166800713262a845c7815f1dee2cec55f40078ace398c709815f11d623c43e08bbb159e1fdc3c288a7000e00c41128ed282570c9436f8ad11d6504761928f0480130d2408e891d001228740958a110b2a3cec70f412b801204741a4891d143a3b8450689f11d261134487890d122224543d98ac5180a34dc33185a90b5604d409541bb870a09ec1ad412b8ee228344d3896f125e382c4ec8f410dde1bc431885490aa6283c505803f1e02217c55887830f3a3d0c70b8aa101fe075c0dd812b1e12037a70bc6310c92285c26d868b1c2d3d0e1df83bd1541217e339885e9e03134c20a844490bf192450b444d801204741a4891d143a3b845068e931e02381409ac58f0b96175c3048607141e15245728e7b19be14f4378851b01f618c4064840f063604d41fc844d13b2282c096885f087d3c067708a0d1e0227643b589070ee238142eb8a0f0a921bc47a0c31b1e7f0edc79c4f019dc2382c5064e9380123c044878ba114323a4c4f84f018012286408e8349123a28747808e0513e20cbc36f88eb1012159c4d3896f125e17742ed8f410b5216ac7a187291e7e2a845c78ab1070a09ec7a2c35b06be0bac0af4f43934e25bc49783bd15422ac43378a149e8327c41978ea49e7f1a645094f3d8aaa2cca780c9d91dc2283470285cb0bae3bee6088a0e9dc327c477d83291e02276450c85a5076e3b8479dc66312193b865ef872b1dc2283a780cddd1df73bec50c83b71e0223ec4838b290ee22f7c3958a0f0b963b644ec8f3986fa3cde0f083e49e4f26a400a88869e0316943b54efb8b4a3a9636f87cd91d6198e5ad876a801304740048ea5140e3c045298663140e3c0452989851a3a2414690890117422b1436f8a890f9a382c65089ee8f9b172c4ca8e830a9239ec29e86310c9e192420787cc9d4b00241a4811d123a3a9477d4f2596b63472752c31d1d4936de2d28db69d4b002408e8349123a3a9477dc9fb076e2ae275dc90f08322162752c0090692047448e83b71572250c4dd8f250dbe29a455c89bb1306250c7568ea50a023aec4f18f310e5624345ad80049d772ae475d88fb16522f7c7418a549d772ae4280800487e32ac43c1884507e13a961718383076e2ae44a189831376291c2d28d1d11f6206c594835b0e521cac5ca82a50bba3bea55cc5950ba234741ea872a888329243418a4c80133aec0048a0714a61104331c32506463cdc54444419d7600245298a0713a6256c2b382e3023a0e0c1a4891d08823ab43318a891e4e20444058813102a1dbc40d8bb1120e0d741ad8d1d04f616a43b287c1016a382c4f78ab90aa6290c01f8131025e075c75240b5835e02d40af4f2794a6198c54483831e4e241c3b88dd514a63cde70589ee9e4f0e0c17182f901920d2448e8ead13a6266c4ad8d1d0b1e16a466f851d0a4229842ab855307f227bc52180cb007e3c3427b84111e4e0b8c1ae8f0703662f12331cb450cc6258e6158d1c8cc70e0c17182f9019238d45298349123a3ab44e9895b0b1e16a46e585210f06207c204879d06ba1b7c5218f07015e23cc0d781a701ba2ec401f813088833aec0048a53140e0b8c08e8383069224747908a8908822404482880f158a348417c8e0b13de198c79989628cc716a4331496385c6203c17c89ef0196281c56289d31336256c78687d309ee0fd45308e7b0c62193c32487cd92c62a12331c0c914a6198c2a98a4309ae3462331c51f07f2) (ReplayFast.packedGroup 6 0xe0c00289a312d6001c4fb85a51a3a240447d8cb510362ca41db8ab906ba0d6c3958b950e5206cc15285cb15422e3c4fd814d13ee161c2c684990b9205e455f815e800f00143fb870b000e1c0c0048349076e2ae44fd838514020ea4496872b17be172c4fc8f0f02360c7c79c8e6b1062163c792492d93f6140449689a507061c0c171890f121a38c44078b5b10120c6c18f8d1d06ba0d6c4eb858f029a09742ab851d0a361bcc06480ed0d860bf40f9829500ea125c2c543858cce27fa002c7f70706001c38182e3000a0edc55c83851d5a169468e88fb10362ca41ae872b17be2e5439481b30b963a6a756c3850e062ae418e8e310e562f7c2e58f10870b0e0c1718f3306461c0c55c83851e513a6e76a8ead05c623ec40d835b054a0d74480880f1d361e1455087c11dfe13cc771815f03ea3baa799c5a51dc23cc654e8d1c870b0c8c1c2870305c63ccc55c893b12f63cc27a7c6550de53b861918c1a9dab259c76c897e9d5b267c76c89b69bf32a7417c43859366169406b8384800b1fdc1c180070e060b8c2808ed50ba217741db8ee1063a3ab4002890111f6203c40d82f91bf20d72770c5d10a021c0c19180050646241c3b88f389dab140438183b715723b5439548b38d2e105c4598bee9d83102428f4ea789ee14b274dc01d003e0bf2746c4190a653a2668e8cf90c1d399e2ca8d1c97d302844c447f7800e1fdc1db8be913ee399c2e585d713f2113476c89d6889b0c7c2264e67876e1c0c171872b121e399c74689fa9ccf1c0c1db872b122a1dc478289d7121e159c6c189f91cce154418d8ed902223d2c2f988ff028e05240cc81e29ccf0b8c1bb8703076e1cac486880906b624543b8890f101e229c75c82771d81360e1718eb497d3001c3fb8a0506922fa42e585d10bae27ec4fc85b50a922b942c3851d038a031409a80ed02e52fa63fb8009000e28141db874b14021c0c395890f122624546028d210ee23c144eb85571cce27ec19e8f4f11fe27d426d8be913f2304472e81110a82360c7704e67922a1dc478289d70aae0b8c3818377076e2434404835d029a16d42c5858703e2146a3fbc0070012399c3fb8a510e9e0edc18e844d13da3a6c18e83b7089a27b438182e30e5619246fe8a5f1bd30cf40824c7d81f63afa577c4ed0a591fde38182e30e961fdc57783b706ee0c7416983e3106620c4417880f10122ca417c88a71c6a0d743958729172a05f40fa81b30ba21a2c33f898313763a9c5504aef8e060b8c5268a6718fa13bc6f447f78ace1fdc577890f121a245440487711ea23a227a9c1110aa20522671c1110aa2338a7a5c33d1da715645f04e89901e1c0c1718a4d131e253c1db8377063a3ae417c88a706ba02bc0fa8e891ded2bbe2b3870305c63b4c70285dd076e0ddc18e82d30e520f8c345867f106620c440788091c6a0be4453835d06b602bc0be81f515dd3b4e38189e9076e1cac5ef85cb1db2296a3fbc3230fee3cec1918703076e1ca4341844d14911fde3fb8a4c9ccf1c0c17185011da6399c4cb895714d617441db8377063a1cac487890d122a203c4048771114e0be41ae8f0503ea05540ad8f4a97d313d4297861701f62fa27a6c807113d3cbe1918bc91c6a2ac2733c501000e00243a58f2f1cce243c4868915101e1dc47a68f51876e38de1bb8e369e9f155c19e8be09e9b202438182e314ce263c4a783b706ee0c741f282f9114e0d740ef80af03ea3d2e06e87991cea1d5a733cf2f0e060edc39585cb0ba2399a63ec70318fa299a797c009000e3cec7974f498976139a797c3230e960edc38182e30e561ca45ca85d10bba260c4dd8a6706ee3c14700868b10661e1440787c117920be4065815e9da714042b383b71da63b547974f4789b63a8a797c7030e562f7c2e58a5f1e8e1c0c39585dd172a1ca44e789970ace0b8c19183771e0a38044198831101e20245e482f91e5e0d6a769c3b7000e3d242b385010e063b542da872b17be172c78b85870a3a04d40718ed311953d262da85670a021c0c76a8e010e5605342e585869d37172c2eb8e9a9e8f30444f64ea98aa62cca74dced914bd39ae66f81350b0d001e004800712c71c2c3a647a18b4a258a003c0071cd6280c18e87a09cfb169c06c8c888f431e840038e6b149e243438182e31cfa29a427788de9cfb001c3d08e6b1406293c38185671d5138ce05a835c9c4b136c74d47a1800e38943d08a0314d23cec539831d0e06272c4c98501122a1dc44868809121e330c40782e31c6a0edc1bb8eb91c660d741ad83e3114e0be4040815502b607d4112821b01ba31ac73e4f41881e33a274fc5971d3d3cee48a87711e0b0edc750c3771ba91e86003890f1742389461185011d4227ec3d08a9113f93b8626386028f4324543b8890d1012243c407870305c637741db8377186a0d741ad83e305f209f40aa815b05320b5406e87a110013a8675080069c4b001c71285010ace280c76ac703063a38c2769c5b50a9614740718965022200ec2a04ea1921e0c946e54e058e06381274fc1550aed001e38180071c093a6e3218ea29d2700fc2214e7f8c2e122c30941358326030c0794007800e1c0c2e585d1026a2a1c53485b50b0e05341db87cf1c030b8c1bb8dd506ba106e4048830826b174400385010e063a8409a83270dbe23ac40485d10b96001c38182e31c02))) (q (q (ReplayFast.packedGroup 6 0x286458980ce87e30edc79b412b8b1e3232067c703081238c450783b717bd01360048005019e281c18e8a0702562a241a4891d009a20444058813102a2eec3b787eb1762241c4188d1d1b82169452983f113de155c3d080e311210fc62c785a514a63aa452185a90706281c4e9899b12b600fc5e88c0b1e7223841d983b5059a0fc25e8c58f0b4a294c7548a430f4203240f08c12809b281c0958a8917a2294c2d28d1d12020b8c1c18a071dc227bc1a4891d009a172c7468cef85c61f4a026c95b140e2bb40fa85a51a3a240465a8eb313a638d44cd838305c60be40688e1d120e1dc477089ef01920d2448e8e891cee076467783e3009a0ecc2ac817b09a6290a677c8fb100e240465a82c707b605ec76684a509de15ca5e8cbd1140e04ac544838305c60be406484d1148614041a4891d0e16274c4cd895b0e9e19246778557181627bc2e685d90baa36f40f08e010b52135c68e8cf90c3138067978f0715420ecc7004cef95da0e0c17182f9019213445218a0713a6266c4ad87a10a3e34741fc8901120e2b143b8804d058e08941118443088e12cc30584d707ca0ed45508f2f19de1bca5e8ca0702562a241c182e305f203242688a430a0238d41a4891d13a6266c4ad8bd10aae302c4f78dbd0196078473b85a91e1a13dc2088bc49cef3c8c68e4bd181920e0c50389d31336256c3d08d1d1d12241448384d709a634843b88ead0c26013455881d9058e2a823d0c58f0a3913462a98ec082570c943d08f20819f00140048a8b019e13442e58a070e962a14169831d06ee274c4cd895b17a2202c4098bbb0fd62cf441888e107d639dc1f189ef03a6077c0d6860907663b4c47f8a431ea6190c4ca8a610baa3cb43c787a90256294c55f8e8d1932040c1ff8531156210d4763412b8b960d2409585570b6a161c07180ed029207140b94bd1940e0c741bb88a703ea0b8c17c80c91c6a13442e5874b150a04ac5298eb31dc203444f78bd1105e3a3453f8e9b85c61c1c46e4e8d89da3b645304bd1940e0b4c4e9899b12b60fac1f1804d035a182430583b30ab215445218a610c861754796817b15621d6443c83ff08222f42095c5cb140e0b4c09585b5132a152429e804d0a3e103c41983f908122b1452184db0c8610fa62cc7790f051346503874b150a0b4c18e837709a2294c62c880b17761fac41888e107d639dc4f781d31da623fc5218f5314c213b4296841914ed31662688a530e962a1453f8a07063a3acc1bb82e305f2229c77089ef18b2032416987071d1a237444f882f199201342ac8a429d1b1c1c503831d06ee229c0fa82e305f203440648ee113de3acc71a89d31336256c2d18ebd0efe20bc1f5804d11be07642ac85511102290c74d8a6098b3032450382d3063a0ddc4e9899b12b613b42828c5914c213642a8860f1b960132713c3b3076a2a8a026ca0713aa23841f58e7713de074c0a58ed30099384e0f080dc89a3281c3a58a8505a60c741bb84d110162eec3f5883111c20fac73b89ef03a6155c76988ff1486052453b80fb02223a3453044d18a02281c3a58a8505a60c741bb89d31336256c17182f9019204ac2c785b51bd629b426881df1d5a0fac6e5c7711155134618e8e3505a60ddc268892d113e20bc307861307c6135426c81d917230ecc559492d85c62372268c31d06ee229c0fa82e305f20b4c27e84fb1e1a1d8426c879f0c1e0374455877111c104ae16985210a3a10242ab8a4313de23843218833158a389a08ec60f035a1862067c005140e2a240678e1311e21dbc4758bbb14a604ac474832505c604742e58377186a3b8417c89ef14fe1c1c46e8a5313a6266c2768a611122042c2a2853f081e153c2684507829a1632268c507148504760028a071512384c4798d2111d620245dd8b3711d20874529895b05c60c941bb82f901a204ac4e9811d133630d40fa8e1d1d7a184c30781d911ba30d40fa83770256047419282e309de316477b84d106ba0ecc76843f789de142a067c005140e2a241928a8b0dbe23ac47988f517762ec43b8892d0b96372c4f78c1113de172c1bb82e3064a2eec17c80c9186a07d4404850113a6266c4ad899514c216d45c885830b0e148438d855508d605340ca83f9148629fc383835d1dd60ecc0678f2d0eb2104427b83f69dd705341a4835d07663cb43cd80dd0156375c04981729b970ddc5038a89064a30d408d81e11baa23841a383b104463824098492d800a281c544832515161b7c4758bbb125a27bc6e58f0f1bd629b47758a609e1f152c5038a89064a0ddc17182f901921b7c28e851f11e6163c2048d2111fe184c0e9811102853bae1718bdd09ea37da6e5c9ef064a0ddc1718dcb0a961fdc06482f915a2384a6e5c377064a0b8c6e588a313de14044cd895b14c22f7447588e917761fac61a82f903ea032478f87f70aaa290c75680dd0f321d5c76ac4111d4d3ab60ef818b0c253a6e3d28757082202e2496c32506ee274c4cd895b05c6308c65881e1023a23ac47888e911e623d45dd876f0fd62ec46908771186a0be45e4861707ca238406480cb09160ecc1da8225044624b47868f2f026213ec3d38aa11aee041a74cc4091c63151c28d4e2787f210247a38a429573152c28e492d8b1e14044e9895b1d32123c24585211d46389a3fbc5b50a39001e2da8b32800b1c0c17187f70e16) (ReplayFast.packedGroup 6 0x2b3c0a88375061a221c1c6838907160ddc454894d1f5e005c7d0867d0c52081c009886f129a21845948923123601a400c862700d624a400781ef03da079c17d883f1d56199446e877f095a3ebc1d5878b002e11d40d285670ade05d469e8acb12b920fe00986ff0e0a20fa494c21912521f7c108406b929a01ac14b82a704da355c7af895c9253081c00988610432248c00c87d70fe62ac40fd8f631d561b4c37f870505f620fe4ae883f078e3eac188893d0672035c43841518dbe23d43b888f1159e23ac5dd801310de086448d80290032009c3108faf0c62194c00b894d12723f8c334866b0cfa22a431386291252104c20b815110c23fa44438aa71f1208443ef87d70eb207ec17382f69f130a9c7f84aa783de079c17b415191ea1dc447588090432248c00c8f891fde3fcc0a88aa704213fce1d98ff185360f8a7f7c20710122eec17481e706b630d41d8893106660c420a8c9231236006410887df02a21f8a7c4c9231236006413182a104221f7c3f18ab102a31d64041815105d60ed41ae49298026005c36987070dfe1c14430895d107e0f1c7f48fab110e24f4783892906720c4c7c481110ca621bc4a08b7712713fb630c84a909b93fae35c83ea9fd300940138fe7873a0c327f2c0171fc7004c333888c9fc31be446f4fdf8b361bec3884e039c06036a7eec4ef0b3614327edc4db0d79383e1c48e0e9fb30e2417b827d84fa0f8a05fc0d1017d3f5e1c581df1f853f562d28d1c9fa7152c28f4fd18b4a3e3a7e7c38905f13f3662c80409f9712cc3134b39967220c27e4c64d0d893f1e1c683e29f8b09b41b84f0b83f23c2a758c38b1d613f0e36f8b9997320f927e0c67f1aad33de1c680d70b4a0be4409880f167a240467b850c9f7f175478d4fbd85760dca43dc0d710f6309a4a8cd6712a13eee31886209f731a4c3c54fb78c7625227dac0af02b93ece15b826c9f631b7c651cca30a613ebe01480271f5b19343104fab805200947d4c5b50a413e9e2e887010e5615dc1d8814d06d920963b288249adb15246b64fa58cce005a7acc4ef1eb13e8e2ec8f029f4318cc4a44f5981ae3d627cfcacf11e22a52300c60112612626491891b0032077c0ec89889f3b172c3a14eb9876a3ae27cdc3e9030a0f8a245c489091632627cccf9707ca061c0c18c889f2f06340c48c889f2b32341f14f93991a0f927c8c8f31a4223c469b86bd07b61862737ce6f08012596009858f0b4a25944624d2b8e0634aa7c7c6f718393e360f083e510662e8465b4f8b8d421a7c04b4f8980d6008c013825704b60ac416f4f87868a1bc27c2c2d304593e0e20c8cf4837f052c0a381bf03c534b62768d2c9e9311947a484689f0318ac07f8e589eff1a847bec3cd0e793dee2e5873e9ef3074c3094f778986162a7bac1c303c53dce07783089ee314c46a8862a9edf01542224f6d883a107c55143a587460e9403a4ae98e2e1c541d183a515d13dae2778e289ed313b406b887b0a1d3d9e16a83ea9ecb0db414683729ec70a840f682649ec30b4c32086bc9ebf0f1c1b54f5d866e0c427adc03315623d5a7acc3830b362cee17c8b3b0a193d5e2598f5583722a82208c4f7082214c2065c0cb05ce0be25bac51d0a3e068c5ba4f538ca6011c2324f518c962cba2f2c5e517dd3d1e27b87589e671504797c4c708513ca631d86dc9e4b028404d8447135d3c862f287269e2313bc2bb4f0f818203ca783c0d718463bee56882f89def0c7c06e427783d209dc1334ef38c7e1b6a775c0fb09da14bc65186de9d9b1c0c40f890f1d993ba63dc88889dcb199c53d4ecd86b6198439440b5973602d2402cd1d100a241a60dc31f18353af63e988329cd7330c5b34d3d8e4e324c3418a6e8b0b028404f86bc821f0ffc21f40ed806600bc29840cf80c221b2026c3771cc100261a4804d143a27c40678d3d00123b342e585d10bae28445078ebd01da1dac48387711d8e3b644ec40ed8b1e1694506854919be2b9429e80c11cd6043c07681730b0a3b8626084289d7b0edc3818ebd1dd13b361db870313e21cac486891516b61dc43b585a5141a3b1c4ec855711c63382763c3291e7d3af64868b5b0ed61694506858f1d510026067870b0e9e0022746c5ab070e1c42742c403108a1e0a70ec8a31ab239943bf4d3d819e1c2c3a68008819f013450e870313e2002450d80cf0e96285c1db82d31c3a282c32184db1d0a34f43944e858e96285c7798a1c9c3b0b4c50986830e5224543b88bc71af327644718ed29a970bac3e94bc786521a6e0f083e8819f013450e870313e2286406786450db623a459483b71dd10d8e2078bc6819f013450c8ddd009a282c50c8a1d0dbe23a459480cf13b20edc381872b17be172c7768a0e819f013450c8a1b019e283436f88f50ee223cc5d888e9165223c456788eb10122cdc50e8703134e25bc49789f100121d4435583b71af207841f8872b172a1ca45ef83e906f60de42ee82c71dca2a84091878f0016003c1748b8f10a223343d4815f08420d8c083826303da04c434d82290c551e861058628819f013450c8ddd009a286450e89f1019e282c32286df11d22ca43d089d9143a1c0c1db8d4b17be172c77d47a18dbe23d43b886450f422872700c58717a304d429047a18e06352c1f885d106ea1e5450840cf94321c0c06785b514223a142e88d4a819f)) (q (ReplayFast.packedGroup 6 0x2a40538087011231544e487490c92336a62ac9c519e6315281fc1710b1533ce81e903f0de627144e088770152028c044874513aa0cec4d2863705a641044d88467081e10bc38d8c750a4a0dd445b877119e5410626d89c10c6a271433e8d5d0156258404c892105a61af446988cf19862ca463a86291926104c20b85dd1cb140fe4e089c50cfa21dc318864f0ca226c44d28d0113a21c6c1ba82d309b61af446988db19861dc47c18cf391c233ca81ec8770dda19244e289c90e2a315281dc7b32073032409942c98c6a3552104c2c9041208ca81bc6d10e4d0bb63b082eca06b0d9c38d502f8152028c04486310c7240bc4d8503389ba185a818c583137940be2178466a05b195c815c33b0ddd403e37c8b370da2169428580d9201d40a63888901196a2e843e9850d05e61b7a813c315057a0c4a812c41b06b5408e183839b87320e6c03a48cd824623321c3c7110ce20e1c3bf4f8195d61fac810852d0a661a5c27b84f91f0140865758626a03f0d041a18048a03b15740248462a037200c48950198a92146a740c4fb1d0137861cf87168af715ec2b981b10302378254dc4ef1535405e732860f0c26134c0c28ab2a02b30ac38890138c123f0a808c729172a009c14f8aa0969b249c4cf87868e1b2eec5ad8321183a0e3436986f9169a1c34758900f850a1244789500d81d203c40ba4f779eee161a805c0d91ce62fdc644483d88ee20f43e0500993420054438500789b2168c7f75005833e03ca801ca0b142e283c31a84191aa6400633e8a149fff0f941f5829d1ffb0b445594ea787da3a9a574c71b06ea0faa009c01315d10e9600983a496eb004c5ba4eaf80263aba046c0130119249600989248117004c0454037802600da047c013011d00e6009803892fb004c4be403b802600ea6bdc0131af5327e0098c9e956b004c55a4075802601d27fdc7010bc21c9a7fcc55501e53fde14882de9f1b0cb47c64ff5832a05ca7f9c40b0a413d562548f549fe317ac1dd872e9fdf175c3074fe981fe14bc0d6812c9fcb004c01c803705c6220c4304fe3848a143a798cf3115d93ede3a3873c9f5f0b344704fab838a04627d0c5e119253e2e20c8f3789ea17342964d6d8852151269ec207131303ec18c482990520f024b2c58f1839257607f85e31d7d24a601f892892ab0a5c10b4951872a034c17f494d8bd22fba49ac4f5126925263468d569283133c16286c8927b0ec43a14939899e118a40bc0fb102d24d62f0852e92630784096470d8da21c3469249298826110a491c5a519ee1b54612475f81f61d7a48dc715115120fe1dd8ab28c031c042f0872a8adf1d1c39f415189ea1734297406d8c622e12026c5a5193100a62768530804f06ac0d6872a80331d0c35f873e802700a4013801912aa2544014802700261882012c77110f9004e00c89550ca2193c49c801310ca18c44a6886f0cfa136c16986bd002600644aa8025110e0c7403683b1129a21bc33e88cf11b62ca43b8804d10c20f1c4ae81510e510af615e821680db00a4013862100da2534009886f0cfa00644aa8025110e18c4328864f10ca24e4169831d0ade085c1888319067a21c401f8601022e250420c84db1ede33d2300c01310e203ec30081188adf004c0128887063a0b4c49c86310cfa02442b7831106320cf407d8871023200fc300cd6d127a035c09787b51a6e3f6a2b7c09100260094443831d05a6081c15f86010ade0cf4438803f04661f945758c6b0e7a25722b7c56f0625180633e874512ba136c635876d0d7915be07d80130ade250408c84191c163dc4276893c8adf004c0128887063a3a0c6b68871127a00fc06b81e10466025e6098bb10fd901b600988a91fca00644aa8029004e359a034c2bf042d00960128027066e0c2a00cc0191291008e5ad88308033004c03488650ade3edc36c8029004a008c0138019002e0b4c36e88f111ea34dc56787710c4219744a6867d0cd61af43138629099e103c103820d08c201b41ba830d110e1804188831902720d1a036c98907d500664a6801300d221942b78fb71246246c01480250032009c37188eb11e223a447a8b5b159e2ca43b8806d12620c2c186833506ea21c404b895d0d1a0544394872718ea34ac1dd83b9096621843c58fe911521c44337866d0b1e1dfc29085af1279025e1ba801310ca15bc04b883f1251025e1ba83b11e6d01b6009806910ca15bc7db86e311ea1dc4475880917762d6c4a689231236006403689411a7a25744b283b1078e0f341e78935012e0ddc61a82e30e0e0d74251835b1f860f8c0fa88df017a069c14c84f7154534f64748b2911e22b3c475894d002601a44328fb71246246c00c868d02a21ca43938c7518d60eec29384b3083a396417388de92cb004c4948747107e0e3445449298e7a1cfc7c586a1039a085c18c483f80261d1c454896518c901b64758b5b002621942b7883f0cf61a344ae89290e7a1d0c3a385f1115201b46db838d18cb1be4388492990120ec41e3893506ee0b8c383866106b520fe17788f1159e004c43286d90c52081c3008311063204441a3460191ea1dc44748b2911d62eec1d88d5712ba0f1c49a837718ca30d22b7c31b064a18020a8c0130dfe2232034c01302a2221c190806882a30094013806b86660c2a034c01310de009401386df11d623c44748bbb0f1a) (ReplayFast.packedGroup 6 0x29c4d28f6105a618341f540a7814e028c12c825503e6187c63985208ed3172c0a2858f0d9a243c451829b139a27046ae89c5010e0214044863110b61b6c4e488f10cfa334c04c8acf13aa269431385f10ca6103c4de89b10b22136c4da8617022a300467241458d9a243c12289d1028a24844e489610ed226a44ea89b9086e228c14d89cd0152028c0438085011226b42e585f1199232c44de89b11342153c5838469136a0fe462a49ad92c226e44e089c5048a27440a28921139219f421b829b139a35744d6853d0a7e103c085862713422b3c4788cb6935b1b34487824513a2051449089c912c21da44d489d517061d0c1d889b910660a6c4e68d5d011234044d0832d03c23e4a4d4c067011211ec4e28aab192525860448525085e09144e881451242272421b829b139a27044e280a901461b6c47588f1166e2b3c7c189b108c60fe42048c991369248605480a7010e022436486cf0e8e1aa20a2c6cd121e0a6c4e689c1138a09144e880a9014e18c436d88f1159e05144e4864b1362216c3b484190c4e31d433d8c3313a9216e033808908f6271412289d118f227545558d4717fd051614d89cd138218c436d88f1159e23ac59b8d5d0156271412289d112c2248433e862710b61da40a28f83083a16d44d889b51932194c2488401134a21043d0875690b718c44e0829b139a1b3436d88f1159e271433e8627081e228c6ae8099134a194c4d88419137204542a285cb19911dce0ea83e4813309144e8871b06ea18c44e0829b139a1b3436d88f1159e271433e8629040e189c4198d5d0156258404c89210f420834169832b07d60f8c0d583b11eda0c6408a89b88d9b0a6c4e68ba118da2e8414d89cd0db610de4e0824513a20a6c4e680a9014e021c0448633139234a466d42458536273405480a3011209142c787690a4a270421b89b5085e1b344808cb51742326436d83f90c6218e460c46cd9aba0914366814500ce022468989ad0b1e1daa21bc245028a0a6c4e686cd0b1e022403389c11aba344c4d68437136218e42b0c7cd0db510de12287690a4a022421789c50152028c20484630c9630a2178c17106e109161788773048a26d428d829b139a022459989c1085210dc29e86db137223c4567885a848b158406482f10ee60a6c4e68087010a022403389c11aba11ec06085830a7e26f48178fdd048a1b6a2b0c29b139a15844d08c5306360c9c19789a9198e2692629c56113421dcc178851d136a021c042808900ce314c23d90308ac3029417880a3028604246ae42f18ee60a6c4e68087010a0224033847b1aba160c4de8d0f137215844d082f1136a038c2908d1510b62c8436f42f1934213d46ae80ab138a1be414d89cd013224842cd82f11a2a1b7c5a188eb166e2d6c7f08c991fbe12447cb82f50cde380a68ac0a501460c6c084814085e3166c14d89cd010e021404480c901c23f745a18f2710e640a417888dc8ac3343c6ae829b139a029c051811b1a2a0c6c193832f13522694100825b0616194c07485609a2b021404380890ee6019c23d8583137a343c4dc84f5053627346ae806504da271438580630dbe314c47588f1136a3f84567885b0a42030c0748f2705c626b41d7837090b70a6c4e689c1138a10244d8863908322ddc31389c90cf6216a687c085010e02243b9806708f6160c4de89c50df20a6c4e68d5d00ca09b468089a11a1e1b7c62988eb136a2d6c2a384290b2a151438880c1018a0dd429083710c3e26b41868d1d1e4d343e6ae829b139a029c051808906360c9c19789a9134a0454100854504b6194c2144c5389de166c4e2829b139a270405480a70dbe2d0c47588f10192035c59b8b5b159e26a42858fdf0cce12441ba828713920c3430e82010d92269433d863b0f42189c1f68c529a03153c0858d6c986326e4616c1150a8921de06185868ee71dcc4ea86f7053627344ea85cb0152029c04380891a8e27043548727121e2e8436d86311859216e05480a70c361b223b9cd01139221dc68a877310b61cdc4e0829b139a18c42e58087010a022436d88eb11d22d6c3f5876b135a343c38886d10df6308461889bc9a1f021c03283751965216e43b86310536273405480a7010e01943658739138a1be436d88eb16b61c441ba8cb30ed626b23b9cd150ee634044e488770c62343c2d289b50a36148414d89cd13721b6c4788acf0862158c09e81371382106442d4d159a02272468a8876819f033c26e486b90d61372687c087010a02242f88595137931562778d248ee7186c3b988778152029c36487330d9d0a6e43b8c55138a0a6c4d8854d0c9e41144e490472082343a823d0471382271414d89b10c9e02a4051808918aa15342178463208a272433e8b830c3e21dc2ac89a100ce11ec0538087010a160c4de87050cce274456f87150e36275437483750e4e096c48a89a50ee234fa823cc55053626c42a689b900ce022423d8877010e02142e585cd20610a6e14d89d5208e27244e288772083199c820429ba08e272426d89c1138a19f431a8067011211ec62a887712c2026449086ff15561c9c459890f1222244c6618d371a423e0c63586690d7a183c30b89b90cd60a6c0c38551156226840ea8aa0a08f1924822c0a9014e021c04486c90d9e1d24354504389da3552820cc5113a140f601183e499e707846304c55a07a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc2d2910b0e22443436f88e911e62ca46908ce717bd44362eb83d307ba31845ef510b8b4a1bdc2eb890111f624145d08b291a421b7c5ef83d90c2544262cd8578a20f1b0c14a510589de16445a14e1f871a1bdc4198901121e3f1c1f28c1d050240440c38e1e97832f0417b5103867a0cec02451018a9214f287fc65b0aa643f619d86f2a1f70cb44f350f98e0e1c1451250f78aa619546af50f58e2e1c542de83a4a1e7199c52d50f18d1a350c63550ef96b62c6a876c2d3178d43ae0428ab1202143a60248460a1cf074c1f250e58cce2962871c71b21c30e841cf8074a1bf11b455950dd8e8e31e486dc71721b30e7c6bd50d7865627e286ac41917890216143808484fb0a0c13e501f8e7a1cfc15d84cb00292c6e2b388ef1635018e031901ea047018c811501d80c64072009c06300250e9603183a496eb018c5ba401580c600526bdc0631af52ad60318ab48093018c024404b80c6012a571c06315c501d6031807499730ce465c50d380c616dc2d98074a1a3066c7b950cf86422a52866c2e3064237de6fb8a94a1870cd407790c2829f1e0c0a7878ea1970ce472e50c9863e032a642c0630bea17dc64250c780c6226c2fd85f90029431639e905506310e6e031839aa1873dcc18590c1852642fe0d183aca17b183c75680cea1772a4485cc66714dd42de26290b58b1a2c742c190b3832e41e2738c3c906d60aec3a14dc5839e37126e1cdc31ce2185a858c41709a61112857c5b30b1542b68568a8b0df629b2856c6f70e0229aa855ca830dee2a12854c3cf214f018c00a8860a14b3c7c08180db0f361e9a851c0630b720e9438b50a183420c2281bcacf122222d43fd86830bae40dc610509f9aa214ca84ec115063141e60e29078a137073c0e38586a133109c29e509786fa3f7a84ac3cf079a3c9a849c2d107c542463338a149f6b15e42b981b31f69423e34f873aa11b2404845ccb5193142260048a08a10f07645f450858a9a3b82841c8df121a1cc2840c29306d541fe1ea8e04a0fb126423d507b80de172283cc0c502e541de0318015006d41d652490739426248c4f25001942e400450950718bb23962837c4b9092a139a836c1d31b4541ae38290698fa233d2833c1e110ea3092832c2150621418e06b831f126107960f181e50332011c0a35061833e0eba82fc33b042d417616086a6a0b7018c00a88a8a0b30acc12c505787f2119282ac2bf1d5d3c1e67b89e09d5f018c75746a584324152351c3271e0d001617780048b8b1a8c04a86a48b83170403885c4a01f007480750558e3e00227b6c0331ed9414e177800883771bf40dd40058e3e0012716c6ff1c5939660188e58a0a318e46aa504f8cfa0b223b4c6390ed13d661718f589cf3251c73c4d27865a349a67bc31f19ed383e18e8e0e9d1b1bf47464e9f8e123a7a826c7051ce9412e31a8f829eab02847aa45e58e0217927abc0331ead4126537866714e1411e23284bb08d14116031801510dd3eae0628faa97a7018c5e9504194a22a2c70c8a5ea0631ee443e502f87f21882814c4090a413ff61d887289fd71ecc3de8131102e08c27cbc33706113e4e2ca876a989307646244b778c7e2ddc20c8c449e371c4430982871c07009c80b4d858ba216543074d5d85ee0bfc17380dc9a8f00fc19482349a53175c6494d15878e0c42687c5331a032bf45ef4ceb82220cd418a4ce58132409a66dc5db1711334e2ed8bee998f03bc19f830a993f155c639c3450de53156141827f0459314e07d8150904b20941cb4c4b9b0a0102620c0ef0a4130ce1f283eb053a0b52618c32d01aa26a4614c6d1168530661ba8aca919b0ec47c9469d919a1a725ffcc4b042122c645886da97fb32ec3944b8b85020a1c1f54b838926123430c4b07822a031a555c5db1e35248e18f892293ab169460e49d18b22184a4e6c90f180a3afa4e4c18707c9271619d8d8e9383303416a49b989ea178461049b58e5606d429749b1836a2aca4d6c4ed1a4926a61c889a58b5e1c424d0c5ad07fe142a4b0c2cb1ff9248607d814290b70f1c18946cd81fe17ac29744b5896e12d221bc7eb16522e2a14dc03f06522ff212acbeb1fb90916030889c828b0e3c1f140a98cfe34aa053c2d307d502965958d5681473fac30b40998616030464f408983ae184a043c6b107cd021614083e280cf1ac47ca40658632090c189406380ce022423d89c5138209144e8829b139a02a40518087010a05142c780630b0626f403284371242272404c89b9085e1da44d88463081216444da4099848a27440328085010e0224033847b028a163c0318583137a0a6c05389cc80cb018c0a2858f0d9a243c14d89cd138235744e2863110b61b6c4e488f10cfa026456789a50c4e194c20789b116ee30c2031c1450b1e1b3448789c513820a6c4e682551372018c318885b139202643b489a50ca626c2031c08904aa10bc4dc81450b1e0a6c4e689c100ce11ec6ae89c5048a274405480a5014602140328063086e24844e487691362118c23384090e3617fc2af858b018603140b88141066a0e9a3b4cc4116ed09562e581450b1e1b34487829b139a09144e88087010a02243b489211392334c4ea85f1137a029e2c889b519d61c6c21b89c1053627344e2824513a224844e4867d0dba23c45678629040e23ac5dd81450b1e1b34469883306ea) (ReplayFast.packedGroup 6 0x4a2e1b0835d0546099a944c9f9014e296a936c6fd24d94a1e511927f1a392c5e20c8b16a50b2c244974b2388322c8a941ca49148a3084519528194ea297c6c08a40a4ff16945224efb9df61b7293ec06524f7030401b527994be294450d8b7113d949de5158d1d142d49d60b6808aa3cb496410a831106320ce48f252738e86160c938c4c51bad49be146830ca4db0e0c1b041138116044c063515b86320c448ad8036a4d7160c92d858aa4d347241865267a0f20c62932ca1f14463084513526394be29d46108a40a4c3296492a8bdea4bf00dc189525da2ca1fdc92dc1c9239135063938311121e0c6c6a05259802a00dc7578318a4af0edc5175255876e28a2929c01502e533169288729198a494a928d2510d0619fc53752538e52244469b86bd14e228f45b38a5aa4a329c43468a78a49744049258540a49f0ae41598294a36b46d452d4fc587863f12926c5d714b1492e2f79076a493252433686951cf1491e4a4919aa48b17c429e5243956a0e7c920c7510e2d48fe0e590769bc3378455a523d98e2288a91dca2d1a3a28625afcb5f0db548e65298a1d20ce27ba91bc09507a148ce9199156a46b29442768a5ea45b292c9168a52a46734748bc5231949e28b452e8a1909da32641718e52a45f240447d8ba116521b6c3948a88a45b2524524522b8342068c18652299452455451752278cce28a28ded1bd142d489653e8a4114be29d48258a82a44728848d98d24a4432884529800514192ea61968ba8a43f0cd41854d058582341290ec74f1785486e36d88eb16b61c447c689eca4330e6c1865217835e2aca90accc51291484e56391ed0b05484600a84c3207d414644888c511962234445905110dd483e4a48a2705c60e0c766520d8e2216946e651efa3de2a2a905d1f1151541462769050a413125c2065207944e1a0c5155205945a2864171835ca40703a407383a9052a01d2900ca7f14862a145308a77083213b433e8d52a3ff11344f651fd81320c528fdca8914f628fc52e8a73129210646628c74a3f33c544934fa59f4a22a242fc2e310bd47de17183211bf547d68e191f322f200148ab51f3801228c28f8ca7f23df199c5424b0b961624ca8f6c08f1bad106e1ae841b07e147ae2f791e9802a25f28f3c53f0a7a045401d51cba39638128f2c0c50231478e53e868d14e946c659487eb0e561b4437f8a3b236229ba8f0c015002d477e1958864a3bb17d42c151db9fea1c6a10ec21d0e061bfc514421d843a28c28ecd07923af065438d51c9818647228eac981145e1c1c53e51d39dca2a1a29bc07100e60eb2216c537085947465208a7d14ea297c3b48a82a39739147635187a30e472a8e7c91d0e0628ba8e6c72b0e524664341919aa39746ac54551c9832605ca8e3c009143e28c45118a27145228ac20c903718e947165098a0f143a285c50590372379470e0048a2ea383298453b8bed148546fe1718bf296ef136c5bb51bd9426283c50a904b141536be5258daf14993f8e3338a86828f3f8c36d40f7828e05240cc80f6a377289c5098ea113c946e65158a17089a27a28dbca4d09da296a8daca4d142e2dc44f451b3944613b451051b1984229628d7ca8b14fa43c453a51ad883231d28d5c6f70dfe29f278ecf1d14f546a66ee86e2a30b2a24545918514a5469e5448a8b143a37741c68fc2a347468c53a51a5a30e1ca28d1ca731492339c52b51a1860e0c3419a80f4a33f0d04183519d9516175c52f519b8bae295a8ccca850bae296a8cbc41914b1462e8c58a60a32b29dc52b89fd14de27946948e4521d9464e81b904aa323296c5428a7114f246343468d52a31f2a1453890f114f125e64bc89e6a31b29c420c8a3ca317290c5428a7f209e29da8c4c6ff21e1461e37b86f914fd3b967728a80a30b169469251838bae29728c0cb850e5545fe3a88714a2fb0d9438d517b943645e68488a16a2ef115c24d840ca2eb199c82d517394ea166c53151718296363c47f516f8f1a22ba5dbc327176d45b62a08f2f0a7d45ae0eb8613036e04c28b4c20d22cf1a4431451659eee375c2c54b478a4203245a351638d961b1415782890c9a0b727e6c1df03c23f32415c82b078145860778fd2a10f421c1f44e0782aa381a730c32b1cc145762fd915ca2bf2cdc285515d8bf23aba8adc109068d2c7e3718b1f1ec145660e483731b8a0a341365157945245563338a2aa2a700541e690c4a2a300e418c514f8efe45365cd815ca29719ac73c514986e60adc18c4fb78d423eda84cc5472131451e10a8318a28b147c47c80f2a287085418b51418a4204dc28d5139985a17ec89c513f889a279289ec3cf02260c6289dc66714bd44e661685f9002944de1c683e4a26b199c54551339a42185a898c015112144be13e82cd046938f60ed8e3c8e3b0e9438e494192820faa7d2cfa5111944b600a88caa25702b4083512986f62fa2893c59519f5449632089fca2471d4c39f4ba98c822ea487651218b1e3b72877c37d1e7243bc418511f8092119a16fc25904ae0a3c16f511d8666419288dc32f007e1b8c5d9812ea2330cbc01f8af4a22f28ec3338a3ca22b297c879d0f314b1444e0d18520a2231b243a9510f828206440f1510d85b21b225ebcbd70c293ee634a8fb8821f122c08750518d1a4142651c4ed19461b6a885cd730e7a1a7c83b4ce78bae)) (q (ReplayFast.packedGroup 6 0x3c0e78189531326272c5398a4f140628fc5438a7b1432169434690f10e4e082c487890d122632d46618b5b1a422afc99d8dc11d1e104c3378aa89e071b6c47588e911e62d6c5948d210e4e1cac6ff82ab1dce2c943468987128e29d4524878125be3c0a592c72b0e4e0aac6ff898b129629f451d8a4b0b4a3c6a176d1870c96186c31882ed164a2a2454586db11d62d6c9a092a9040e4afc50e91a511214afe4b2851b0a42158c09e914106292c96176864b0c9a186c3189343257e46949a9886f111a1a34592889aa6a7146c29080ef0ac52c962d990d30406408c18d888b164a232a95fc63116464afc5398a3f14f629749a7c68d26174c2c63852bf8c622c8c8c386db11d623a45ad8b29257e26fc4c3894714de284c8cd91b10e4e4cae34a83bb0f014afe36d88e90fd62ca44788acf257e270c4a58a3b14b227fc5ef85d7083225346c08c211daa4c360da84f925894afe33786db11d22ca44788acf11d62d6c3468c7518d625243368c710e4e0a9c4db893f141e37047ad51a582e22b1c074934d0b66080c90c51a3959e31aa8c2cabf082639623cbc1f505ca082c3cb516382e21c3283dc07320f51c360468cb285db461c325864d0d560d2431891630e1a0bbc8d1895b133629dc5298a89140e4aa45218a61230a0cac10584191bf60fec65180b705d9468e8b1864b0c62468c5398a4f147e29ec52e9183257d468e325916323462b1c828d0510bae232a8d1c6310c9a192c8b186db11d62d6c355870d1646461c2c7871106ea468c30e922b2341468e2c781710b1a3f1424c91a48e1b2c8c8d189d312b6294c5448a1d0e1a1b6a8d1d34f1646461c8d1932b14f6460c346930ca657468c6ee91a911d22ca49958c710e4a1a3498a532ba4fe4caa8b1c64b22c6160c77085450a7a04442b2470d8b4a1c328b1c64d0c62458c30e922b0b9201cc9a68171245f00dc01d8544a2c7163c355916313a6256c5298a891516287438686daa2c7163c3a6918722c60ec49a58a73150e29ec50c868d245e30729a5cddd235223a45d08b292695458e6e9836d06d6065c2e48073093a35f48b1534d8b1a12641cd8fc59f8a0db2087c10f26994d463378e78a69f461c8fd86111bba46a447588f111d223d45d08b37159e2ca43f58771269648b44e9895b133629dc50392a914862a2c5308d11234e26a457f820d134230840d6934d8f1602143bf534b8e523b9c9a58949137e261c4a38e1f14e94d2e4e1898b1296387c53e53499dc22b1c9a3c0370a8949260139248a68b0a4c1d751a58736080c811830d0636032493d931906320ec48fd86dd11d623a459b8b29245a32245308a5714b21a348d253438c964d0699f8ee10b1a05c401d533f8a8a4cf608a8036a67729cc63a8a7aa673290c7ed8a84a66f0e3450c5319a632085a99ac3a52341029636d868d014915862b0908d949e28b48468a5ca6671a9c3a152d9a5b22a22998c4db14654ca69948a58a65f1c441c69178a65b29fc7c78a14a65729744db893f148a283c36e870d8e1a23aa994ca7b135a292a98bd21905164c5a993cbf719314c9652d8a3513f2332426d82d31a7734ec452509f96ce106484f5323943e28846968a26a6330adc98c4ad9873e2b62990c57f1eca434a925c54924954c7e53e89e7142a2c1492a8dd4970b474c5c29300a63b2ca43f592bd1486298453b931b9a22308295ed2bd0e4d4c4e9898a3aa6330ac414a531787360daa98aca3b11fa4c4e5258a6f14b24c462768c20a61f12f426586caa61b4bfc3938a3f14e62974985ce6b121d4c265378a7f1476296453c9251206f40dc5b353078e9235ca8d7d187235d4c1667b88c4a60713b47165301a4a21c9a97fcddd1cbd4bf63468f478dfe397a69acaa109f23d1a02acd3500aa489297dc41d15514be69708a4ca5ef00e48ad52f1a5e2005a97aca79014e27fa979c40b24312c8e5438a8b14ea297c53e8a4116461b6a978c76911194bbe2d28a4aa543497c18c833525414146828889aa5db386452b52a1a54204624a2c09512894bae93d9026a403480452952e98d0618b2973d26b22ca375c972c09323914b8e96f8a48a4ff49fc52f52e18b4a2a0a96fc5a514e94b7651f8a8914ba460c75d8bdea0ff41fc3b552db923a1c4296cca2d25af1dac1ea8d2aa5ab2474388837d14623e3c50445618ac2488a969cb6714814b46388837d183a2822922d2451de2364a69aca7514be2a0c69a8a40a59f0df41c68a08a59b47549649224a11b42343b552cb821a41da964c711160a199c3b58a2aa58f1b6c4748b290fd6498496492c723654b269638a1f144e288c2eb8c20a58f0edc9238e04a58b396431552c3945229f44ff8ec713cd2c9620c8b2496471a3459152c1876e287a95fc68d20854af639592b9a572495295dceaf20ee0c5a95cc68d25494ade1ba80c906194ad61938978a56728a46358a26a56328ac0028a16a55f28a40028a14a55b031401b52ab945a0edc8fd52a995121b6c4788acf23814a9e51785a5144146166889184a54b0edc51352a1839a4a82951c76f1d45460e8c18a88a54307142c44d119a22294a91ecd2b247a28ba94fc5d714454a761908a1ca5370ccc183519794de28ec72d9197087d4a662c3858b0bea375a94bc361252b0d6c0d8815ea5271c1c866529185021af2947c9df1a7e27da946c0a713f9) (ReplayFast.packedGroup 6 0x11d44db88271e85477e4748b2911e22b3c50f8a2714521a3463a8b670e4e103c51191638b964cfa857c63100da193432591f3215e458c0048a2ca36305349025163a2c6282477386db234b23a45948d2aa2c71b6c8ea800911d22ca44788acf11d62e8449989ab143e289c4f98a2925660c94346920f18ea397c5b3840f0966104c2e581b91446396417385451fc203ec08880b32236276a878c323025d42be53a8a87145e29f45028a1b076e0c945e5cbcb129136ce9288728985b434c2c3457d8032192c2f885cb21e21874318857d26a630b4857837522c60dcc13682b7063203ec8d28a8714f6293c52e86f90b4a36cc75f51a58db623a43f591a524fe37848d3cd811d7e29228b1c1710b0200e495050afa2c63f12616c06f1eca0e640b891a08afb00642f885cb0c62163c616857f0afa0dd41cd839906e642bc13682b7063203ec8d28a8714f6293c52e8c651b623afa8d2d3150db623ac5ad8c65250137866f08a40a1e30f1c32680190bea4bdc0b88f6506da0ebc03881a320a311ec81f4fd79b6230726f0c5a5146537169088ac69b8717d48474c2d86da15fc00c4c299482106452f475b9bc21c52036c75b00da490c8bf4b2594f239844ff475b80da18c4326864b0c3a1d6c5448a0711220cac5928b151fce163c2da80c924f603845298b430aca45b46884b25940e29fc53b8a890656290c37188f1159e45a447487eb112205c450e8c290b9630b40e783c3226248442f785b5164930b67b291b098531fac0b88a43065629dc4cd895b13a62b1c2c685b9156a16d423d8273073e3d9452984a305e20ec412e93410f2e298468884190a623f5c61081b71da11d6e30e806d0c961934318875b113605c46148b151fce2e042da927b01c20ec42b2916d23f530a653d86ff14e630a42e590f1040e456c1d883c5078647ec2f78014985305c45639341156a47ec1d88f648eb71874036864b0c621d6c58a839d1fce163c2da830701920c6c37188e9165230b42e5857f17020ec49168c290e5530b6828808f02e22e042c683b11dc230b48c2475b8c3a01b4325864d0c3618c46ee91a70b9646943ad87150e361b041d0839f00ea12842c08dc523620f146e151b186e63ecc8ad4dc5911a4bf4437475b8b1e2ad42da857f073e3d946e291a9249e23ac47888e911e6005459b8acf165234843ad51a58126025404785ef242205c455a8f6523520ec48d251a7a34e4144563871b0b0e00dc01c83650631414621485b90b6a344c9a39050a34f023c0b88ac70b1a2ad47708f65076246a461691a591d2461659491b1233625249265161962a080c55a475b911a222c437882d1232219444388c50dfe31d4635894907762d8c8c242ed87620192036c06d05da482a036d18705da1d6c8b091d3230e172c0369300a2c3474c30e91610636408c0398b852102194c8ef5161a4a218c436e88e916521ca41d88f351e0535068698520970b05c49a68ac68eb70bb43188d410ca62e148e99251230e420479a83b10eb5420601b808f10de223401d808b011a222c00b854521012e168c385cb170942063b4912c9c0729f467a8a829a830bb492891870c62380c78181711e6a0dcc7b285cb04da0adc6a091d29e6b05c45638f6506da163486981a31e3712642e44f03806e4542701d18723a60ec49a54d9da46a498a6b6c0151135350e840820496473b842a24393a0ee35b2176c3930c96290c3268a07151229fc53b895b13a60bb42e591870c622c8c6a18a61255210646c086db11d21fac8108ed518421a3c27c8e59035203fc0da89ef234e0cac7e1833506ea3dca6a1c5ef0be644c41e1889102e2367484e4b25a6362982591ca770c62281c5298a890db623c4567916911e634844758b5b1516266c4ad89d30b96169438886130cde076480b439385da172c8c3864b0c9a186c31883931646350c2e59187164a2c1c4df8987128e29d451c86db11d623a44798b5b165234847019352964b172c5924b2387260bb42e591870c9619343188b231a8729cc51f8a7b14ba1a346a18b66964718c48c385cb16461b6c58388eb11d226fc4c3894714de284c5ad8b290e4e4cac3954b078db623c44748acf16521fac393872b17de1a344e1894b147629644ff8ed5083236049868c2087270bb42e591870c96193430d86310bde17cc1c98f031e36226c0b880e9160d3c6e8b085cb0db623ac47488f317422d6c5948bb11a421c9c39582ab1e361a4c3468a7513fa28e44f28d591cca0cbc01f8f3526a13c6e2e58dff1316252c53e8a3b1c061484074888c9e0718c4325918705da172c2f785f3164a29cc5278a8714f6169434690f10e4e081c4898d210c1e226c3a684cf213a341400a4b258db623ac47488f317422d6c5948d210e4e1cac59282ab0d261a3453a8a391492356496f8e8f0c2619bc0ec8e7887270e4c5398a7b21e2081c44d909d1b870f0c00a43939e060e4c4df8987128e29d44fe8a3914de284c8228325052e1b8472f88eb11d223cc5ad8b291a421e043958e03036a146c290854b0192446c4f243939e06140436d88eb11e223a44798ba116b61dbc5948bb11a421c9c3958bef1bfe0aac773868d1316252c53e8a3b13fe35647328e030a3614842a580c913ce446c01f8c13036a370c550860d15620e4c3884e038e561c9c155858f21a61c4430982731c05))) (q (q (ReplayFast.packedGroup 6 0x2c1a9c5d38311514b1e5208de1258d4e262f8873aa70f297c93f876b14454e1639b911ca58b22a496293838ed621829c0c74718614dfe1e5937d802a2312085c10b006d047634386af023a2a8241cc83912914dee36a8eb08efb1df44244e2b8e0638ac9bcc7031bdd4dde2aa851aa6eb0ee45f453738b721c529b8c32114254dbe0389280a6db11e4217536b89ce11829b4c80d19d639742f785f317a530c685187148b5f16bc618419b8332066c184536793b61dac4f65365816603729b1c4f301b54d868b2825ea6bf002c17481e9252d4d761b083b502bd4d6e2c681a11e350ae615c836ca6b309ac1b55357947228ec6ccc6ff1b314d560648efaa6a30ddc42f83e703be057a9a6c14d10bd4d2e1bb832107c54d0e51182e3141d4d062eb8a34a677028404e8618a6573814504531b89ca341298ac0a1013626dc20c8444a61b07f494d52ff811e11ea97ed079164501060208446a5ef1dac51352c78ed6287a962c5a511894afe7b28c2c907f0ee441f4c8780c22ac44368c86a5671a5c20f8626990f2a8426e8c86a557081c18852a9878a0f0c6b652a1813a027c1f44865802a2192940c3a50e35493643484dca49323cc69081e11705490e07d812ca4831bdc2ed85dd15422ac42d583910e21272647a877111d62d6c1c889c90e21269601980310c5505161668144872b0e544d24eb79562209475b8aa0907f26a441f521183be18621fac4b30a4e0fd421050cd81f604c2606d04914e92ffe195832d13ad2b46513868d145126c6867834d95a230d2036c9b1069a483c036425f81d21482036c25f181a194c521821914ee29fc4d88a851512266c4ad8631143a4a7486788eb11e223d45dd8acf0ee233d4557841300da28c410e8c35219a0b8c1bb81e71df63e240598bfe981b30344d89210981b097c03691f29363097c544834d00da29dc3268a07065618c43258a430dc623d43b888f3176223c4567876f23e6186c53f9169181a1c6c1d28481136243aa71ec3fb20e126c61ba899b12b6274c19a830313de148401f81e111c2294c8588e3d07ca04c416689b0981b19342dc8ab5074a080c5c39107061a09c493d931905720c6257dcf6d0c4d097e6068a7b00da28b457d8a8114e6494410e8631076e34ac487890d122a330c4048771267631ac12f92111431097e4e5899312a60b8c42f83771c6e0d6c50182a103da097c3298211147e1f843348417029d485e1018ab50e35303657d8c0d24230d34907d241074a16e48bf50af9a562882606c63116fa243c60690aea34b34ac5044c0d80da2bec10e8db30ca60ec495e85cb069a18c43a88c4f181a4b1a857cafb00da0d343189251043a377492091a925624bfc1ba88f111d223d469b8b290ee234ac4f982d31ec2182c1f54afba15e483c036864b0c9a18c44a98993139629cc5168a03147e29ec95583b70d1a25244878913122a1ef46618d210ee24cec63587a10826081c8758afb19d6226c18d85cb13d602ac01f83f103c21d74897837b1cfe1e0a857c34d00da0874907864b0c9a18c485786db11d22ca495e85cb2422466c930868d23494846875933f066a3b842c191e70b6a1592907c06d0c9a18c410e8009145a289c5148ddd23521a344788e5f159e172c2eb8c7514464206207933e869b42041a6920aa3bf16bc2d6877ea10342041a691d2a10342041a6863123be1b6a8fdc109006d477e4748b2924a234aa57dcafb267d42be8ef86daa10301b4517834d22ad11462a284510a7d32061908a1a981b194c840811500c92f2e61690d317a12c1e0788d40835b06dc0d6477387060b8c1ad4411865e00fc07f86e111d223cc3f58bb10a6606b60d68130869b42bc03691d50c961934318834d13a6256c4cd8a77151228c45458a7f140e290c3b992a914c2083436d88eb11e223a44798b5b10122b3c3f58bb116ce1a3c208837d25b6124c337866106b60d7c36a8181242e3202208cb5b14c208341038a311336256c4e983b106fa4b6c249866f082203ec0da831715420c6c19a8ab113de062c0c38c0c8823106429884111b0213e40dc8e588ee729dc3258a430c9a281c518899b12b6274c31890eb06360cd436e89ef112223ac47888f506fa02ac08a8b5b159e1dc496d9169092619bc3b9868f160e0f940ea81db15652c1e1da8aa10b562ac23b9c6290c4e081c20b8413063239641d88772869b42bc036864d0c620d3453a8a8714fa43ac18d925717950d36857806d0c9619341a68a3f145a29cc53d868d1406272c4a9863121d60c6c19a889b13d602ac695837d076e243c48a8cc30ee24cec63583e5082e104c0ea8e58869b18c436d91d50c96193431888f111d22b3c594834d13fa27fc4fa868d18ea1c9c5b3840f0b964cfc4fc434d8c62192c8ea91df11ea1dc44748b290c9a0d345378b0721d7187470ad2eb06152c1e18d8335254a2794695837d07ca076c0428b9524910d368ea91df11d22ca44788acf11d60d3470a8a590bae2c1a7a1c3fb258938564a5898b138623d43b888e9165223ac5ad888d022a409c18d8335160a49544f392db07c60f940ed849321d50d365ad85670d1a31d463589490e4e00cc20784b3077e172c99f834d25b6124c3378e1516ce149c20e8937135e3f841758e589c2b26dc49f85ab1c290d3625980330d1a1e341a5834d1fc21994755852707ea) (ReplayFast.packedGroup 6 0x22c433d861b00da18c404984bf0992131485a81d718da1b6c47588f111d22b3c3f58d9d1506255c4e78a75145e29445028a7d14be33d431484ed22d21e8410388df1d360bac50d8f6d066a176463e83149b3b2d6c262809323aa18742c685832392163c3888375061a48ca0ebd1d50c3618c49ca858d0b1e16dc0a691c902e6147c05585550db623ac47888f317422d6c5678d211b3a2a0c4ab89cf14ea281453e8a5f13da33d48b487a11eda17647d180ff03ae1e226cec58f25911f0e45880190f864174891806c9ad710a423d90b48f87194c8ea88b1003201b431884c9098a42d46b586db11d623c45ad8acf244a1f0c9644d6b9162132403684c5216a024c329861b003218c49ca858f0db631fe47588f116b62b3c9664c6d8abe43a2458c019121201b23e1d2f91bc249fc971904b25dd1b0e97c866725dd198e13882948afb1cfc16093a084df114483c8c7e821f294452f8c2714350066036861b021e00649cf826f190a0f242be426fa71e0066087864b00da00642fa8c850d4209bc3a38c7918f62ad42dc8291272509be0878a7300da006464286a104de15869d7873c84df2a1c32585f114ba172c5168a3f04de293c98885a50cc62202137c7370d86192c51f85f114ba106464286a10b9628b432686310ace29ec13782070c5622bc45a88b7198620243fd8d2118423b5473286d509f20df437e89cb1326254c6ac866f0efe2e6c3ab826326be1f0a137c2c30c3a226c8ad826f01d249ba00cc10f00da006456988b08033043c03688b1021e29cc53d84a30ac201b45438a2d149e16943b58901198630143258a3f0c9a280c4e5899312a618c400c83b11ad62864636889b14ba4234055841926220fec838862a9ad716943b589070ee223ec40d8901101e32d43b982e3157e0c747588eb91fb20984131817a8ac301b42b08b5d8e8e313a2b0c10f00da1584458c8b100320f3c6b648b1879a00622b0c06d1b8601b434f84a3021e2a1c30d864b0c9a280c2b0809500324ecc86985b30d86192c30e889b04e2441c90183a90a3e487c2b14561945a28fc38f85670a4a364c1d893b30b1e30444f581e106523ce401f8833106e1ecc69081330262184c8b580ad0bda041c3d6889c821f01b408785610bee17d4458910b00d922c6036939f0c361cdc2be4561a71e043a0dec3cb1e6a022a087c64b00da18c408785f50bee17c40de874718f231ec55a85b90522139436d86cb11e22b3c45841bd80da043c32585f10bee17d42e5864d0c3618c40de86db11d21fac6ce86db11d21fac4798d2111e22b3c4758b5b258e4e1c8d380fb0ac20f349c641bd8be217dc2fa85cb037a416c1e68d6a837b47540de48b18cf61a848968015116241120dec5f10db623ac5ad85f50bee06f49a98b5d0b1e1c441ba8cf1270506f636d88eb16b63774968858f0e1e06f41e690952732429a5f6ca4925be4bda2b0d387258e0c64103856117da4b8a2b0c56125ee35a43154d6b94ea28145208a5f08320cac37188f111d22b3c3f5862b1a7a14ca0dec6db11d62d6c968858f0a42146c2b19141027a0c4a087c64b00da043c3a38c7918f62b4c55a85b90b760a4427286cb0d4200646b593a2821f01b40878018832306f40c8925296bb080c8699352821f01b40878b5ca45706541d64b5d8c6248fc32586db11e22b3c1e783cd16b93c6e24c858c96bb370c39d912d002a411433d88b196ce222a087c3b10c961934036863111621b6c47588f111d223d459b8b5b17761dbc56787eb0ee24b1c5ae8957132e273c53a8a2f14fa2944502832b22d20f3c1e6905b0946393c50d8c6d270e4e4420c8f990bb2043a727c32b186a393c75c8eb303ea3b425aecf1b076222c4318806d0c9a192c8ea8b5d0db623ac5ad88f1159e2024636926925de4a9c9c392c7076218c491583750b0e05341af866116ce16945245269a3aa18c436d88eb16b61c441ba922b879e187493485869e370ec4458806d23aa2d741e686310c9601b445886db11d62d6c35f86c10c9a31b41e7858f0c3a10ac9c5922b1e361332636d0eb066a15948f34b5d8c621b6c4758b5d0b1e4a9c63685a5141931b64048edd237d1dce37e8772916301b41d8864b0c9a186c31891d5276616dc86985b31162255c4cb89cf14ea28bc53e8a0514820cac37188eb11e223cc47a8acf17621dc48b483cf079a4e8c2518c6d13da304452f84190c56430c69a8a1a98db3a840f0803f14360f940998203256d22c630d93b321a6163c31893b116ba080c458924e96bb31b45ae92d0a763186c9d986310c224ec29d9c5870a42071c8e453b18b1e434c968871104060dd41389106a75f0f3c1e68dc31ad94eb61e68d6ca3630ec48d853ab8bee442a9d4c9bf274f4c544d7510b878e442c862539f98f22ad41cf8c7aa47f17c491f939ea5df4bbc53e5389879a3eda91fd38908a2370c00c86a1247d24b65198a35141613b449653a5944e288c50f91b318414996368870724c94e8e9298c7ea73f17c49c48dc300321a849cf8392a7430f3c82d4d3597760b8c19083771d72237c5538d34a73f17c40e581c7272e16320d6c1ad007e0b529ceca2f14364e6e1bb832127330b8c5a3539788a22c8a9cac587239214825cec15f173a0b529c5c01527154e4e27286caa72329d49888a50a71f01b41e38018a71b00549624b0780de)) (q (ReplayFast.packedGroup 6 0x471e08a9026a0f31924328864f0c62494c8e34e0da3e61a0c0048a2313e6287c20c84db1c19394e81088cf0d7938f6729850a993b1d2c6184385a0f230340eb90790c9e47d485986510c620e145418a41140a136c169922514fa330c33e88d30d790e160eb861b1c7a41e48fa864f0ca2499c8ea91572166075c8bc9227070a0e0c17181d724ee0ec439f86e50a36147c2c780c925a224044078c9ca4ef2fcc4188e36a44f0e0c171863114b6280451e831d244e1b9428d851f0b1e03246fc92d0a44f1cfc39d83b10cf62fcc4578b669c7b499c83c81d70c9e47d485986311c7a28bc5418a511482297c50d82e309da106477fd1d520d229f271ed07903ae47d4933864f216619449d08eff244e41e493381d70c9e19448fa90b327423bfc31882e3070622b471e866721e60c6c19e92ef10f6279a77fca2b236e4be493b86fd1dfd4e8647f8a09142e27c45068a0b141e0df42d284db083213b4169876b120224144838cb5180a34843b88c890a62186447080c901f6074c4ec88e3028147d693381d70ca241e48fa47d18fa22d9a9ccd2b115094e5e541868315154e4e5178a5115164e3e4f68a1b24ae1132087c10f13d94dae52d8a4d10f627a26b0c08b011e358297dc03b011e4daa966d2510cfa29fa95bc337204d42ce85981d69c7b23fc71e866723aa28ec5258a59160a4bbc2768419241a396c4808905196a30146908c890a62186406480fb03a605049c84e3da3aa28ac52d894f138e29348db8a01147a4be48c692c9120232d46028cc30fa601346108aff0c560bac71e526783ae494e3289223866e43aa7b7cf6f0c4d47965798b6d040e0ec490a8aaea353330c5b38a44a16735ac37282409c972db407d8e4a98af07cc62b50798c92075a7fac5d723953af62a48d6a981310646044d6b9ad614fa75ad2610d1a48f2725d2ab1ee135ae29e8ee108a1356e530868d14b133fe7738a1c98db28ec3468a42964b292c3468a52845f08bc64442418e761cfc458905c83af00640eb8a8114f609047f144518b0642cc2c6424183ae29ec30d8019150201b431884510432194c51f824120e24e34527873511621a9c82e82bb056a1cfc9c78ab50e2624f60ff82948e6b136c539867d1396264c4a98a5d16ce106427688b51986354c5818d2111a617642ea84450d7a19a49488fcd0596392c30c424183ae01b400c8a8108a2194c51f84db043229cc53d867d145a1c1c30d89cb1326254c318893d048229745b38419115e22d466188091606348446984450d7a19a49488fcd05963efc30c86170b1e17642c3871b154205341ba8e97240a4d4c527445183ae01b400c861b0cba1cd459288b108a21f0c44d4b25a0e24e345168a7b0e0e2a04592905d20aa356c44d4b7d94ba13b453987071396264c4a982e3063a198c83488dd076a107c405878b1d6638d4334877e964b293c52e84ed140628b404a84c9098a12fc2c1858d18da16ec83c8217204e0c6419a83b10cc6286239ac1d71406006432e806d145a29ec383861b150224f41208a5d234e33fc13393950b0e160c52791c9097213042768c6d0c3a198c90f8a188cc70b8c75e8e3684cf469c9d68742849f3ad452e41d783ae01b400c824f20e2099c38a85870b061cd426290550e36065493342e1a36e4adc53c426783ae16e455a8019049e41c4133820307460c3417691c90b1909be61a8a1484cf18c4133806d03ae006430d824f20e24e3432e85b90b762ad4139826f235223d43b888f1159e23ac59b88e90b1e19ec30e82ed0b1a05cc0558b7d05c20b0415f915a85c335ac17082170cc6456c1ba83b1164a39849664d6b93ee27e44ff89f109da3a6a5bec93312e6289c51589ab13e628845148a091446488c9298cf50f42124406c92fa84df22c4137426780da075c00c824f20e2099c38a85870b061cd4262938f23c9099e036801903ae194c1279071156a16e42dd81ff16fa0bb42c691c900d6099a176c4c508f5099e10c8631029a41e4176826696fb22c46b5424f96fa075c1278587029a01b400c82410b06186c31891a724061d0c9c683b10e363fd40628015204e11e418d83a50dc623ac47488f510121dc438d8375164a4e4c38392cd06ba0b8c73089f0a72728ac73089f296fb01b412781d70b0e006412086310ca62df29c8c1e113cd493e5138a2b143e28a47c18a2296fb08640a691a70e8647241d8826704fb080403542678db62df447588f11f46207c4198bbb159e46f4171832106ee30d442f934b04fa0d6438381e9053207ec13387f10fa9093e00c81d700da09041278cff956a480c39d82e10e261874331424f956a18c432981ff0e761d0c38983b1249e198c162824f19fe1b6c5be88f11f4620cc567934b23790906120938f8b0e160c8ec9396848301b4120865d267a1142120c73b0e262ad46c981ff249e4cfc33191e7049e090429d8314a71b16d49ca530d9f1234d2966d1b7256f3a6c50b526f949a285c83189e8a4d3295c33e8a5aa4a728848d9850ca4070f343a151a7879e1d0a883c293032a01d2874cab50e264c3285bc377142d42d619a8118a11b1f0c01b4bf385c62d6c404923322422fca838c09301221a9a7d1ca271456287c5118769145122c626490b683af22c400c806d03ae367682e91229ab70c643e1c0c51ab6163424c858683af00643e1865d23aa) (ReplayFast.packedGroup 6 0x31cc18d86c30dda15445919157263a28bc9c78a50a63b455c9dc92d51442277c525837d076e078441c4b238e761cfc6e186a116454b6e36192d78a9a14fc29e908d884e4232915d22b145e294450d8a8b2386495c9da522b98e61b0c76c833b2113455c844800525aa28828abd22b14a538ce719863d0c6a2802719ca3d0c6e27d2639c1d70d861bcc2a88e3318e52f3e5108a4913be294c5258b2506fa0edc69581e1107224541948771179e27da639c6c303ae1bcc2a88c7322ae48ac96a938f145d4b569dc922b0b4a4b5448088fb120e32d45948771263e1a348d292d71246276a915ca1d151628c49b989eea2af31cc36181d70dde1bcc2a88dd900961d248ab8a2f14ea286c54189ed14820ddc171844d01ae078426d863518360ec440888130e8634dc5d8867b11621af460993bd058a281482a8258a2af1b0c0eb86ef0e9231cc379855122ae45e41718cf712f131ce36181d70de615445288a21149228344ef837d03c20c7c6398a53076e20e45254c7394a2075c63986eea39f2b341ba92daa353080494d4c6389f2318a850c6830c6a46a271dca290bae38b242bce9b10151b0e3618857066e428445480c3018a0c2c10092b690af1b0c5288a5f145e286c1718857151646748e78e3a90af1b0c5178a1b05c6294452f84ed14ea273c4cb895703ae215c54180a70de6303c4f685591dff290420c86351dfd303e1bb82e309da078406b831f089a306c74a83b50766202c4098bbb0fd634844188d7707d62a841688e9690af2b843a4869f0af91b0e42b8a4925c6295c97b8901120a32d46908c8901921b0c51c8c0f14e2136c30c81e113ca48ac1a18b3506124c161d68195214148ae52b92f7120a348430c81e113ca240465a8c89019223ec40d8a270dfa284c19e886f02120c4c06383b12699303e42b92e314924bdc47d8c0f14ae13b4513930514de3ad674d8a1290af075c91588571d6a42ce3a793ba9d6b215c48e86c32166288c51885d71d6a2bf49d250b383ae1b0c91586ab10ae159c19b86f30aba02042d290b314c2356c96b50b38b4a247485090b30e224f2c96250b38b4a247448093c5196a2b346448537032a032459a8074810324745228a5314660df41db85d71d6a302498e890d0daa23ec44f880921663a3473281bb01014f2e1ba80e1061148ae42b86c303ae4f3400493cb0d86215c9e681d724554f369538a2314624b542eb8901180a4e92915c6ab0ace002497c83450de6360c48e85a525aa23ec5948eb514fe344474d8a1c9b070df448e8a4514a6283485983b70b5616a40408bdf04f62434404877290af1b0c0eb8e4910ae0cdc379855d277a42848e4921f0612080c915485783ae1b0c72491570dfa075c3618e4910ae1694968890121e6360c8bc4e499abe1d24724530583ae1d2448b930490af075c42b8ded18e71d246e64857948a1b0c519841914420df40eb930513be157452686f3266218d419d89f7251e00fc42b88328d87075c3618c730d860cdc7194c738ab20d0c37946c38d8631cc9e453cb8e9e40aa9e4ca21254e288c5188a090bae32949e3cf4b13b531ce36181d700124be42ac8c72a78b240447d8b291d6a34443e952f9923a4f0c2d292f8a78729145298a0d13be0edc9e0cf051c8a2f7a361d3c30d8542a61a18ed28d871b0c51092a714123d2c4ed892319ee32d4369890125a11b0e85493c327823d2c36191790dfa0b8c78353c3866e3b4c719ce3321414f068548dcca14342842c353bd812641c49de8742a77f0d1476950a983ae2b846af87490d421a7c2ac873f21524c163a4873f15c21a7c35081d727760f3c84a9009002a0b8c98253bd838e41f62c3907d0b194eee19b86ee9d3b103c267845e814f2a0c5178e9d06ee0b8c18d81e101ae0be45dd833b1062029c50250a18b1a41ec24c90bf214217229dcca271492284c9b989e4964715341c981c703962c8c2c653b7879e44b29dac44d068a27b2607d2e3181d4ec627691079c0a4de44864e3381ea0c241858537220d020649d89b300c221b43c388010efe2e6c529927f0bae381448a8771122634844868809121e30141db8e330862156447189df0432078430b83e709ba020416a4e33a4fe378494184190daa38cc29940f58186064c07a53ad8aa231ca566c6d5159a0c229d0cf6d0a594be697c8a8b13de28749b9c2e319ed4be68e78ff505c63c1c97c4ff5941e3fd450d50b3a16628829b5cbeb124547fe545925723fd4be652f919d194a27b2783d2d112021f4c2768f06a5df00248f99089227f288c51089db0bae3292859ca5114a629147fac5d720fd303e5138a7514ee466c83f48e394a2294c4fb8a451fea277a3e8c49d0d9d0e168ce926283af075c1c286eb189e16d43728c0e8dd70e140eb86eb18a2075c32786490dd642cc1c287450e2e0dd461886510e7e0ec456f867b0c62163c82e84c508a2409c18d833d23ea238c3e88a27227e2922933ca2325f229123e8d26725de1f4497cc44d13c11f4617184ed10f627744f387070fa14bbe51189f3143e49dc4ed5267946627dc522933113be106493348e3942627c45078a0b11c649de20c84db24cf00fc7b752278ee23a828faca011456285c85b831d05c64daa8dcd1b91499428e176858ca0f31d148518c508dd70e140eb86510c9e41e46b586eb0dca4dcc38a85bb1ac2)))) (q (q (q (ReplayFast.packedGroup 6 0x2497c834527a21c2c17780090ace360c6c753cb8b961d2432486fd05c61c2c17793cb27a249fc6f68f06a7a313b468e53cb8c921bbc18d86fd05c629149e78ded12f624ec4d9837d13be07848168e77279627dc2d585a901963c329e7c4f7083a2f129e5c37d10262eec69088310c2e0fac26782c50d9d4ef63bf87830eae1f6406882f905fa0c740fd53b98d56474a9dac3b510bd4db606c85a70a19207e0128a5d149e13b45168d1d004a28b4177881f150d42f600e90bc8f031a543c043878ce60e1a8e6c71f239943be1a490eea4bb16d492e51eb8be647aa7e6c09d1f9944663229118a2b3073c8ac510989de442205fc2e7017d4b3635592cc9a6b00c469a4eb7a5423ada13cc4b704f1321e6ff8c86a5f702749b650bd9bfe42f280bcdff202d20fe37b883e9c731c1471c43878dfa0e1a808c09f20213b1618f8ec4a59300d497d44118c8a10424c0c9812591301e20f8c06a4bb49749d74fcd80363f3288dc645223545660489158a2e33b4c8b8500b8b4e402a494c63d12511a9617786a4a62f01cc98b52e78a324b9a5a8c70116a1442637d9108992b164464a40bf89e602fa9b4c33526d149b6171926ca37f1bf48df53af8b6a146a216c4c708594e86558877f15424b5c3ab4d1d85c6169437e8efd1a394e6624884009f870ed40ec8fc2a71f2a444758bbb064223d43b88eb911e634844788acf05c618cc1bb8efb01a223a44bf89b7127e4b2c52c8e9b19ea2abc2788505154e1d644268aa107ea13543075379813a027c1f5530d97ba23d43b888f1159e23ac190837712f626cc49d8a4914961c1c67a8aaf083e4c329b9c0d90b4e3a529b6c1d90c164e8299cc5d9263f076430952d78d0e083c31452cb8d0e3e2431451b18d0a2a8240fc02524ce2864965831d14060b8c5278a7b0e0e093c40f8377236207fc55a871b074e06542c352cb804a293c52e84ed14320b8c53d87071d36202c127881f06ee499c45381f3236300940eb862107f248c42c78587236249ca945c3b90d321cba933ca4f14ba28645449183276147662eb8d98a3272b4c84a856ea2af1d1c9d7856ea21f02bc945508d9dfa4b42845c463081e130429880fb0282443c0f1819d0b113b763a183130d421a7c96540a78e064c7a04bd2ef1455009605380250aa214fc29e908d1ad50096053809703ae0cf43798559004a4074715c2010a0747ec8134025a1160094053811b067a075c3798559210a494404b821d238a38ac2818a269c57029c19e81d70de615648458025238a046c8429251012e08747158503144628a48c98a1e8a073b741db8d2b0a06217a715ca2b05c638aa842ca6114ee266c4e98a7f150a290c33e86350832412c26d92011ede330c2ea85d911a64ce416982cb189540762c192090c4138ae8db8a79233238b2053c097014e38ac2c3858323b23cfe29f90850a8938ae04b80a7004a087484581d724ce3cfc7158a271442288c8d98a2b13b628a450485d71a52078406b831f199a243c4898a1f196a1ecc6028d2116e204cc296861707f200f449cc40f12713cfe19b86f30b0e160c07a906f06160c24100861f074a4db480e4e2ba4ce38ac1db8f3e9c57422c9338025043a4f0c04b92511c5608741db91cd121a24543b8890f237613b460286cd0f1a301465a84ed043a1f4c9bc8b7b05d20bac4d38a150b06175c235852d22ae1992715c4ed13b2175c7155267804a025c8459373066e161c07a8891061648ae0628201204d44fe6cd83a49c77289c51191b31c75025e053922b03ae025c89f83430e2643a43798309026e409a89fc0972456029c3898ab50b72422c0eb82030c42467c183830d081a012437480f50b1a41bc6eb8ed98982119a706ca4513be292c2eb8cf31a51025e0538ab50b72422c01281d7012e3b647a592d7273200245138e331c19025e0538ab50b1e422c01281d7227e499c0f981ff0012289c5108a091456276c4f981e101ae0b4c31b91a5143e025c6a351a58a9a479a89fc21d26e649448d2913f26e646949e1931f85c64c7a9b9ca5325b628c28d2ca0f13b246942eb8cf2a63f0edc6958dfd1e7d4bbe1db91b8a5b729844ad899b13a627bc50e8c0f15094b5e1a281ff0c423b4c20652678c424b5c60b522b804a029c0eb93bb1bda1bbc376833b0e2a163c55a87170526188460b854d25dd45de1db8838a2af09847b6508b804a029c0eb874b193a1c542c78857174e40b46f692ee9ed31d2c38b8715156a0a4c1488d6722ee1b3a42bc5b9156a1c5c283c291097f1b3c6e784e4804b029c0eb87450dde0cdc05387450e7e2b7c1e78ae303ae1bbc881833b1bda1bb442b8241076241742ae84bf08c60fe438b8c5106ea163c8fa8f3f0a0e28848d98a0913b630940128dd48a0f1d14377831b0e7e0ec42838f6913b227c4876908b10653da627682e31ed2279c4eb87070cc5141e56f87450e7e417426283b1141a277c5258ea10e0e20c4404850710bd3cfe9338a0e90af029c56f87450e7e0b040eb8ad7193a370c377831b1bda42541e7912d201200548538fe5118a13b406b888d06ee215c17c4c739736057a053cc73066e029a591c76b00463cfa361c63d1409029e63986c325b62c8c05391570dd235aa053ca51014e286a8abd1570d86075c376855118e60c6c98e51578d860904591cc7316461d249154b2383ae) (ReplayFast.packedGroup 6 0x2db47028683040e243c66186290c6218d431b93bb146a27e46d3874e995f009447189451ae232bc00482171eb938ee92986f2995f04dc4718025128a35c46578e3b1eba2db410380fb09da172c2978885180a2b3c4878e0516fa2a2c6d38a430c6a47026d3c1cd128a41dc2618da71dfe43a47d5858a9c7725146b8833b0b962874995890f180a382470c4caf942e2a145b68703076e2f7c07d890f180a3862471c137004a32bc47187451c75392e1e6911c91c71d1461884ed0b9617d42fb8745125e269c50b9001142a400c4718df113e2276431b82d31aa6107c20e871706ea23844198c0519863afc55780ff01fa396271dcc31141d369e1a08da6995f00942fb85f5026e172c6578a5f1436416c54184ed079a44747ae8b6d140a081c07d86370a5e22145678aaf14f932be01285cb026e17d42fb8caf141e49fc8968a5b270e0df41e68905120e4474690877113f233241698a3511c234067a589e0995f00942e58b7c979f2cdc5ad88df195e2b325bec5a509da1bf43b58901120a32d460287d31a422dec0268c8901da3a9c17582e91ce6184c3ab81e10f32036a471ccdd0676158639b9065257504de0128561026e32749e44137928a35c42e588e316da03ec0e69077097a132c09b8a5f1516495c82087031a0104de5b680fb1eba0cdc97c84ed16fa14bc4408b5b258e106472586310de6157409b82170402487a5bec6550de6156404c8217046e1b22471ca1d143616947fa4561804a17dc2fa8561103f215c83b8eaf15e51586793909509e1020601285cb014e28342b0894514a638144878081193a29348508a331ae20cdc7a58f5d16da116e10b82010131020652980250b96381448780810e9e29348508a330c9e4eea040c5670c921aac52883370de6020476988e3179e080422d8d668ac3158483c8a508ac300942fb85f526fa215c6e640a7814e28b42b0870714f515860538a4f14ba13b45168d1d103e0bbc9338a870ac22a046428a7b0b96293c52e8a73145a13b417186d70ff63afc07d8bc5083e106412788a3279e272c4a98993181e27ac14b8d1d150e0bbc71d8de70e6e39bc501863716f939be19c91429c77264c4e58a5d2462183c99c84d91cdd158664286a10e8e158271acafd262137ce7a589ee9837100407e8df2814f207c0538a57149213b451385cb1836441c53b4d83921a381260dca570bee17d48228297144e292427689bf128e261c2e58d1d14ea215c3a28a71181e27946f89323147227f4537831d20160b8c27687071d362f14331889f101610541da8e8f1c6a39e242bc3cd09e31d24350873c814f207c2e58d8310ae029c51191b3145613c460d8a31067a3b4c50f821d1999306e51785cb0e8a37c46f693a50c62354492744f19442172c5118a2b2016360c51789ab126646cc4b989db20ce163c2d184f114621a0c60d89f30c6e354c20e8e3b14520b94173875d0cd61e0a60dc9450676306c85383d10986162c662cfab0625306e0e781cd062513c651091b30b96276c83383e18b1e3142053c81f10ae3c1c17185cb05de306c00480a71dfe4b6c51a8a5b136e298449f897f0c6a136c34187031c0a441c1bb83b7121e244448984f1101e330c69b8d21261233143148669252239cc30b83e125df2a9c9de52db814e046c276910721093bfe2ac80470cb6263430281cd0386368a053c2ef25b64bbc34180a69837207c42b8f0705c6360c2e585f50bee306c77f8a5b14be44b43a283771be24c8c51a89f91c66136c169831d079a1cf452c867b0e0e4c9435e88d3101e1f4c28282f89dff13b4171833d1e963bfc3a28ded264618c49e193b108324c446a988890cf61dc439e83b1079a38dc43253b189da40ac1e6873d147641549d853c3a31a2f143838a789dff3bfc54153b1862e1c1c07d88df11023afa815c0151115306e40f8d830bee17d442b8f0705c6172c9d887450e2e0dd49e189e103c20c7c60d8bbb205620c494453c38e8a0b8c81593c327960c7c43dcde710f54f2e27682e312ce249c80489d713ce402c14b863705a61c1c33e8e9b0cc6233c40583b50d7a383c5f453c385de379c8fa53b192ae273c52f8a83132e303c4f64f078b960bbc5268f0714a61c0c1db8e052786243c48a90a10ee228cc71b8559067a362c4fb4f079b06294452285cb0e8a3c1c6f893311466106431a932313ee0b4c8ff8e52a6470d145f24f078e8a0ddc4ef81e120564a3c7838836a3ff19f4525502b867633742ae86f099bb196c8154857903e360c42b8f69145d215e40f93231b06172c1778cdd0012195c8ff93b10e961bd442b8714a763297c9d88a8aa3ff0bbc8ff93c980124f1e3a5902c99bb207c9918d830bea17dc3a486491ed21bbc19e8cdc9d8b1d248164cdd85c627b482d83771d8a1a8466e53239b06294499193c69ed31d2c3248f690dd94f1e3a582ef205a0022991c6491ed2357a943c6550ab2357a783c7151b4334846d04d838b961c2c6c18f07144628ac51092a7194a4f1c9914f079b061c2c2e593c91e0e4f2c52d927f250e24146908cc9279b3d2c51a53cb8dfa0b8c38584ed11ba237c47d888126223d2c96353c99b9a360e38582ef1b064f149e493cca78b17d42fb87491efe429a97cc70b24fe41fc5304f078dfa0b8c38582ef1a3a13b493f8f069b071bf417186ab0e160bbc9e593c5270e)) (q (ReplayFast.packedGroup 6 0x46bc8e7d211236730148e751af8b4a1c2c6618f4b23652bee11084ed180a03b465a8b7b1172327466187b322862bec7b489e9236a49bc8cc8a01184e03f46108ea70f42168c6fa4afb980a32d44e79041233a27b493c8a0501fe03f42968ea7083e39648d748b98db2020488386d9010222e457d51a18c921d246f648b9998646847a588b8a34319246af8749250e1bbc5b3888b194f05c46534afb8db2020464e8cb504422dec74787b315f62a0c4f6930720c603ec1e3878895f7330c65a85a512462afc4f4899f13ae4c1c3a487a11b86279c8049169034a2bea64ecc05044213b464e91a1142e28747b485d7143630842d28c711416244c9df8d21238332844ec51a1993a08848d08c0509da4704908cf69233230847a58a3ca383301427691c1239f3d2c1c251c1998616949df91b3a30e307447d8b2918e22d9c52151a1844232748d98f69196a450c8d051b399861ecc8b7926ea3433014820919d01f62d2c10391aea287169449183d513dd327611086d901023a3c64e9107942e4c1c3a48dc31e4e42862fb907987961cfa64eccc3112a4efc9918749117346343134895912a3b145414895996a248c76289e884431b640408a49112a243c11090791171225636c80811492088444a86d90102292434188b99172294a44ac6d9010229241108c9d112a2924529863713ee41e448a8771122634848508a330bae28344bd893b0d764efc4ef46bb863e078430b86bb07d60fa41c4838b07764dd283ccd291495225636c8081149208844078c9d14a6428451990790e16330c5068567220e27dc18e82d30f423d2c2eb89b31276277c0f09143071234ec1c588949a77136469d8e7ea28743241f5882f165240847f8928b1ed9441e36c80811492088464e8a53214228cc83c8a0d1e96277c3858cc30f66159c8839143112a31348b7c0fb1c1b30dc5a54895936624ec03088950b6238328a1c6691495441e3358a4aa0f3294c3558a0d14a21d3c1c68c71122a1dc47a58cdd251d327611088b99d1e22b45284221941a29347b48a51193a294c110890f164a31c2110ca4d193a2c946618a4d193a294c2eb8f6914a21bdc1c6897b12760d242b38c71121a244c48a8b5b0f1a34843b88f8f1b8216a445c89f7063a41e431e8a331e96277c0f088e10c2e2e2c1638221190e42f6253862ea0f3330c2eb89b312762d9c83c8a33059a3d2c47089de917329347b48a51193a294c638890d16b63e3c2d486f71b82441c85e8219198630142eb89b312761b6455887871172231c323867508322e947a18532a20f29347b48a51193a294c638890d16b63e3c2d486f71b821e3466185d7136624ec1a4856720f242f63378a4aa0f31e1c03087f9118e219c33a918918ea4acc7b1841d1885327698387491b8632749be85f70e7d417e1698637063a402c2768cb5101e3014661852d0f42107482f89111226245469b8d210ee21af48039079010a2e2c70783b905ce4bea83cc7870efe231c3ab867705ce38b282fc41f1fe24a2c3938f6d15421b4c55f8e0f1d2d400e2d381dd83ba184a7b8c90f11a6228c7b886169feb076430b4f718e5e0f6c35e4f4fa4222ac27a1c0fb1dfd3c1e1e28dc49dd3418c7748ebe9dff081c5a54ed983c239fc6434e8f8e8a1d6a6d3c033005e00c47b843d59f1e0f546384c9d87924dfa5b5c74b0eb51e26189905f06311bae2ac8f4e84cf237471688fb2659055e0b7907c814f1bf43818a8a810302040538a2d02ae286452e8a8900da460c5398a4f09da1c0c1db92dd1c0a243c602852d081e386407d89131a422df454382670dd60cd481346eb93d6157c02481e116d5099e61890e904023a3a0abc081014e28645168a731326272c4a98a5d149e159c64e8a8727022a046188da71406099c2e58c850e6e0a5c375833513d629ec31b84ed0e0e19f40ab8d5301fe03f420f841d15423db441382630f4245bc62146eb9326272c4a9831301f6055c53d42678102029c50c8c9d150e4e045408a731b4e280c31b8a5d0dd629ec33e8789066a27ac024826724ee28fa133c3350abe099c74783010e353a3e89f871a84cf30c49c085b90b762ad4389820323420c3406190a30b1a099c8378ed88f13409c8fd8ce51f56080c55a858682af19f4169863709da354c297841d110a301469b8acf11461af48b487a11ce61234335877f17d21d5c0ec83b502ae1e226d3cc31040243a494d83a51b4e4e146424da78dd61884203901c995f18d439a4c9d814e02045278a2d14ba2864539870b0dfa2df42d2876b0b9617542ec8901120a1bac65a8cc3049e34840268c8905d6032464e83f91396254c52e8a4f066632bc5018a3f083218f47a14caf866a0ccc4f5855f0092078423484cf0c3132765668b352609326e31b8a04826f129c85e4081804a172c05380811492295c5138a13026e251453b8d711c0a243c6028c9b1c3104de5248a27004a172c52b8a1316fa41e453a4081804a172c0538081144628248d98a21026e28ac64e8945146235c43418b6d01f63864602890f043a1c9a64ec0250b9617d42fb90a7079a3d745b682bf01f61cf42978745110228bc95388e396b6260209bc337144628848d98c9d145e4a9c9e28945146224746b88b6d01f638644408b3716b6473c46f4081804a172c0538081026e238c4a28d71195e283c5308a5b1eba) (ReplayFast.packedGroup 6 0x3a9c2008df510920b947e780608fbb01143be87750eee003c20e87dd156218bc1c48f8904211f1e08f890f235e175c7a59356844f088408f8901044e10c43e38c9d8aba27123e3c6d901020d1464e84ed083246cc45a87fb0f8d205626d8814993b2ab408d8431210a410c7b489d5a33a461c4ea4aad8bae410a113c2210432047c487890111a6228c36c8081044e046c1338c9d10e62bac3f591af09da03b45564c9d8db20204110811f1146234c480890f044e099c1a291af0bae1cbc1d88c9d110a2b3c955862899973d2c5204c9d8db2020413391af0bae4a2c7f8811b09da03b464e88b5160648c470c852d083e10743c2878f0f56211408180d1157e143c2d18400993b13b4076811b043246bc556c5d71c323fc42968dff2516107c04187850c521f8c3d582110016040a40ac9610d79099e74793bf148237841c68c651475089e10c84ed044e211c06b831f03c2099c439887d15d61fac3dc8815112a03b478a9063026603f402287750eae0b9431481e71995099e42381e1063e035c10c8267110a222456787b9112a3d4a423c9ef23b2279a133d14316f6086413380d7063e07846138b710b1e168c4238aad116a2ec4099809b008a1df43bb8ea71d2e181c9489198955b0cec314820716960c4401b83c31e0d211e7b48a8b070b476453e4267a12227b2113c22710e62bac13342279d1e099c45a8bb115f60e3449185a518ca279a08fcc05044213b436c8081044e1aac4238385143a175c70c8c210a5a03ec505840f0c9e047c31b89f11e860cec66e8b4b06261d3c10a83c5193a221a08fc4ed180a175c6108a0b125e25bc4d38aad13e235e466187a105a6301427685d70a5a107420f8c211c321ef465a81e1065203f43668d3b1cb237d4119811f0a1d2ab66028e1901f6330c7064385844e2ab431a86370442211c60287b3196a13b41c28a070bae14b420e8b4922de035c18f81e11ea7309c5b881330b461df21c2c22109da30140768cb516f6089c55686350c621aac42386d901020e141a291af0bae386429680fb081e10747a18b4b062608541d883c5230a2f4c51d889f011e38b480380ab1b8a0b942c78df50a153d0e1a280470ab2368c7a9846703ca101c04984e6870b08841138aad0c6a18dc42386ab198630143d98cb509da1b640409143070a424406b831f03c2309c8318b710266168c07d877d083a3d0a848c9ef1c320cec07d831307860f144388c9d9b8a05c42dd80f9018d2ab66618221044e211c8488b67242245bc2768c0501da32d45bd936d1986225456287bd1692473c918831d05a61e842d18c9d24a62ab428752538eea1dfc02181f904693276661880f112a100464e884905ce383c03052319e964ea28e7ccc316921e848e7521189da30140768cb516f6330c3d980d7063e0784613906316e204cc2d180fd112a48449888c130bae281a908c77d0f4237d28b7ccb5228613b460280ed16f627bc4cf89d70bae417a848ccc316ce0884423916f198630147a590911485473e2768c0501da32d45bd850b157e22548da516f8432330c3d98cb522de035c18f81e1184e2dc409985a3112a2d9c3bec0450efa10028b7ccc3180a27bc848d16f1c310e163a78cdd0709211e11386d90102211c8484959883225628dac75710824e62848ce8f1837424450d48478db2020474782270f6608844238c1b0c6e18d45028a41277e2bea60dd1b5140a306c6618f4b25a5306e66187a1132e255c3d98cb513da043c93c80d703c2418c2d188951826306a8daccc30f662bec1a293bf148246ce20c862d040e345257dc9ed20c603ec1e38b7e908f089c11086d901021aac65a8923108e18dc57d8e331e96275a57dce8f180a0f1c19d831301f600dc75f85cb1e69211e65a85a5157e13b460280ed009a248c11586d90102330c4238671112a2bec64e84190c5a081c19e8d14993b37d43d08b499e9627d257dccc3112a275c3d08b671be9225620e8626908f1b640408cc304cf0cec61b8d14844f301465a82210db2020444a8227142e28747b48e19143603ec2d28c8901922d244434227912a099c1108afb239e0884423863d09da089c8d98f691939089e2768c0501da32d45bd831d101e1ecc9088f6913d246d4937919901ae078461380fd1d4e089a908c4ed180a03b465a8b7b063a203c3d99041233a27b4087927901fa3a9c06b81e1044f168c20081331082089c3ab82e51995473e1c68cb50b4a450c38591870e2223ec5948c71140e18f48d7cf4b14852bee44a82670442086457d8847980a13b48e78c05196a13b436c91af1ed227a48da9199108e309a8d7cc05196a13b48ce810f24f2211e6108ea70b46191c200884711753d0e77f862e95f732d48a193bf0b4a0e343858cc3180a13b48c3871111f62ca46388a43083214c47a1862e912b099c11086d901023a3c883889515f6329e54193070e92370c82d85f70afa2b8257dccb5220e13b449188b915f632767a58e3295f718c46af8749250e1bbc57d86f90fa6329c7f24afb947618f44ff48b993d24c1c3a48dc32142402244acc0509da22541a293bf26461d248c687c78a621d8e07d885a84cf330c6028cb5044213b436c80810692327445c8afb12de24bc50b8a1d13e23da42eb8e190f42286c29685a50dee107464480ad0ec61f1c1334afb844222e460284ed15f6))) (q (q (ReplayFast.packedGroup 6 0x23ec59486f70e4e1ca42e583b11e6a0cf492f408780ae3da452d86d90102295c1138a61141e021c52c813905960ee44a48911122a34dc3b8813f146a3d2c4f0831f0d3504fe31a8fda827329147b48a5b0272176c2ee897f136e1e3c3d4813f196a1ecc6618abf020e418c4f08f4b067a28d431a8c6b040e07468fd8314827f17747b48a5b12fe24fc41988d3121e25241d8820913f20c7431b82d30d7a19ac3058be907164a2209ccd99122634846648613146a078468040879ed2296c5308a57148a25fc4db893f0b1e168c2d38a59027217742ed860912c2021c55083b9129224543b88c8d07cd021e4db893f010d04e649f89b712fe291409f8cc30f66169c2d18d9903a20884488891512c204e469b877107721ddc18e831f13f227849df8a350c6a2052110c3bb03b2366448a8771122634844bf893f0c2e136c51a8f4b13c21aec83190ed18d603ec77f89f883a336644898d2109aa074451a8f4b187627820e8c6ff0c6a22ca09fc90f1b3225242ee85db077204e655080878cd63a5a02bc6d90102088402b8a13010e3a3c53a92e3071a29bc6328901196a41cc09c826714e104e63248d5f260e1d243778dc3027204fc82285f707960742133c0570db202041108a13010e3a3c85c8a74810f13b436c808114ee021c1338a7525c61bdc60e88fb165210dc5ef82ab0c8d099e7b49250810f29dc0438a7525c60f52043ca771ed229c42eb900b137e261c4a384ed14de1bfc694890f1226245465a8c051a421dc470c852d200e03ec13386c312c2021c14b83b90ef6326455f8cc91bfa3a9c3e2c2e51be91dee2c7877706360c5418983c51b8a00e23bbc58f1f291b0e0ec80ff0c2e279426d8f4b1471099e20a8d77147207847a589e4810f402c8a540578db2020402b82270cf6088413386c3010e441c1c685a509da2b042e585f50bee1ab46529307117229e47a58c65231a216448046ad9d5e41dc44140878cfa1b640408a150b4a13b43bb8cb5158a248c55f8087133e1ab491840878eee301407686850d0e19ec043870d0a5d021e1c68c2f03b24ce40da88ab0ee2021a3bbc67b11461abc307870d8b962b02361c67b096a2a0c983874915c2370c2fb905a896b19f453e426784421b640408057044e099c3618a1d13a6266c2d284ed0ef624044828cb5180a34844918abf096a4ce44f791af14fe10643488c2f0a611b0e34b86991dce191e2eb85a509da3e3c6528901120a32d46028d21157e03b470c93391bfe30ba133c6d90102015c11391e31515089e7b48e8f044e494454242279d1e4b32107c38b1561082619d831323f60cec188821506263eac08fc3731eca09b202bc6d90102015c74788bb0db2020402b8e8f044e047c48088d3114608841048431041e18c47248e32841f10642768267071a169438893390da6369c8218b6719ee175445788b5166e2c0c3fd8b7b26da26840268abf19124c54298881507f6040c80787a70f562ac43ac878504f6083c3e24267886228146a286c31505082636c808100ae3a3c113811f1202234c451883304420824133838d0b4a1c443698cf70c8e18dc38642679936329a104c6d90102099c1c685a50e224ce43698cf70c8e0824386c8b91e9628f4361c6491c91082667b85a5071a19c433982088c8f2d244eb42098b0a13b46d3831d05a64dcc74a86bd07d60074068860b17d22ac43bf8d5325961ddc20e88b700861d5c3f7820884cf3a3c5028ccb078e27b41338a830e92370c9d5873e84cf0f1c16988e106ea2b2c7af81711f56235c18c93190e19015e08f890f04ce089c110811f121e240446980570c8e1dec63886c315591dee545838d0b4a319453f464788623da43238e3309b62ab435e82d3140d015e110811f00ae243c480892b0ef61f7654587dd13dd1dee2eb877a925746bc6388cca908f0e3469f4057844e047c48782210db2020402b86468f8f228c419858f0c1a1c6c1ba80a280af228c41980570c6e281c5a4892b12d6275c2eb86ba80af1c2c48788d3114620cc36c80570f8e175c50389ef21da0b4c47083b106ea0db41b5871b1f56235c55a931906311f1e4698585114620cc80587c7063e07847748ca50c2e39fc017800101fe163c26a896115d11f1e487884680af1614276811b169246bc18e82d30bae47647f887272516401c35e900b0da613546d380830f16231c33b80571c1e2f649294227844e1b6404087c71d1e22ee60d91068f8f089c08f890f04cf28748ec8a14844f047c48789011146088436c8081044e099c21886350f8e327474793230e924b845418c1d0df229e23e3c6350c8e13b44ea8c2115861f1c2d2804d0876183a3e3ca8b0ef746ac39346479ed22a148ec8a7884cf089c110811f1202228c41986d90102191c1338e8f0f8e1dec43e87b915f61f762d28cf70da630723bdc7c71d1e08643bd85cb184e163c19d8d15158e00e23e3ce8f117227b433389e68ef71f7445c89ed0b4a1ad43074647844e047c48788a31066088436c80810f8e211c0f0831f01ae086427686d91a7621cc43e87eb0f7203b46bb90631fd204cc07d809b008a1dd43bd878b1176191c16583e916ff0ec45bf4d3b984e163c10c87dd0b96175c56388908fbb309c2d18b7109da4db45bd81e1063e035c7748dff005e03f469d81330efa1f746a88ea69a771ec43d78bbb0fd6) (ReplayFast.packedGroup 6 0x160c2c6814d0b1e024c04a873f15c6492c33d83b103ae4eec37686ef0aa60cec5749229100a2a0c5028a41244a1db46a24805a2f220148df44f189e2207c353873b0bee00544468017189e45d240fc8b91c16207a45cd23f1cf5207e87b8c4f09e240b445c900f0e7e1cf42e585f7278a19ec82280152012416c815912d103e21941be8329123200ac41681e108323c9c31e90211aa639dc40584f909ee16ac2d48f0ca01f47541d883cf002a402482d912d214e207c4328329123200ac4168f3903c20df47938833106e0b8c40787d31a4243246de84f717063c32278d00f21ee35cc35084f10566416436386cb0c361394290849524d541662d9931aa01f3df4807855720b24196071808ca0b31bb4828c61b0a3d0dbe802836ea01f024433d82c1201d24ae2a9892aa0874a64290500f9bf22c04627873f0be2172c57490c501f6403c53a8a41213e297a807cae9201e29c451e909f14b5403e57490e52172199c51d8ccb1cd6228a580c64f1601256631b89588337066c0f15003a51e29327fecdd11ba641427f8c2b716213c6e048811e99771bdc65d87269a2705c46898ac69ba301c46e84d139e36344a7edc4c51f9f16340b8808e9e2b327478a4c6d98da28e278ad0771e29327619d8c9c9f670cdc5f04f69958e3e927a9cff704b53d0e7d5837297fb1bdc5fe4f3f958e023202bcf0302e2015c81f4f1586762d2c5e9831280af11ec7b280569d1f009c1f24097868a363a02bc071075d009602b80970be2009474785f1078e3cd49174eff964a2922724c94b1316270c55943d187a24aea5f6c2d9042a09624e6cbed14e921c62d28ca126cd025e04b89cd00ae21c401285f30bde392419b86490de614e48134e498cae2cc429c8e4895f7195c9d649cd80ae21c404b86491ed22bec8e189cd1e9642224e6c8712386015c47f89cd0aa23bfa57dd3ad2726273696a931d13be0c7c50642b985720dc2438c05710e2153404b86550de6273419b854d12fa469457d91ea90e3273402b8b6b10e138ae36786c5056a0b725b5c33712e3471c4924871812e2dac4e6805710e22a2c5298a1d12e227bc9b587dc90e33c5404b8b6b139a015c4388a491496277c4fb8a51141a0ca40f0838d10720ec4462811515f61e22438d187139a015c7158871110e3d0c0b881151e7e1632438c0570b4a38ec60e89e513ba275c4f389010d1a18f4661862710e24202715d18700ae286c5028a4123c627b418e803f1c5622a43d7811515f62ca47fe87889c77169471d4f438be617bc7938afb110d21c62f985ef20122bec4384f1580ae27344b84e3ba6d63e3a4e6c09700ae3da44e64e2b93da286c0f08e0d81ae04ca4e6c33b193a24940b8811511ee031c1e289cd1b8a17bc9ad4c1588ce119424d84e691230d0c08247d58faa07ea22ac74f1bf1025e44880250b96015c7068e2b0a9a47ac14b84551c7647cc04b831b17c1025e04b8c151492292c4ef8a0d144207841bb9176982b494410e8c152602244448989151a6e34843b88009126625cc4f989db0c6e0b4c87681e120061af45c583bb17d111562a68111067a041477f84550a8138ae7068057112200942f985ef0b963d0c2a885391e2a38ac5794f439c1a23fc44880250b96015c77f8f151c770cdc71d4f1595d23c5453b8a53150a281c4f78a43143a4b3401f81e101ae351446d87b9063a04ca78ac09724a22ba410e9301122234dc0048f07943e35144f94effa6d2044419e91c701ed383602b8e0d1d2b15346ad4e0d8676015c44880250be617bc4e285510a72012c3288e0c9c932cfc715cbd316d938366c5821520b20c5a6c5ceaf05bd356e19d8d8a982b4a944f28a13089a289a574ce3314e227f43218a389123015c6ad854d0aa22ba43a7889102e204540638df9204e0cdc60a80f9834203e26fcc33b17c9356e574874f00ae1bb43278d51a2da04544be4d3b87622522680d0cd0a89332e9c88e5b0c2d329e9c88e5b0c3132761e190649937485463a4c1b8e3612848704ae995d2021c02b85510a9a224460a85b9156a305c870871705e21b941458620982b05c4563903f0bde14e423d80c700e203e25eccab5182e2e160ff86209123223400b889110de023c046808b10e2222c1c981e109b6172c5a4c61717aa3662574c08700ae25f40b88ae90bde17cc00a89c515f705c44b881150786031c1b6819f01f12ba629e853f0f8613042c64ae7999228e2561c53d1dc2160a556c2b504b127561e182de939b04541e183c51d5e0c524b8c111067a409a495c65b0dd9249601b8039062922ee6fc87109173428435648b3939a3662441c201233d21663a48c148ef74e4497a46c389da2b9a133c64904131d249dd41bd8bee06f202bc6d90102015c1048337078e34545b6803724f605c498b8fb306e5082602b820904cd1a6e184820301ea3f121eacbcf1219082632486d901020cdc37982090aba0f5410082030c3e01248138fab006e3f145c2839b12e2138c23143d5a046101c6b34209866e38ac104921f1ace038424f89252425099e36c808100ae021c3a78227866e08869dd8be521d508261a181398736408c184820301d601d2043c39d066e458418340578db2020402b80871d1e297c87993070e92370c850912c810f015c5078a570db2020453080871ab6297c522927f1f1e240465a892313c2)) (q (ReplayFast.packedGroup 6 0x163c590d1d516424b444808ba10db61b7c9b886390642282a590d1d514ea255c4e78a5f148229f450d8a2f0c722f7420c88eb11e223d4567877116ce18ac3488b7685e305c468990a30b1a12e4364828905220bc222fc28d21a6117c1e38191110f2b047b286a10d3e05be0b786ac88bf015414685b50ea60f1c0c8873e851b06442c185871dc20a34590813d00aa221c973851d0ac6117c30f921e88bf015409e88870322160c6eb84b9092e49c422f8b5d23aa00642c3814d24e60ec404781670d9201d416282db1bba1b7c47588f516b620243b88c7f25a21c3c1f14c7f9b16286a1bfcd8b06fe2f72443c055110e04f60c892130279117e14681910b063b842c3845f1643151406281c5011e41da465d39520e2394a22fc1910b06015422f88cb24e22422465c8cb00aa221a465c45f03223da222fc0550322161c0a6858308be221c1fc92e724e2375c24b87f70ac61d0c1d8808f018a4a044658ae906720c541038b21162f18cc82348cb8db63e8c47588f110121dbc56791bd10be1c1c8cb445f83220a342c38583158e05bc81a917d06d6438423c88ca851b02540c885831bae024479f9394832317d40c885b309ca434c14680550bee006422f8b171ad9117e1468055003217d40c885b309ca434c139858f16ba117c58bc6a1162d117e2fb85f50be2172c822912d002a40ac82d86390832223448c802b105a1be436d88e911e62e848108d211c3a1a3c34893390f15064614685f70bea17c402a8019032235b44379165081631fa0c8c28d00aa006422f8b5d0be2221c9739165081614742b1811b0bee17d42f885cb1a6a41148968015205641dc853819d20b606446c084190c722234015882d02820df436d831b11d23f0c3f5902118421a3c34884f9185d34d62fa8c7f89ca1a8436482d700ea059c0464c45a3aa29d44ab89cf14be290453e8a2f1436306e20c863917ba23ac47888e911ea2b3c810877116ee18aa443d3530a42146c2b180e310c24e6c4434b778d1e34d2437c5210a36158c071889a88bf17dc2fa886f03e240fc22f4b1785ae1b22437c5f1027b0154290851b0ac6450409e885a851b01542f885cb051a163c86985b523a621bc6e18b1725ce474c4c08c7f12021b6c36f8cc315d20c840ff806b23792c5e8e98c7f0db618c45c28ae890df17d414685b50bee3e945738014851b0a3402a8b7722ca3e942fb85f50ea603148a942c3879a39ba146c86f00aa17c492e856318360fe41468a3f14ba29ec5408a73083218d426d8c4520950a3602a85f110de49742b18c1b08164a0402a85f110de49742b18c1b22ca17dc8ed80550be221bc92e8563183645940a6840b07f2046c62787330e6e17dc2fa85cb0a0202ac0b3801500ea1c6c1ba828d05220b0c1038b211f46386c5378a591476396c3198b1715212c865388a5b147a463450b86390c562c845ee4e1b9c362b3c47886db1522411e31f8a389c371c1c10391bd05c60c8436f88eb11e62eec40488df1a420be4584836104c608545748aaf130e295c7568c631c35306e9a9852124d6038c38d8d7525fd21be4378b7703e240fc7d24b778a4217c402a851b0ac6038c60d8b771909306e29085f100aa146c832856296ef17dc2fa85f111974114823912c90df13a42f88055189e1cdc60d83f903e240fc44680171196226c4458b7710dd306e290851b0ac6038c60d808d0b02047a823d2f12055410e5178ea11435403e0b6907c9f9f0f3c5e94ebd9bba3bea729d3b30e85370e5418cd11481362e42f8a2e97e703a41cc4ae787924c8242ac2db0d9113c60ef83e4873348641cc828b06e1117e04686ac80ab01542f891a500aa17c42a48ebd078e491202ac4f10e92117c02a4561885e305222fc55317c2193c2049103208e117a02bcfab06310156278874500ae1d245418a4109b629d431a8a5f083229f491280550cfa330c1fc8f6f11a6362c01e8d45027e281416286510676078c12d82011f0d015e278874500ae158419b892501d20c2c18482030c3e2c1c1d6456189e21d246c5885500ae1d148ea85610dd2078c57485f50bee1cdc95d85cb011a409c1888fab0182081c821858f246624044828cc31a42329c5738a7114b646343154ae7955e2b9a2b0d179071a370c1c68d8f0de62ba430d8561063e2f2e18e89d690ab13c43a49179071a1d1402b91d51b16075c72986e910aa2f2c7c38073204e3eac2c390a30b1e1d0c91983b1120a241c6908771194e199c6ea89e890ab13c43a48d8b00ae1d148ea8e5322f20fe428a92730762215451589e917e620c47504855a2f2199c5378a2914b228ec72d8bf3083218d442a843e9f0f2e145e54e5383ae45e41c686f31b870c6c19d8ae90ac20fe4973851d0b1e48cc4808907158a1dc43bd866715d2296c51e918d13d23a4c50045618a36147c2c780c9246622ec48082e31986493a02bc4f10e8a0f1c2b081711e6a2b2c2fa932126c2015a6c5c4f10aae0cf4379861b0a3e038c2b081d70bea17dc39b808d257515861e38f0283c717d42fb8560812f155c04b419d802a00d20ccc1e30332067428e4aad9b1641545564b978aae0d0c5498ae38c361bca22fc5531d5210242d9842f09ce117a45cc553172d207e68b86168edb106426d8e5289e313c42fa873b098a3f3c3b648058aae3e1a3b6c4f10bea313c6e1873b098a) (ReplayFast.packedGroup 6 0x23ca49ec16900d6192c350893d0a4249ac23d862100e6138c8868204960f28645168e89150d24f60b48b5d02e240fc1e4836d1ba211ea0c9c06b0812064c2fb85f502d201ac02a8b07011a00ec0ce801908c6138c22fc2f100e9064e03584090bee17d42e5816900d601540468c851e4e00ec0ce864b08ca118c2aa84cf09c6402423d8c2311e63484307858f0b16117c0c9852092170ce40238bec91971024035437f86de01aa15ac3cd228d05a6035840906fe05a415a81d7119621be17890d286ff01ac20482b500d601541b785b523a60ad4035836f0b6605a402a85b50b1e2424851814d224647541d8837f246624045d090bb0dbe0c8450b437f86fe286a129c1ff04a5206e260907c84e341c4138417380e2022c0b9436fa6ee38020b4c2b502d20dbc6c543a987924d621b7c5b5162905a615a806b081205a42da8d8a82d3161c563816908bd0ad602a82b514f62a041b783a90b6a3f8a1d4c05514f6206c540436f80aa0ad41b783a90b6a474a1d4c05500d610242fa852124d611ec43791d286df015415a8a8114f601ac204836f0752206e4858fe286df2cd41b742b580d610242e5881b0b1e434c2da82b517f6080c1d486210c621b6c4758b5b1a4e4d9a1d4c57f0b66434c035839917e6145c96442b596ee015440d85b521a6163c2fb85f50b962e445db808d176e0ea43a983cd203e1cf482a82b5127a456a5dbd05b1e4e429c80481e11ced2e4640d85b300d610242aa851f01c64b225bbc81b166b0f1c990481b80d6102440d825f1f4a242e2f8806b16661554204825f1216313c39b9150903701ac2048b3506de4e745bb866717210dbe03584090a422ccc2aa81350b16206c59a80550ea60dba40dc5f70bea01ac00a881b08f50dbe035840907920dbc15d873c966b01ac20485211666155409a858b0bea2cd4437847a972328549cd8a2896ef285c9cd8a2a966b313c39b806b081214845998555026a047c0358c4f0e6e10241b782b70a422cd40608318966b01ac599855508121484561d0050e350dbe588836e954b0f3418c436f8a3614842aa813506dd123e24784890c1d221e53e8a2f1d36286a437cd750e35206e038840508bf146c7fc8520851b085c89e4271838e1d0a120c58f26a506b6247843e83230cd4189413d8c6618e451e406b80d601540d68a7b04822a1c37c8a3f032204f46b581d70a9627ac138858f21a61454139828d05e3080c310428d83c228b41be89cb1326254c50c923b05c60c7c4828907117634843b880d30c323a8475c84d309ae2e42138c5830b0e3b849568544827b01ac02a82410322362c00c813d21a616cc178413da692160a035c055035a09048e98019147e29cc52e8419150e064409e8a2d04e20a3486982030c420fe4973830b0636117c41990c300d627ac5018f390c7a00fc1d884430e86214c33d8aa488bf29cc20c8ac5218601ac4f58a030c7a3a4a146c19100aa160c2c3935325ce14742b191ed066a48ac90f427180aa06b409e8a2d0482474c00c86ab14ba29ec54386f914e628fc4e5899312a606442b38a1907520b8c22f858f21a648ec846828d04e6240447d8905120e13dc27c814d1986206c69087710b1a4ce4437863d14060b6c0ff8621052a375c04a827090df10645b3862b0cf61a443478e590e86020c3c283b110021f0416a935088bf01540d6813d145a2864171824107522a1c1be91d30032297453d86f9147e272c4a981910a02160c2c3814d051a16a42d5886f25ce125c6eb92710a3a024c25c85630236117c0b98075015609cc3648783051e0b6c3ce8a032632037418e915b05f20ec4405881b2409117e02a81ad0322161c437858302ce47b2146ca2d14320b8c1be86f91396264c4a9923b211a23ec48284f709f2206c690926d240a4ce413082630eb23cb455084d30c1d04f60d680550482474c0c8813d048b221c8694241835a064402a85b5189e1d1c2c385831dc2090456185450a960714062824523da4e32122c5b50b06161c81a8ac1078e33b493881351f51090651f8a73150218d453d867d09b616d44e5899314ba1064825866b0cd23dbc45a8cc316063484469843f027e35141fc82cb1f9a4d4c7d486171f7e04d42ec811b189506b65bb819108be35ac2a5828d0a2e091486982730b6a163c02a82410d5606b469a890117421b7c18d8b34835b29d44ab89cf132e290453e8a2f13da18e419686e303c2349c47888f311ea2b3c5d88d210ee2186425484d7176e189c33d86911b260ec41f283e906f62ac43ff81ad15412ede20784391a0109063a98240848b0a342da8b770a4a434c139858f03221c7c2b3845f1ad6075c8ea85150a960914968890117421b7c7c38ddc848b29d44ab89cf1482286c51789ed0c720ddc1718321176e07846588efb11e623d40698d210ee2186475c84a909ae09142f642f185e248ba443c3c7110d362e02a87531a270f1c39f4b7796ee064422f81d7051a434c6898d3512022e8436f831b04061884973830a83fb0b6c0fe825a9a6b16d48ea85b321a616dc2c7871104060dd46788d609a270a3486985b508be06445bb91d504e629d45208a7d0c72297c5178997139e255c2c786db11d623c44798b5b159e34845b393390cf61a44347878b21861d0c9b383b103c2486c30c837b09ae1dfa63fc203205d2dde14685b508be)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x76480b41378afe23b41e4805502e64e042f886ab0b9604dc36f831b0b020adc68a413789da23ac47488f3166e1fac690931315de498c2d2804d0c1e32242478d690cde04da2bfc3c900aa17c42e58a4f148a2924519857f1b0123b62f88055052e13a404088ed124231142d28b20924305cc00c86a10e8e1b1c1598fb691db24ec4d98a45149629245108a33141a1c1c60d44e98bea05cc274808c919723ac4748b5b0fd62bbc9c3486f8d420f240b88b1106da0abc476839a89d301541e481711f6e3ff415c417382e60a0e02a802482e717c402a828301020f240b985f709d2226a141c5f102e6172c1418a5714b2296c9348a910c6623c45d08d37159e2abc103913b18621cdc88e831113f20c6c19a8f6113c21f1c658448b98ba142a141c1730506122c538863b1c962802245c6330c82392c4fe428382e601542e5828314961b6c4a5898b138629e453784ed11e223a447988f516d22b3c3f58d210ee214bc5778e7301f6107c20e83cd06260c6415a808d06360cd410389ff01561dec4f3939118aa03fc73f93a0850717c40b98055052e172c1418a4d131e253c8db8a710db623c447488f311ea2b3c3f58d210ee22bfc2978c211ce603ec1e6831306360cd44f481e117163b62141c1730b96122c27686db11d21fac29780fb11ea1dc44798d2111e22b3c5b48297079a0c4c18c82b506360cd41038aaf13ca27f47398cb103c203fc169822d0b4635dc94682831cf1187620e84ed0db623a43f580ed11d62cdc5bd870711be0bac17487571eda1e6442080ff01b64e640a344e982e22c445c08753203d122e2f8817300aa17d4524867d0916103c20c8a33152223c447a8acf0ee213a455745098a5e03ec55244e9840e0f341888319223a00dc19a80c10abe01248018c1506ea1874186448ba04223a4548417380aa17c40b98a1901020f2402a8a4f0b9617c452e857f1dd227ac54f84e882e717c402a85cb02e629348db8a5b14f2285c5ee88e90fd63a6c75f850914550a3e74b8ab10916183a0b9c0550be205cc218828f0e6621bc52b8a23271e283a437c0550be20a3c39984ed10de2a3c3198a6f144e111e2238bdc90df0a3c02a85f10e6613b42e586db11d623c447488f3166e2b3c3f58d2116f62bbc75f80ed1bfe03ec43790011426232c314486f8b961fac75f829710de29bc514832106ee107c1718c0f1f863bec0688c2e90df172c3f58ebf01f621bc55788cb840e2a92437c4ed0e6b3a6c5134733948a2834546930d14410a3e02a85cb0be20f241478a8d151e18cc52b8bdd11d21fac75f857f8e662622147c3c900aa17c42e586db11e223a456787eb051e28348008a13141e18a469e8ebe851f01542e585f10db623a43f5828f1496296475f850981f60f24274c08d1fe20c62147c5cb0be21b6c4798d211bfe2ec44788acf1a6e23ac5dd8b3717420f240b98431052e13a42bf8a57127e25fc9348aaf19ea0c84739866714be0a3c490886f20c6278428488cb125a135430787350c2d142636d88eb166e142454fc109011924b6210884d10a2210c091939903b2142c3e3861690df1b6c4758bbb064223cc69085cb1ce60a3c4908b3701f621bc284c3ed0a1121be07d886e924319a4335871b0efe0dd45538e908aff15fc274486f90de232e17382e50eae19a4711486f811a05c415c80c706ea4d522bfc5cb07921ccc2bf47358d7a4a441ef85a325dd1cce15b8581962202322bfc6db11d21fac2adc9891d7d1426046850f02e22a7a274c0550b961b6c4798d211bfe23a43f588f1159e0f242f8893b12f629145248667155e2944103828f09d2262429744e98db60c844798d2111d62eec36a84e907163ab477d44e9864219a4335871b0efe0dd45538c62888f3a6c474417380aa17c42e5855b02e602041788fa30db623c447488f30ede2b3c3f582e11a4246f4989926506420ddc171816f125a3bec3518cd109b6032428485050c2e111c94981d3007a295c4f289211d7d064e9988a4c82e717dc2fa85f10b9601541e481730e6641540c9828f0e29064e8bd8daf23a6474419083191dd643ca0b9c3c900aa17c42fa85cb0e7a1d4c1478193011a05c4588903f08f64a6415c825d08d612041ba862111ae08640b98a3f14f62a045398caf149d05ce0b982f1827a0b5e51c863f14e10a3e55a857f15b1064e1e48193048b1d4c39e4193879218c427480550be2172c30d90e309021284235858106e6097415c83750cba08640b98a3f14f62a0439a8a4e82e71b6c47588f111d223cc5dd878d1a6e1dbc56787eb1a424ea48de9313064205bc73982b501f63afc52b893f12fe28d452d9269155e33d426d8665154e104c94886d3277905be5228a4d14663e0c524416995620ecc796406b8262267a02ac06b081205bc869824500aa05a400c82f082df01ac20482450326161c2c1816904be0a3c350869f02de05cc97f428f83260a3c729429585b60a52122c06b08120912147c19315810916122886f03260154035816900320b5c2db90d30b6618841478d61119624f634f8d889197403c9d1481b90361632122c19302d201ac122836e90df05a40c9837f8d42480a16bc37f0327232c0c9816900d6192c16b886f04bd0b5e02a806b032605a432585f50bee005435085cb16ba24f42c790d315ce0b5c31086c903fe133c5838e691caa) (ReplayFast.packedGroup 6 0x1da67308210833b1aac3538743079e429c9be8015033a00ec44684ed0ed24a4c4458f27182a249419a855e820300ac0eb86ab0032289c53787071216040431f8641147227f443b8887142521de02a91f7149104062518055149213b45378a27130e26fc4a381d70db623ac47488f5166e1dc44908a130cd221dc335892d15b61d0c1d88f9915621d94426879f020225847ca41018db623a43f584ed0bb2064475f8aef09b6040407f842301b60fb40a3492d8b1e2ad463f89ac90ef30c418d832b13fa43a4100808f10ee0c2a490ca6f05de3ad2485c6a7234e411205fc633152223c456789a51a6e19ac44a858511d62cdc47a8e7d0cd24e843bf8b9b017d23b6355886f803200ac56086a70f8f0f1c4374741851609b2303c6070f8d0cfe100833f060d058635387411ad902fe73e8161017d232e9cf8a708be3107c2f8486f9fb61d0a3e1c96127421ddc731474187961d0a330c0151d5e19822fbc3cf23c106464798d2111d21fac2ec8ebf0352185a086c10d032100a6019802f005225fa2f8c5d515dd1606019802f194625fa2bfc1e113b90dfe7cc8eb6823303247f3401985060464015801914ba024404a857e823300ac1bf8095012200ac08c857f879a480c82a909d011904662bf8019012202540158055148a296452d8a2314ae49a4548863311e22b3c5578207079a142408c8a0e8a1318cc54888f1159e33d447a87711a6e23ac5dd897f136e24fc9c782e306423ae475884170be90066015837f0056006404a8d9d240505ce8e48586803300ac28486a1003205ca284c52500aa024404a802b0afe075c040850914e228ac2c086db0dbe32dc09e863b063627a43e18a008b03024404a805511d21604170450980aa14942f8857f010200ac0eb8297012a1d04548863311d623c45dd8d3716d214242fb886f03e609bc100820313fe2ad490183cd06560b4c11a85830cf649cc09f803d085e41bc2318a3a90df17c404a802b0c420fe46eb89ad0c3b163c2c145f789da2a4447487eb01da23ac59b8b7b11e634844788acf1a6e18cc33e8769252633d457f88950b0a17dc2978e730c39142602a85250be213b40408a9111d21fac07688eb166e2dec4788acf1a6e18cc14b89ab249e28a4218867d155e2bfc44a82070bee14223a0c1d7144e1d0431f8641147227f44378887840244fc94d486f930e26fc4a38091012a284c60789e506721f0e0238aad24051d0653784ed0a4a024404a86db11d23ad42c0d203079a1602330c311216a0c622fbc5d902462a844249399135a181c9488e968beb19a440a45f1805615fc0eb85f10d4205ce3a38d4f02e517c62bf83cd00aa2934527802b0a4a024404a87332406160682a811986320c4419a87c3023115fe01583c924060aec2c041738d421d1c3a040b5a5422584558837907c500ae14185f70bea02d400a882d123200ac2f8912d00aa4df42e58c85208a05cc82d86ad214e0a3c5be4173816a17d42fb9045190a00544168919005617c4896805526fa172c35690a702e6005c9c08f27051f0b8c8058bdd06420ddc47588e911e623d47e186a3166e2eec3f58d210ee20be475f8aef01a2107c617810307661e9c7ec828e82e702d464285cb00aa17d42fb937d0be244b48228a9111d21fac57793111d7e23cc69086ad214e0054739888d208a2a444788acf11d218cc00a882d09da41dc7578e9b0c3a3c9c8b4817289d33c9c0b9cb3f10c904de0178c2e816b015401281730be2172c02a8019016a13a40408137271249fc9c38cb1120227845d086df0656242c4fc41378be201542748081016a05cc00c85cb0ace198409b82ef0afe21bc36f86db110e18ec65b88cb16fa27cc48589da9197281448589ec910f32dc19589e5121627f2437c2ef23aa23ac47488f311962d6c3f58d21139a3afc6ff886f14522df453e486f883e2cdc5bd803316b613b414b88df10de16940268c65091e169473993390f160e3c3bf486f816e03ec14b8a2f05d20f347b6831301fe0cd44f6457fa3aa24ec4d9897b149629245108a5103c61b7c195832d13ee242c4ef41e386fa23ac4748ba110121fac6ac866f0cda1dfc0f188df0a5a0bac174857e83c72e6c36a84f918c6098c94b413780aa19842f884e9010205cc35086ab0b9604dc27687351cd21b7c18d81e31ef91cd647588e916b6475444385a525a119869c481728c2323a439a8a1289d305cc05a801909d221bc0464137927626cc4bd8a4b14922834528838d06422f7437c88eb11d223d45d0866f0cda2eec3f587711ab21d943c3877f0f3e200409b88dd0a5a0b9c172857f883a1d5a09bc6d509f2318c17b82f903ea03740f08c32816b01542f8817311da4e0409b8081016a295c51a93870c72184205ac56700aa172c2f8817311da4e0409b8081016a0bbc276857f0db6198431c8a1f16fa2902330c2ef14ea2df4513457f91d623a45ad87eb258e30844e640b5a3aa24ec4d98a45149629245108a3314a20df431c8d8108321b6c47588e9174220243f590211ab24a0c330866f0daa0d8405a8e1c826f05cc47693810be20a5c2e5857f026e254c4c98a7b14ba29cc51f8a870b4a4c4437c8881180a2d6c451871126720e3c80b413780aa05cc47693810be20a5c2e5813714ae24fc4bf8a59146a49fc52f86390df21b6c47588f316b634843888613071e)) (q (ReplayFast.packedGroup 6 0x75c6c983b1145a1c1c02a8427098228fc2c1858d0c6a2ad460b8bd9029a188450182031a8a286446881c79012217a0b9c109002200640158d6d038e05ca084c0110056045c08481611162242499f816d805622c40eb801900aa109c26084bb0b06114483d8c170d92188416e8247046e0c520b0c11700561f1a084c02b0022045c3e3809300320424601913908f24bfa084c02b0022045c3e381d723ce2b4c2518055081e109c260853b02da160c5ec858f182e409c5748621066a1b6c0f988eb11e223cc47a810902c22eec5678d210ee226943db862b0552400499d81cb19ea28ac4a78e4f1401072e1378a28837b28e46a289fc82db01542b28d6a822f00ac00c8011037a071c08b907d02da45420e3c1cb038e206c58e41bd802a48ba0b9c28f1b2505a633991df070d0586513937114260d3436f41099442293452489b1141902fe54180818c6618a2008c0bf003200ac02a801101022b041e3873f0ea61a7c0de8d6c8023015405f802b02c24754008810924fe4e1c5b291151202283c5d086df196e0c6c19589e113f23b741e78172821300440b0802b02d2015405f801903c61b7c36d831b051a111c22f8cb70c76024c015808f02e6409c08489d682e701540b9820120f642fc94d44df81c209f222fc4470dbe015497189cd065624044fe8cb51912116e064827c888f1b6c36f802b03ae4dc454886391cd2024c36f831b09da00ac65b832113b2285c5048a151416011c1be85a509c231944808cb5180a322464c80c907f2422a146c6df06360a341bf8661021a0c4422d831286ff0f3c1a8c01512490a3636f937115220dfc1909095063632dc1908edd13b1078e0b484ed0022058401581d7017e23ac39a81e30b4a01545ad8b3723aa0064015898119123264388869f01920fe41ba874304fa0d44184808f061e41ec06382dd02ce1b2426f85c883c7169402a8b5b003200ac83e92c502da4e2a008c0bf03c6004436f8cb717ba0cac4f68a1b140a09f4070808e802300ac2b38019017e01540b48a5f02c228bc00881e30d3e1d0c1d884a3012629f453a84ed03ae475447588f111d223cc47a8735166e237c5678e9b1a421dc417582e9051a163c0b9835107f2143c064861f0b06487c26084b92412157c88f4351811e161c2c1816708f2117a0b9c17304f90a364cb8957139e322499c80c904fa281431d832b22d23e643c78ed70f3a0de47c680da83c702fc00c905b079e078c65b8bdd13da043450d41e38056006405f816914be058482d84ed03ae23ac39a8b3703c60fe46eb861d1931078e3108201051a22a2008ca7d14ea13b44cb8957139e2a0c48486a7152219f431984a311d623c447488f50f1a2b3c3b88629112a00420b4c0bf02c2475402a8567127626cc4bd8a4514a2292c5108a4906a216a42d58169065a0676190832b13be0674506416986fa1b7c0f1866f02d240521a8cb650ed628344808ba10dbe0cb419582e193be06764fb8201243e03844624161817e00640158ac1078e1cfc3a9869f037a1ab2080c2010c4102fe05f8055003202040158ac122ae3f6c0b040bf803200ac05f819d0202296c2b78ad3276d067653c856f15a60f3c0b7c0151119040605f810100aa00ac00c835115a6111c0eb8a2b05c2067431d816f140106760eb8055033a24b48ee847925010b8650b82e11951111e05f802b06a22b4c437435180aa00ac00c819d09da0d441bf9381232615bc1e78447214d0dfe2fb933286a32b041e3828f8ade1a9a0ceca4d0ade2b4c1e7937c820300ac02a8a4914de29c446584ed2702464c3088bdc817f015400c802b0d5623b40eb80bf127e25fc5228a5924d2295c5118a910a1218cc47888f5141e34dc56787710cd6040443b8743076205bc4fc82d31ec245a419581919f36421a0b7c5291861040635391a7225902fe02a88ed020200ac00c81d7033a128c0b78a9111ea1dc431980bf1452064449688770e860ec41a889ff191a39820c8c9c3152223ac59b8b7b11ea1dc45dd86330b022854137832106ee0a3c73e8eb903e618841fc93290b4618247ff40bf8ace128c54888eb166e2dec47a877111e22b3c69b878d11d218cc2c084ed0056075c355870b0cfa2abc2c2866b112a00447d180bf05de21dc443874313e60ec419591690cd20dfa05fc567094613b43198581152223a4475878d11ea1dc459b8b7b0cfa23c45678aaf1a6e161444a8011017e2822008c70711ba0bac1748e27002102fe2518a9111e22b3c319867d112a34dc335858511d62cdc5bd88f50ee216041908e7d017e0ec40c886690f8506464798d2117424ce43038190817f13b49498a9111e22b3c3198aaf040e19f44758b3716f623a43f584a30ace156c18c80fb017d156e2ec855a82df01544768101005600640eb819d0d56292c3998c3110ee1d0c1d8816f065627dc294d0e906a30804443901c82df19f402a897b127618cc35586e311e223a447988f51a6e2b3c3f587710cd633d4557889502de081c2948351110e27dc1698f6122d23e6c5f443518bb2076429783e901f60b4c59f89f680231c1c17582e90eb200443ef8867188609841a887688a53081c02a89b31276128c27c85270a52023c3c98e5913ee2cfc1998201021202623c9cd2103b24ce4890879290ef30c402a8adb156a16ec2dc871304064cd418680c32145) (ReplayFast.packedGroup 6 0x5c6b686df11d600444de803509ea1ab4430870911bd00d601c80171ada1c9436f88f50ee223cc6908015006a23144be83d1226200ec83b912d15ee0e4c600902b0b9640240f08cb1226e2d4c2c78ad7115100e610c8017007235b201ac3d1226200444de859107a244c400889bd09de005c6b6897d0432005401a90770d5a21840b683211fca0ddc3518b430dbe402406488f506721dc4873814095af31e48f0497d8762496249acfe511bd246e24385788e4b08640b64721929205ba1e8c0171ada03cc4be88e91652246c1e888e916521c843928afe923741dc7578cbf0e550f4600b8d6d12360f4482d86f71a9a03ca1e8c91b126a243c5d080171ada1c7c56b83d117ba3c9c573c39d23512b5e00b8c691ad924d683b8eaf197e1cba48dc0150b96175c5734919802a00ec83b84f509de44b460088c48f231ca47228fc6838f1c240ac81d5076a178c07f81c70f2121ee575862a905b24d42f08e4286a313d438085e11999005e43d902b06a2005401d80351236305400b8011137a005443d902b0aa623142c88559201220b489685cd09ea41dc7578918923721ec327902a9233419c48c4017802a0d4400b9131208a1a0c898891b12fb1bfc0b7491b905a44b42eb887b20561c9c4878cb520ee3abc5798f2706a2005401d80350c9e3d2c60a90090aa623140128f6b137924665798f2690f720b4896801506a2005c822863510f644c4341903690f700541a88017208a136c416912d002226f42e68f8b180a228c307858f11ce3144454482d802a24948f48551201200544be88c520ee3abc5798f2701ae0d4400b854d2056136c4168919067621940f082d3007e190c60987b50f6634dc3b788331146351422288e121da185c5c1828705560e2c7ad4351802a21ec4be912d20ee3abc5798f2706a200443a4910b1fca43dc0b789bd208a43e481584f50b9a43521a8cb1d2012078400a887b12fa44b483b8eaf15e63c9c18f913106a2175c48d88a9189e0c644de83b10e022f7c38a8da1122525f62a4897c92371bdc48d435186a244c458e900903c241dc7578af31e4e0c7c00a874b0dd2416c4be86f7225a246e18c83b117be391489b487b963a402483b8eaf15e63c9c00a88c510f644c448d874b1c76416a48dc015118a21ec48d912d004a005401d8603268d246e00a88c510f62c7480490771d5e2bcc7939131002a231401289bd0bc2329401289bd002a23142c7859b123521ee83b8eaf15e63c9c58e9009063e0054008874922163f944de88611eb20ddc4548ad710f644b258ec33d06a12c463a48ec881e71b7c1958039864205b201bc4090076022c047808d006a00dc325846508c618842a985470aaa138c8228d6d225a402407980390a4103ce2c785b51af626f40ff85cd10ca18ec6934037811e02340458409007600d4588912d006e163c2da85bd137a139c96485cd08c6154c2aa86311ada349c804403788122ccc2908555006e00e638d9281200900de01b808d006a00e403880f30e363fdc182830304a2409a588ce310a8e16f49644b079656476227bc4f711bd2bfe00a872b17be172c573d22f22592b9637886f30cae1d3a56dca530b4a2a2a4dfc6c7137e1b1256cca0b0a02277456c80110e8a28dc5208de11ed61bec5f58c1c95b3290c505850113ba009451b84ef0b22174483341c181aa14320cdc34319c639740e0819a956b01242344aad9bb2018c7674aa5937600444e9455b96b62cdc37d84ef1fbe142c143818909221dfc3b280610f3e21242ad8aa501b60bd446f4aa5801a10022adcb3709de142c37d83fb0ab6036c05888de8ab72cdc55f855b0ead12be37d800d015e442478884af08ed2a7e72a891292b31cd44ac413f85a618d426d803f03c2186445188a50f7a2b1469b8cad088a189409f49cd8d0618d498549bf89ca01cc16e406f80de171a4d8c5d120fd26b654585d114d5197e32f85729273315c099492d930a2a2a490ca5f0b2a2952485c7b9026124265628ea291db175c5ef8afd15dd238e68880111197232c23c8a44919711e46c348b19942278244dc1e113bd223604a82dc911740c409948778cae2cc2437cf6520c20db23e3c54913891f0e37f870114c91e4e2a487928183147c8a280c10f273ccc572448b996a122a3b4cf8b14d91cd642987eb1f151cce10180748cc307cc17f461d996a294c0128f6b14d9184660982cd01a62ac2303c413082e2a8a0eec59703b917fe1f684208bef36dc535859114a116062c890668ab70b9446f453b881e415a294c1cd09d114265288a5f14d6164429144e98bfe004430244c1950229cc5578a7a80db0044036445188f21144286447989de13b452a445f94ce054452d43878b2217341c344519b6e16445354447858e0ecc5e3438791d623a44798b370fd6348464c8f370c1e0fe449c40f1866e03c418583090c3e444a1a6c40911f10a3e04b88ff051b03c41a1855721a2052a141ca61132a34b2137c4ef14d908de1c682d316720f8a0f1c0111449072e2da85d1144905ce008806d0c364064012416da0ee3abc274416191c623aa08bc66d0cde1e0a084d35f03f501560f98d4680570f3439f401987f23eea008c2830212004400c81cb0022058408b8109005605b48e9402b821205840088019005605cc02a81cba272226a02acad3150229ec4588a730cfa))) (q (q (ReplayFast.packedGroup 6 0x26549004c5d8ca2322a62bccf31c09312e38a8e4d0e2d03ae075833506113116464867881cb03940454c3f8c863512617c74518371cfc39e9071182b132c27445699a6207842b48616981f19440128a47149237649d6819313be0784601c5d116913006399830697f735146838d2a97e707cc7f549099212228a4c2c1e1278e2a2c1c685010cae0cec3798c0b0a92046c87f804b17da290c18f898504b629dc16282db07d6359c41985150816301403a808b1f1629b40b39164930b0784545838d21fe290c0ff8bf30b5616a44c24bf394fe31944808905101e3484309899521a62fca4c2c1e115160e344e9899b12b6163c4c28bf310262eec69088311f7e37541f583b1053a2fec5188eb90f162e2c3bf4bfb9e063cd48ac8dc497e707cc17f80c90c3e14825ecc6f30de219543a740df826204cc05680de976f13d42778a5f1cf629425bfc39b0606147424f851e95b3024c91b434f85a6078453689951bd6184c45088ab103a1dc478888e1069e43b2392ca8502da290c53b809714a617060128283850615862c88a6c88bb11747c5416d8b820cec28080251b1a15844ca816c8b8343fc52945618cb6221a0b6c501004a4efc0b641e58ab2011c32d8da303ca024c2b0416d94da16442808bb6807700942c785c1002e37e43a587450e2605b45068a171422287427785d10076332450593bf238105b6392816d004a17046fc87450e96005c2c78bf318022fec5bf84ef15b2419c4f44b7f93c62f640f086d10c26228c44f87b31652418c39580fb16fd2b66012858f0b82005c6fc874b02da1c945f9874518022fec38984ef0e022b646128e9513ba332428588a10ca20fe440e86210aee07fc0a68fc495b32cdc4508cc91d2a2b62600ca6d150a27bc7b58b3711420cec6988d8d15b12fee2e88a6713c6298c2e889831376250c2ee85db0d062fec74a8a3697f7035c18f81e109b634c431a8bcd114622941ff8cb5101e34dc612937b10292fce0b68bd5868a15446c74725804a291c2e08df90e8a294c2e887010e9629340b6858f0e4a227c59484410e4d1c962e88e951d0d05b601285c11bf21c4c3a2874b002e163c4ca88cb02da48e45f98725148e2f544ef4725932a2f645fd87010692300c487890d122632d4602881d1a42309c5bd8abf193200a429689e91d4e123c3928d6918021f147164c039ff6419c4f4868313c92fce46589d914222f560f0803b0c2505b601288cb0b8237e43a289950e96005c2c7816d142e28445078a1d17aa3bd47fd4bd5921e244c6028d210a5e332430980fb20da282a0b6c16d004a232c2e08df90e8a26543a5858f277e2f545268b7714912f564ca8bd51806299c5428a3d14e2476457e89b897ab265452a8a61146a1c149808bd517e5300e6018a63147229dc64b8bd51f41300e6968977126e28dc5218fa11c5a243c48982e705ca32d46028d211932401c7538df482db009446585c11bf21d14389874b0b1e4efc525816d004a17046fc874b14f105b64ca83491806303c52a8a61146a1c045f98bd502d9303e6078d2d146d303e6968a4318021a0c7fd4c03932a0d245318a57147229dc64b8c01114220747d34c018e02402c487890d122632d4602881d1a42326455f8ea71e2215cc803883da672183c0ae84a510792fee83389e090eb035c0f088750a252fce6648a5a97b3284483389e2976f29b4277923897230f2c1e4801496f317ec00a4b779466291c52288cb192e345c6104b5d9a622a1259fca0b2622283a073c0e701152ce68c39300966b301465a88cb08a24a0a598ca53148e064c6c243bd8d320ef43944b219f4628b258ed2d9150d2bfe4f789e3105a278257bc5d114852b5e4ce8726811b073c61f408b8116023c0468014908f293c2cd8a688047297c52a892113c2283c4fc86fb183a008c42349bd94ce296c50b89e9150617340f085950df63c8c60e497d866a397249ac8c5202d24963ac8ee307da143a48cc80711f5239e023880d022232e40e181e4918b1c9c155872a91530cec4ff46f5933e268c4e586f5135d219635883ea879f0f3c00a4861a3fe2932390c72f0e421caa1c9cbf70a19005e1c98017169e0e740748cf10612080c3748d7b0a390e4e1ce8393066e1a6e34d83068e4b39cc2c88c95267215dc2b98613094e05741f981e10f7e27a44278c9708451c86380868314cd1ab64f28a71190628e21e8c5b50049005e047808d0116005a1c9c39d068605be18480e1124905b66868a5681e7263460a403b9142227c40e8b291f4d00d62e88e04802b411483b8eaf197e005c6b6803510ca0cac31d801522621b8c4748b290e4100e6247850a802b1ab400a40378e0a237a00ac0171ada00d443280150c761b6c01c88a9065623d43b890771d5e00dc18c902707620cd480490ed03c247841f2874716f100de00a8037118a005c6b6803510ca18ec36d88eb002226f4430870909de03ca01cc015006e231400889bd0b361ab401d4037806e416c356803881e724d4793403b802a005c6b680f311d62d6c9c14039802e35b407988eb16b6004400a88e7270500de01a8865002e35b431d832b0dc623a43f58015006e40ac00889bd20ee3abc356831910c2409c01c87371f160e4c8964039806a219400b8d6d0c760cac37188e902de43d4793834712323a6a01ac72500720f4489880151fca) (ReplayFast.packedGroup 6 0x38c04540e181c2022a0b8c1710115030e061808a815702ac045429b93fa279451c829b14e1023e04785fb0bf22f4c47b408f811e3f3c47b46e586523faa09fc3291f090456194813e811f023c213933e811f1b9408a808e8dcb3ccc02580950a7e409c10083070aca2f9442c86e51ea53cce4be8ceb079a085c26fc4df01153c9e213854f0a853c8e01b8a789e072a5436e863b14013bae2c8931e8b3313bc2cc84891a492a660238a989dc729ac2e68a5e9dbb052c4de4ed997e227ba764c5cd09b6325c30b85951d253a563938e05240d3a2e0a589e897e327745f88e8a9d2707844f64e3592021ef46564e338ba227ea5f8c5d113c52cb65458a83272e2cb454849cd9846279247bc8f7011524765188a1f139a288a0b3c1670115029e053891d145d2aee2768abb0dbd2be62768af90dbd198638d862106ea1982549c5250b9a2a4c8cc483d9cfe40ca361c185031a184a353c40b0b7a12820a5c6a7149a3d2c51e814b0aa2296c0128a670b2229c420c8f3711022cdc64c83ff07f61734602890f11462074361811b107a2a145f893231c6628045268a5b14ce164420c8f3711022cdc64c83ff07f6173460288a3110a2b3c36189c7131e253c307933909a60f4440e84ef1e2215cc68380af0eba3964431878f0c5a1a4423b4bf18e8a2fc241ec5cd0b2213bc3808f110ae639cc6cc8e05015e20f20a5c9c5067a38d454286a7004a299c2e88a4d0b223d2c51e8a7111fe03dc52d841913721b0c60280c911463de40a54e359c6a1d145b74e358d4e3d2c51e8e3514b629c40128a6702363a547c54e358d4e3d2c4e280f782220cf447f91c7033603da300c5e11c6a18026d8ca830df642ac549c01114cd1a9e2ab86a71b622a4c50b4db18d4e155c6d88a5b11f2203419e86f31e963dd4671865111fd36c66d88f4b0d4e155c19e86f30c62382c292874f23324ebc53384f5232136c67058f4b147a29c4008874514ce2a0c37d8e93183a36c47c54eb781de487a353c5570d4d3ad608887929d5f155c3794e9597e22202749c0110b2a299a554c5770ae605f41f78aa89d0f38145154bf1949a299c5418595138e263c4a78b370ab611421aac35505ed1bc600886f30de2021c5f84e6f81de06fa700c55317b12b8e0ef8616958f29bc51d930b14b12b0e2a488768f2b366463a85cb081e4402302c9e71496113450a43a789b62a7a0a1c53f1eea050a043c0250b6a1c6c30293af0aae16d40438fa9074e097e12f808a874f16d493581351aea3ddc23d4305833e0a4c18283a68c0b021c62785b525ce45943fb8cdf0aae1b9437485531f56012c2058795074a06541d382930522096c8134087810e16d456385490aae2b8c7d48ac30b6a1812571c5b51cdd2b1e2da80870a361fdc8b281350d4f0cf457143d18da21a9c0089187043a091c00b802507a23a1c2a485570aa63a4c37f918b0b96160c56391ed1c013a4e53c8a7f14b229bc51d8e5b24a2175c31a8e899cd63dc2743c6a70022461c10e83d1004a146c737c40b21c539a650a86ff143918160088171158e3ddc4a286052136047a353c6a71c3539861e580149c3725b470d8a7c8d4f1f0c3a582470e8a03120bad0db0e2903161e38d130e7a132c83886a7218a0aec7af8373074203140ba47c38f8629fc3828a6c9cab28ec61f89fe9ca7199c5324e4d8c92357a12acdb704aa30725f5c9ef0fba2fac6124e4b94ce27a450b8f59145539161c68a0c979739145e589d89c8b0c7c19489f09c533a8471b89d69c4f17e48474e2391de4b4267cccf91fbd386e3828a6a9bc32a0c4f68d31148137166e28a4a8ac315845294c0f93be279c4f489e313de16443828c7e975727945318a71149235b451c8dc30b22378212cc33b1b1a37e43a287c7048e009432893ad04b228e44f28a6314e229245378a7709b607842e885910e0a19fc5eb425984b20cec6c68df90e8a271410387c7048e009432893ad0a4a2eac3e18c0e9757302c53689ef14862a1453f85910c6a2d745d58aae981f0cec04588f707621f1c12380250ca24eb49288729121e244c6618d21181e299c4f48a4d13a317440f089d0981f096419d8d8d040e1f1c0128c0f14ca28dc31a8aae981f096419d8d8d040e19449d687c7048e17446658aaf181e18d42c88ca113b9096632893ad048e0cec6c6804b04b20b7c1598de5a13a022a6f0cbf71a6137462e88d989b8b279c5328f6b1429370e4f28a631c52284a6d1ca251442276c7b58a089b4311c486f4d9d8f6604c26c9c2e30dad362e10391889b13085c1884c4b8e2e35d46254d878ba2291a6b6ca6309de29226b5ca3709de28ca6b4c9fb09de27da6b0ca6109ea29b26a7c9f513f230844fe4d4d9ed6278269ec3b7144934d64ff89f5235a27e2063c0c7011534b639e81cf0e75344651882e314391d2e87c8a290e122992137c26f14a5115e1a08308848f1d2c32484570dde1c5438b81a3052201d424f849d1ace091c71544578c921d2c36786ed0e2a1c5c3e881a3097e01d422b82931acd343616083189a0f237c0f7862a9a030ecc1da8379225133ce3108c170e3533c6008920e997f325c46ac8d5187d197e450881d0cbd32e631886370c4208045014a9f953e3812657ca0f1bca175c654c011143932363a28df0991717346964c85a03615da5fdc64317f531fe2e88e5098d3)) (q (ReplayFast.packedGroup 6 0x1b0a7d4ca671d163dac50b42378cce1c2c70d86ab14963ea44ff8237063a0e345328fdf120e1dc497a81ab0c6e2d8453d89031a6e240465a82ef1b8a077c7a58e559caa1a1434386710ce639227d4c59b1f4f394c5334fa39ca6166c4564f838d0e46c27accd2d1efa00527a7cdf913f93a3e4f889fb13ee3d644eb4e61946e282c5198f5913b9384e7ef8a649b9f278c06b8a469b7f1a7c730873e8bc713d42f180ff0a5d368e1dd8dbe9a6716ac5b042a98c560aa43134c9787763a3a645c3351ee5318681e871096f315243798b73067a03021a9c5cd0b2a23ac47488f316b61fac6908711050e0d4a361c5f916f10d4e40e84f50a5e1b0c309933b11be15dc0d480b70efe0d4c8a64c498cde36644a48f5b18e92fbe2c78b6085670acc00a4be589ea16547eb852c971317cc2f7801496571b1c6e786a88ab7166c2ad4ab58012029a4dac5eb13690a360778557051a06fa556cb2b16a1247648088fb17422ca436f872b0ba229a2357c60f0c261234624411d8d0a1abc7a7811c91df02cc709487197de1a5c7e5474b8bce0eec39545e9871a3f7a104c0d704a9078e2ee8ff4819f17a45c440a783c628840128a250b22033c35580a70c9e078c0128a25144208244ed81e107ae28c43a588a3114232d45ad8da311de153451185cd10e21d149dd48ef83c60824012874b114632d46d18fb3014d1d2e0f18025144a033c355820913b607841eb8a31014e193c69986ed0e8a28bc3a58cb512022dcc711474b83c60094512820913b6078451086130b9a288c30c84cf014e193c2778da30a160fe455643d78ba231843a542099e96029a067c0a714563d2c0f18025144a28841238a2f0b36029c7c184ef13b6419c0678a08814f078c0128a25144216440538a2b143e078c0128a251442289c1138a2304122f9407bc55101ed08265108a2509de276c6988115114627cc65a8da3020b116c28640a783c600945128a21048e28bc2cd80a70c9204149dd8749146217441048873166e32d459488a112021cac1eb8612820b287c0f18a21004a28941238a2f0b36029c3248a2714124b4412a890101ae30144ed8f8b067a041451143d787ae3f7a113c5911915078e7e381e3066e089c3248b7327761d247dd42279f8e089c5178337144e28ac4778011123a152437848ef94563f1c1138a2f1f46287c4f98a27144a16545cb811513b5089e7d18247010e23bc5188745044d078e7e381e31fc628ac7e38a1f1f4627cc5138a23192e28c448e8ab5145d325e20c8011144a256479b89db180a382c4518745192e165451741e394123f1c50f8fa313e6289c1238a2f014e4b3c7d485570a92276c51181e11f4a3e9c0f14fa9848e28bc3248fa313e6289c7e38a1f0c7a357c7e78a309f4f0784513831d0c7a24cc4d589730832175c7c08fa7113e20bc2d585a91f7e0f941dd8fa89fc74cf43c94fcf943e289c568930b1aa2288a7e3cfa31e96154c204864f13b601245b9846908ca078426784bb09ce091c87b80a714622b442178ea9234a163c7e2c5cb17ad139e20484e70c4201cc1024fa3938a0cec87f80970a92287c5118fa31f7715245118a310bae289c50f84191452205e6cc890f180a330c299881717493ede045827c9f530c7c89b8b8b07722aca7d3c613113e2ca495e4fa58b2a32aa7d1cdf9144e00447628745144a28ac7648f9b9a2e3e2a6cecd9d120132ae2e68cab1f153e661fc80c09b13175c4878e1d1afe1e2a4a2c9451ae23622572c33b15c934ce2ac854d13b634cc5114f9583a6338a5f2c3451f2a3e643a28be49f2b3e545128a2f0b2a3e6c48089809f373e545128a27180a19449df93ad143e3e2c5114f9994623e545128a27048e1d2c4878c0504b2288c7c593bf143d3e5604b80249e0f34dc56786bd086633d255ac08711df28945138a2b13e618dc16986830e96244469b86bd1e0e133c3278f4b0aa6102455a474b933a174474a421d843a1d2a053ca2f014e00444774f878bb6173c0f1c1e3146134be25b829f0f1512962778d2e819f140401280cf1449082628084ef0b22143449989ab048e28bc51380cf143e26843248a29094a4e9444889db03c2184c44f8b291b32082451844a58df616442778881180a2d6c40e88a31ab21c442bb8613050e02bc0d3914e819f13bc1238a2f0862165437d86ab126626ac7c38873166e32d440388a1120235642b9860f0e22121c2528287019d3e1e1238a2f09de165428584310df61aac43888fb120a201c69085730c1e123c1f784a51b5310046d484dc90e328bc27785950a163f7421886fb126626ac4b98711050e062424880611092100485480ab001e21c47a68aa89f0b13bc37d85770ae612bc0ae807f08ed3e0e2e885cd1462288c3a48ba69ef303545a145ad8b5a124457c4f75935219b43bf883f1f721ca27b4c6991ed135fe1dd8d7e9edf1a2c7b4c3b90e513d4e2ee80270c2502262ee80888ab72cdc2ad8fdc843b004410e4f3f8672153c4734f358866142a78dc7450e79222e445850c9d7b136c5414eb3934a4e82554c01d155109e675982788e4b091c39240c580220312228c50108a10a6e574829a985f091c6174b398e3e2ce2687c5d71a1d32e61778ebc8bf718cc65c4237863a08da138c1c904e10ef638183bc81d305ac78d408b81d2022a0b2c165011505ae0b5808a81c7) (ReplayFast.packedGroup 6 0x4cc7518d310192316a29cc087241511366908667147634c44f3443d8e8a1bb21e4c3c924a219ec344843d03261d1456f844d1efa1b0a226c3c9089a19f452c83c9089a19f429c89e724a21a240088a650cf610f40c98adf0b9624243a286ed0dde197c2a98d850b22329419b90008cbf0f249288689089a19f429c801114ca279c21e819312121d14377893512b222a229cc44d24a20f24344843d1212064c3a286ed002215442ab8559166224d2226d25107921a2421e819312121d146f6925107921a2421e890903261d14377833724a20f24344843d03261d14062900124a20f24344867b121210f40c9874513ca1bb478d83b115be172c05391bb089a20dc5248d210aa62fd221ec6e5079219f492886890022197c48483d10a7210f44f38e2507a249441e486890022197c29c90010cfa10f44f38237068a1d8c7698a3a8ec749441e48689002214e480082370cfa0f4432f843d13ce2f545984539a4a20f24344867d0022242429c89e70686224475786f31662156451d4539a4a20f2434480110cbe046c29c81e1175d14e61e492510d12004433e88a116b622ac3b889e707a214e480086b10ec62c1490688e11f6e27fa3b1c3c91212494434480110cbe19f434388a3180a22845ad8a6507a214e480086730ce2207465a89c312961a141a4876314b22bdc6c284ef13523f742858e490efe174c5cd83ab0ae60fbc7c24763802229940a883370ec51b9685c83c88cbf25a42ca867d14c514e660e84d18cce25a221eca15183a0c7c48289071a421dc433d838d03c244dc1f583b10d661d0c2e5861487934944484867b07a23a2c542801114ce0f245418595087a285c29c81e1183a24044828cb51a42248c5268b5909a2317c56045398cf60f240088edc887b4944542801114ce0f4433d890914f20f2454185951d16078421e8a5b0b9a13d432f8612887b24245b983371d16494454281e10cf60f24541801114ce16545ac854d149a28f42778539130224044828cb51a42142c2868619087610f4064830b04fa07cc3728a008a732b041e3853916d92bde5ac854916fe1524045851f0c3e0c321e4c74527761d143768f1b07621bbc0088a671d16052c50b83c914b60f1c19d80a714e239542a98af714793956526859123e90f2678d83b10e8a052c1e48e7b2371392e79d80348d9b35fc57e86cc9c830eec0ea91369c4b0cf47574909a4a224226c2c86114912fd6356867d199524d625a8a3c921319ec484824b0e8a2b7c7be86c3126a37c40a58e0b11c6092c33d8adf0b96021c1e884b509b62cc45378a6314ae292464a85910cbd2cc633e886114ca089c52c493584961d146fc824b0cf63c6c1e380a715be1d147be86c30762172c043864f2446400449a8e8b147a29c45338a5b15ef3e2c9138888926b12d449a867d13fe299452c895913cd24d626d89e51c520784899883692131a24542428f86860a32125c64f24a2064c12584b50ca21a2400890b911fe0f4433e89ff14ca25a408a89e7121228541478a4b044e066c52c490993fe0b4c60e838d063a240c4838d370ee20fac0ef81d91ca90a3e2ab8343051e39ba344d2cd14ed12d651c867d1475092e32783d10cf6064c9288a85096a004412584d189a20cdc50b424b8ca228048759251150a004453385951d1628f453881e11956296c194814b1c96092c6e644b59d1628f40088a670b2a29c41e38ac10e7a172c37381e11956184c52d88a10d862d6c64e8c1d21d6285a201c08b20a1064e53a84b51505049e9cb8a7481133e9c2a889790a9215342a88ff51212064c38590ad08062a145008a4d0ba200fc0448cb50f7a3f747d480c9066e3e5c185837503e63f7c47d89051652348439586130c1e0ec4093843b17ea3d72044c8a31202243c38882870111100e2a4854d0aa23fd448481930e1642b4292840314a609bc1ff86890b9624d44518b5c926b281c321803f09b62b1484084448d13332445188a1196a2b145ad881d0e22199c14389348807136c2e88d851146228444f8cb5158a2d6c40e8b290e22199c1438671126a13ec6b484ef0e4e190c20186830d1221044258e40926b0dd401085770ae605fc1f7893513663a1249ac4db1ed63f740648f97134e27c4030803f0c86219c22284ad08ed242638590ad15ee28cc4ee8ca11146228465a8b5b1ed63f743888a0b10f303247f8419390f2277c0c98a4d13ee2cc4321890890f31c2c85684ef0a1621cc43c8b37196a2ca43b788a112023b6438882870112281c7128a84811302242e88cc9131e253c49a4ff58a9200946db4ff186ea3e5a7f2c13d11fa30823c8c31d058e0ee434a87909e431d2c3c58fb91e4121be09a886e9b633f9400884d19d16029c1718cf7149a07841c682ef0e1636c44e3894f02960c6c53389bd16361654877833b120224144838f3111760ecc5008549158a34843b881f90192034c47084d10a3e088c1128a3d07f234642218e7709ae3d6a7f2c0a7150a0cec002424b8e164cf412584090f25092e2a4851b11f23f9437985c700e61274310916d049608127f2c5490c9e03025bac30b04062dd41844fd781ba002c88744e78812193c2a9846908ca12ec2734fbb9f9e0e8e6bd83a31f753f3e0458fcb8a42102c9404fc7962a3eee6bd820301160c325a2cb4505fd38462e68e1102a10f2639d873d0792)))) (q (q (q (ReplayFast.packedGroup 6 0xe8c620471d986229b41fc84a514a60e8c205871c894b164425247558d121d6c5188a89150a256c4cd84310eaa37ac3f68a530ac209bc53b863315224b3469288e911ba1edc17482eb07da46d23f6c4090fcf0e8c12f47c58ba63baa3bbc421095a12cc2b9475599e21a263ad8a311512287494e86df11d62eec61a875b0ea228748f98a89253a1ddc5298a31150a08646278a6d14fe0ddc4ad899b14ee1a2431990cf252623ac47884fd09f62eec567866b0c522a9c3aa4777843228c45448a8512b6266c36f88eb11e22eec5678c3514ee18cc3bb8a7f252619ac74887d48eef079c5578a7e8eb729fc3a88de715122a143ad863314ed1d6e0ba8a530eb609bc5a7929d0dbe23ac59b850b103a28745a180d91cc61f0c536834913a6256c4cd871721c21204335873305ca38fa399c7650f061f043ae83ef1f691b36856892d0e222a2a0c2c185031204ca30ec0e30a3d17063368c48846f1744533420f80c6083c3a78bda841f3d2c107806300aa494401285c1046e45e22e0ca6b1506297c53e8fa1121e32d42fb810e846f170411b8a4d1606299a11bc237115a187448088fb16521b347fd89e28d9b32d48b98c268c3b0e343338e128b83296c11b8a56841f018c32790b281e729942cd8a4a818322fc522406380aa018c01280c11e961534327925107a201242e08a4d149627dc524820f198603ca2e0c5c11c6627c44fd8d690b02275a2e0c64f07a249442a680490b8232d46618fa901e635b46e140f38c6e189c20780f3267d1706451890f0b821c9c2e88a67041e29922e0c9e513a2298a107c90f11a620cc31b8cd31ba236642c2866b1306250c50889e30bba0b4c7b78d3f15421af4246820e818301543278063004a49441e889951e96030438585c10b2226ec4c189fb14aa250c5338a65142234a4487905f14c517065e588cb149a292c49d897b13ee283452289df148e324c16981e10d9a165c48989151a421dc430b8d3f0eee0e249ba445f99320fe43078e9d15dd03c64898d21121e301465a8c9916f6401c7538abf0f8a37f2060c995119601243938abd0e4e243c4898c051a4222c4309860f0a5a133c207846307f2142c44d4063810e015400b80a70e0642a4327925116e60cdc813854d01f649ec465899515fe0c2474a8375121e245460287710a5e117c69f89f880ab0a0c02a864f018228742e0855308122f8c078806308d2359c27187328b8301540608a1d048e2b6c0128f4b066e27bc6ec81e1132a21e45dc40c1848e2a2c02a8a07063a030456d8adf183a240430e8df281832f8c2048553048e2a2c1c6864f1e96440c4f784650a3e11a406484cf09c2359c21781f31d52469417f858f0b96204c690897480ab015450e85c113de290c0608a6103c2110c5458a771f4a29b419b80251c2a080c30f808b1a81110e123828280ab01541418247151629fc1e88a070b8227bc1918a43007e030453089d312b6266c3f387ed16d22d6c5d88d21106a07841c684031b823efc89b88e10cda19bc07f829d1565015650385c113de290c0608829116e217453b82830c9200fc530863d08322d9c22284430cf6133c1fc86c91ace0b1402a48298506091c5458a070b8227bc19182ef148600fc0608a6113a6266c3dc877103c20e345d7913711c20a7453b863d00123c044144baf90a62bac3b887b90506091c5458a7f05de281c52185c113de00fc0608a6113a6266c53b863d16ce45a4004868f10530e342018dd501fe20a23b4ca77004a1da22e0cbaf14a6046c0608a4317ea2a142e08a7697eb03045218bd5848e2a2c5298a6113a6256c4cd8a77004a29b47c5855b11012ebe7128b7f8c920a0a5bcc0ef16e903060608b791d6a294a5bcc0c10a0203da060c0c113de0a0c503832903c2294c521803f10f21ec4201813301f6035c95b8a1c90f3091c5458a53166e2d6c4918a1d004a29b47ef88791fb92cc60648f968183281c52189ef007e274c4ad899b0a9203042a0910101f6172c0f0832908061ec43da87b317761dbc4518b05048e2a2c732861314ee163c2d5901919be0fe406489290c922dcc50e838d05fe43247854b0596a62a12060ca07148627bc01f840f01820fe453b87930c7a03ec221885d0f72100e0f08329026103062a480c10a92100c5bc4b03871a166c2f08cba95ef0dac1e283c300292b7e01290ac85930d046c74283850629fc54282c9226924d63a78b00869f012427342c994a62a141e4808714ee0d3c49a82c9140d24d653b8087150a0f2431b893514c235844ca8adf1aaa290a56fc431235d24d675a893512d3193c2048b5902763f4a49ac219051e139a1a7ca77010e294c54283c913de0b24503834f14a629dc1e48a85010e0b2449a8c0b00923ecc273493587922a1404389ef059201245038a6d12b2290c2a989351f66287249ac2ef09cd0b260b687c7148629846b08995059114e607f80fd15450d3e52186431a8a197c46c428394fe24d429c91ef050605b450385010ac209bc5428adf132a3d2c4f79239069e25a256fc5010a9a2dcc7a592391213172c8d2428394ee14045428a43050609644844969802e029a49ac6310a0219443278a77004a31a4484c5611486281c54280f7022a303a421c843080122a67298a6a8ec728d464189e08dcb2fe464189e28cbf0ca401f864303c2136c5d88b031a42) (ReplayFast.packedGroup 6 0xdd49bc42fd87f23c92141c9d31bfe4cec2eb8ff5136d09be8fd80c6836318e436d416d81660c9466a41699fda184a02acb7f02d243f402a416982d2155c4f7805502da28744c2845500aa05a42ab89ef02da28744c285490a02302c2a98a4314ee07840438a6d132a3e2c68b8b0482db110c0b485011816154c521855713de078453b8a8b1f4a29b4542805482d3015452981690cb615342ac816d11c627bc56d8beb143a00944ca90b3194221e4450416980aa05a450e81b111422d6c137855d05062a2c56f8adb0e220dd4441428384b20152137c26f148505a60b485510506240417e8a8b15be2b6c60e42fd8e4a0152141ca61148630143b4416994a601542ae816911422d6c12c87dc8363290c13781b113dd09be08d855117aa0a0a0d8ca1d14a60154012826f0ac22d7412381b106ea1b344808105996a04120d8c055110628720b4c9ef1486294c012826f0ac22fac1238b5c816706c417e82190166007c5fa880916b61bf41c182e306922c6c388828509261d943e0839502d2002c0f4935c85fb231c17e807d15122eec5ad86fd07060bbc388929d07010e5605988090ee607a40b442fd96b61bf41c18711016620241db8773237e07a40c086a502d106c6463905282d302cc5ad82850dfa0e0c388849317ea007c76d40b385c61bf446f8bbb05c60e0c17e8b5b0dfa1c440c588a700fa2fd44048505016605a4337827b03760d840d8856d02be1efc3ce80dd064e29ea0b4c0b30a0a062c249801d0eca1e7c77b40bd80fa2fd44048bbb16b61bf41c1870b05c61aac38886670ce6124c05e850102d216841ca88a705fa00743b287870f3e1fe47eb832723a50e560b4880916b60e0c33386fd0ce61c442498bf50b42007c3c387f9154615b46f74169918e0bbc0b48219001105a60b4884716b61bf41c187110ce6199c40487da82d31c2c03e93b8817b2d6c03e8169118e293c37e8395151213441c1871117760b8c35280bd15fe0bf20b4c4d116b6231c37e86730706199c3888809108e05a452986a50fb702f40c0926d154607a471087f4817b007c5ad86fd07061c4424986730cce2fd440482e30eca1e1c3e087db0ff2237c0fd8aa3017a2d320b4c847003e2d6c37e83830e22124c339866717ea20245dd82e3072a05a43c38b9b0fe21f6c5518b0905f20c940fd800b169b07a494a4b0996b61bf41c1871105c62bfa423cb5b0dfa0e0c38884930ce6199c5fa880917760b8c45382fd064e00740c587650f0e1e7c3fc8aff1fad13465ad86fd070601f438884930ce6199c5fa880917760b8c2b38fdf0b42211c49d897b0eca1e1c3c1879f0ff2134445382fd064e3f5a268cb5b0dfa0e0c388880909a12bb65338fdf14992a8e37e838305c60d7493682a304ed134617184d09253264c4a98aa2918f004403e8bf517762d6c37e83830e160b8c38884930b1e17dc4c88bb91286370446381170cde1e743ec877f06422bb417c8a631fc213fe0648501168e02cc1fc84090a3a037451b811b1846158c47885250ede13fc007892903f5231e0088bb914c9134646f856d1d0207a4936407d80fa1c2c26888c700220154012855713de261490548c780fa2d6c1c1870b0d9a2d6c37e8383118e2d6c5a686490e923b143778ded063613da493c4f511bd13de5dd838305c60be458484d117ea2d6c37e870b1cce30744fd898313c6373c6e084932192152478684f71241134603e8b5b138a015400889270c9213445a6ce6714cd13465ad86fd070601f44e280550e220044268492780fa271402a801116b61bf41c183490de6357c6d888c789a21c42396c419102d01f65ad82e310120edc0dd8f8f09262fd48df8181177601f4584878715da1dcc3ed81e90d4a07ea03ec07d05de0c6c18e8baf0e5a27dc5e5855719c11cb65ad8f8f00fa2ebc18f831b0d5620241db91bf0302124c3b982e303762fd437e83830e16195c3968eaf0d151cb65a6896713be249c4e288c70efe3c5c33a82631d9a318c3e9468b804a17da03ecb5b1f1e20241db91bf0302124c3b982e303762fd45dd86fd0706303c00e80af0f0e1e0c3bf87db0ff21e745cd807d114e0c7c57f80dc80fb07a40fd8f8f03020edc177834904324ac43338e3704ee20bc03e868b1652057c2b5872c981f0be417e831d003e07a476d4bf596b62fd46074c27938e199c4e14c0f9cce2a925facbaf13662fd44e5809f013a2eec5ad86fd07061c2c171871f076e3e3c1f3858f105e2ca460789a3184e032417c831f133e155c5724c2799be2f7c4db4c0f876e01ec03c807700a60274027805107060c7472488391cf12fd636c8baf136601ec03c807700a6013c0288bbb16b61bf41c182e306922ee44dd87110b1e01b45fa852107f20c8420486df135e23c43b78f250c7239e25fac0c905fa07cc973862097732d6c7334baf96b63f52581c50100492bfe28288de95ab16845b04abd99d60af472e4a859f6e00924e8c20106ea4a6a4bac17106e124b631d8a06917f0cb44f7489ba42607c42c5482985ea358a3f3c4d50b9e183a3adc1dd01fa3aca3aac5470116147a38ec84508011a2659b8ad50c411296905875115122a143ad86890eaa290c51889d312b6266c618821d14fe29b438e8a77259a12943f38a52894b18fc2c884ef1de612943db8cd11c7e23c42e982e905d63c1c16586068fdb)) (q (ReplayFast.packedGroup 6 0x14403d804f00a639e400389a3013a028464a8cab114626bc65a8c050cb61564023804d0a762bba0f2c99f015a26cc04d89cf00d6272c01289bb0b36001c4d1834500ee01e4028807b009e014c73c834d136e02740508381192a32ac45189af0dea30143a481e4815b026c4e7834d136e01dc03c805100f6013c0298e7900d6272c00389a3013a02b49df8fa5135d02b603589cb000e268c4dd80110aae2b9404dc34d136e01ac4e5809b07060e045528247138e01dc03c805100f6013c0298e79000e268c6ff88a5015a43fc31a89ae81370e0c1a689b700ee01e4028807b009e014c73c806b1396001c4d1835113a61d1449589af1f36026a1a8c38300d6272c12389c7069a26dc03b807900a201ec02780531cf2001c4d1835121fe26ba1c1c9b3069a26dc03589cb0706269c00b80251376091c4e3807700f2014403d804f00a639e400389a3013a164411383d7135e274c3a28cdc870701ac4e58025137626cc12389c700ee01e4028807b009e014c73c834d136e001c4d180a10706035c4cf83450702325411388a3135e30140f2cc7d03c90e0e03589cb004a26ec1a688cb136626dc0508591072632521a6c06b1396001c4d1833b00d6272c00389a3069a19445ac434d80d6272c00389a3136600944dd85912676228c4508259196a2d6c4e78fdd1fbe1bec60e80c906ea115c4d343258a8e0d32146c3a30a42102c1d2830c820302cc5a0409b8b9a37fa035c06b134e040436f88f311ea34843b8933b26f20a342c783750e36273a035c06b000e268c080809b013a0c944cf43818b9a175c552432584fa03245da4323977a04c2147c5d70c2e227c59491d9138502b669b80ad0b0904a65c9871082030404196899e820301ac19089a6815b19fc4e1406b81c201aa04fc653020101ae003827d1345001e00389cb065601ac03b807900a201ec02780531cf2027c34689c2813f01dc03c805100f6013c0298e79013e026c00389cb0c7601ac09489cf0dba23c45b48233040e23d43b888e91652376c056899f07620a344d38335062102b603b807900a201ec02780531cf2001c4e5863b00d60a3c09489cf0dba23c45678323112a1bdc72f809f01362da4119820b11e62ec4355895f013a247c1c18131015a14ac3ab8c75118619d2191c06b00ee01e4028807b009e014c73c8007139618ec09489cf0dba23a45948ddb0762027c04d88f116d208cc10388f50ee226dc1928323133d0c96675828d134d0c8e03b807900a201ec02780531cf2027c04d8007139618ec36e88f116d208cc10388f3176202744c48130851f01ac03b807900a201ec02780531cf2001c4e5863b0432271c341858511a62e847814129813a028409488f311ea34843b8937906ea36e2094c007139601dc03c805100f6013c0298f291cf101ae00389cb065601dc03c805100f6013c0298e790c761b7400389cb0656274c09489c700d6273c47a8771070231ea035c007139601dc03c805100f6013c0298e790c761b6c00389cb06560a3c4d388f50ee223cc5d888f116d201dc03c805100f6013c0298e79000e272c31d809f01360274119820707d20ec41888319066a03ec035428f91ea1dc400389cb064a0a32094c00713960cac03b807900a201ec02780531cf218ec0508e490cfa2c7a003c07700f2014403d804f00a639e410c8129139e091c4e38007135e0a3c4d98025137616441138115136e03dc4cf42fd8ba21c9a147c129139e0a3c04389ba851f001c4d7807700f2014403d804f00a639e409489cf048e271c10c82fd051e267c19481150cbe163c41b83810e350a3e47f828e85fb269c268899f06460bf20ccc5571822338c0e1819889a3001c4d7807700f2014403d804f00a639e409489cf048e271c31b84d1136e1cd49d444d1800e26bc03b807900a201ec02780531cf204a44e78247138e18dc04d80a109a23d0422244d1813a02843b788a50c2e172c60842fd800e26bc03b807900a201ec02780531cf204a44e78247138e18dc04d809d133e25644db854905fa1e4c42e80fb1215001e09489cf048e0f2409489cf000e274c3a28aa500ee01e4028807b009e014c73c8247138e18dc2c288d91a4202845808bdb136632544db400780ee01e4028807b009e014c73c8129139e091c4e3863704321c7c3418585119e2ca41078553000e26ec1e883d38ba24c02094c129184d0bf67928f9927510a361c69378825301dc03c805100f6013c0298e790432027c04e82fd134e04a418d8329133e1bac4d788ff0c7a0a344d9802513760f4c7ef8901120e2b143b883e7076225f498a43d38652267c18d807700f2014403d804f00a639e410c837507a60df44d58283078e274c3008abd136d04a617e89a7043204a49bc92a106ea0df41d889ab05073d7410b8095056e2bda094c2fd134e01dc03c805100f6013c0298e79106620dc69081290c6218f44d78b730e16027405082830aa6186400885f688ab0cdc70a4129958a1ef43d989a700ee01e4028807b009e014c73c809f0136027476f823303e6081c19b8af3061603ec0648129133e1bac67593a685fb270c1c6831d26f220c45ad8833158a1ef4385807700f2014403d804f00a639e437c8c1d088626bc31e8edf03e60bf46b344438b1e3aa434543958e8a083a1c1c32f07062ecc37043838136027419781328703) (ReplayFast.packedGroup 6 0x1c70346e1800e00a470f46cd8052001c7dc414f800e00a40a746a5800e20922bdc029000e15ea345c0291d011a2600380291f01196e01490108c5b00a47aa4601800e3d5a2f0c0071c3916160038f6c8ac3001c7ad453b80523a4229ac0071d2d09e6003802904f114ae01480071da105ee014800702f513460148be888b700a40038f2c88af00a43b0444380521d621ebc007005238e21c1c0290eb90dfe014875686a300a40038aa0869b00a4003878e865f001c014878a824700a40038122864700a40038784810700a400380828593001c3b24231800e1e1a030c00700c10886003878283cb001c5584173800e1dfa097c0071cb104a600380290f0102b631e8b66813b1b2c68282dc8067065c9b740318c8200be31d8a70805b299c2cd8a4c8053261c014897f006602740168bdb12ee18f46fc896a805b269445b87ef005225fc019809d006200b4017896f18ba25ac056823103e62c3419b8b5719c902b604e803306360882017c8b7116a2ec4056897b00660274014897f005a00bc7418df912ce25ac06b90f0815b1fbc019809d005225fc018802d1cf62d5c32486510636263c656896a81433dfc3614033815a259c4c980330142266c0088983005225fc094831b06420cac4b7896b022225f415a83c706fe3cfc361897315a625dc6088709132e18e42fb837d16bd04a6056896713261b7c4788acf069a00a44bf8f3f12ee18e44d240ad93260cb4016802f03c20c8a019c98f0c662a4401988f1159e33d44c540a1815a02844bb8639013a00c401680330db623c43b78acf088a36ec31684cf131e19ec7e440ad815a25aa050c0a1005225fc2a780ad12d60ce447340ad865602b2050c967014225ac19780ad8c760274018802d00661b844788b690ede2b3c11981e50c5a0b144c7867b0d8e1b2c3258977099e1112050c967015a25bc01880330142308a056ccb711e62ec4196802d005e116c097409d8252265c056896f013a264c018802d02e60b244b5863b06a21d1c4c78381995a2da447888e486a302744c982c912d618ec056896f02e600c4019899b01421b72164c0ad12de137c4b3827d019202740b98993005a00bc0978bb111e632da0b9c993065a0cac4b384df12d504a638580ad12de02744c9802912fe04a419689671e661d32094c17312f602744c98351059204a21a8c09d12c50b2600889830b3613bc04e8993015a25bc318863b12d6080436f868911d505ce04e870b015a25bc014897f059205ca1a2c5471d8105ce04e899302e623cc5d888f1159e02b44b78345069b25ac31d89a4868b00b4017820104fa331c064812f12cd0b264c9832d12ce25f460887370e990ace1008eb6815b02744c980ad133600444c182b30c66263c3a389970b2a0c8437d8c1d12022e840b942b3813a264c190812883cb00c4019863325d105ce04e8f2a82531b744788acf134902b604e80330062264c19086df01430284478409d806200b4056896b025225bc04e899b00221d143a48983132e263c37d85950c6e0c7471a8c1c813b04a40b989970dee00c4019809d005225fc4b78997115e2d6c60e85a508863f8c4bd4173825225bc056896b006200b40198247131e1a0c31b831d0c5a2b746564129815a25ac01880330252265c1238745002e263c4cd89730d0618dc6858d2a825304a42c7802912fe16542d2898312f605cc0f24129815a25ac014897f0252266c3a4898f0566259c08a89770c9e15345b942b3815a00a44bf90a911fe066a094c02912fe04a44c180250a92079437386f083cb00a44bf854916e504a62e88337005225fc056896b006237644bb863d2312262a056c02912fe09644cb80ad133604a44b7820105924a6c7db8ff506ea00944c589830ba21a3465d4129805225fc056899b0f8e25ec12c89970ca24eb471d8966815b00a44bf8651275a259c12c8997005a00bc00889830df616540f0809b12de307418f8d9c813719449d6834104023edc03dc08f23f900a601780330136260c27a81e5015a266c01485cd0a6a3014451807b0e8a1d244cb898f0b2a332431b897712d64efc650896680f7026c4c184f5005e00cc01485cd0a6a22243dc80ad133607940168df912d618dc31e898f12ee4a1c20189668053079404d8983132618ec4b58029132e1bec27a802f00663cdc2e6859517ca22047d8896f16b60c6c094402983ca18ec4b5863912ee18cc4c780ad133601ec292803100661d1c38a828f12f600a44428acf0c5e19ec39d86c50e7a1b1c69684bd05650a3e59781ff1af502b604d898309ea00c401780330bc202b429a41e58136260c27a8da681db336436d409b8022266c0188033013602b644280a1959e02765d2898a813700444cd85d7005e00cc299407b80f6264c318803100661924327898f1b7621ec429407b8db201b44c184f50c6223f4076407987de210a03bc81d1e2101ae533824714d1014e433847680a3001c00d8c590089013e003801b005a2aca003c007154a0d344db807700f2014403d804f00a639e404e80a1051d001e056809b139e0d344db807700f2014403d804f00a639e403589cb000e268c04e80a10ace1bec1c085950c2a228c4508cab196a2d6c4d790ff13661c447b5845106ea2cc44d340ad869a26dc03589cb133e02b401289bb03ca274c2f089b30136273c2cd807700f2))) (q (q (ReplayFast.packedGroup 6 0x278c194806b0e3e07845238a6b1c76284453181fd03e642b44a18a37007e18f419b90271fd603ec480890f026226a43da8a65159e095e8b485c083fb1154072c06b14d61944293872d0c8e28441a082010eda012c12b825b05621df40fe85f714c6299413e929b0d1a03d40728375075a2ff41d8811e8efb0804328834104ae096c1588ff718dd1db63968527146e19440358a6b0e3e42b44a193ad14aa232c5318995184230246038c0507722994337878e8c8f1cb4523865100d629ac38f90ad0eda4eb452a88cb0bee265460e88fb165210dc46286468edb1cb4523806b14d638ec4f1472d8a4e28dc328871f06762d6452a899514ca1cb453145278a4e28449df89e300d629ac87f8e3b148d149e9df89e30ca201ac535871f215a0d0445c8ccf164e17dc4ca8375069f078467d406b869e005c4ce8d3d0eda29545ef890f1986149c3288341040201ac89f8b2680d7299452a86d900d628dc8258a628a4f0d3c00b8d3d133a1db452a8bdf122a1dc405386d900d627ec87689e3215228dc2938bfa8edb0d3c00b80a7048e1b64035871f04b227ec3b68a3707922fea3b6c259048e083c1d18ea8869f13dc38f834f04b21b944b8933d0dd245b2372c259048e25fc1074527848e0f221a7ca630e3e295450882470db201ac341852713f60b4c31b876d146e083c7a5834e8a4f1b64035868314aa1c7c4ca824704320cec4e2852713c61df4451890f0dca1c8452383b11c123ba23bec9e3063e078465a87b3180a198c5fc8a471b9e32945b881330b463a9c3be4663998634e2293c6d900d61a0c52a871f132a3d2c04b8a37148e18d426d9311180a3dc227bc4f700aa1b646fc852714d601ac12389a3134a28dc3c48a550cc6382c4ca88cb199a298a331c66314c51e265318e830cc7278c6fc84f70a4e29ac12389a5146e1b6403589fb0e2a163c08a45279f4e37e43248ded2776278c50886490dda27ec27b80550db238ec5238bf91cf629545318a650c7a4d3a27bc3d10f12149c123864914d6198c4f1873b06fa13dc52a8e7b148e17dc3888901196a248c1338a1089ef149c1238a6b0f121cec33189e303c21924377831b1abe299436c89431bf2099c4fd8a1105c633dc27b8a470f6220c44508bf918263ae42238fbf01a61cfe19788528e77029c9838dbf0e75198e76585278792299c3c4873f0762269c4f1852717b628dc6fc89fb12e643b2293ca5514c6269c4f18a650f121cfc1d883c914ce0f444a18df91a2627ec05390ed0c6e198c41985d9198633d48b487a10a4e352c2c249a794ca298c1e48a67264637c44fd8a37187e234c6618e83209629523c4c5cb14ca198c05381cd14ce03144d341cd878e1cf42658857221607343c446639bf227ec36c89430cc6091c3248d5f04ce29ac6f68a1117960df446389e305c633dc3d88831114207845238eb9088e238473f861717f2184426983508cc737e44fd8a670792198c5ed8e83146e278c26d8c3f03c236d2331cdf913f6299c1698a630c6e0f241e88a5518361db41d88a371602193c46593bb0cc628424d3c66714d52696580820e93470f44534481f903e30824cfc095012213a20d7c1af0fb9266e0f08329080644ac099499794ea27948e589fc93270184424498f9e862db24c5c373056e047a217c40908ca11a425d842e9313337c06492430f25261e3a48ae1137e12f436249858572055a4c1ca0114b628f40568a7092ff1f1c12384e712ce0122015cc2f0e8a091c015905d1a5925ee1d987dc8beb077c0ec85f48a0f16f46bd87130a0d0a3e329828e92ef194c1478e988ad3136c2b440738bf24262037c07300dd25ce6a48c3e925344bc49480de80af0f1c02b8aca92df2a4c52d496b84c61b9a015c4e9005600524b4cd7b0a2a2e124b3c96909cd258e2e585d1191e29a2446ce2b097e22342724961881618824afca350c7a295a495c1ff165d24a63ce8220879f03bc19a854b16e90f361e683ce924b08047d6491f8cba1882485d32b143923f61bd88e780c23112467c27f0d4922de3ab83e90f060faa453c1d90ead226e0f0832d17321b8a444ca1119da289243dc171113521e6329828f2051055e0ab801490bb08041998d9b20451d9e4ad8767128d206e5c4881b2201055e1e2811e8127024c8ac81568587044416190c690a719bc3368172908f29748c185cd002229a2256c1df03b205fe639817280a720745ad85f70cce1c442bb85730ce619c40bf83f3095a018402944f1871613c2421ca0f09ea284241fc37f02e520961978172902b283c50889b91415001e00389288eb7001c7894733800e1d6a014c029000e1cca078c02901e1156e01480070ab514e601480070a71170600385c0823b001c014811c8d5f00a400386ae8feb00a40038f208fdf00a40038f828fbb001c0148da08fb7001c0148d2e8f1f001c0148d888f1700a40038aa88f0f00a40038f748f0b00a44924783805234023c0c00700523c2a303c029000e181a34ec00700521a72308c0070c2102d601480b48eff00a40038ed6832300a40c84117800e045a2fac029000e17d209bc007026d1dce0148c628ed300a400393bc8ecb00a400388148ec3001c759475d805237d23acc00724a51aee01486ba8eaf00a400389608e6f00a40038e4e8e6b00a464347258052001c41f46f5800e00a492046e78052) (ReplayFast.packedGroup 6 0x7e40fa89a10f16142a141c70b0a022b7c02a8b0300d6190c19b84ef0b4a0f5417785a50ba241fc053872b118a1d2c1d8828306ea3f7c48288551a421e645b1832e8507220c141485589de240447d8905196a201c690850d0aee328473980af01b5190e2d28055160601ac2e8907f09de1c2c2808adf10aa16942e8892f10ae24344898d210c85215e773872690ab3e3c1c688fb19762ca440388c50e9615cc2bb84b106a22e3c3ca82548f63244c6908cc9146a03c45054795815e05f40ae46f382be1afe5c783508c87184c0f0855a80fb029c03e8d82895f13bc59b8b5b103a268428587110cce0fec0c4822102e60e0c1d584ae8afb1d2c46283508a131b340b943cb89560f2a262c12310d90f2e197924c870b073c5e9410f8796297c1c28a41021e2a2c8ce8a75185229f48f1881723b20cec4878a050c7a39aa228c165018d0f2e1e586491bd227b41c28e9308a23f8c0124451870a29042288a0514ea18f40878a8b098a1e4c07d84030f6a1ebc5678b290f2a29f2262c10f135a01ac2288a0506520e14520803f14a217dc2778ca120ce228c50d8455066e2fca228c3cb0c92043c57d89ed06762d64528802500d617dc4d684ef1942419c451810514350f2e1c28a4115060f2c0878adf151629d401285f7135a39421e5cfe3070b043c1c2864f199e3d2c19b89ed14360f2c528845107f200942fb89ad10e9114608783cb15be0e143278f4b1d26333c8818a8b1d9e00948f184cf0bee26b45eb43cb821e0e142a6864f1e963a4c6679103151610245998ecf0b1e0f448f191a5099e3f121c2cf4b14ea297c0878a8b1d260f2c2a980250a12227c59483848797043c8ce8f4b13da297c3278bd916e6440c50d842f004a29441e58ca482773b4c2ac8409085e04ec28f43cb8b1e3aa42fb410f8796043c008806b1e9627b42628451199e0cec88183371436139c2fb8a5109de24248334451821e3d2c1e584510aa643fc024842e88a3043c7a589ed14be004403584f51dc63a4c2fb8a510a12419c4518a1b196a301419b84511d7e032407d851784fa409a262c3cb021e3d2c4f6801100d61d2487b8ba704ce2edc2fb8a511dc6419c50d43cb8c9e043e0878ec5140a131452083cb14be004403584f51dc6043c53a92630c7a22145678857130e19ec5b344c58c92043a201c03f08050f2e087874907961a7c35086c30af90f2e08787491c4e3d62087c10f14822a0c53a8635002201ac1e4825b1dc6297c61484f51aa5043e0878a0513da3a4c1948a411506190c75e801100d629d408a89590b1e17dc52f898920321ed41fc92a2821f194408793ad13da0f2c52880110bee01ac04d8a1b1ed62cdc4508ec51bc1043e008806b079629442778a410bee3b8c9318881180a2cdc4518cc9150621643a49323021d0f2e008806b0f8e297c27a8ee31482194464f9263180a228c6fc801100d61d247648a82812302441e5811e86d30da403585cd06d21bb44ca8749135e296a24cc37506fa029c1e38acb255a2db21b4c9ab093226dc008805506d2029c1db802523361a344a4890f121a330c0598caf066e2f8c9a0863d015a326c3d09169127e02ac2ee86068933004402a8369014e0edc4d5801100aa466c0088055129224340598a85195d0da62e5809306d212647ed8f148933172c376870b00221d3c01283690d7e389424c8517204d12667d5858d098a41f21b4c6ed0e1600443a786490dda1c2c008874f004a0da471284990a2f0c6c19b8caf071a26ac00880551376268c0f089e089330094385801100aa1bcc70086f70b9605c42c3858d185a163c24c85171eca0e641d88caf183a461447d4369804a024c2e586570676327c78a87b11f560c4c1b2836912e91ec62c68c2d097312e442a46ed935626cc4ce93bb137e382c3768bcb195e0e343d8801100aa268c78b81e1137700442e5919b001220e405383b1134b05c495f47b1933a4eec2e589951a26029c03589bf0dda26cc7058bcb136e01f43d885531346174c2e789bb1e2e28d41d9803f134926fe4ce93bb0df2172c012899500d636dc68992d1120232d46f689a3195e353452249b3a05a26ca4ddc9a321de27824dcc9a314ad26de4d189f8936725bc4d7c667135729644d1c5d70b9a0154008806a933b268c02a85d70c9226724d1c6491345269e01f8447134b070c4cd49a3802201ac2e6899da1ca25ba4ccc4db147126364f18a25064e2f224b9c40b168d248e6f5899d146123e6204861c91531964271846883a30ce40e8478fa1c22b2a0e1c7a9069905264c6852909d2070c0a447898ba2172c4cc8e17148d1db64be82bd19d51cee3f78f60839b1d241a481cd0e750226044921c8e5b152480c88f90b8d191e086801489ef19ec7ce425b9e9606662a889c511fe066407b40e5a20610ba035c4f700d601543a48a670e8a22a2035c0e500d60cf428141fd83ca18b2035c1fd09ee01ac38f874f0c92278c0f080e513f60ca45358a6304b628441c68009014e299434688390762149c5978a371fc618f49858a548a4f235c6a1425b89ee01ac38f874f0c92078407289fb0652298c4fd871f0db2250c19b8b7316b2409c5fc8a55132a03ec01f863d083204c434487ae83fb13dc035871f0e9e19244f180e514d6291c71d8a1114c607f419b8ccf204e29544ca80fb116629920fec0e513f6)) (q (ReplayFast.packedGroup 6 0x11e2321c4d10c2d12c63808c1d153a0e341aa8f3105fe1b5417285770ae632ec0be84b10c85195e32b8c9e914b155447c47ed88161fb21ebc7050fa60f5a0d2d0f5114a28b40088a6906ea163c6bd82730522235c7bd8a7b115a3dfc2b78015218e069452e84f514320b8c38489531b261f4c40183d71d3e25ec2b948d79af60a4446ac3cd115b4c3c56948a5a1b231e2362ce271ae600543619078813b1cf4362864d01391fbe1ce8c7a8d63293c277803688f31bec447891a83571ac43f7801f87c606ac1f5401b8036007c11a424181c20c2a082c3a714e6090408286df11d22ca45a88a6311d62d6c2808e050b96466c23c8a7525be1daa23cc06d1dda11e4770810b0a8911e661885830e26485c67943a7a1522e5c0128a391492298c02685910ba229d400b8247144e0e9c5384241820a0ec4952897d08f229d41208a73172e01345244241820a4a941d8897d08f229d437b8a57066a04e436c8ce714921b7c7b98b79081623ac1ba855516b609043884479866a005c1ce8a7319160c241838b151492032490b858f08f22d0a082c8a5149222b446a810514c635b41d883d911ae16442e8870112fa053452b85771e9a148a456c8a5149229d402688ac91af0ec45c092a4820b229452488d514c635b42c885d1020a29cc12390a914e228e4664889f16522f9a082c59106562d444fe8105121d23564528025115b29cc19584df13f922961598b9713fa0cac539413b94e20044531813b149235b4026859114ea1d141e488a513ca4c8c64689fd147232fc12d8a56914b01340088a750e8a0f24531859114e222945ed8259147227f446a8d30914b0784008804d14ea1d14531859114e226e460d861320ce0ec44558a130ee2317487689fc827729c409d89e5181a1d1458083c914720f8469888a51a6e30fc7a7413b82761d14705413b972e284c04b89fd14e200445318a750df6165460e89031a6e04ec51c83c9187d04ee5cb80970c9e259c09d487591ae08144ba806e8cc31484064866090ab23cc69088e916523d4a3c5c6f70e561c9c95c83b105de1c2c3c5858f0b2a01ac012887510de21ec290478b9c0a21543c5806a90ab215443ac0250aae0cf437848558dee1c9c1c688550d1a0d3c4f248558dee0e349c88cfa895f015438586f705de12bc00480a70e560ec424c478b80aa3e3c4838771120a348437b87270cf60e3402693010ece1a2c3c081df0c2a0fac26782c50c921b223c0c6f70afa1e6c7c789051a422404407838d0c86002c17282f919420372345ccd30d2629ba321cf8f11f6201c37b872b077623141c6857d069a2e3c34585770f2a190a24cc86f0a3a126428f464391760b9c0ae44af8e162b9224cc49f0b8e065c564448583aa0eec41c43d5809a22b21d5c74b0bca0cba141ca1501ae279a12ad02724f63e5a104c021003a144205dc79d0699026e30788b1099e32445774079900e3c42029cf8b0ab62202026c04d00f21ba4141801100d6014c04d8fdf06ea0c2444192ea813701e4141874901360da4008806b0b4a24044828cb51a42095405d820880a7013403c86e90506026c02985010aba10c41b4801100d616941d580111fbe388c1ba83c7198a2b2a03cc2830136014c280804d0aba10c41b4801100d61bec2d28079066e0eac60e80111c4607348bc43ab8df613bc2d2890111f632d460288070456143428585730aee02bc24283ef080205f43ae88410fa62e6c17282e913b2283c4ae815c80f3026c0298501009a157432786ee80a70134141855900a601e424c838d141501e604d804d0ab2014c51a811b06d20a0c008806b0df613bc2d285010e163f7c67d890111f632d46028b35100e142c75f8f1f0ae612140d4810300f21e9a029c09b06d20a0c008806b00a60eac2d28cf91991014e026855901360da4141801100d61bec27785a50a021c2c1ba80530e92052c66488a311422cd440e80c90aee3e5c0a68acb259d014e026855901360da4141801100d61bec27785a50a021c2c8d0814b1992228c4508cb5180a330c59a822b00a637e41438aef15d212bc6838a5687570cf4588814a84131bec27785a51fbe240447d8905196a201c690850b0ae61f9c2478cc907de100442083ab0cce11da026c04d013608241ba828306d2004403586fb09de16941ea88a1017621cc4038577029a2b2c1be80a687ab0dd4008806b0df62d6c40e8577029a2b2c4c040bb86ea0da42d2825519920e34650845f191203247cb8d7914150136104870b0506026c1b4801100d61bec27785a50a023f7c48088fb120a32d460288071a4215dc12a8cc911ba02ec02683d5066e2f8459a8cfb019232840e9917113b901361b48283002201ac7b582e508be2dec0268ea7091e1d7222fd3cd13c10f565078a0b0c9e117a12acca11d15082614181cd01360a0c3a48bc3259e029c1b4801100d63b146af8b6f1796195412a409b84b60824141809b16d508261ea8283002201ac37d850122f208244bc43fb878e0cec47b43d58a4a0a0c008806b1d8a1d241338649174e1bbc741831b039a029c2808e8f1cc24b3c27785a51c4624044828907196a1ecc690877104aa08ac28589a10f8a173c1fd89a713b23cc455f936d0f01095637d85a504aa3bbc67d425585c61bec27785a50a0217a41c6906704aa240447d835513ae27740688cb5100e) (ReplayFast.packedGroup 6 0x1fc5088a6d00d629a41ce8b4f1f8e1d1c53383c7159621fc53180f513c618cc548827d1fce23c44fd81f316d204fc495c20712374ab418c48938c8208d204ec09d0b9615ba43fc335078e2b2c95683128d7326a40ef8e730b4e29ac1f283eb0c32172c1d886b90ade299a410c1d90d0a0f923f7c7ef118e172c04e47d783c22ea469f83750f0636e23b4c0c901de24c44f1407f80fe298a1e0c71b06ea2d1a005c00d00160c847588e6302561da203fc07f14d601ac5348109144a0c845368a650782299c3198a9511e22b3c5578207078e0c64086c10d255a4cf47b2811f1afa13fe4cf92028783042451287470d8a0f1c10dcd1312b21cf203fc07f14c90376173838280ff09dc1c68a630fae01ac5348321128623ac47a8b5b0ee230746e086670b5219bc118880100fe18e431d8a371866229448d407f80d629a44758b5b183a16a44a18dc10cde08c440081170f3a214c41087d7071a298c33388f50ee223cc6908bb111e22b3c5dd85010642042410d82f705fe0b9c06e81e11baa30cc8b483c100fe06e40da84030e69086e4a1806b14d223ac5ad8dc1022e1f643ce8c1d0b5219bc0f2866714ce214c2c788f50ee223c456788e9071a1f5c19081f309fe0b9417381fb06fe45a47a88a370826189c315868f0436007c1a844ff8fae0e340358a690642237427f8efa8faf1c2c0358a690bee2d9239cc7390bb60d4239cc8eb11d22d6c59481290e4d11d653685db14ca1f0c3468d571d56199463a8629054e0fcc23a88270c011cde33481728e4319b433781e48a37155428d470791d22ca44788acf0d061c8443f83b101f630dc18b46f38c66299a05ec0bd1a3d02460e480908d0b06d40dc8ebe8c8723c4567864287b70f6c48046438d062d9a0edc38d00b6076c4a88dbd18660b943ff87d703f516c6329892a8a67038c04583468a0b0cd45c080f51fcd116e532868d14c50f6e5d08276859313e446f42a58816148409a836c853319c4412427980d6116c53441858dbe23cc5d881851a65069e0358a69034e0cac4fd427780d629a413b8e5713f509de0358a690dbe069e0358a6906420cb450884df13c5062e3a38c7b0e2a127c870410da55a0dca084c2e306ee09dc1a481a705320ecc1da806b14d20c841ac88eb17760be44798d210166250c08483db05a60b4413c89fb021a29540c584db09a228dc79f898c8317250c30c8b8303160b2446f88930a0a16c2084c277037e042213cc3db05a209e2084c35911d60a640d383b3076a01ac5348bbb186a0c84171837705f223d43b888f11a6e202413b894307d6060c0f0810913f6383c26886bd14c60b8c707832106ee0be433e81ab0d0a1e6c3f987371fad04261f5818312860864531828509a21af40d58b8f0fae042213cc94304f10a661a4821c84f33ab432141a7869208741bb806b14d20c841ac88f50ee20f9417188eb17760be40c182771c6e3f6461a880906b6217c0f481a7015e38ba13bc37705c60d240358a69064209dc53689231a7a08946958e05172a06cc1f283e3004e1f6c3cc835911d62eec40482f904f2217c0ef81e1161d06ce1bb82e3106620c4407880905f20d6c42f82a5036602bc0be86f2844b0ddc1718321121e243448a880f174220243b88c3505f21b741ad885f07ca3f641f1822503060a640d380af173909de533834904ee172c299445b8c76298a13bc27714cd0d660358bdd14d109de0358a6906421b7c47580b3118e29aa0dfc06b06b229a2086c5250b9628941bb806b14d20c844ca8bdd1f86175447588f5021a2eec404877114ce09dc1d883b308b61d0c33d81bf07d618243058f9106b318cc53141bf944a0ecc0358a6906420b8c1bb8bdd11d62eec17c80c9021a299c4798d21166e3f0c16982d107b627ec1ac81791cfa062c4c68a470c320ce426d8a37008e15540df435994ce250c26881e50926186213bc06b14d20c84171837705f230d42788fd907c63a8416580830ff21ce4057885f06b21c1c13b473986461f04197879905c601ac534894301ba057c29581e906b1043651288eb016629ac08685cb118e1ce24b3c7fd05a91ce60358a6906422894171837711d62eec17c88f50ee223a4594880914da248c69e85eb07c60f9442f81830cb602bc78c453380d629a419086df021b289447588e901662ca45358e0514da027651287470d5601ac53489431efe231c3618a55013a1cf45318c1514ca08740868a1105c60c841bb8bdd1bf623ac47988f50a66291c5dd8d210ee2106420f8c3505f228dc0648ead0e72278c2aa8ec08e7307847508c471cfe0ecc39a410d8e8e01ac534810d0e2a278c2c78cb0813b1d1c46383cd0e7212f44b38a11170e02724b3c3cd076201ac5348747144a0c841bb8bdd11ea1dc41f182c51159231e2b78ad3079914ce4758bbb00d629a461a81f306420b8c1bb82f911ea1dc475c88e90fd623c4567880914aa231c78f852d0a66232c4b3873d07620f346ea835b0946098409b496780d629a433d8a63204223dc3188b2f146d231e0358a690e8e29ac5ee88c711d525668ac8c14923707844f1490994ee004453146f78dbe23a437b84370b5a2092481ca5116ca293a1b7c5cb132a434c1b7451b8a36147420280e700e90a36045828c9057020c41548f78c722d9a46bc68106a1167e8b5873e86a71c141a944798b3e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23ac5dd806b14d20424512832100fe1b4c0f382fb1b9e0ce468a439784f229ac0358a6901c228440848a25064201fc36983970e360dd44b990e0872f19f413c8a6b01c228441ac88f1159e33d44798d211a6e250c2c7828f146e136c19fc4170bea1862070c39713f60f6c53382d300d629a419586df11e22da419f80e104f229ac03f8a630c7608741ce8fe7078e2b2c0f9892b04590f6e19f82790fde29aa1cbc0e104f90cfe03f86d100d629a419f8a4704f229ac4918a6d162a163c070839d06120c6c36f88eb166e142c47a877111e634845a18deb05de250c199833513f6278c0f080d5196218643918489178e233c1f240e180fe1f0c064806b14d203844f1832d03c232dc4798bb1025a03ec47a8771072e163c13c8a6b07b60ccc466831287b703240358a6901c2278c19681e1067e32dc4798bb1025a03ec07a83970b1e09e453589fb204e0c0c38c8acb0e8e28944988a66872f01ac534833f148e09e4535807f0da2143459b88eb0fde1b6c3798a62867f09e453583a304f229ac03f8b1504390c1e0f2886a8593183c29684a70d5d09e64b6807e834f0c845b286df0b5616a44748ba10cde2ca437081e51b460ee439c41458b0a0b9c164409d8d1202e203fc06b14d201fc04e8a1106b223a45948da314c63da4669834d0fc20d4441388f1159e23ac3c6871f028a172c4ca81a70e520ec45328279058a0b448408ba485a308440f6800f18850b1610c863b068e4aac635427980d629a408890cb063227ec103863b18d5069e22d807e828b298c04e8a1106b223a459481a700fd03be8318535020e0e24864409d80d629a407789e3065a084c07789e303c201ac534832d00fe250c5948da3028a0ee404e8a6b0dbe23ac47988f517422d6c6908771177e2e2c197816f0483356473f8172813b2ca404e824084ef0adc10b424180fe298c0d3cd9914c902765948145076202745128b8105de22241ce807f01de1c7c0d3833313f6097445e8aeb165201ac5348a630c7611d20d3c309062603d40e2900c828b01fc6d180ef13c602743958729172a069c0a28a6a834f07840358a69065a01fc4a186df202a247447988f5071e34843b883e9053e05be5c186f4828b07840358a69065a0bbc38586df11e623d45d88d210ee20fa41f2829f0fb609fc3fe882310d20e5c02e8189031a186435989c109b903be04e8a2500d629a419a81a713f60cac09c816f14d6051464580ef04f2102c1ba8bef0a4105160358a6902de29ac19a809d144a04e424081a713f60cac03f8943148e17dc67386df10aa295447588e911e623d44be8b5b165234843b883b113522d8c0a2872b0f0e1bd47b7875a82df0cd404e8a25073a05ba0d3c201066a0f6c0d341bf873a4a6a0d3ccc7060e02745128375073a29ac2fb8710813b01ac53481091422027418d832b065a27ec4f1824102120804508409d834e01ac534810914220274535807f076e250c0df8a470dbe23ac47488f311ea215459b8809165234843b88d2b1c0a09dc4f18335058a077c075848104ea0f8c1ba816e84eb0edc32d83df171e079413a8f4481d70cd41d280eb18010b161f283e90c320dd41bc837b0fb60c240b980c90912144a13bc67b076e250c0f083f107d218641bc837b058a0a7c3ed84cf09a205cc53384d70fd228da0dfc1a700d629a403f85010dbe23a442a8b291c0a1e244748b291c0a34ac47a8771076e250c0f083f107d20de41bd87db249205ca0d3c06b14d201fc1db8b8d00d629a409f837b06f20edc4a185dd0c121b7c47488f516521dc469583e90fb6124c0b9413f876e2c4c8098e04813b01fc1db806b14d2069c1be9015171901fe03f8a11013a29ac13b88eb16b604fc3b585f701160274535807f1422298c13b88eb16b604fc3b585f70b1e16a474688f50ee223c43b781a7128609f429089fb081209e451b81bf13c60a7619a8502837f078479c8447007e2e2c1da90b1104904fe03f8a11013a29ac536827711d62d6c0358a69144a0f1c09f89e3037e17dc3888cb106ea172c7af8acb158203d498b8d7c837f289409f89e314da0f1c03f8a11013a29ac13b88eb16b601ac53480b50116148498b858f0e2232c41ba85cb1ce232ca09fca6d078e01fc508809d14d609dc4798bb111d62d6c0d3887f066a0dd41cd83130e2203ec2c785f70ed23fca05ac08b0c3e4bca04ec07f142204fc51280b5074a06fc0358a690146278c0f0832d013a1b7a0dfc3a30816097a051c0e123f60cd428b409d948e23d43b888f31a4223c456788eb16b629b403f8a11027e289405a8a6514c60e94240837512860fac1f2829d0762027453381bf05a233d405186b90ac102d65368c7b14ce01ac534895113c60cfc4fd832b0c821b8c0358a6914da31ec533895113c60cfc4fd8641016a29540358a69067e27ec1958c8b066a291c18480c90e36163c11740b594da25444f1833f13f602d451b897d079a04442fc8f26816b29b429288f50ee223cc69088f10ede34dc4758b3700d629a463d8a670c820cac4a184db187e19ec38d858f074618643078a4703b2077c2e584b70e8617b41d88897113a226405a8123109e0ff41ff8687084a10fa4a8cc7b14ce24c48d489fa926301ac534832d0c821b8c47a877111e634844788d3703c201ac534894309ef2ea469f83b10f06185c27b8f60827f) (ReplayFast.packedGroup 6 0x15fa01dca0b187e27c200bc0e501820cdc00b8087021e0f4401d801100aa024c7f1817102a60ec41e1806f230a00548e288fb12ca3dda0a9c171023e267c4d2406f802e0044043810f007601bc07280c1066e3f8c0b883d100aa024c1d883c3061e461400a80c711f63ddc28c858f0e22359c1ba887481cb0304881833d066e005c043803b0aa63b04327817110de10bc1e1881a8183005c043803b0022380401d8fe30076005c03790270de249ec06086ef01ca145443d40e5802e00ec0b8806f010e004429085b30b6e434c1cc874f1ace4d1443a40c18022021c087836907a20154318864904964c04563890f0cce330c4c1406f802e021c008803b21fe0cec3288e250dde012c3a7806f21a60b6c6e4406f802e024c78a81711eed005e00b83c700de0cec64e831301134ab408f406f802e00ec037874502e901be0448017078e01bc06080911eba2db4956827706e503061e38f5f15964ab413b83188123068c1d74089802e0f1c0868017007631441e38b6d06260cf4437849919be1ba410d40178112043c01d8017012225fc5f185530c9e0392048c089021e091c01d83c9002e01ac02a87011fc626542fe91c501224c0419d8c9d012e363c328890f1226012c4b4880f1986348438d82df1996438410386ad081631ac317866103160c7c31a89dc81230224087803b048e17141e48175002e01ac02a8701132a17f42159301121e24344888cc3103a34dc0488207018a13d4060858f0e2616f42bb847d09d605342668984818b27e451a8c3f14b5030608782470792471412380552602243c66189150ee2244469b8ae9232202440de80c11a6a0cf461f831d05a608341888a3b126e1af41d8866b032103060de8d35187e0b4c38d89dd06ea2382048cae9231e18a40de40898e1600ec04489350e9e37e4824806380aa01ac2e885950e161d3c7058b3912263484653870b00aa01ac57485d11672243c66185950e9e382c3808c75081e02442a480630a8203ec06240918e1601540358ae90ba22ce44878cc318ea17f4333818a81131c2c01d80890c9210245f18553220610bc76784e30e59022602a806b0ba216543248701007602447db833b16b2022460e838d11f633ec594918507b21e2a048c05500d6165401d86491c4a1c04048854916e61e4c07d80c1018b243c48687b316b630744f889d90806282a060c64916e6015403585d10076389438084af10ad024602a806b0ba2165401d86491c4a1c040488337204e03ec0458fab06120e6c2058521093a0304393872b0cf60ec4364898f055e047a060c90f1226301469081511161024602a806b0ba2165401d86491c4a1c045e580891a121e2a044c06b0e02284c42b8afd1029018e044810e8077018c087804d00760f540e68a4c807700ec031802501220154087804d00d617dc6c38055009a292c3338a4d0182153432a8eff16e6391465d40c1809a03dc4ef81e10c26227c5948dd1149102461a480250076018c087804d00aa03044658a4b13ee24ec03585f70122283419b8eff19760dd412a40918df63e3c1c6831d11f632ec59488070d261e042bb8573096215f40a9847303ea110a031c23707b6091c1e483d1018a024452280251bc6091c01d805500c61c9c5248a330cc6243a062c23707b6091c1e483d1002e00ec012806b0b22031402a89950e4e083c3d840918e8a0f1c39e83df012230521efc7451a250f6e01288cb002e091c0358a4d1d16285c4b78580872f4bb452442ad841a0ab211bc3d1018a096c00b82470076009402a86e517564cf44b8916d0dd21c542c7823704f327dc5268a33022a277a11bc06b09de026c7458a17046e419a04dc4ef0ba23944505906713b900ee13c803b004a314404d43598b221c047288683105a28d217dc5e50af909e6087804d004a01ac37d833b0db209e42fb87111202301417d80e1078e0fec1898c5314890bee087804d004a361c38f810f009a09e401285f71dfe32ea13cc04d06ea0e344418a0c813701ac02a8701048e005c1e485c5138a096432889950bfa232c980890f122624546028d210ee2026c506893b149a292c5249283148a4efc41689df01f61aec6c58b4a8137244c690890d103a243c6028cb5193a01ac38085911f5215dc2b9850b0c1e1ec40a6846b07f2133c9df81570136114c26641fb883a1d720f3c1d907760f92062c2470e8a03120c5c40f231a440452d4109814e28b2070c055151101fe239846d107d01ae03f800b0f85007e169863325960fac00f81df09a21cea005c27914d60384508835911ea1dc447487eb11e22b3c4758bbb166e01ac5348109144a0c8403f86d30da2250c5328a63001627ec707863b22d2062c53390dd0e8e31ec63c8a470d8a0dd42c7936d14aa0bdc55f85f1104207d40bd418b80d629a40708a1106b223c4567863b22d223ac5dd807f0da6383c38f88f50ee234dc0848a250642250c33e8aaf05a63d841038191078e13544158319003e4ab460c400b94c609e453580e114220d644758bbb00d629a40848a25064201fc369818b14ce18cc005418b98f6062c32683751b2d002e10c8a6514c609e453580e114220d644788acf11d62eec59b806b14d201fc36986d1128633d4557866b072e291c0f3866926da0c84005817304421f641bf81fb07da0bdc095850a83cf081c0708a1106b2)) (q (ReplayFast.packedGroup 6 0x1240c5802280c7091c03180c5020a195c03ec0550002005c08792cf014e1bf457290ff0a920da403e892f142627645058a0f12160edc0f08c09083224344898fa50daa13e46878b5b1012348407f8e8d03760d74732817e80fb005c03e4105818a00ae000802a818b018c87b87491c9a152481680011c16008a031c247021e005c05386d9004a17dc03589b101c23934123810f009a000450680250bee005c05386d900d626c40708063084a1d242a6902d041d018e00b80a7048e043c0598881004a013472685510ab2232c6f192828003005c05380630686000412386eb021e045402680250bee2924519876b00d624046028f8b148a2bec107400180c60d0c76983c900c6052c00b80a7022a009403580010b2217dc5248a330c6a03144488b0d0e8a0154328830e818b28cc4658a451bc63552000c115004a01ac1e4806302960f4400b80a70db20314448891707b6232c026810f0e8a01544ca8ad7020a0edc54f83591ca2243c4868e5b09b2000451a8cb5006e23b464c82e905d607ea062c115018a043c0268dae818b19443188115004a01ac1e4806302960d0c08d8017014e1b640628a39146624dc51d8d6b01ee03ac22f84811346354c20e815301c21d1461787170762409c1ba80fb07ae3afc17482eb11021d748af4153a3ca03ec1ac40c5822a0094035806302960f440a980c5161a1d1463f805482a7018c09d83a700a9031608a80251196018c0a583db09b6194403583c9002e029c36c822713f224fc52c80c505a6092c46988d911b603840758cb51a4230bc240850d0f8a1f9c30c83b1030619ac0b9832f04c20ab208acb9700c704540a98063002e029c123885910ee2b0c08780551fea00940268d8720fd054e0318341022a21dc7db855c822b018c1a0804b0ef9021e008800a80c7018c1338087021e0d04031820f06d20f4400b80a700aa4af419b8997122a1dc4961811502a6205c20c89dd1d8e27d208ac341010e043c031820f00aa005c1e88369257a243c66189150ee24b0c05389970d1a0f7c0128629040e2bcc7ae808b08aa3eac56c8f970a52430429b847b0b11018e043810f009a36bc08a874f0612066c04381150e9e005c087804d068236bc19b8063277625140eb419b822a01541a08017043629c49529194822b04ec043810f0022002c2ca804d068236bc19b81151d1628f450081cd03c200fc6558a5b0336152441987b320722dd208ac087021e16541a08237022a066c2268836822b28d44fc811513c108de043810f0682149411b40879f76091c1e48087068209541cc43418c9e0d0419b93bb17c60094215824707290d06327834111722c9c1008025227e10ae00b80a7021e17dc026837d0ed6241c3b884251b1a333c32a9002884b013400b80a70ed6241469089df03c20da430943fb8d063a5448789130cc634843b142378b2a0da41f08a3d13ba27d40378dcb046d0f862ca845d1f4a078474543df821e01ac02a8017014e0da44cb89150ee2244c690890f180a165445884f51f16353c76389dc87b729246f18b7687ab077c453439980aa01ac2e88017014e2b5c4898d210732164462b8bf087332934187ca3317f627da184c54917850b7e3a28df8855f021c035429b802209da015c0171569008e008800b002e029c01189b9142627940f0802b14e2091c08785951ced00ae355813a8047004401589f9141e28d44f081e10536296c01183e102290a6e0088017014e091c3a4810f12421bb473b402b802e029c008800b0e121734015829b08320abc74589d9048e2f9408742af8022002c7c58885159e07847d2810f048e2ba41e48b668537173400b80a70e1228f450589dd048e0ddc0f09127021d00ae008800b0b9a005c05387090056043c1be859508ba0d3c4ee402b8d562ba4008800b002e029c3a2829b13ea24dc4ee83c9005628ec2518a0b038f07842e683771a7e071c4198837180a330c69088950cd6054473f8732853717346f3845c84f3096c5e540c19fc6004410780f7018209de3a280171895066e19b820f15d2005c053819b140207347458a3d03c200fc13b80550e060edc1f8837518de07cc7f5890f1b65066e19b88ff0336086c00b80a704f227d44eb84db03c209dc02a86831a56244c69086170b9638cc01281d716b109de47f819b066e083c13b4279866e23fc0cd821b041e005c05386d9046e277412580e104ef004412a80c121d62d6212ac3370e8a43ac9dd424b8d062fea11bc2d3002e029c36c90ed11c20ec41db837d1eba03840878217057e3c6a10dc20f11fe005c05389fd14e228e426d82d3046e092c509819b04362794451832921da078468c88e1088e0ed41db8b8b17061ab40c689090b9e39e2125c9fd002e029c1bb831d1a7e4a347ca89e4846f083c5388ae9106a34dc1e481bc84371ef43d98a3913fa083c47f819b066e279414d832903c200fc49c420f802e091c087804d0c92083c52485491c9a0154952804d1492152400b80a704b62dcc50991bb016620c2107c247021e083c3248017014e15247268b59066e0022107c04d0a4a005c05389f7004a28cc6db863d0ed6240448289070f662b14690877101ee277c194803f216245ac4d341cd9d160ca4500418b8aa6193c217415392be27e2072c63d2311030608785f7009a09e45244093914201be307861309b6) (ReplayFast.packedGroup 6 0x330c5d086dd098100b61e38105063201e47af82b7042e000408283c7063201e47af82b704da0a2404a874115960c4c18d820701120454199806504e2188407f91d3002a19ec26584c90a8a00b4204810c812b0f1c18c821700ca03a400a869f158212f43644079878e041418c8079056e0d9c08f407980f20f1c1b9819506ea0414189831b0632081c0448115012a0ad41998271075e03fc00a867b099613242a280f30b6204360008ee50dbe23c45679117021a29c447b8a5a821b199c31f862914dd03ce00880f30185025603c8105078e0dcc18c8271021a025410b410d80020f1c3a990c480f30f1c1b9810506320224086814b042e00043628089020a04340a68375078e0c4c18c8011022a025415f82b1158211fc2e5815b02a618c432586c10c3610a403c8335073612842c78b5f069e27aa03cc0010022002c08a834719d236dc3888b5f11f601e452741538d92188424d815309ca11242a0415b8602149a0a9c49b08b213920a5c3c7063204ee10b82bf133e2b02086c001032a05341ba83c706260c640088115056a0ccc0328339047218841d783f9021a04ec2d88563093104ee008800b0e3e36dc4718711120223ec65a88070a16378c2bb410d8d8614fc560854508961a7c2144105878e0432079c6df11d62d6c3888fa315d900b600886df11d600b40798b65142900b65ad8011265e199c01640c380023b92044c3c701120c644c5808902962b040a681050186000454382b5140a0f1c18c8a750c76025410385cb133e054c20784290c560d14457881d0275054e00083c706260c6c54386e311d6207409d8ce913da0d1c69380b518cd04ee008800b022a29442fb8f10820b0f1c044814b1a362b0409d8015097a0412044c3c70112052c560933d133d052e09d83c702964ab47de811e8297000433d8a87078e0c64189820720aa0c6c34f8a8314ea3e7c05f413b878e03a208ace1b0022461a087c0010db62a1a082c00106260c6410b8065047e444207fc001048903de0008c81150d0316749883c818300044a98a2d14f6056c0aa807e814f18c4207862308c61cbc1fc8407121e438465a871b0b1e326204dc555085d01f600888a518f231ec0d185c323f6216c6ba4063800227ac50c8a87063e43ba02ac001043203844f78a43094a287435581e1184623c447988f50ede2b3c690877107d2375489b84f104fe0dd454580550a8a172c6d2405581c2256c2078a770c720aa416a87ff03ca135c0d68d18809b18e418983190636081c6b7402b951627bc2a58c1119d2044426380e3018e1fdc0b58602804b0e747e340238002129200bc08b016a1482000c001002e029c01180550a9a356c004802b0a020094026810f000209da02ac02b0a0200940358591002e029c384802300021b6403e821b01ee015404d80c101c101560158501004601f40008279004a01ac2c884ef00c6005c02a80a680fb008c015804d04b2043a02ace8b142e42dc06b82e3167500ae011806300fa00ac3e38a4c805701f400080550056283202ac7c7004500ae01584db004610c402a81990022005c05389df018a1d1408785f70166228468c40c59bf201f2049ca971e5e203202ac07d0046000400b80a700aa1f1c506802500d6392c12d89de80fb000400b80a7001200ac218802300020302015c02b00c6008c2a48001138a096c02484e71fc500ae0118001002e28cc2a68d5b244200ac327843c8057018c6d7402380c6005c053802300560b8c01288cb00fa052c0498a45018a3d2c51940c59492009403584190c6a41ac525409380460094035859100c601f40a58001002e029c04989b9027601540048a9f277e2662049c04d021e008c012806b0b22018c03e814b002e029c3848093018a03fc6fc874500aa265472840ff802e029c026810f000209dc00440c5a79a01f2049c04d021e008c012806b00c601f40a58017014e00ac00086d91346024c13b80e08127089c2c8870901e2381203ec023002e029c012806b0e1200ac171809300aa265403e8e050b22244c6908dfd1161024e01180250056024c19d89c51bf215743a2842a8127024c026810f002e029c01288cb000201ac0318e55185e0ec41718e290c0a00dc418409380020094035801700c6395446580a705c6277c4fb83771a7e20cc4188cb5006e371203eca4513be0ddc049402b80460004506804d021e0a6c0008caf0046283400b80a700aa3814004890f122630146908a13004a2cfc03593bf0b224702011c0630002008c87f802b00fa283c50b8caf141618d426d80c500aa3bd474440c58002018c50b84db141e32bc008800b10860f8440f810f03c21d1440289d8812f106427a8bc480fb008c0318001002e029c36c807d02963a2c85b8a5b0126038400882df1379024e38183b71c8d01f60118097004643fc03e80931bf101f6015802321fe01f41578017014e015438180630ba20fec72589dc8127005c053801100161d1408783690b2a02cc049402b8002284c01180630db2025c015813b01c100ae00b80a70e06295c4f292a52781008e03180230aae3894705802b0022002c3a2813b021e16541b48001002e4b3c053870900c6052c19e876b120e1dc40629343141e27e4169831d07d622ec0e980c922e103162ca8017014e1dac480870909ea117467780010c9e282a011c02b0002))) (q (q (ReplayFast.packedGroup 6 0x1b8c02388f313b22ec469081e1026204cc07d80c90286283c11b85230b1e40a20a1c199010e151c50685911b56349a038c08701da066450b810b0022284c03886e311e223cc5678d2101fa194c0a1854f0a8e276450681e10b221864267846708c5050e4798d2111d21fac5078caf1e6e0e1c2078a0d08c615542678c3b13b103f60768199142e004437188f50ee223cc69088e90fd623c45b48431142624bc04389f105a6050c5078caf1e6e05442ef841d08c215544ec81e1175223842f18d2703ba03f430b8e7f0f0604bc2ca8c550d49118650784f5195e066437188f31a4223a43f58a0d046e16448828c951a4a39cc2cc811b1e3e1e8a0a1ca1713e20b4c076819900221b8c47a877111e634844788d37010e24bc38f854f0a8e050c4ec824b141a13545d488e10f8a1e0c504882b12aa3452038c08701da06640858011142601c436e8a1701da284c4788d37159e050c267846108cf103c67a8a14828727c40cc8a1720023d82038c1990022285c04386531e9211a4267849d1666283454a8591070e23cc5078d210c3201c4777410b83320fe42048a0d09de164469240718ca606640088f4908d201c424e8b33141a042c88280c902850d4e336835288bf13bc77e8fde87b704541ed445d83861dea086c5ab0219116e10e926088b3159c2e344558ace170a0bbc56702ed01ae2c5806a889f161c035444da4ea01aa0b8c17100d5059e0b3806a889316cc03544478b6e01aa21ec5bb00d510be2da806a885716e403544258be601aa1fdc5ef00d50f8638581151b810f7e38581150e210f763858115183900a600e80288037006c3ac43db965a07ea0d3c6f9034d0f5e380857c87a31bfc3fa43c988623f921e2c21d25790eae2ca89b085f71c0417d43a78e8e22b21ccc70107550c3e08a830e872b0c7c72040bf817e07ea1c2c3a31f950da62448da8862f192c42e4003800614e211ec7010e9507464e6817e804300843ae41c3a1f6089a0a5c23d04890526546819a81db2a3c0cc40118642004203ed0cb070a0d3a036c58300d500466ee831b065a27640a58a0f195e03b40a48a0b008e004494e937100fa285c5478ef51522340c6cf87070e0603ec0368a0913aa0c5a008ca1302960044421832d13b205245058a0f01da32bc18d807d142e2a4447487eb0a5e03ec18a41498296283c076814882970cb44ec8ddd1e7e37740a58a0b065a27648658207065a27649b886390762070c2078cd90361070e6ee821502224dc42a2915d171206c494e8aad00d5052e6ee832d069e27620a4c31b0a4a32bc50985250362360447480fb16521fac18b8c2107621b444218bdf195103b610393710292282c31c841901d9052619689d900fa2a3c50b9371040e2a444788acf155e285205cc58d00d5029e31c81b1083223a43f5902101721a5c34c81c280fb0c6c6ee814b26e201f40a4929d1e7e32bc50781d1114a283450a8d991166243c07d8c0517422bbc05386da83a33cfc5078caf008e1964504890b0e060edc4878913180a34844528a0d11da3afc20780fb08ce2a642678d90829319640238f3f0292231a03ec31b03a201f450e41d18a9e283c2aa8a0d09da32bc497811b0d5610c46ee831b0e3e28547348d99116638b4603890f122603ec05b8cb5180a2e846908aef0db639cc20e80a714120ba4221837f0f4e1e6408180db2672078c28785a31b51029e023831303a20ec41e28bd309c2029a0a5c36900d603dc19689d926e237740a58cff005a002c47581b114163cfc1ca8a0e82970da4035814b142a03dc19689d926e237741cc929d1ba217444898cbb1a420f74309439980d6052c50a8115005a002c44088eb07323cfc0d88a0a87334b4447d8807141201ac4978a0f108632bc79b908d0aee1074174866d0cde1b9a1cac14b022a33fc016800b259e22045af86231e6d0da650a80f7022a0cb44ec93711bba004494e8cff06d2283c8ec8ce7121e283466188f7114a282a1b4c1111e7e282c31c86db11e223a45678b291b5a31d21b3c4c920aa343435443598a8a12ec2278428869f04441a3c33906290a2610d817f048e18dc14443438e061caa1a0c115150607ec6818a74858b078419689410c2d000600082c4867b000478e433b800214ca0d2c00103490cde00086b0861f000448143098002211a16fc00112c50b0e000891e8563000416140078002001a157c0010bf50ab60008b1c8537000459042898002130213fc0012551093e000824e80db0004036427980024cda13bc0012409099e00091d284b700048ad4259800245fa12ac0010f9d092e0008346848f000450142458002254a11fc0010ea108de000855e844f000453d421b80022a02107c0010e9907ee0008a8683af000451f41cd8002158a0ddc00114b906b60008564833700045274199800228620c5c00113d5060e000865c82ff0004539416b9b462314197415b89da16943888cfb120223ec0f081d9196a301459484370a1a14bc78f8153918a04da0a5c595143504361c8810583be33ea07fcddf09ea02dc78486d7100615da079c00b168103a653a859525ed02260008a0313d60ca4044400b96b6004400592cf163501e60008011150e28b44c8807912321daa04ac427079a0c62044c001150e28b487789ea80f30004008800b14ba13d44238115150e26442b940658002) (ReplayFast.packedGroup 6 0x7ec00c858f092616442d3871b0e2a08fc0bf833d0d56239c11683b1076e432c08481110632085c15b817106e508b613d83751292243448a88090f1a1dc4332808508d60c6c035814d06be04241b28e5c8033078c0fd810301c203c4113847f066209cc140828504f60064116887305e72ca423a422d8daa1434064817f129224543b8808506360bcc0cc830b04021db200cc0e10daa1b4c11383b107720eec72e90cb022225f418d824706320664103820505ca0b9c0bf833d093221cc3f2850b003208b224ccb2915d622f46698ba50cca0fcc003447f8daa1b4c1138481090e12442858873165222f40bf833d129234ac33283b102120e7e12e90e106d50cc60fd80e102360e7c014819906621aac11f8433969e0f2408443318daa091433c88e71186232441d81df08c220644878913122a32d469087710a1a39cc0c485dd0bb60f941f38351058e0cc2014c1fb01c21b54369824505c60b9417380290d5611d4473890f196a4db2014c10901c2086c11f82591f821c5c487890d21c232d440e802908550e7e0fd80e1048a0ec41db83b90776432c084811112fa0c640cc820708661aac11f82590e2e0e7c8708205093e10ac31085d10c6246240bf443385ce0b9436a86d30cf2239c461936d0fe20dfc366832f10e6099423788bd0cc9078e08180e101e21b543698227048a19bc2d281e305ca0b9c1ee890111f6241465a8b291a424db46d1847516c60ee40bd41e38b4a0384113819902fe0cd44be847f1a75040e078810302b63ccc0cc415b8e161b5468e8153805a0422081c0870b2203c436a86d3044e07ec799819905c60b941738109078e044486580951cba0c64123821b02fe0c6c103866b0cd218dc1448065115e223c59b8029a6da1434014850a81e3046c0ad80f101460662078c1fb061206ec36a86d3044e0914171900b021203c443488c30906086c24480e1093219e4081849b121e245465a8c050ee214b425384dd08663cd4287860d05e62e2a081c2e705c6042424480e102a60c240dd86d303c6040c602890f09370cf4393410385ce0b9436a82450a5a14bc08187a7088610740bf415383761b5436988a3113e30145948437136a054a24cc48d092612449938fee890719ac39b40f185c6042418481bb20160b9c17281fb0daa1b4c113824506fe03c41c482810cd6086c24180e109131d1c46389591a35120e241882f09120eec0ec83e689131e9408186cd1c863862241cb29086e05aa078c2e705ca07ec18481bb0da60914241808701c203c4473848d09260ff45fb8fee89071b54369859100fe15cc4478cb5180a3a9c28540f18d560bbc18481bb01c20964649858f01e1056e18481bb0da6089c122870b021a214c241810909120e340ad802d01c112260cc84830212169438586d3044e00b419a80e108fe31c4349816a89070b8c5be41538daa1b4c0dd830902a614ba23fc6d50da6243c4868cb516b62f3c2868c6505ea0662078c7b1086203c223ec14d0b1e00b4070833d08ef1b5436985d1190a1c9a23ac94902fd063e215807482c70dc415c8740809f0eec1dc9067009e17442ed86bf02c5013e06b831f03c20eec1dc9067184a222c2ed887d009e0e2c0c7446d8a0a3392233c5d109de38b2231c5090e4d118637f8da30d9a1ca2212c42507f600521c9c4ef0b220e4c65041c18b4e07021e4c2e303321b541228717074a1c542c7842b0ba200d41e4890c88a71bfc3989083121a13ec404835d12d60d6a0e4c1c902ed1116036925b00d510fe0f88dd725ca113a211c55517450b7e217822702fe0b7c6cc4417823e267c22742df8b960b7c227849717a10f560ef81d91049069638b81a518f1030608482e901810f26382881d079211cc2b943c9903a237c78882e90dcd0e1e06a8306870307844f442d38b1e1c4c56642c9894e13d4211884d10a2209c3d681031e1215dc2ba8705090611da119c66b0cd2077c2fa81e511ad019e31f86e311e634845a981d91872163c26d8ae3010e164c47a877111d21fac4788d370e3e3cdc20a87650d3a0aac033410b88422134428844325ae048a050c1e1026d02563a380a1118d00f6509803d012a042a0c8cf8922cd050e3478b1882170664008808702161d1c63d8c791aea068c36f807508aa35944748293074e1fac7a88a0b09ca3e2c3658a0f0d421b0c463410b833200440798a1a812b284c01e802d0d5606643a38c7921ba0044362858f141a283c65786df1576107c20c8af911e6107469083690c1d01c627a83c8807b066450b80ed142624bc0438011007a282c37188f111e634dc3b78d212002010626d8f610d7a0b2c04a841700e2174c1a6877901fa0f540f08491008103f630c8b830b2e1d5a04ac4db0d7a0b2c9488f61088a10fc2488fcd16a618642e985cf0b2e013a038c4db0c2e164c1ea403d8332004450b80ed142624bc0438071007a03f408589f105a602545078caf09ea1b8c47888e911e623d469b8b690fd634843b8823311263cdc0a8820d0c4a3d8414282c90322165c0da84d0812b01c40768199142e03f4085804913e200f40088381040e044404a8540821700f4043810b03320044023865313b2078437188e911e61fac5d88d21026204cc07d80c902860d1450685910f76349a0a1ca0f195e3cdc74e861681fb01c401e808701da0664008845301fa)) (q (ReplayFast.packedGroup 6 0x66417382e5048e0914058810303f605d411f817f0d5604b40a9c3890716239a096c32903c220e424283b9025a227c4178613171618b441d8678825b2ca457583cb0c7a181c63a410383320ca40f082450cce09e43c883dd18c2240447d890707761ecc594877109560f2c1f5861106a102c6125818b03c2038419e8bd700b325c4184404f8902123424984870cda07ec870871b085e174430a8f4d0ae500a600c818b00ca091c194800703c2089c0cd80b10332002406b804f0052123424984911799013e142828700b22e2a014c04f0d56038471d82e70daa091447385a70051013e0708e3b03f60b9c36a821b04b219ac334858f0053013c01440b18336001c07082270162030c10d823f03f619ac334843281631aac00c819b031601941238329000e03840f086d5044e09140bf80b110722524143890f121a244c48a8cb516b634843b88b8307d20b1c06a81c111cd03562d286f5194102c600380e1067a05fc096820305de00640cd8065048e062c0f08227048a0ec41db810901aa07ec10780b1007e075c3258e2b099e138c601839b01cb05c40b140d5962a2e042c7814d032e11dc0c740b187760ee41db832903c21b54369866d0b4a040c44580d50162214c08b87cb065e211400781ef0bb60394200412d8032062c03282470652001c07081e10daa1b4c113817f067a056c318864b03ae06b401f816502a607ec985812c82cb20e44a48375121e40ec186415b82fe066c0c58247065203840f082450c420fe408181fb02a620e44a483750916243a0a9c0e107620edc2368108820719bc33685a502a5019600380e10032062c36a86d3044e091403280c30cde19b43268103033638ec2d28199040205fc31083f902a7142c4398b37196a2ca4450890116c61c944a4410380ca030c326810302a602d610080b50c41054e03280c30206001c385820f0432038400c818b03c21b54113819904f20c7c03f81ff02a60ebc03a817f10720ec41b682a508fa05c20a9c66d0cde199c0c581e1048a05e411888011866039c0b28833018e301407d933d03760c24297407f8c9a089c7a8896102fe12fc41c82db05b20ec403a8165023d0196003801903f6019403f810905c60664100828c80ff03840c581e102ea009411f864d00fe3d444b081d702fe438438d858f085e25a4655812d9aa206ea03fc18b03320c7c326822703fe35ec38d90e1081619840bf880b1652374416f406583f6001c07080190316078436a8245033601940cc82e3063e035c084807f03e607fc09682590e361aac1ba90e105fe12044098bbb167a20c49b6813b9716239a096c58f20ce174407cc43d031d01fe0cc819b01c2062c03f90e10e36163c07c90670612174499e810582e2031a03fc0e100fe419c2e585d1085603ae0b8844e80ff163c2c882590c9a188424b817100d5019600c819b03f6001c070818b03c21b54113824504020cf40df8109076e34ac13e929b121e24540648375074a32d43b883e70902143414085a70792239c355823e802f00941ce869a800f03ac0438019002e174c2e7810500ca001c0fd807f004a01a61258970800f021c36a86d3044e1c2c2ca800680cb041404380170b9e174c2e580eb0032062c36a86d3044e066c2c8806900ca1c2c003c02d0112042417582e90ed60ecc1ab800711f611cc403857880cb05fc0438591048e0ca429281e10daa089c12281fb012a086c335866900ca0834197832309061eac06a850d10fa1ee409680b7020d01960bf8247043618dc19486d5048a0a2403288af10662cdc8768d3f0a1a0d2c0c486a480d30bbc171824b021234540348ac0820b005c2e580eb010e00640c581e1020a066c2c8807b05c63dac0ad810910e621f459b81fb078e2b0457587b91142025433d90630c32086c0bf80fb0d6a2ada03dc19904020ccc03d41058182040e08482e31f6e0662060c02d158225dc778933e802f03ac00c80c1002e06641718109005a0f1c99e83130632092c11c824312ee18848b6840b0a2a438a00bc0eb01820064113817f1f6e091c00b80f188121d5200bc08703161b54369824503ae03c42c78595002e01fc0fd40f18c7a00fc19481e10c26228c45088ab0f66330c40e87710266100c8b485770ae62e2c0be81ae8183021c00c818b03c21b54369819b0726164465080c901ae22844558199103a1dc413e8f110ae6091c0a683291716030401683c7170103ae043801903161b5412281bb061203ac0cd82370726164465080c901ae02c44518199196a3014661827d1932178c2968247009205fc1fc8ea7081e107c20c812f03ae0a24325846481d71b4c0c581bb061201e436a822700fe009486e821b078e05fc82781d701d604ec43c8215026a047a075c3c702ea015c18c83a10e263c3c814407f82120b8c7dd819880f3021c0f081fb0b2a33ec1be815280331b4c11382450032066c078808702060c2407581fb005a19bc2ca810900f20bac174837d020a01fa075c0eb03c70f1c8fd831306320ce410b82bf09fd040e2a58ce9079e304408884c703321b0c1e682e30632042415b802d1ebe4384205861c81e300640cd810301e2024e2a5809282070064452819a81e306ec08d80190336038412a86d5044e075c078817e81d7042417181990fda03aa078cebb23b100663698227048a03c408180e103c6) (ReplayFast.packedGroup 6 0x1db40c589a71a3212a46504025810e066c1138705071a117a00cc02503361c7c0038227048a05fc19e8029015a0174027810303f6083c061866f0cda16943268019052e0b643678133099e0dd465d8c650bb624141ea8d228033066c38f833d044e05fc02780ad020607ec32685a5041e1bfc59582db04da053c1ba8bfd0762432c08f818b01ea09f400c414f829e2ff41d8836a829f46a413c41338c9a2cac36382c105760daa081c6ff0e3e019411f864d01c6172c2128d9905b224343c68171020610f4215871300ea07fc135829482071c6c03590e108d6125433286c904ba0b041b940e382e202c6326844f017210f4215847b05da12e403a405d8212001c0128029015a0864113817f067a1c7c0cd86ff048a34ac1db890f121a245476187d310121dc427980b10e16037c1ad835d00ba098413d82630cd2110c1c184ad029e1f7c1f385db04221adc8c440df86ea0ddc8d4819880bb13cc1ad835d04c209ec131853b07061ff446187bf05aa19e41f3805d03b2057a058c1fb0b4a0ab2056c22702fe119c0cd402982fe00940cd8227000e00a4084804f08ce4cf44b8817100b2113c1fd842504fe452202cc171267a031c03f830300b2374a03fc1710572055c212933f0172109c77040658e2a1c5c02cc42b21c1013e0dd8309260500a61138007004a066c38f833d1a5600240278913005212342498d21066a34640c5404f848e1c7c122800900520cd40c58d2b076e24543b8815a805305fc37f8029121e01646cc402992e2093a012c227000e00a4012817f067a037c4898d21121a20244878cc3180a062c0fd8255009e042445281d700ca1c6c870840b1cda06ec20c80ad174a091c8a08207068d01960eb842f1f16024c0dd404f83f61bfc12283b7009e0e8c6bd842f033209cc1bb8453000a0d6c334828f03fe097410d82950c9a141a027c3b703f61bfc38f82450e361c541ba823f06ba0d6c35588a504c209ec0eb804f091a134c47381810d5d013e5718a9f0926239a012c02903f61c7c003822700fe066401290f5021208fc0bf804f076e078437f883912920dec48980651a422e0a03fc1e1023600a40fd82270dfe001c12282ef063e038c058810902662e2c03f8dd50762040c487890d067a203c3c6812d187a239a096c481073e3aaa03fc02903f6089c03f80e303c21bfc1228153025a123421785d1067a2f5a099c0b1021200a40fd82ef023620bc5948103844e05fc6e8842f05be438a058c227063e078405840e3863e078438f86ab047e05d408480b1876e0ddc41c817e80ff00a40fd871f0b1e096400382270dfe00a403f8199063e124c0f081fb048a1aac0a980b111ce0a145e08b8a8163066418f858f03c2046c11386ff02f2060438d80b121c2102c290817f026a3c3c41c83b101a70dcc08f82b7228e096a058c19902123c141db8831101209da03fc49303f61c7c0128109076e43d411f804f00ca06040c6841a80cb1aac1228065050e239a032c3b7048a1aac02788e707e209ec81240298a02001c11382450186199c337866d0052163c38785950b5605cc11888010162078403f8199009e05fc7db824700ca075c204825e80ff078438f870b041e089c18f80d301921484204840b03ae038c17b81f302fe20e41d883b7021205c403f861b1eca2232071c1e110262eec690883115560e546ea83b9065d034e18f81e1044e0be4408881317762b3c5d88831026630cc1f5821f045231ac0bf40b1844e062c058819902fe037c48680b30212038c0b8826e8053089c014818b0162034c0cc40df84aa3662069c3dd11f62ca412a8d9902fd02c645281d70566091c0bf833d0c7a4c2c1e781ba80531c7c38582270cda19bc33380c30a021bfc003824503c20064177817f067a013c014837507220ab4030886d0162019412380b58c9a02d2058c22703ae05a47a8889f02c62ca46e8817080cb19bc33682210f3a00fc31e80df0f6a1ebc5678b2904ad013e1948fb7048d00a60bf81e1107209147db824707760ee437f8c65120a34840c7401983c209140cc8279063e33ec63088bb0bba176c1dc80d31049001e11380190316001c0708065048e00a4058810303c21b54369824502ca0edc1dc83bb0212009402781fb0cce19bc0c4818f11422d6c63286f50722118a0c7c1e1031218643098b630796175c37a834d007e24043d487b313350626486891316b6348437a861282cb0bbc280832903c21b54369824502ca0424012804f03f6199c3378c61072208840b980610f3a1184436890f12261ecc69080df007e05a20b2c1e1048a11d448989151a421dc45c1815a820700640c58065048e001c0708227048a124c0818109076e056c179882e82b70ca40f08b8b21da3ce447e83e4820700642c78493016200a40c58065048e0ca400386d50da6089c122802503f619bc38785ab02e605fc07081e1107212141dc832f0bb6301c5a481bb09a6075c04585470a3902c60148065048e001c07080190316078436a86d3044e09140cc800905ca0b9c084804f0162163c0bf812d0206172c2e880ea825b0dd41c6871b03f5040e194868d1b3220e4242890f121a24541dc87b3101e1e343b88b8b07d6040c069822102e60e0c3f8832f04ca11bc33241038266088c17f40b1844e1b4c36a80190316078400380e1005201940048109009e)))) (q (q (q (ReplayFast.packedGroup 6 0x1aac008870b012e1c042e88135141622944ec8eef19fe1c9c48989151a421dc40ee8e7f027504d650e85d10e02284c31c86e311d22ca467f8726812f3eec5098a1d002210bc38d8e6919fe28541ba817f1416229409a8eef012e0ec441c417f943a18e437188f111d22b3c59488f70c4e1c9c507809b881e458a002cfbb0022008c11f809b02ea01a4928817f000a4ac49578a270c663d1c0e5871482ff08740088a17142628241db8bac81373eec0088023047e05d40bf83b71f760044589809a82ff28a45158a1f0cfe18fc06c842f0e29056638481592769007e221837f003e1f520aac37705c61c245dd88091cea237c61a82f910be0d6c27e857102aa15b40f48cb108ae1e7c9b2417d83be23ba038c5cd010e1b744798d2111d21fac0a88f3711e234dc038806682bf077c2cb852280cf2d4c0338415035208ca0add29f0e06172c657929f089e0edc9a641358a8e3eec217815f1c62056c28e4097885e3eec04b90e1080a108c2908135082d05ee0b8899f023d05e6589803482cb1b542bd415f8846438a0adc1350211055e0cf8195021214820a0c23b0281054e1db814fa53e0f1209cd247078904ce26985cf0c2d009e47588e911e623d44048b2917621dc48fc83e307ca009c0f089ee804f009c0f081df04ea276a086ca71144e27f43eb89e4821301ac0f8844e8137026c01140579af6015c1d48216820717342e88a6081fb17441e240a98152288a039c07307522e44361933281ef073428e40e18656281a06cc7010ba2397a061c5d306a1026e5a8842f0e3e096204bc42f0e3501a604d828f012e011c7e780690022066418f818a80d3026c14790290e360dd432984090c4207cc7e780c9012e01a45a2803d01da284c50a8a1d141e2c1c371406981360a3c7e780970ca61024113821b03320c24330880b1652324c03480e081373edc0618097008e102413385b101b2026c36f40d9804623a4594836f1671026e36d80ed01360742061c087012e011c01e80c32092036427a911481b3001c07b8097007a011c0618087005a02f406c80fc817b29e405e8a2881fb00dc5a040f7812e00f402380c304ce4ad401e409b864e2a444f440478ca6011c04d40df8212288c51584f51bed036617191548187021c08a81fb14be29d44f68a8309ea0c9c6fb82e3015f00b451740978a8e0d1493d853f0b9625dc04584091c62163c08a809724a21c9c4868b5b265e02b608a81fb14ea2a0c07b8b9e812f151c1a2927b0a7e008c15a86c281130dfc241407b84020ccc8fe40538c9a0b643634029866a04e200cc0af0a21001e00c80e10052030c10d81fb00a6001c0eb80698812089c03486531f6e16c414788790c421c6c28d813524f60c1415a83c70e820dca034c409009e01a42aa861c80d3021c0dd84f5061205fc12386370cfa354c20f818b037605fc12386370cfa021c122805d070a14840cc824b0b7a071c81381091f561e3a02ec33b25d5013e20480f100d2151c30e40078052030c0fd801901c2014c113817f043619f404380070862013c46988d111b2236c602878d1a421dc47c581bb0126136c334866b0e0a09140c581e11a3215a430b858f0b2e19942e985cf0e3605cc07e8375065e0a8c1f3404f810e089c382817f00ba10c4027405d844e05fc10d867d187e091c26d86350862021c382805d03164cf48b681e100f6103c216842919ea030426488af116a04243a188091a42037c1d88d190c2e15ac1ae407ba67a0ad4361854480f31c6c031c3050a4101761588c1080a7089c0bf8029043600640708087000e014c0eb819b09b618d42c884ef0cfa1c14122833720d22284468833e80a710c400c80e1000e021c113870502fe00a410d866b0cd20174292819b066e22bc38284ef0fa6230436b880311ba21cc2c8867d048a38f428680530ba6173c031800d001e11cc1f685790cca18bc0be82a102f5018e1fc824508022104424884b00c2108406c8cf5055e0662029c4ef0e0a15cc788847300a501760cd859109de05fc12281bb0612093c71e93cf111e23740278f1110e610c42868053880205f44c9404f8612075c04b81ba8053089c0bf801901c2021c3828007004a00a40fd8595009e06ec18484f511ba1b5c47d87fb10061dac6328f8b0aee04241ba81d7029a058c7a8404f80320384012802903f6089c336866f000e021c01481fb0b2a1aac1138705048a00b4084876b12022414483880f1a421dc402782191f6e066499e82b50d8630440c5806303c20c7c0ed83b31cee07f430c404f83f61654084876b12021ecc1be817f048e013c0cc831d06aa07cc7a881d70126062c031824b0ebe100a027c24703f61654084876b120e1dc44808ac50f6614941e780f1031602240eb803f076a18f485889a680531d1c0d240258d56089c00c80e1010e1c14003802503f602540cd859109de05fc0dd8309049e38f49e788a3178a325420c841f06d1009600c80e1010e066c2c884ef044e05fc3828007048a1c2c336802503760c2471e93cf00f20434029871d022d0096003801901c200943558199044e19b4337870b00320384043819b0b2213bc122802d02121dac4808905196a348402780290eda062c0f08ca10a1a18642e78386809f0664051807a8053066c12385250e16021c2c8802d02121dac4808905120e1ecc69087710f8a) (ReplayFast.packedGroup 6 0x237c1e580b70142185a000c6ff0f6e18a420782d100021512065d37b26d903062d184d91f21025e5bd893e809b001c026809701820bc431986410dbe27f403380108183013436d409794e21b6c36f8089027a00440338a00809b23a459488f1159e008c928823f1a5603040658065043a3a5404b8a29144e172c319804c81971c041e940c194f229c45158dd100c902a638b871508560e9204bc02308b6025c69480a8812f25bc743408d859a0a146a3400182220002044c32b1e5101ce4a48a5680e308745108a0d1dfe0edc11290ae80df0fb4085406d81462ffa033c653110d018e0f7821080af2c4c69540518b3a3de2026d08119e9005610181188007001c001801500ae01a40278fbb0022000c043803d009a005402b805100d2087420486df11d623c447988f5177634dc5678d210ee22c2c03182e306ee30d417c80c90a3e155422e904d021a18cc5578df70cd62a9c27e801e80c708745138a291446037c33e863302be0b941738895011101460348a79145629c450082e306ee3c0c31d8cb911d6032401b834500a1015e63c8c7b1af60a4c7a84015809a3eec001803d010e004400a86ab162e1b7447588f111e62eec69b876f1a422c2c02b806305c60ddc77d80c9010e4cf4063827102ee16fc8eb4063962e289c50f8a290cfa010202bcb170dba23ac5dd8b0b0d560874043829b05c6249c58b8a3514ae00ae36e88f31a4223c43b78d370d56021c02b80410cfa296200acfbb0006013410e803d010e0044280802b002a29c44a78a2b14f228f431c81b105c60ddc77d88eb11e223d473a88df02aa2eec567877109fa0ed41d98c3502860d44041879b088620040be81f703ea30ca00ac74718f231ec7138d7b0b7a0a4427286cb08521a843618015011a15ba015cfbb0006013404380110dbe23c447488f31a6e1fac690802b0e8e31e463d88c71af616fc283829103924c3c274864d00ba044a015ca3d0056296a02bc63f00e2021a026c00321ba0134034817500c635ec389806703c6015a033d0dd00e5018e204805d0a41014627a8a5a809b3eec008800321ba00f40438063126e28e451e8a3b027a433c25a870511d623c447488f317762b3c3f58bb11a420134335858f00ce28d467a840f010e0144674806e80a333d420789370b96174c29e85450a9603ec4ee81e1189a04c430c84d909a245a402840678b9a057c2ef88952672183c07f84d90ec1018e00190dd00c618e416b40639f760044001803d0dbe23ac5dd804d1af609cc2c790dd11e234dc47487eb11e63484015876f010e018c033806d02960104668867b0e1901b62c7806d0a2a3542036d0dd00da32c44f480798a961872036d0dd0b960f1c06085270585019e36f88f31a4223c469b8087128e29c453784db19a21f9c30c85d30465018e49f8a5714b62964334811d0081013686e871b21c2102c290866103060f1c93e402b810e3e2c16b80870b9a3e2c0a88f37128e019c538400585a231aa001cfbb000a00ac0018409114a3d4403c858f051e47cc00481cb1962276a001c02b00c600143558fbb00221404001804d12b6290c51891f31a2229dc31c83770e1208640d88efb015623ac47888f51776202473a8acf0ee230d40ac8a7f006e06440a1834d01061e741c1880102fa07dc7b3404d9f760044026821280ab23a4026cb2901f9000e01580631f760044217871b06ea35d436f88eb11e223d40018bbb10122b3c3b88a43146247cc6888a770c7230d475c8219078208740ab810914fe01d40a68191028609cc1b0834d03d23882001cfbb00c600ac217871b06ea000c4748b29009a172c1e2404d889e01b40ca92fc8007004436f88eb11e223a447a8bbb10122b3c59487eb0ee2056c0f38e05144e287c511928b0c72360420c8c2116ce3b5427c86970c5604dc55380028057018c0028fbb002205d401584090c9622947a886df11d62eec3308d7b051e1c4c145824b0a4e0dc415e92ad062900ae0268a7f1f7600440318097026a1b7c4798d21009a290c385802b03c204cc53b863911ea1dc44788acf11d620745dd83490e0a015465886170b1e133c38d837521c20644065889b08161a9c1e0846b02c901560268a771f7600440318097026a1b7c4798d2114861c2c01581e10266046c31c88f1159e0d242e585d3267a4cfc20782a90c5620ac103805504960c52026cfbb00221b7c4748b290276025c2e887011f76004403181350a4a1cac6d18727118a334c6e883b118da0d340d887a9267a23cc055809317623484083939113ce04c430b8439009904ee04b85d10e023eec008800500c604d451c86df11d223cc47a8b291a421dc43958da30e4e23142c983b10cf64cf4189868b01260c6412589e50486077416283891cf104d636f88e90fd62ca40818135027637445218f8b14c104ee52c8cbd147504d636f88f31a4223a43f58b29020629dc4a38a6f1472295c3808da305fa1a4c2c9815f1daa231473c834d04e60e246bd871b21c2102c5a380dd85ca037204bc063000a3eec008842f0e360dd4870840b0a4203245a281f312c2193402e40639f76004450e8097141205e404b80051f7610bc38d8375026a10240318f50826b287450483b71426004450586390dc6226c47489d91652242c2e58caf089e01b42a58ab9239207147708542812f00147dd8a1d125e)) (q (ReplayFast.packedGroup 6 0x3a7c17582e925063cdc033841d13ee0dfc195863b22d216140ec8fc31cfe00e200bc01500060e741e3887f1ebe2b2c00b85050e820adc48d40438b22142c28685cd1e6e054464a8e111d4e3cd4164403986f205ca012c375057100560268003002a0092014c5a30071005600a804d000600a410e804314a629fc02a86df196e004407084df13dd01562c884ef14621aac47588f111d223cc47a8b37103a2b3c5d88d210ee214343e280c914ee00dc74d8d1105d60ba413e8a070c7645a402a8cb10ae63a7c06d84710175015650387c50b22256c08185cd0b9e1db41a6812313de0e0c43681e1134e0ff40b440438052087400a804d0d56000c01a80550db61b7c008832b0086070c26f89fe808716442e8810c806b288401a890f17421b7c65b819c805300a402186df00222b9c0704043805229dc00a800314a616442778a7f12b60d2402688eb11e223cc47a8b37177600dc5678d210ee2143428587c501920fe40218a1d10520b9402c80110b9e040c7b589ef019601c41d8882b219624b40c8407187ca0f8c0e9807080b3207438284ef0ae6016423980dd0f7d01c64ad81030b9e01c450382cd058e14aa038c1110c9a0d3c19c81410c41010e277859111d62cdc28680c911e634843e288f50ee223c45678a7f006e2074382895b06922b9c1ce8acd1fce281c0b183350c7605344f791691e2215e40e087dd0b9e0b344158bc680530d2400a804d0d5600a42778591008629bc032890f196a2e8428586df01120fe4008892513fd01962c885d10e022d4417d823d171e016445088eb0c260f6436f405989de2cdc06f40438b22174427787010086243c4868913196a2e8440e8d210a16041c36d40438b2217443808727118a1a4c11e80ff06a21b7c8828b8f11d61e5403b4029802a1c0402680030ba23bfc5248cfd0e4e18ec31c890f13ee28cc5d0831700221b7a00ac04d002a29fc014821d14524954021845b0e5601cc2e580b10011010e514821d0d56243c1128ba1142a1b7c021832b13fd00a60328349002a000c5258a7f1296013452c85d714de00a40088a150dbe2aec80588eb11d223cc47a841f083a10645dd8b290fd634843b88a3b251603e40718351069a27fc3f980dd1c1e09a43cb852a80532c542c7842b196200a44f3401580b20134038801500ca28c40548011143a34448f980b10dbe0ddc326842511d61a8c16c8215177627bc61a83391b2902a60388015009a01945188a7712b6016400180d700861db42e5842501c2281c99e89ef052e1b7c0f08cb111e223cc47a858f159e34843b8871b0c2e0dd447083e5059a0ec41da853506320d44103868f217900560388059009a000c4718a6114ee005410e8a310152010c08c40a992b6038450386df1bf618ec47588f111d223cc47a82eb05d22cdc3c68acf0fd634843b89169015203e42c28aba815317642ea81130a6204dc0e0877f06f23eba021c0a9235209f4492871302390056038805914ee298400188e312b6013400a8011143a1b7c47588f111d223cc47a8b3717762b3c3f58d210ee2032c2f8804315764c4420e8a4301c6281c31d916901f20d441a680dd1c1e14d40f2848f15f103e699c812b1041038e32580e322b205c42748c1509c2130c364806b05b603e2021c6df11d21fac2f888eb17762cdc06588f1159e0d244ad85cb0bb2038c503863b22d220ac1a8834d0ef204b43698e0f0a6a07942958af9183e0ffc10581f500862bd2096cdfb05ca0b9c0a2852b19460e247c68136802b2b9c58a80e1140e163c21e842b0c7608bc00a8074823334440088dfa80e31bfc038807300221b7c47588f111d22b3c5948065078a172c058800913e62b445138f870bba1ca431d83b11ed200063c68351069a209c3f0800081630134058864d00ca4cf499f835902ce11341b386c905b6359403a842b0e35019699e817100ca03ac21283c322910196032871300fd01ce026800301464cf403980d70b9610941e2890f17421b7c18d8bff042a0c5206bd33d0146151429f81ad0c96019c22589710c420c0410180f90e3501ce1ce807e80e30164026800300e6004436f88e91652046436f88eb166e025c47487eb16521bfc03888c51b321c9c6d18a57072e284c3498dfb157602dc09b835105ca035c3c240718dbe23ac59b809711ea1dc44748b2911e22b3c5b4878d17761bfc2e58caf2336038c34689491ed20ec40dc812d0bae27e42ed80cb0c760d441a681e518ea1e843bc807080e7016403986ff009a04644878ba1196e1b7c09884ed01462782098c31b196a02a43e982d3026204ce2818bfe826309f4492811d887e111208cc153027101ce02c800315ce2c542c7843d085600a403a801717fe080c36f8fe70a0a23ac47480c907622cdc5948c8900e501c61c48e0f03f20b34173823511c2181c02140598006294c02686ab1dfe292408c801100e21b7c4748b29245a36648ec83b10b96291499e831300b203aa08cc6ff02321c9c4878ba1196e022417041198b96175c52280a3267e4cf44ef840f0a7e32dc0d688f100ce2b3c4fb863b18e9044e20e85850706098434888631885043627780ff121e24344898cb5103a348428581078ae6183c1f7847108760da207fc59109de1c04393872b047a381434983d907ae184c5c788a3114232d406fc81d0a1a1e5478840a19b46) (ReplayFast.packedGroup 6 0x27fc8ec89f880a716542cf4025804a014c50e80c3141e3b9c6e34053804a1b7c4758b5b00a6025405983dd1462163c2ca80eb02e201ac26184e90a52073c0694053804a1b7c4748b290122014c01286df11d22ca44758b5b0166053c8c283b11f1e163c2ca817b01d5014e01286df11d22ca44758053012302a40a68d9901b5014e059814f114a102406885b106de038406b867b0762014c0d28cb3012240a2012c0d1015a00945058a1d142606c431c88eb11e223a43c68acf1652066c0ca81970106048c3f188671426066c10c8a151dce37440d98c6a81cf030c50492cf027e04da012c0d1015a009404a80a9011e18e40d888eb11e223a43c68acf165206540cb807984320012012c101004a28c40b2858f0b2a03ac212933d0786451a012c0d1015a04040df80250816193425f933d05b601d40738450804b193403c86df11e62ec48fc88e9165223ac40e862103e607fc01285d10b2a12c20dfc933034e28a2056c64d0812151c74c83250b622cbc03a88a904921f42012c171004a111c2248074804b148407580c9084a00945a2401f8bce0d0a009c01f0025028600f80a0804f007c0134003800602b20ddc00308b106d6001834082d7007c0b540e9800603a2016c0030059031600180c48123000c04841b3803e0b420d7c01f048106b600f8854830b007c0c240cf803e033a0d4c003061d0696001886e8347007c3bb419d803e21c20cdc01f19a5066600f89b4832f007c6d14195803e3da2093c003024d064e0018192831f007c5af418d803e35fa0c5c01f1edd062600f8e948307000c1ed418180063a4a0bfc01f0f0d05f600f8d0682f3007c5b04177803e340a0bac003246905a60018ada82cf000c70140bf800602fa0b2c01f16c9057e001922882b7000c8214159803e36ca0abc01f179d055600f89c882a7007c6214151803e4c020a6c0032339052e00191e2821f000c087414980064a9a0a2c00304cd050600f8e5e827b007c8e6413b80064b0a09cc003247904de00f92d0826b000c92b4133800614da098c01f19b504b600190408257007c4d4411d803e2a6a08cc01f086d045600f90148227007c4a6410d803e1782085c01f1d55041e00f8b6281ff007c46f40fb803e356207cc01f1759038e001895681c3007c39340df803e1ca206dc00314f9035e00f872a81a3000c10740c38006286a05dc00313d902c60018a50815f000c54140a9800629d204ac0031515023e0018a4080ef000c52f407380061722038c01f0cc901be00183ac80cf000c502405f800628ba002c003003e29d4438834d0fc2048c4338a7d23c63744002405b803e1b744748b29073205cc1c88ad480b3000c53e88e91d3602ba026c003003e255c517925705c60ddc1128d2b1c0a2e540d9934b009a0f9414f87db0ffa0b5402d805f1fb23be413a4055847a0f4436683b91bb5013600f8c968073007c2f59181036a3602015c02b0db500ce00f86df11d21fac59489b50ded00ae2ad88ea803f000c08a4015840a1882009c5db0d26397a001c007003e005463d8c790346004c0438003012a11542448d74804318e4519401f802a004c01e83210dbe23ac59b8087003e13bc2c8850b220a03444798d210f8a3dac5dd802b250a23a43f588f1159e2da479187e7006618cc01b80210506237c52c821d02220f1c18c90cb040e27fc3158cad07da10d408540338026005401e83210dbe021c00f88eb005613bc01b8a6e803f004c00a803d06421b7c475802b11ea1dc44788acf1a6e000c5268a4900262eec00a803d06424a14043871f10c2292c040866b006e413410388e309fa00cc5108377186a2a9c00f4033802a0f1c6f2402b8026005401e83210dbe23d43b888f31a4223a43f588f1159e23ac5dd8b37010e1c7c17182e50066032c882859116aa1f1417a803914f21f9c01582cb1f120f8c155808114dd00e600a8013007a021c19086df11d623c469b8acf11d21fac4798d210066441417a87c5166e2d542c88f6b1776032c17282e705c623d43b8871f00b2172c2e685cf007200ac16586811f120fac040860b13ca295c35e8eed05e100e62e58a71145627a44b78ac11dda19ec1788a3d0f6e0644303403380062924526814914960054009803d00060b8c51083c7010e2abc103831901f6054499e8a44805714ac4159092804316443f384ef0a1617340a88c211d4e00a409b92d70041005e2e780c28027001c00980150056025400b808711d62cdc01c84ef0b221434064933d018e09c4019817680870ccc100808f19d647f201cc8f50ee223cc69088f1159e1dbc69b80150056025400b8087000624ec5258a49144229340a48861155e01041038a3319d6019c4ef900313ee2ea43c18f60805700ac009c0150dbe1b6c18d813300ce0bc43a38013124900ae0018015010e1c7c4718039008623ac59b85910a1a032413e850b012e23cc69088f1159e005c17787c5009a296451190d713f200dc31d82eb0056296c3a388c71efe2e1c2e582dd11620e9c46a86468057296400a808719ea00ac3f3806e809b23cc69088e90fd617340a8815f1c224292021c8f31a4223a43f588eb103a2cdc52b87c5008500e60018a49007202240d889f700ce28ca01cc0150006021c52285cd002e28845248a4b12761c7c471821d11d623c447488f3103a237c56787eb1a42))) (q (q (ReplayFast.packedGroup 6 0x23ac47888e911e623d459b8bbb1a6e2ca45d8877123f2002c01880c3030202bc09380b1032e062c7b080cb17161342018c2190022000436f88eb11d22ca44798bb123f234845ad8b3720ea00c450b8a0d1dde2e0c0cd86730e4a03e2018c24b00221b7c4788acf11d62d6c079868301f20ec418882070101002e00880010dbe23cc5d891f911d22ca44788d3711d62eec59b80230016030c0548181015e049c05880bb032e062c0cd81831c1a18cc065832f01821dd43b280448017004400086df11d623a459488f3176247e46908b5b166e41d40058a17141a2764339867103160352005c0110dbe23cc5d891f911d62d6c07980f902ee06e436f88eb16b623a4594803a8013000c00880010046002405480af024e02ec65b863301f223ac47888e901b204d41dd83b90f1a2b3c594807900b9002600880030002008c0188009009e1b7c479800b1416285c4f8865f13b1002e0008011009e0bc400581bf0282174402e4031800245e40008011000601a436f88e916520bc4011800b1bb605040dc80110dbe23cc5d891f911d22ca44758b5b006200ee0c580fc8063004400086df11e62ec48fc88f50ee234844748b2911d62d6c5388381032a2e2c0b7400b80024942001c0010046000c00d800b0219006e00080a70045002e00880010dbe23a45948023019e046c00580110dbe23ac5ad810107b9000e023811b00220004011807d0062038c06180a9015e049c05880670dbe18cc07c800311d623c406083b90776176c59b8bbb1a6e2da41a8832f019630fc00d403182220044000803105e21b744788d370126285c77a803a8127004400082f10dba23ac5ad80f300020bc436e88e9165223c45678d3711d62d6c08381bd1bb605041d885cb06320d8c2a240318022000401880ed1dea0472018c001012600c400886dd11d62d6c083811d8282172c77641078002041a049c00113fa28044fb8633071a16940c7407d8126152c47c404782360004011807d0016011c053810d8022000436f88e91652033c00880010dbe23a4594803902ca31c42d2844081e700047e88a4c807300040798a5a8017004400086df11d22ca401182f10072002c067cef518e2283a005c00b00020bc400886df11d22ca45d0867301e6033c08e8129128e466c0b5810c8253004432186de823b28e43418c7081e7004436f88eb16b619cc4748b29127e0f840c5819701e5002e00082f114e225bc51e800b14b501f6008800100463cfc17886dd11d623a45ad8b2900fa432c1d880df024e3bd4083cfd1088101f66088ce9098e01f2082c001028904062c78f3c8037006c16781e4803f0efc00f40fd8ce60f84079c131053102b627780ac81df239454a89fc81af29c45158a010c7605b2053c14d036900e60a680770152023c005c039014d00060038011000e000401e800b0dbe035c070c08700ee13d402c400b800200f4355800b01c2060405480bb010e1b7c06d805909de02c447a877111e62ec44788acf11d62eec36a8525005a017c0ad83771d7230d41d982f907d6311c0648345011e18e40a1832f134e259a073c64b0a8e0d142048e99034211a427181ba8017000401e8087005a002c07080a900be019c1bb82e30c76022402c8efb09de0324058834501250386000802d01e5002e000802d007a021c79f86df11d62d6c00580e900be023c1718639023a024c0584053807e014a06bc02d010e1b7c4758bbb01662c2c069ca2906a6288a056c59b1981028661583de813b12441c7875a80d702a4032c015149101363268b2a8053289c04489f2804b18ec31c89f4802b166c0b24001800e005404e86ab002a009402680090dbe23ac47888e911e62b3c59487eb1a4201ac0548067033601940ca81970c7600a406d814b129236641d885cb000100960038015004a027604a816902ca2872012c6ab002a00941a482190dbe23ac47888e911e62cdc5dd878d159e2ca43f58bb11a42013403580e3018602a40cd8065032a065c1a8808302460c8c41387e310a21eac014852501b6052c4a48d9903660ec40028ba50c7217fc86583f50a1603bc05d402983362cdc03b814d02ea04b49888029014101ae36f88f31a4223a459488eb16b62cdc35585a5045606b41ef8107050e01ac509812b032a05fc197875b0f3212445c1850b0a2607849b1406b91d62d6c7e8404d8dbe23d43b888e9165223ac5dd8b5b141a02c449d8a4903520f840cd838d034e06540cb85a9065e1d6c3cc8b8b050a07846ae402584321b7c47588e916b62ca407380fd004a01342d28136804b02c40598a20802b001c012801514ee02544ad8a1d140e47cc1c680890c7605e447888e90b1e16ac2ca8acf0fd601745308a7f22d2214c0358a430832050c315832f041617643b98c2080d710243258b2f0a4207cc0648b44802b009405686df11d623a45ad8b290122065c06b806b0336065431d83230f56005406987eb129628ec52c84190bae027200ac6ab0812192c00a40d7928e284c0d38a6e802b066c0ca832f11860054069d1d9141e24fc0d34015a65a16a433a8273002902b60128009015a1b7c4748b2901a602a406d8dd100b9034e02e88e9165223ac5ad85d10b2a03849968ee70ece06b4094405da67a017408240ad80be4b3c4998a2713e618ec044817911e223a42d58acf165206542e08a2880d7) (ReplayFast.packedGroup 6 0xe6c000405781320002001c0030f91014e1818000809f0c34000404d84060002023c201000100e619980008053295c01484ed033100a65948a57149229bc2768119005100ae5198a45164a2d9a014c66f02fd00964fb863b1491004600080110052021c0118bff007209f40e180450056199c012402b800246a4099864d124a00ac20640458116000201cc02300220cb405d4035800246a41ba82f1031d00a6000801100da000401480110636008c45f820104fa46a40cf804100de0a4401a804b05e2094436d820711e2468c0e140358002004401191a904fa067c03782910082005c07a831b0402026445f80290ca600e4189825324a20ec456c821501be375c6b8890d0172060c5ad815f212e00d2021c6332249010619689e480530104008802917fd010600080d1002e46a413e80a300f6067c10a806f05b60132013c69501bd00965158a4d004a27a200bcfb70001004600b8011010e008c01380e30152017c05780bb0c661b8c47588f311ea2cdc69087710302010405884ef0b221f140e087e70c32166445b4041804e008c008801700be02ec0c080a9015e18cc37188f50ee223cc69088f11a6e000405780411f6e019a020c0e309ed009e00b8011010e16540b086de802f000c00b801101b6017c05480e3010e009c033863b008202ec0c0810f11d623c447488f311ea2da456787eb176234843b891690086023c01f81431f16100c4d381b70f8a0ed42c981dd1251010e0c080bb0d5610c4021801b00ee13d42e685e31aee13140624043966e038c05884ef0b22070465886190b9e16645c58306808300a4013c0170152004404380410086023c31c86e311d21fac7c5802700ed010e326802a8083137c00040258b361f3465b40178002005c01280311f6e46a4099840d1249009601180170c6200440158011010e009436f863b11d627cc5ad8f92805700041008fb704fa46a419980990266067c1898075079a0b6c49e40258022021c61580e8802f008c00b8011010e1b744798bb123f2009406986dc802f008c00880870dba23ac5ad80e9002e009c01286dd11e62ec48fc8d2111e22b3c4758b5b1452276c50f89f316360e4400a402780023edc02140178dba23cc5d888eb16b6021c00d91f9004e00ac7c986dd11d62d6c4788acf145227cc0a48a210b5e32c4336866f22d2079400b402b80860002014c29d0001009e01589de8033279c1a989e0802b050c8b480528023004402f80950296015a008c015002229dc518837d004e0064529402780023edc503863b004b165466b401f859a0a1411a40118022011200cc59b0141004600a801900221b7a00cc001002a007c51080190b36009a00fc001002a3edc1d5802480230edc47588e911ea00445ad8b290ee21dac2f28949003e0ef404284931c91009600a8933145200a44f988f10c762b3c337866d22d2016a00cc0151266288401489f30b3613bc47588e9174218ec0bc8b3716520e3c1c885e5047a065402d832308f212443e0801902b900560128015146205a47524015808a01040228025002a18c431d8047009e00043b689d713ee1694591404f800208048d4827d09be1884099819f01ea01cc0844047800205244f9802793a2028200ac001008a009405186dd11d62d6c4798bb111d22ca44788acf23f200544ed8a29144206542d785c0802b0edc00a4025804a29dc0008a3106fa256c7db8a070c76022466b88f111d216ac567802714c23f0c53f91690e420d4420f868f2041009e0008a310c76335c04488f50ee223cc5d888f1159e16a41be8525079e006c4f7802714fe290c1da8143134d00960128045944e4a941be813f022a41fa012c0011f6e0094020c6df11d22ca409c868d08b5009600083cf0082006c01240418dba006c47588f111d223cc47a8b5b0f1a2b3c5948bb10ee20f148fc813b0d1a31d46358949033a4b040dc82a70826048c041832f10ce1fe40a981ed0cde214c7468264807b1a3406c403b880e00e604f8000805f00bc5004031804a28e432289fc8047028c000401b81e2000200ac0f90dba335c47488f500222ca43b88949010a124c3ad4011876e0552005c6f5065e06ba001c2ef00030414001803d010e0004008800b015202bc05890cf09de000c02c803c80170044001803d010e006c03280010006021c01e80150e3e238c1c683210c66433c338817911d623c447a859b0b422b3c3b88a45127619cc110800b0061005600a8a4c8037000c01e8011010e01ac00d8003007a0e340088321010e00045388a4d0bd2166c056890102f227a45d082f11e7e3c0a008c003007a00040118011015202bc07090ce8063225406e80fe8047000c01e8321005a000400880a9015e017c319837705c63bec0648345011e02a4001803d000202bc86788f31a4223c43b78d370c66038c043819300810046001803d064200b400080110046289c05988eb0dba03bc0348b168047004400dc003007a0c8401680010cce02f2008c003007a0c8401680011456035c059806911d60bc436e400b90ca06ac0c381e48013038c0308561119233d433b4003820a000401180090036043400080230012006c00886df11d22ca40018001019d000e00080090046006c00180390022000436f88e9165204f41d885d7031205940d2858f205203da004c0030022000401180090dbe)) (q (ReplayFast.packedGroup 5 0x44000800b012a008c05d805d18ee23a459480908017004c0058023117e010418d802317fe011c02b831303860ec405240138016008c00b8bfe801f004c0078a4a80270154429400f8b363f7c04e83f68017003c8f8800f00261b744748b2900160542009c00f002647c436e88e9165205640a892512092007c333894f004d007e1dc86dd11d62d6c0958a79129619c433985610f6d004e00791f1001e373436e800f11d22ca40a885cb23ce003c36e88e9165205442e580110a8e01cc02e80eb0b1e00d2007c0130046003c36e88eb166e025c28088f50ee223cc5d888e90fd623c45678b5b003e29dc4f78a7f14c2238c2d78af1007e1cfc4ae8032807f45a40c88a0706ea01aa019c011004627bc0ea86851fd20f94064837500530394027401f8dba23ac59b80970a0223a43f58b2916b6007c01480278dba23a4594802711d62d6c09588f1159e170200fc6dd11d62d6c0958023166e025c28088f50ee223a43f58b2911e22da44f38a6f14b2065408984ed0b5a0664019832f1716210404283b1007e27fc046801f024a04840a38ca3083a100201fc023008e00e402b8312801f004c36e88eb16b600fc01189ef0b5e29fc53b850112b614944788acf103a2cdc00883490056166c2778fdd00be3f840668853022e00e4001884b140e003c0f5817d03de44640d1403f8a021aac008802b0dba23a459488eb16b62cdc2cd84ef1fbe0824143812b07ee1244037875a80574cf40b880c7002a25c4029807e802b01940368c170211004e36e88e9165223c45678011002a004c5248a531276291477f8a4b005631ac089818d112a01944fb80ab025d002e005919a8027004c0088001002a1aac011895b14ee27bc5038a7f14c21b744788acf15e245a447a877100220d240f0866d1716010c01f8419030a10444124043809217644158042809323cc6908ba101f61cd2009c0150dba23d43b888e916522e84024800b14de466c00980270cda065c0f080fb171639e2005c6dd11d22ca4024802311e62ec48fc88f50ee234844758b5b1742002a024c02313ca279c8ec89e0801706540cd81e1032e2e2c00540158dba23c456780151492294c77f81410136189a00ac011002e017401186dd11e62ec48fc80491a4223c456780e700e629dc4f78a0714fe290c02d801480e71b744748b29004601cc2ca824c80e727946e889e6809b0134290405189de0142013c3b9004d01be02a817280b716841c8817880172e0c005404382aa2092017c043005d0136224844700b6013403a4001816a0002036c925000101ae8d4800080cb0c5c000406184fa000202fc1570001016e90c800080b3) (q (ReplayFast.packedGroup 4 0x34277859b00121b7c5a180a111d623a400e8391166e2d6c594800e80130024001400d801600040118bff001a004400180250dbe23ac59b8b5b07be0dd401480030c62008c00880c901ea144c0b1902e801b000c2d280248017002c000800d0026166c27780030c62008c025801100c200e45f680c901ea017c08f8b43121a0ec445f80411292070a009c00300422922006c0650021002e00080230022018407a8014801324b453b4001800600041788069005d00060018023002200045ff80310036102436f88f3176247e4022804d0b2a040c65880188007000c002c02d0021000e00580a9004602ec00280b1012a00441a4832d196e23ac47888e90f1a2b3c5948195000602bc09381b50306036c0b380bf0cd612cc30087f3104e3d8c085807100120fcc02881528007002c0548095000a02c401180bb196e23a4594819511e22b3c47580110692036c0a58c6b18ea25240ce83bb0106048c1a687e310a2004c2778ffb006e07bc0018063001a033405b911b0841004e0058095000a008c05d8cb711d22ca4008802b01210016005802301760cb405480db002e002c0548013015e008c05d832d012a004437180f911d623c447483bb07721e345678b29000a024410c805c8027004c011800b01760cb405480db002f002c01e80948027) (ReplayFast.packedGroup 1 0x7000a000c0088001015218cc31d8639015e019c032808e80030004001802f05e2004401d805900d50006000800300461aac0058bff004a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438848 : (runProg 6 (evenMask 217) (s2438848,get4 s2438848 0) p2438848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h48 h54 h58 h59 h64 h91 h113 h114 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u112 := (R u48 Z2435 48)
  have u49 := (R u113 Z2488 113)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u115 := (R u121 (R u114 (R u113 Z2516 113) 114) 121)
  have u117 := (R u121 (R u114 (R u113 Z2519 113) 114) 121)
  have u97 := (R u121 (R u114 (R u113 Z2522 113) 114) 121)
  have u81 := (R u121 (R u114 (R u113 Z2523 113) 114) 121)
  have good : Claims4 f s2438848 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3550,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u114 Z886 114),Z4044,(R u114 Z886 114),(R u114 Z886 114)⟩,(R Z1716 u50 50),(R Z2431 u112 112)⟩,⟨⟨(R u7 Z297 7),Z3718,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4162,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1905,Z2810⟩,⟨⟨Z487,Z3876,Z487,Z487⟩,Z1306,Z2117,(R u57 Z3117 57)⟩,⟨⟨(R u6 Z642 6),Z3960,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1487,Z2317,Z3373⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3596,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z958,Z4079,Z958,Z958⟩,Z1768,(R (R (R u114 Z2593 114) u118 118) u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3759,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1122 7),(R Z1952 u118 118),Z2841⟩,⟨⟨Z532,Z3900,Z532,Z532⟩,(R u32 Z1388 32),(R (R Z2168 u105 105) u122 122),Z3225⟩,⟨⟨(R u70 Z677 70),Z3980,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1517,Z2339,Z3418⟩⟩,⟨⟨⟨Z162,Z3632,Z162,Z162⟩,⟨Z984,Z4111,Z984,Z984⟩,(R Z1821 u44 44),Z2665⟩,⟨⟨(R u65 Z396 65),Z3805,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1156 71),(R u71 Z1997 71),Z2902⟩,⟨⟨Z574,Z3920,Z574,Z574⟩,Z1416,(R (R Z2220 u105 105) u123 123),(R Z3262 u123 123)⟩,⟨⟨(R u71 Z720 71),(R Z4004 u115 115),(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1560 u27 27),(R Z2376 u112 112),Z3446⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3663,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1019,Z4131,Z1019,Z1019⟩,Z1847,(R u54 Z2704 54)⟩,⟨⟨Z450,Z3837,Z450,Z450⟩,(R Z1214 u96 96),Z2043,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R Z604 u5 5),Z3940,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1453,Z2273,Z3323⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4022,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1604 32),Z2394,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3560,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z899,Z4049,Z899,Z899⟩,(R u114 Z1733 114),(R u48 Z2439 48)⟩,⟨⟨(R u71 Z303 71),Z3724,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1086 70),Z4166,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1918 6),Z2814⟩,⟨⟨(R u91 Z503 91),Z3880,(R u91 Z503 91),(R u91 Z503 91)⟩,(R (R Z1318 u89 89) u122 122),Z2135,(R u57 Z3124 57)⟩,⟨⟨(R u6 Z650 6),(R Z3968 u115 115),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1492 32),(R Z2326 u125 125),Z3380⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3610,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z970,(R Z4085 u117 117),Z970,Z970⟩,(R (R Z1795 u97 97) u115 115),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3763,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1129 7),(R u7 Z1967 7),(R (R Z2858 u115 115) u117 117)⟩,⟨⟨Z548,Z3904,Z548,Z548⟩,(R u32 Z1392 32),Z2185,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u7 Z691 7),Z3984,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1529 u96 96),(R u48 Z2343 48),Z3425⟩⟩,⟨⟨⟨Z188,Z3641,Z188,Z188⟩,⟨Z989,(R Z4117 u115 115),Z989,Z989⟩,Z1826,(R u114 Z2684 114)⟩,⟨⟨Z421,Z3817,Z421,Z421⟩,Z1170,(R u71 Z2003 71),(R Z2908 u118 118)⟩,⟨⟨Z578,(R Z3928 u115 115),Z578,Z578⟩,Z1428,Z2252,Z3295⟩,⟨⟨(R u71 Z727 71),Z4008,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1575,(R Z2381 u112 112),Z3465⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3689,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1028 u5 5),Z4137,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1851,(R u54 Z2756 54)⟩,⟨⟨Z457,Z3858,Z457,Z457⟩,(R u57 Z1234 57),(R Z2062 u112 112),Z3097⟩,⟨⟨Z616,Z3944,Z616,Z616⟩,Z1468,Z2278,Z3331⟩,⟨⟨(R u1 Z798 1),Z4028,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R u32 Z1612 32) u64 64),Z2399,Z3510⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3568,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z919 u27 27),Z4054,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1748,(R u48 (R Z2457 u44 44) 48)⟩,⟨⟨(R u71 Z311 71),Z3739,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1097 70),(R u54 (R u6 Z1924 6) 54),Z2819⟩,⟨⟨(R u91 Z510 91),Z3884,(R u91 Z510 91),(R u91 Z510 91)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R Z2142 u58 58),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u70 Z661 70),Z3972,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1497 32),(R u48 Z2330 48),Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3615,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z975,Z4089,Z975,Z975⟩,Z1799,Z2647⟩,⟨⟨(R u1 Z376 1),Z3787,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1142 71),(R u7 Z1974 7),(R u54 Z2863 54)⟩,⟨⟨(R Z552 u44 44),Z3908,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1399 u27 27),(R (R Z2194 u44 44) u59 59),(R Z3237 u59 59)⟩,⟨⟨(R u7 Z700 7),Z3992,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1534,Z2354,Z3433⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3651,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z998,Z4121,Z998,Z998⟩,Z1833,(R u114 Z2688 114)⟩,⟨⟨Z431,Z3827,Z431,Z431⟩,(R u32 Z1178 32),(R u48 Z2013 48),(R u57 Z2924 57)⟩,⟨⟨Z586,Z3932,Z586,Z586⟩,Z1433,Z2259,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z735,Z4012,Z735,Z735⟩,(R Z1584 u96 96),(R u48 Z2385 48),Z3483⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3701,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R (R Z1056 u69 69) u81 81) u117 117),(R Z4154 u115 115),(R (R (R Z1056 u69 69) u81 81) u117 117),(R (R (R Z1056 u69 69) u81 81) u117 117)⟩,Z1866,(R u54 Z2767 54)⟩,⟨⟨Z466,Z3862,Z466,Z466⟩,Z1270,(R u57 Z2072 57),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z625,Z3948,Z625,Z625⟩,(R (R Z1479 u89 89) u125 125),Z2289,Z3339⟩,⟨⟨(R Z814 u49 49),Z4032,(R Z814 u49 49),(R Z814 u49 49)⟩,(R u1 Z1649 1),Z2420,Z3517⟩⟩⟩,⟨⟨⟨⟨Z35,Z3587,Z35,Z35⟩,⟨Z951,Z4060,Z951,Z951⟩,Z1754,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z315,Z3753,Z315,Z315⟩,(R u7 Z1113 7),(R u70 Z1940 70),Z2824⟩,⟨⟨Z522,Z3896,Z522,Z522⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2161,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u70 Z670 70),Z3976,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1512,Z2334,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3619,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z979,(R Z4107 u115 115),Z979,Z979⟩,Z1806,Z2655⟩,⟨⟨(R u1 Z383 1),Z3794,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1150 71),(R u71 Z1988 71),(R u54 Z2875 54)⟩,⟨⟨Z563,Z3916,Z563,Z563⟩,(R u91 Z1409 91),Z2203,Z3257⟩,⟨⟨(R u7 Z706 7),Z3996,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1543 32),Z2363,Z3439⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3656,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1002,(R Z4127 u117 117),Z1002,Z1002⟩,Z1839,Z2692⟩,⟨⟨Z440,Z3831,Z440,Z440⟩,Z1196,(R u48 Z2025 48),Z3052⟩,⟨⟨Z596,Z3936,Z596,Z596⟩,Z1449,Z2269,Z3319⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4016,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1593 32),(R u48 Z2389 48),Z3491⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3712,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1065 6),(R Z4158 u117 117),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1880,(R u54 (R Z2779 u50 50) 54)⟩,⟨⟨Z473,Z3868,Z473,Z473⟩,(R Z1292 u58 58),(R u57 Z2080 57),(R u57 Z3110 57)⟩,⟨⟨Z633,Z3956,Z633,Z633⟩,(R u32 Z1483 32),Z2301,Z3353⟩,⟨⟨Z856,Z4038,Z856,Z856⟩,Z1693,Z2425,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3553,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u114 Z889 114),Z4045,(R u114 Z889 114),(R u114 Z889 114)⟩,(R Z1718 u50 50),(R Z2432 u112 112)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3719,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1074 6),Z4163,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1909 6),Z2811⟩,⟨⟨(R Z495 u27 27),Z3877,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1307,Z2122,(R u57 Z3118 57)⟩,⟨⟨(R u6 Z644 6),Z3961,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1488,(R (R Z2323 u105 105) u125 125),Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3598,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z963,Z4080,Z963,Z963⟩,Z1769,Z2600⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3760,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1124 7),Z1958,(R (R Z2853 u115 115) u117 117)⟩,⟨⟨Z533,Z3901,Z533,Z533⟩,Z1389,(R Z2169 u122 122),Z3227⟩,⟨⟨(R u70 Z679 70),Z3981,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1525,(R u48 Z2340 48),Z3420⟩⟩,⟨⟨⟨Z163,Z3633,Z163,Z163⟩,⟨Z986,Z4112,Z986,Z986⟩,(R Z1823 u44 44),Z2666⟩,⟨⟨(R u65 Z399 65),Z3810,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1158,(R u71 Z1999 71),Z2903⟩,⟨⟨Z575,Z3921,Z575,Z575⟩,Z1417,(R Z2221 u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z721 71),(R Z4005 u117 117),(R u71 Z721 71),(R u71 Z721 71)⟩,(R u91 Z1571 91),(R Z2377 u112 112),Z3458⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3665,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1022,(R Z4134 u115 115),Z1022,Z1022⟩,Z1848,(R u54 Z2710 54)⟩,⟨⟨Z451,Z3839,Z451,Z451⟩,(R u57 Z1223 57),Z2049,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨(R Z606 u5 5),Z3941,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1454,(R Z2274 u112 112),Z3325⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4023,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R (R u32 Z1609 32) u64 64),Z2395,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3563,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z902,Z4051,Z902,Z902⟩,(R u114 Z1736 114),(R u48 Z2444 48)⟩,⟨⟨(R u71 Z308 71),Z3733,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1089 70),Z4167,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1920 6),Z2815⟩,⟨⟨Z504,Z3881,Z504,Z504⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2138 u44 44) u58 58),Z3158⟩,⟨⟨(R u6 Z651 6),(R Z3969 u117 117),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1493 32),(R (R Z2327 u105 105) u125 125),Z3382⟩⟩,⟨⟨⟨Z88,Z3611,Z88,Z88⟩,⟨Z972,Z4086,Z972,Z972⟩,(R (R Z1796 u97 97) u115 115),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z368,Z3764,Z368,Z368⟩,(R u7 Z1130 7),(R u7 Z1968 7),Z2859⟩,⟨⟨(R Z549 u44 44),Z3905,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u32 Z1393 32),Z2188,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u7 Z694 7),Z3987,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1530 u96 96),(R u48 Z2345 48),Z3427⟩⟩,⟨⟨⟨Z189,Z3642,Z189,Z189⟩,⟨Z991,(R Z4118 u117 117),Z991,Z991⟩,Z1827,(R u114 Z2685 114)⟩,⟨⟨Z424,Z3823,Z424,Z424⟩,(R u32 Z1172 32),(R u71 Z2004 71),(R Z2909 u118 118)⟩,⟨⟨Z579,(R Z3929 u117 117),Z579,Z579⟩,Z1429,Z2253,Z3301⟩,⟨⟨(R u71 Z729 71),Z4009,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1576,Z2382,Z3467⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3690,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1032,Z4138,Z1032,Z1032⟩,Z1852,(R u54 Z2757 54)⟩,⟨⟨Z459,Z3859,Z459,Z459⟩,(R u57 Z1235 57),(R Z2063 u112 112),Z3098⟩,⟨⟨Z618,Z3945,Z618,Z618⟩,(R (R Z1476 u89 89) u125 125),Z2280,Z3333⟩,⟨⟨(R u1 Z800 1),Z4029,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R u32 Z1613 32) u64 64),Z2401,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z924 u27 27),(R Z4057 u115 115),(R Z924 u27 27),(R Z924 u27 27)⟩,Z1749,(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨(R u71 Z312 71),Z3746,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1100 70),(R u54 (R u6 Z1925 6) 54),Z2820⟩,⟨⟨(R u91 Z512 91),Z3885,(R u91 Z512 91),(R u91 Z512 91)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R Z2143 u44 44) u58 58),Z3200⟩,⟨⟨(R u70 Z664 70),Z3973,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1499,(R u48 Z2331 48),Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3616,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,Z4102,Z976,Z976⟩,Z1800,Z2652⟩,⟨⟨(R u1 Z377 1),Z3789,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1144 71),(R u7 Z1976 7),Z2869⟩,⟨⟨(R Z553 u44 44),Z3911,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u91 Z1403 91),(R (R Z2195 u44 44) u59 59),Z3245⟩,⟨⟨(R u7 Z701 7),Z3993,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1536 32),Z2360,Z3434⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3652,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z999,Z4122,Z999,Z999⟩,Z1834,(R u114 Z2689 114)⟩,⟨⟨Z433,Z3828,Z433,Z433⟩,(R u32 Z1181 32),(R u48 Z2016 48),(R u57 Z2925 57)⟩,⟨⟨Z587,Z3933,Z587,Z587⟩,Z1434,Z2263,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z739,Z4013,Z739,Z739⟩,(R u32 Z1588 32),(R u48 Z2386 48),Z3486⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3707,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1057,(R Z4155 u115 115),Z1057,Z1057⟩,Z1869,(R u54 Z2768 54)⟩,⟨⟨Z468,Z3863,Z468,Z468⟩,Z1272,(R u57 Z2074 57),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3951,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1480 u89 89) u125 125),Z2297,Z3341⟩,⟨⟨Z845,Z4034,Z845,Z845⟩,(R u1 Z1653 1),Z2421,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3589,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z952,Z4061,Z952,Z952⟩,Z1757,(R u114 (R u113 Z2570 113) 114)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3756,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1116 7),(R u70 Z1944 70),Z2829⟩,⟨⟨Z527,Z3897,Z527,Z527⟩,Z1375,(R (R Z2164 u105 105) u122 122),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨(R u70 Z673 70),Z3977,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1513,Z2335,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3620,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z980,(R Z4108 u117 117),Z980,Z980⟩,Z1811,Z2656⟩,⟨⟨(R u1 Z385 1),Z3799,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1152 71),(R u71 Z1991 71),Z2878⟩,⟨⟨Z567,Z3917,Z567,Z567⟩,(R u91 Z1410 91),Z2205,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z709,Z3997,Z709,Z709⟩,(R u32 Z1544 32),Z2365,Z3441⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3658,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1003,Z4128,Z1003,Z1003⟩,Z1840,Z2693⟩,⟨⟨Z442,Z3832,Z442,Z442⟩,Z1202,(R u48 Z2028 48),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z599,Z3937,Z599,Z599⟩,Z1450,(R Z2270 u112 112),Z3320⟩,⟨⟨(R u32 Z751 32),Z4018,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1595 32),(R u48 Z2390 48),Z3495⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3713,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u54 (R u6 Z1067 6) 54),(R Z4159 u117 117),(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R (R (R Z1901 u69 69) u97 97) u117 117),Z2806⟩,⟨⟨Z474,Z3873,Z474,Z474⟩,(R Z1293 u58 58),(R u57 Z2081 57),(R u57 Z3111 57)⟩,⟨⟨(R u6 Z635 6),Z3957,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1484 32),Z2302,Z3357⟩,⟨⟨(R Z868 u50 50),Z4039,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1695,Z2427,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3557,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z892 u81 81),Z4046,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1730,(R Z2433 u112 112)⟩,⟨⟨(R u71 Z301 71),Z3721,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4164,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R u6 Z1912 6),Z2812⟩,⟨⟨(R Z498 u27 27),Z3878,(R Z498 u27 27),(R Z498 u27 27)⟩,Z1312,Z2124,(R u57 Z3122 57)⟩,⟨⟨(R u6 Z647 6),Z3962,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1490,(R Z2324 u105 105),Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3602,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z964,Z4081,Z964,Z964⟩,Z1772,Z2613⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3761,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1126 7),(R u7 Z1962 7),(R (R Z2854 u115 115) u117 117)⟩,⟨⟨Z538,Z3902,Z538,Z538⟩,Z1390,Z2170,Z3231⟩,⟨⟨Z686,Z3982,Z686,Z686⟩,Z1526,(R u48 Z2341 48),Z3422⟩⟩,⟨⟨⟨Z164,Z3635,Z164,Z164⟩,⟨Z987,Z4113,Z987,Z987⟩,(R Z1824 u44 44),Z2667⟩,⟨⟨(R u65 Z405 65),Z3811,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1163,(R u71 Z2000 71),(R Z2906 u118 118)⟩,⟨⟨Z576,Z3922,Z576,Z576⟩,Z1421,(R (R Z2222 u105 105) u123 123),Z3291⟩,⟨⟨(R u71 Z723 71),(R Z4006 u117 117),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u91 Z1572 91),(R Z2378 u112 112),Z3462⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3666,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1025 u5 5),(R Z4135 u117 117),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1849,(R Z2726 u49 49)⟩,⟨⟨Z453,Z3840,Z453,Z453⟩,(R u57 Z1225 57),(R Z2059 u112 112),Z3095⟩,⟨⟨Z612,Z3942,Z612,Z612⟩,Z1457,(R Z2275 u112 112),Z3327⟩,⟨⟨(R (R Z790 u96 96) u112 112),(R Z4026 u115 115),(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R (R u32 Z1610 32) u64 64),Z2396,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z905,Z4052,Z905,Z905⟩,(R Z1741 u97 97),(R u48 Z2450 48)⟩,⟨⟨(R u71 Z309 71),Z3735,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1091 70),(R u54 (R u6 Z1921 6) 54),Z2817⟩,⟨⟨(R u91 Z506 91),Z3882,(R u91 Z506 91),(R u91 Z506 91)⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2140 u44 44) u58 58),(R u54 Z3166 54)⟩,⟨⟨(R u6 Z653 6),(R Z3970 u117 117),(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1494 32),(R (R Z2328 u105 105) u125 125),Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3613,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,Z4087,Z973,Z973⟩,(R Z1797 u115 115),(R Z2619 u59 59)⟩,⟨⟨(R u1 Z370 1),Z3784,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1132,(R u7 Z1971 7),(R u54 Z2860 54)⟩,⟨⟨(R Z550 u44 44),Z3906,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u32 Z1394 32),(R (R Z2191 u44 44) u59 59),(R Z3235 u64 64)⟩,⟨⟨(R u7 Z695 7),Z3988,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1531 u96 96),Z2346,Z3430⟩⟩,⟨⟨⟨Z190,Z3644,Z190,Z190⟩,⟨Z992,Z4119,Z992,Z992⟩,Z1828,(R u114 Z2686 114)⟩,⟨⟨Z425,Z3825,Z425,Z425⟩,(R u32 Z1174 32),Z2005,Z2910⟩,⟨⟨Z580,(R Z3930 u117 117),Z580,Z580⟩,Z1430,Z2257,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u71 Z730 71),Z4010,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u91 Z1578 91),(R u48 Z2383 48),Z3477⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3696,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R (R Z1053 u69 69) u81 81) u117 117),Z4139,(R (R (R Z1053 u69 69) u81 81) u117 117),(R (R (R Z1053 u69 69) u81 81) u117 117)⟩,Z1860,(R u54 Z2761 54)⟩,⟨⟨Z460,Z3860,Z460,Z460⟩,(R Z1237 u27 27),(R u57 Z2067 57),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z619,Z3946,Z619,Z619⟩,(R (R Z1477 u89 89) u125 125),Z2283,Z3335⟩,⟨⟨(R u1 Z804 1),Z4030,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1644 1),Z2408,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z929 91),(R Z4058 u117 117),(R u91 Z929 91),(R u91 Z929 91)⟩,Z1751,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u71 Z313 71),Z3749,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1105 u118 118),(R u70 Z1935 70),Z2821⟩,⟨⟨(R u91 Z516 91),Z3886,(R u91 Z516 91),(R u91 Z516 91)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2154,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨(R u70 Z667 70),Z3974,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1500,(R u48 Z2332 48),Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3617,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z977,Z4103,Z977,Z977⟩,Z1803,Z2653⟩,⟨⟨(R u1 Z379 1),Z3791,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1146 71),(R u7 Z1977 7),(R u54 Z2871 54)⟩,⟨⟨Z556,Z3912,Z556,Z556⟩,(R u91 Z1404 91),(R Z2196 u59 59),Z3246⟩,⟨⟨(R u7 Z703 7),Z3994,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1537 32),Z2361,Z3436⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3653,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1000,Z4123,Z1000,Z1000⟩,Z1835,Z2690⟩,⟨⟨Z434,Z3829,Z434,Z434⟩,Z1186,(R u48 Z2019 48),(R u57 Z2928 57)⟩,⟨⟨Z590,Z3934,Z590,Z590⟩,Z1438,Z2264,Z3317⟩,⟨⟨(R u32 Z745 32),Z4014,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1589 32),(R u48 Z2387 48),Z3488⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3708,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1060 6),(R Z4156 u115 115),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1874 u5 5),(R u54 (R Z2776 u50 50) 54)⟩,⟨⟨Z469,Z3864,Z469,Z469⟩,Z1275,(R u57 Z2076 57),(R Z3103 u123 123)⟩,⟨⟨(R Z628 u69 69),Z3952,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1481,Z2298,Z3351⟩,⟨⟨Z847,Z4036,Z847,Z847⟩,(R u1 Z1655 1),Z2422,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3591,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z954,Z4062,Z954,Z954⟩,Z1760,(R u114 (R u113 Z2571 113) 114)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3757,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1118 7),(R u70 Z1946 70),Z2832⟩,⟨⟨Z528,Z3898,Z528,Z528⟩,(R u32 Z1386 32),(R (R Z2166 u105 105) u122 122),(R (R Z3210 u118 118) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3978,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1514,Z2336,Z3415⟩⟩,⟨⟨⟨Z141,Z3623,Z141,Z141⟩,⟨Z981,Z4109,Z981,Z981⟩,Z1812,Z2657⟩,⟨⟨(R u1 Z386 1),Z3801,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1153 71),(R u71 Z1993 71),(R Z2884 u64 64)⟩,⟨⟨Z569,Z3918,Z569,Z569⟩,(R u91 Z1411 91),(R (R Z2217 u105 105) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z714 71),Z3998,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1549,Z2372,Z3443⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3660,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1004,Z4129,Z1004,Z1004⟩,Z1841,(R Z2698 u115 115)⟩,⟨⟨Z443,Z3833,Z443,Z443⟩,(R Z1210 u96 96),Z2034,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R Z601 u5 5),Z3938,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1451,(R Z2271 u112 112),Z3321⟩,⟨⟨(R u48 Z752 48),Z4020,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u32 Z1599 32),(R u48 Z2392 48),Z3498⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3715,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1069 6),(R Z4160 u117 117),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R (R Z1903 u69 69) u97 97) u117 117),Z2807⟩,⟨⟨Z478,Z3874,Z478,Z478⟩,(R Z1294 u58 58),(R u57 Z2083 57),(R u57 Z3112 57)⟩,⟨⟨(R u6 Z638 6),Z3958,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1485 32),Z2304,Z3359⟩,⟨⟨Z882,(R Z4042 u115 115),Z882,Z882⟩,Z1698,(R Z2429 u112 112),Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3559,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z898,Z4047,Z898,Z898⟩,(R u114 Z1731 114),(R u48 Z2437 48)⟩,⟨⟨(R u71 Z302 71),Z3722,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4165,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R u54 (R u6 Z1915 6) 54),Z2813⟩,⟨⟨(R Z500 u27 27),Z3879,(R Z500 u27 27),(R Z500 u27 27)⟩,(R (R Z1317 u89 89) u122 122),Z2126,(R u57 Z3123 57)⟩,⟨⟨(R u6 Z648 6),(R Z3967 u115 115),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1491,(R (R Z2325 u105 105) u125 125),Z3378⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3606,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z967,(R Z4084 u115 115),Z967,Z967⟩,Z1777,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3762,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1127 7),(R u7 Z1965 7),(R (R Z2855 u115 115) u117 117)⟩,⟨⟨Z539,Z3903,Z539,Z539⟩,Z1391,Z2181,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u7 Z688 7),Z3983,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1528 u96 96),(R u48 Z2342 48),Z3424⟩⟩,⟨⟨⟨Z187,Z3639,Z187,Z187⟩,⟨Z988,Z4114,Z988,Z988⟩,(R Z1825 u44 44),(R Z2673 u50 50)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3816,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u32 Z1168 32),(R u71 Z2002 71),(R Z2907 u118 118)⟩,⟨⟨Z577,(R Z3927 u115 115),Z577,Z577⟩,(R Z1427 u96 96),Z2251,Z3292⟩,⟨⟨(R u71 Z726 71),Z4007,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u91 Z1573 91),(R Z2379 u112 112),Z3463⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3670,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1027 u5 5),Z4136,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1850,(R u54 Z2755 54)⟩,⟨⟨Z454,Z3854,Z454,Z454⟩,(R u57 Z1226 57),(R Z2061 u112 112),Z3096⟩,⟨⟨Z613,Z3943,Z613,Z613⟩,Z1462,Z2276,Z3328⟩,⟨⟨(R u1 Z795 1),(R Z4027 u117 117),(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R u32 Z1611 32) u64 64),Z2398,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3566,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z911,Z4053,Z911,Z911⟩,Z1746,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨(R u71 Z310 71),Z3737,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1095 70),(R u6 Z1923 6),Z2818⟩,⟨⟨Z507,Z3883,Z507,Z507⟩,(R u91 Z1354 91),(R (R Z2141 u44 44) u58 58),(R u54 Z3178 54)⟩,⟨⟨Z656,Z3971,Z656,Z656⟩,(R u32 Z1496 32),Z2329,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3614,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z974,Z4088,Z974,Z974⟩,(R (R Z1798 u97 97) u115 115),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u1 Z373 1),Z3786,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1139 71),(R u7 Z1973 7),(R u54 Z2862 54)⟩,⟨⟨(R Z551 u44 44),Z3907,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1395,(R (R Z2193 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z697 7),Z3991,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1533 u96 96),Z2348,Z3432⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3645,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z995,Z4120,Z995,Z995⟩,Z1830,(R u114 Z2687 114)⟩,⟨⟨Z427,Z3826,Z427,Z427⟩,Z1176,Z2011,(R Z2911 u118 118)⟩,⟨⟨Z583,Z3931,Z583,Z583⟩,Z1431,Z2258,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u71 Z732 71),Z4011,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u91 Z1579 91),(R u48 Z2384 48),Z3479⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3697,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R (R Z1055 u69 69) u81 81) u117 117),(R (R Z4153 u115 115) u117 117),(R (R (R Z1055 u69 69) u81 81) u117 117),(R (R (R Z1055 u69 69) u81 81) u117 117)⟩,Z1864,(R u54 Z2762 54)⟩,⟨⟨Z463,Z3861,Z463,Z463⟩,Z1269,(R u57 Z2070 57),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z622,Z3947,Z622,Z622⟩,(R Z1478 u125 125),Z2287,Z3337⟩,⟨⟨(R u1 Z806 1),Z4031,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1647 1),Z2419,Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3581,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R Z947 u81 81) u115 115),Z4059,(R (R Z947 u81 81) u115 115),(R (R Z947 u81 81) u115 115)⟩,Z1752,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3752,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1110,(R u70 Z1938 70),Z2823⟩,⟨⟨(R u91 Z519 91),Z3895,(R u91 Z519 91),(R u91 Z519 91)⟩,(R (R u91 Z1373 91) u123 123),Z2156,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨(R u70 Z668 70),Z3975,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1506,(R u48 Z2333 48),Z3410⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3618,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z978,Z4104,Z978,Z978⟩,Z1805,Z2654⟩,⟨⟨(R u1 Z382 1),Z3792,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1148 71),(R u7 Z1978 7),(R u54 Z2872 54)⟩,⟨⟨Z557,Z3915,Z557,Z557⟩,(R u91 Z1405 91),Z2201,Z3247⟩,⟨⟨(R u7 Z704 7),Z3995,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1538 32),Z2362,Z3437⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3654,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1001,(R Z4126 u115 115),Z1001,Z1001⟩,Z1836,Z2691⟩,⟨⟨Z437,Z3830,Z437,Z437⟩,Z1193,(R u48 Z2022 48),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩,⟨⟨Z592,Z3935,Z592,Z592⟩,Z1440,Z2265,Z3318⟩,⟨⟨(R u48 Z746 48),Z4015,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1590 32),(R u48 Z2388 48),Z3489⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3710,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1063 6),(R Z4157 u115 115),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1875 u5 5),(R u54 (R Z2778 u50 50) 54)⟩,⟨⟨Z472,Z3866,Z472,Z472⟩,(R Z1291 u58 58),(R u57 Z2078 57),(R u57 Z3106 57)⟩,⟨⟨(R Z630 u69 69),Z3955,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 Z1482 32),Z2299,Z3352⟩,⟨⟨Z850,Z4037,Z850,Z850⟩,(R Z1661 u49 49),Z2424,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3593,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z957,Z4078,Z957,Z957⟩,Z1763,(R u114 (R u113 Z2577 113) 114)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3758,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1120 7),(R u70 Z1949 70),Z2840⟩,⟨⟨Z529,Z3899,Z529,Z529⟩,(R u32 Z1387 32),(R (R Z2167 u105 105) u122 122),Z3211⟩,⟨⟨(R u70 Z676 70),Z3979,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1516,Z2337,Z3417⟩⟩,⟨⟨⟨Z161,Z3629,Z161,Z161⟩,⟨Z982,Z4110,Z982,Z982⟩,(R Z1820 u44 44),Z2664⟩,⟨⟨Z391,Z3803,Z391,Z391⟩,(R u71 Z1155 71),(R u71 Z1994 71),Z2890⟩,⟨⟨Z572,Z3919,Z572,Z572⟩,Z1415,(R (R Z2219 u105 105) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z717 71),(R Z4003 u115 115),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1550,Z2374,Z3445⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3661,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1013,Z4130,Z1013,Z1013⟩,Z1846,(R u54 Z2703 54)⟩,⟨⟨Z446,Z3835,Z446,Z446⟩,(R Z1213 u96 96),Z2040,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z602 u5 5),Z3939,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1452,(R Z2272 u112 112),Z3322⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4021,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1601 32),Z2393,Z3500⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3716,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1071 6),(R Z4161 u117 117),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R (R Z1904 u69 69) u97 97) u117 117),Z2808⟩,⟨⟨Z481,Z3875,Z481,Z481⟩,(R Z1295 u58 58),Z2086,(R u57 Z3116 57)⟩,⟨⟨(R u6 Z641 6),Z3959,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1486,Z2306,Z3372⟩,⟨⟨(R u114 Z884 114),(R Z4043 u117 117),(R u114 Z884 114),(R u114 Z884 114)⟩,Z1704,(R Z2430 u112 112),Z3546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438848 ok2438848)
