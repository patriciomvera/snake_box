import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304358969537) (lf 155653) (lf 155653)) (node (lf 125905424130211) (lf 14362402902) (lf 125905424130211) (lf 125905424130211)) (lf 55531042086981) (lf 1153043565163184288)) (node (node (lf 1433759) (lf 3195173) (lf 1433759) (lf 1433759)) (node (lf 129204361715875) (lf 105565196386356) (lf 129204361715875) (lf 129204361715875)) (lf 7449747535) (lf 1071984270166769830)) (node (node (lf 14429642899) (lf 3473749) (lf 14429642899) (lf 14429642899)) (lf 31339638579237) (lf 9002984002601856041108) (lf 69826572574767)) (node (node (lf 14832345237) (lf 3187075) (lf 14832345237) (lf 14832345237)) (lf 12953493661) (lf 122610245001371) (lf 2007267))) (node (node (node (lf 172037) (lf 3326211) (lf 172037) (lf 172037)) (node (lf 56628003266595) (lf 10201735192) (lf 56628003266595) (lf 56628003266595)) (lf 118211393151171) (lf 15772475619)) (node (node (lf 3422724115) (lf 3522861) (lf 3422724115) (lf 3422724115)) (node (lf 1417381) (lf 131954281152576) (lf 1417381) (lf 1417381)) (lf 16040845519) (lf 1117024664621465768)) (node (node (lf 84628054252196339615170568) (lf 3162463) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12819161239) (lf 119311441649815) (lf 132507192058031)) (node (node (lf 12819095707) (lf 57349) (lf 12819095707) (lf 12819095707)) (lf 1564847) (lf 12839352759550854397980) (lf 206716306915384))) (node (node (node (lf 2751668233) (lf 3293453) (lf 2751668233) (lf 2751668233)) (node (lf 22542605918217) (lf 15436226662) (lf 22542605918217) (lf 22542605918217)) (lf 12101460473105837752328) (lf 130307766132963)) (node (node (lf 29139004497941) (lf 3309887) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 136353804124246) (lf 11745452199) (lf 11745452199)) (lf 5839151123) (lf 9224444022773874507946)) (node (node (lf 7969822190145161560200) (lf 3506535) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524816023577) (lf 8120901717) (lf 1974385)) (node (node (lf 12953329821) (lf 14227767301) (lf 12953329821) (lf 12953329821)) (lf 12953575585) (lf 14967070935) (lf 1121530463204868280))) (node (node (node (lf 1417373) (lf 3375385) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 126454038577176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 129207314768067) (lf 1892455)) (node (node (lf 7822122132367603810436) (lf 3375433) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 91882494649641645491191824) (lf 139653412798566) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 46734814781461) (lf 132507057873069)) (node (node (lf 1286173) (lf 3482023) (lf 1286173) (lf 1286173)) (lf 106115288604825) (lf 52233044189267) (lf 132507057856721)) (node (node (lf 15235113123) (lf 17046683653) (lf 15235113123) (lf 15235113123)) (lf 15235326147) (lf 9371950412022486253726) (lf 210015244632158)))) (node (node (node (node (lf 1204357) (lf 17249018097) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 15301927012) (lf 125905692598437) (lf 125905692598437)) (lf 125357547602052) (lf 6913040483)) (node (node (lf 1187857) (lf 3227943) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 125356405981236) (lf 1417261) (lf 1417261)) (lf 6375989319) (lf 128108608659625)) (node (node (lf 13745439023113) (lf 3408215) (lf 13745439023113) (lf 13745439023113)) (lf 1387139475112869924) (lf 52232775721031) (lf 69826438324303)) (node (node (lf 4228128799) (lf 3416479) (lf 4228128799) (lf 4228128799)) (lf 69823350956063) (lf 9224371956933029675162) (lf 1859795))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (node (lf 11342766243) (lf 12080783412) (lf 11342766243) (lf 11342766243)) (lf 963883583311200390) (lf 15772442787)) (node (node (lf 10134659219) (lf 3162419) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 119860995244116) (lf 3288719399) (lf 3288719399)) (lf 7583965263) (lf 13355938164705535475786)) (node (node (lf 101715094462613) (lf 3342687) (lf 101715094462613) (lf 101715094462613)) (lf 12349390998) (lf 999917878962176198) (lf 131407411994831)) (node (node (lf 14966841503) (lf 139269) (lf 14966841503) (lf 14966841503)) (lf 17114325151) (lf 14832803997) (lf 141303956283609))) (node (node (node (lf 237585) (lf 3244303) (lf 237585) (lf 237585)) (node (lf 89462576903014139050622984) (lf 16107315312) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1477229061658411016) (lf 134706081112293)) (node (node (lf 83417800140907063963435012) (lf 3440961) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 128657491050586) (lf 16040452263) (lf 16040452263)) (lf 14698586323) (lf 62129722712141)) (node (node (lf 1270031589472165906) (lf 3441003) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 12416622745) (lf 14564384981) (lf 1657386792662171696)) (node (node (lf 2617548835) (lf 14630469637) (lf 2617548835) (lf 2617548835)) (lf 17248559289) (lf 14967038159) (lf 2089211))) (node (node (node (lf 647185) (lf 3490073) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 139648178307096) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5167996997) (lf 1612349146650951718)) (node (node (lf 47830433718291) (lf 3490121) (lf 47830433718291) (lf 47830433718291)) (node (lf 132504104607919) (lf 136355548954736) (lf 132504104607919) (lf 132504104607919)) (lf 12544200349672429731860) (lf 131957302050988)) (node (node (lf 2214830101) (lf 3391859) (lf 2214830101) (lf 2214830101)) (lf 9150449853405299277976) (lf 12765570287955625001034) (lf 132506789224625)) (node (node (lf 55528088969251) (lf 1187975) (lf 55528088969251) (lf 55528088969251)) (lf 14161633475) (lf 14967054545) (lf 1720444884026638398)))) (node (node (node (node (lf 1335431) (lf 1157564758855909568) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 15704580202) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5839052867) (lf 7181492323)) (node (node (lf 663569) (lf 3424553) (lf 663569) (lf 663569)) (node (lf 11068532859376786292772) (lf 136351522422836) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 14027448519) (lf 136905372803301)) (node (node (lf 31338296188951) (lf 3539287) (lf 31338296188951) (lf 31338296188951)) (lf 1387139475112755220) (lf 12617996333166656897094) (lf 110620845065368920025317422)) (node (node (lf 4228112407) (lf 3539325) (lf 4228112407) (lf 4228112407)) (lf 12953575599) (lf 1810525) (lf 16712114357))) (node (node (node (lf 73735) (lf 3178761) (lf 73735) (lf 73735)) (node (lf 15503532199) (lf 14228267092) (lf 15503532199) (lf 15503532199)) (lf 5436399685) (lf 59930162520101)) (node (node (lf 14161207443) (lf 3375413) (lf 14161207443) (lf 14161207443)) (node (lf 4228243499) (lf 131955623329876) (lf 4228243499) (lf 4228243499)) (lf 131955422773392) (lf 131407546245323)) (node (node (lf 119307280507017) (lf 3424613) (lf 119307280507017) (lf 119307280507017)) (lf 35737953542185) (lf 999917328870719638) (lf 140203773452495)) (node (node (lf 35736342732825) (lf 10200743941) (lf 35736342732825) (lf 35736342732825)) (lf 35738356228145) (lf 69825364451415) (lf 136905641107641))) (node (node (node (lf 630789) (lf 3522835) (lf 630789) (lf 630789)) (node (lf 10920724719606218145800) (lf 17046839422) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 58829979639883) (lf 134705812644005)) (node (node (lf 99516071190675) (lf 3359043) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416622121) (lf 126459138850916) (lf 35737416622121) (lf 35737416622121)) (lf 14430134467) (lf 7315742765)) (node (node (lf 10537361555) (lf 3162479) (lf 10537361555) (lf 10537361555)) (lf 16711688377) (lf 14564384921) (lf 1657386792527724592)) (node (node (lf 3422871587) (lf 15435874309) (lf 3422871587) (lf 3422871587)) (lf 4765294659) (lf 17114587295) (lf 25502253148))) (node (node (node (lf 647215) (lf 3277083) (lf 647215) (lf 647215)) (node (lf 1342130966160048171) (lf 117659019165736) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 7315529805) (lf 131407277777095)) (node (node (lf 10256777031044682629126) (lf 3293515) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 132504104607913) (lf 119311307530437) (lf 62129856929895)) (node (node (lf 10805813403) (lf 3252619) (lf 10805813403) (lf 10805813403)) (lf 12819194011) (lf 122610379350227) (lf 9445818464107209818288)) (node (node (lf 55528894308389) (lf 11275395112) (lf 55528894308389) (lf 55528894308389)) (lf 5704818755) (lf 17248805025) (lf 140203773386943)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 16644104312) (lf 1368103) (lf 1368103)) (lf 6912925767) (lf 15504023779)) (node (node (lf 1712273) (lf 3162411) (lf 1712273) (lf 1712273)) (node (lf 15906218155) (lf 119859653066816) (lf 15906218155) (lf 15906218155)) (lf 14966972619) (lf 1117024664621465828)) (node (node (lf 18143619751945) (lf 3195229) (lf 18143619751945) (lf 18143619751945)) (lf 1098979476296204436) (lf 12617996332616565440534) (lf 132507192090831)) (node (node (lf 10805829783) (lf 3441023) (lf 10805829783) (lf 10805829783)) (lf 12953575583) (lf 6241869901) (lf 1117027413064843444))) (node (node (node (lf 1122439) (lf 3178765) (lf 1122439) (lf 1122439)) (node (lf 15503581351) (lf 14630920282) (lf 15503581351) (lf 15503581351)) (lf 5436399625) (lf 1603340847750594596)) (node (node (lf 15944596496403) (lf 3506485) (lf 15944596496403) (lf 15944596496403)) (node (lf 11879702699) (lf 125358687682646) (lf 11879702699) (lf 11879702699)) (lf 5704933443) (lf 9224444023324234498218)) (node (node (lf 7969714099905612644488) (lf 3359079) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279119913) (lf 48934106603545) (lf 8855513644349823500462)) (node (node (lf 106113677910169) (lf 12080021509) (lf 106113677910169) (lf 106113677910169)) (lf 1441187619047604256) (lf 69825364418639) (lf 136904835801273))) (node (node (node (lf 1286289) (lf 3162391) (lf 1286289) (lf 1286289)) (node (lf 128104447402149) (lf 116558433779736) (lf 128104447402149) (lf 128104447402149)) (lf 12175328519692063703115) (lf 8707908163813707907236)) (node (node (lf 117108525703317) (lf 3195205) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695672361) (lf 139653278580836) (lf 62125695672361) (lf 62125695672361)) (lf 8043744303020015894674) (lf 7315693645)) (node (node (lf 120407194820755) (lf 3375473) (lf 120407194820755) (lf 120407194820755)) (lf 136902151184565) (lf 136903762026649) (lf 141303419363561)) (node (node (lf 11476967587) (lf 16107044869) (lf 11476967587) (lf 11476967587)) (lf 97322144410151951708749891) (lf 140202699612367) (lf 25502253148))) (node (node (node (lf 1695889) (lf 3277089) (lf 1695889) (lf 1695889)) (node (lf 11611234467) (lf 128654135607336) (lf 11611234467) (lf 11611234467)) (lf 1695823) (lf 131407143297191)) (node (node (lf 118208171548823) (lf 3342673) (lf 118208171548823) (lf 118208171548823)) (lf 3557187619) (lf 121510330671253) (lf 69826572574823)) (node (node (lf 10805813397) (lf 3449251) (lf 10805813397) (lf 10805813397)) (lf 1581213) (lf 121510733439131) (lf 811059)) (node (node (lf 88255274414894044026257412) (lf 12886007872) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 55531042021443) (lf 17248788641) (lf 1153061708313116862))))) (node (node (node (node (node (lf 286725) (lf 17249067249) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 14630469639) (lf 125905692565667) (lf 125905692565667)) (lf 97926681115943859833552900) (lf 1153043564894748832)) (node (node (lf 1695903) (lf 3227941) (lf 1695903) (lf 1695903)) (node (lf 15772016811) (lf 116560312827956) (lf 15772016811) (lf 15772016811)) (lf 5302214727) (lf 1071983720075411622)) (node (node (lf 14429708439) (lf 3490133) (lf 14429708439) (lf 14429708439)) (lf 31339638579221) (lf 9003002017000365523092) (lf 69826438324327)) (node (node (lf 1810589) (lf 3219847) (lf 1810589) (lf 1810589)) (lf 105565197271196) (lf 120410684874907) (lf 2007251))) (node (node (node (lf 303109) (lf 3350935) (lf 303109) (lf 303109)) (node (lf 10846892702916925472774) (lf 11274616849) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 127007486173379) (lf 15504007363)) (node (node (lf 3422740499) (lf 3178801) (lf 3422740499) (lf 3422740499)) (node (lf 15906218149) (lf 136352327729216) (lf 15906218149) (lf 15906218149)) (lf 8781650092566125297862) (lf 1117024664621449384)) (node (node (lf 84628054252200188107210760) (lf 3211615) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 104465954029718) (lf 122609976631447) (lf 140203907735759)) (node (node (lf 14966579355) (lf 1105925) (lf 14966579355) (lf 14966579355)) (lf 1564831) (lf 14832853205) (lf 206716306915384))) (node (node (node (lf 79790579942186610048679940) (lf 3326221) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339370061863) (lf 15704342545) (lf 31339370061863) (lf 31339370061863)) (lf 1477224662940811272) (lf 128108474425541)) (node (node (lf 46731190542357) (lf 3350935) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 139652339056726) (lf 12819226795) (lf 12819226795)) (lf 6107586627) (lf 1941613)) (node (node (lf 1269787) (lf 3539303) (lf 1269787) (lf 1269787)) (lf 66524279021593) (lf 5973385241) (lf 62129856946257)) (node (node (lf 12953329817) (lf 14228168788) (lf 12953329817) (lf 12953329817)) (lf 17248559295) (lf 14967070927) (lf 1153058409375531192))) (node (node (node (lf 94568470151300) (lf 3408153) (lf 94568470151300) (lf 94568470151300)) (node (lf 8560118009301034123428) (lf 128653061865496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 119860593516738) (lf 1612349146651181126)) (node (node (lf 7822230220957683957892) (lf 3408201) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030849709) (lf 131957099724906) (lf 132503030849709) (lf 132503030849709)) (lf 51133264076821) (lf 130307900350637)) (node (node (lf 2214830107) (lf 3506545) (lf 2214830107) (lf 2214830107)) (lf 136902151184553) (lf 52233044189259) (lf 141303419347153)) (node (node (lf 1017906985415508131) (lf 17046741118) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 13624729795) (lf 14967087321) (lf 210015244632126)))) (node (node (node (node (lf 1335429) (lf 141303956250817) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 15435874311) (lf 125906229469349) (lf 125906229469349)) (lf 1026937276495052932) (lf 7181475939)) (node (node (lf 139273) (lf 3309863) (lf 139273) (lf 139273)) (node (lf 3288703013) (lf 126455917625396) (lf 3288703013) (lf 3288703013)) (lf 7449731143) (lf 136905372803303)) (node (node (lf 31337759301653) (lf 3424599) (lf 31337759301653) (lf 31337759301653)) (lf 1387139475112869908) (lf 52232641470487) (lf 69826438324271)) (node (node (lf 6375612447) (lf 3441021) (lf 6375612447) (lf 6375612447)) (lf 1432179870104141854) (lf 9224371956933029609626) (lf 137455329886418))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 127004935774371) (lf 12885426193) (lf 127004935774371) (lf 127004935774371)) (lf 1035941177349128326) (lf 8634112179769926238370)) (node (node (lf 10403094675) (lf 3195187) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 125358553464916) (lf 4228259887) (lf 4228259887)) (lf 7583965261) (lf 13355938164705535475754)) (node (node (lf 88520954929289) (lf 3514795) (lf 88520954929289) (lf 88520954929289)) (lf 104465954029718) (lf 999917878962176150) (lf 131407411994799)) (node (node (lf 8191210140627843104918) (lf 1187845) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 17114325167) (lf 121510666338460) (lf 141303956283577))) (node (node (node (lf 368657) (lf 3260687) (lf 368657) (lf 368657)) (node (lf 10920724719606218145828) (lf 16643981329) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1663051) (lf 130307766132933)) (node (node (lf 83418980732527781374738436) (lf 3473729) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 131956025983066) (lf 16040583343) (lf 16040583343)) (lf 14295916739) (lf 7315742821)) (node (node (lf 87421711769747) (lf 3457387) (lf 87421711769747) (lf 87421711769747)) (lf 16711622837) (lf 136903762043093) (lf 13577312605488510795824)) (node (node (lf 3422855203) (lf 14630821978) (lf 3422855203) (lf 3422855203)) (lf 106115288670369) (lf 17114587351) (lf 16846250203))) (node (node (node (lf 253959) (lf 3522841) (lf 253959) (lf 253959)) (node (lf 8560118009301034107016) (lf 98967321215016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7315497035) (lf 13208364209366475784230)) (node (node (lf 47830836387863) (lf 3539273) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751766697) (lf 139654083887216) (lf 106114751766697) (lf 106114751766697)) (lf 12544182333624451366932) (lf 130307833233580)) (node (node (lf 6241394717) (lf 3424627) (lf 6241394717) (lf 6241394717)) (lf 1564843) (lf 12765570287955625000986) (lf 9445818464107210014928)) (node (node (lf 55528894275619) (lf 10200743943) (lf 55528894275619) (lf 55528894275619)) (lf 15235375299) (lf 17248805081) (lf 1720444884026638398)))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 16107044871) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 6912794691) (lf 6913024067)) (node (node (lf 1187977) (lf 3457321) (lf 1187977) (lf 1187977)) (node (lf 11879686315) (lf 139650057355316) (lf 11879686315) (lf 11879686315)) (lf 14966989007) (lf 132506789388457)) (node (node (lf 48930482233367) (lf 3359067) (lf 48930482233367) (lf 48930482233367)) (lf 12416622757) (lf 12617996333166656897046) (lf 110621361578709332567638062)) (node (node (lf 6375596055) (lf 3359103) (lf 6375596055) (lf 6375596055)) (lf 12953575583) (lf 51133398294605) (lf 16443547861))) (node (node (node (lf 188423) (lf 3211529) (lf 188423) (lf 188423)) (node (lf 11745419427) (lf 14362001425) (lf 11745419427) (lf 11745419427)) (lf 5973270597) (lf 55531981545509)) (node (node (lf 14161240211) (lf 3391797) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 136353669906516) (lf 4228243495) (lf 4228243495)) (lf 1728595) (lf 131407411765419)) (node (node (lf 119309428007063) (lf 3457381) (lf 119309428007063) (lf 119309428007063)) (lf 35737953542169) (lf 1777753) (lf 140203773452463)) (node (node (lf 10625473221738958618640) (lf 10201636888) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 35738356162593) (lf 52232909938719) (lf 141303956185305))) (node (node (node (lf 368669) (lf 3195157) (lf 368669) (lf 368669)) (node (lf 10920724719606218129416) (lf 92369177608216) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 58829979607107) (lf 128108474179749)) (node (node (lf 117108257235091) (lf 3391811) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695688745) (lf 128658162139236) (lf 62125695688745) (lf 62125695688745)) (lf 14430134419) (lf 7584194661)) (node (node (lf 120407060603027) (lf 3285391) (lf 120407060603027) (lf 120407060603027)) (lf 12416524441) (lf 136903762043033) (lf 132507192107241)) (node (node (lf 3422904355) (lf 15436128358) (lf 3422904355) (lf 3422904355)) (lf 5033730115) (lf 122610245099727) (lf 3113068))) (node (node (node (lf 9961593105864873607174) (lf 3490077) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1342130966160039970) (lf 119858042454056) (lf 1342130966160039970) (lf 1342130966160039970)) (lf 6241755205) (lf 131407277777063)) (node (node (lf 10268893331) (lf 3342667) (lf 10268893331) (lf 10268893331)) (lf 7084346957107568115856) (lf 121510599237829) (lf 69826572574827)) (node (node (lf 10537361557) (lf 3375481) (lf 10537361557) (lf 10537361557)) (lf 137451705548954) (lf 122610379350219) (lf 9445818464106941382832)) (node (node (lf 55528894341157) (lf 12080021511) (lf 55528894341157) (lf 55528894341157)) (lf 6778560579) (lf 14832836817) (lf 1153061709118554334)))) (node (node (node (node (lf 873787397950718084) (lf 3227907) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 25841275035683) (lf 17046683655) (lf 25841275035683) (lf 25841275035683)) (lf 56630687883331) (lf 15772459235)) (node (node (lf 1204243) (lf 3195179) (lf 1204243) (lf 1204243)) (node (lf 11879686309) (lf 125357211287616) (lf 11879686309) (lf 11879686309)) (lf 16040714443) (lf 9150666052579048063144)) (node (node (lf 48930482233365) (lf 3244381) (lf 48930482233365) (lf 48930482233365)) (lf 12819308711) (lf 119311441748167) (lf 132507192090799)) (node (node (lf 12819112095) (lf 3473791) (lf 12819112095) (lf 12819112095)) (lf 17114341567) (lf 6241869853) (lf 2039929))) (node (node (node (lf 1237127) (lf 3195149) (lf 1237127) (lf 1237127)) (node (lf 8486285992611741450374) (lf 15301640209) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5973352517) (lf 1603336999258325028)) (node (node (lf 29138736029715) (lf 3522869) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702695) (lf 126458199326806) (lf 11879702695) (lf 11879702695)) (lf 5704933395) (lf 8781713157805590528170)) (node (node (lf 7969822190145161576596) (lf 3408231) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279119897) (lf 8120901719) (lf 9372026984762365821102)) (node (node (lf 10805829785) (lf 12080685108) (lf 10805829785) (lf 10805829785)) (lf 11806208975238511067168) (lf 69825364418591) (lf 1153058410180968664))) (node (node (node (lf 1417361) (lf 3211543) (lf 1417361) (lf 1417361)) (node (lf 128104984289447) (lf 117657945423896) (lf 128104984289447) (lf 128104984289447)) (lf 120410416439491) (lf 9003056068993060733092)) (node (node (lf 117110136316053) (lf 3227973) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446957) (lf 128658296356966) (lf 62126769446957) (lf 62126769446957)) (lf 1744981) (lf 7315693613)) (node (node (lf 14698143899) (lf 3408241) (lf 14698143899) (lf 14698143899)) (lf 101716973658265) (lf 16711884953) (lf 132507192074449)) (node (node (lf 15235063971) (lf 16107217008) (lf 15235063971) (lf 15235063971)) (lf 13356277955) (lf 140202699612319) (lf 25502253148))) (node (node (node (lf 1302663) (lf 3326241) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 131952670539816) (lf 129204227498147) (lf 129204227498147)) (lf 5436465227) (lf 1071984270166999238)) (node (node (lf 14429659287) (lf 3375445) (lf 14429659287) (lf 14429659287)) (lf 3557187603) (lf 9003002018649834406084) (lf 62129856897103)) (node (node (lf 1319069) (lf 3473785) (lf 1319069) (lf 1319069)) (lf 1482925) (lf 121510733373595) (lf 679987)) (node (node (lf 88255274414894044227608580) (lf 14227767303) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 5704884293) (lf 1153043565163249872) (lf 1148555359906676926))))) (node (node (node (node (node (lf 548899) (lf 141304358904001) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 14630838362) (lf 125906229436579) (lf 125906229436579)) (lf 125908377182403) (lf 1153042465383121056)) (node (node (lf 1695919) (lf 3309861) (lf 1695919) (lf 1695919)) (node (lf 15771984035) (lf 117659824472116) (lf 15771984035) (lf 15771984035)) (lf 6375989323) (lf 132506789404901)) (node (node (lf 7895918115861830975622) (lf 3539285) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 29140480991253) (lf 9003002018649834291348) (lf 61030076833871)) (node (node (lf 1302559) (lf 3375485) (lf 1302559) (lf 1302559)) (lf 1564735) (lf 9224371956933029675210) (lf 2056419))) (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (node (lf 10847144907794593103878) (lf 11275477032) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 127008023044291) (lf 15504007331)) (node (node (lf 5570224147) (lf 3211569) (lf 5570224147) (lf 5570224147)) (node (lf 1941677) (lf 139650862661696) (lf 1941677) (lf 1941677)) (lf 1712209) (lf 1925227)) (node (node (lf 84628054252200188107194376) (lf 3244383) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12752191654) (lf 118211661586583) (lf 140203907735727)) (node (node (lf 12819095703) (lf 1089543) (lf 12819095703) (lf 12819095703)) (lf 2089151) (lf 14832853149) (lf 206716306915384))) (node (node (node (lf 684626317392527492) (lf 3162383) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26940786663433) (lf 15704662122) (lf 26940786663433) (lf 26940786663433)) (lf 1477229060987322376) (lf 128108474425509)) (node (node (lf 46732801155093) (lf 3375425) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 125358956118106) (lf 16040452267) (lf 16040452267)) (lf 6107586579) (lf 62129722712165)) (node (node (lf 50029725442067) (lf 3359083) (lf 50029725442067) (lf 50029725442067)) (lf 12953526453) (lf 66526426865689) (lf 62129856946225)) (node (node (lf 7084274890716363292816) (lf 14362001413) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691323553) (lf 17114587355) (lf 17114816747))) (node (node (node (lf 253969) (lf 3424537) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 131951596797976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 128656686538946) (lf 1612349146651181094)) (node (node (lf 7822230220957885309060) (lf 3424585) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751783081) (lf 136355146301546) (lf 106114751783081) (lf 106114751783081)) (lf 51132995510293) (lf 132507057823917)) (node (node (lf 1946378261) (lf 3539313) (lf 1946378261) (lf 1946378261)) (lf 136902151184537) (lf 52232909905995) (lf 141303419314385)) (node (node (lf 1351717) (lf 1187847) (lf 1351717) (lf 1351717)) (lf 14161600707) (lf 14967087313) (lf 210015244501054)))) (node (node (node (node (lf 1597573) (lf 17249018049) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 15436144742) (lf 125906229502117) (lf 125906229502117)) (lf 125358554259588) (lf 6778806339)) (node (node (lf 270353) (lf 3375401) (lf 270353) (lf 270353)) (node (lf 7315267629) (lf 128654940913716) (lf 7315267629) (lf 7315267629)) (lf 7449862223) (lf 132506789404841)) (node (node (lf 48929945346069) (lf 3473751) (lf 48929945346069) (lf 48929945346069)) (lf 11363446580124630417428) (lf 47834326425623) (lf 69826438291535)) (node (node (lf 2080595991) (lf 3473789) (lf 2080595991) (lf 2080595991)) (lf 1432213954964602910) (lf 9224362949183415074970) (lf 16712114405))) (node (node (node (lf 1613957) (lf 3547567) (lf 1613957) (lf 1613957)) (node (lf 11745435815) (lf 12886089792) (lf 11745435815) (lf 11745435815)) (lf 1035945575395639430) (lf 1876069)) (node (node (lf 14161191059) (lf 3277107) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 126458065109076) (lf 7449485359) (lf 7449485359)) (lf 12396716465226540220432) (lf 13355938164155175485482)) (node (node (lf 101715631349911) (lf 3375461) (lf 101715631349911) (lf 101715631349911)) (lf 12752044182) (lf 972895731106496662) (lf 140203773485263)) (node (node (lf 1318945) (lf 1089553) (lf 1318945) (lf 1318945)) (lf 17114325151) (lf 1826911) (lf 136905641238745))) (node (node (node (lf 630801) (lf 3293455) (lf 630801) (lf 630801)) (node (lf 10920688686960707141640) (lf 16644186232) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 58829979623499) (lf 130307766132901)) (node (node (lf 83418980840616371454885892) (lf 3522881) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8781505959783715651750) (lf 136354072559706) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14295916691) (lf 59930565189677)) (node (node (lf 10671595675) (lf 3195245) (lf 10671595675) (lf 10671595675)) (lf 12953526441) (lf 119311441764505) (lf 13577312605488510795824)) (node (node (lf 6644080675) (lf 15301640197) (lf 6644080675) (lf 6644080675)) (lf 9445602264933327044768) (lf 14967038111) (lf 2056427))) (node (node (node (lf 385055) (lf 3162395) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 105564391079976) (lf 1400875) (lf 1400875)) (lf 5436448837) (lf 128108608643271)) (node (node (lf 47830836371475) (lf 3162443) (lf 47830836371475) (lf 47830836371475)) (node (lf 132503030833321) (lf 139654620758136) (lf 132503030833321) (lf 132503030833321)) (lf 12544200348022960848916) (lf 131957302001836)) (node (node (lf 6241361941) (lf 3473779) (lf 6241361941) (lf 6241361941)) (lf 1564827) (lf 12765561280206010400794) (lf 9445818464107210014896)) (node (node (lf 29140078370853) (lf 10201653272) (lf 29140078370853) (lf 29140078370853)) (lf 8338874188302428700867) (lf 14967054497) (lf 141304358887647)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 16107233392) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5839118407) (lf 6913024035)) (node (node (lf 1319057) (lf 3506473) (lf 1319057) (lf 1319057)) (node (lf 11611234469) (lf 116561118134336) (lf 11611234469) (lf 11611234469)) (lf 16040730831) (lf 136904835899561)) (node (node (lf 31337759301641) (lf 3391835) (lf 31337759301641) (lf 31337759301641)) (lf 12416622741) (lf 12617969311018801217558) (lf 132507192090855)) (node (node (lf 6375858207) (lf 3383707) (lf 6375858207) (lf 6375858207)) (lf 17114341567) (lf 6241869909) (lf 16443547829))) (node (node (node (lf 319495) (lf 3227913) (lf 319495) (lf 319495)) (node (lf 127005338427555) (lf 14362484822) (lf 127005338427555) (lf 127005338427555)) (lf 4765294601) (lf 59930162274341)) (node (node (lf 945840594210685075) (lf 3424565) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 7449468967) (lf 139652204838996) (lf 7449468967) (lf 7449468967)) (lf 5839167571) (lf 129207851638955)) (node (node (lf 119309428007061) (lf 3506533) (lf 119309428007061) (lf 119309428007061)) (lf 66524816023605) (lf 5973401685) (lf 9372026984762366017742)) (node (node (lf 10625612834976808796176) (lf 11274616837) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1441187619047669808) (lf 69825364451407) (lf 141303956185273))) (node (node (node (lf 630813) (lf 3227925) (lf 630813) (lf 630813)) (node (lf 97318121824421) (lf 98966247473176) (lf 97318121824421) (lf 97318121824421)) (lf 12175256455500821782594) (lf 9003074085041039229124)) (node (node (lf 117108525670547) (lf 3490115) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446959) (lf 131956697071716) (lf 62126769446959) (lf 62126769446959)) (lf 14698569923) (lf 7584194637)) (node (node (lf 14698127515) (lf 3309935) (lf 14698127515) (lf 14698127515)) (lf 16711622825) (lf 16711885013) (lf 141303419363565)) (node (node (lf 87650737709102135901454371) (lf 15704342533) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 6644342851) (lf 140202699612375) (lf 3113052))) (node (node (node (lf 1302673) (lf 3178785) (lf 1302673) (lf 1302673)) (node (lf 11745468587) (lf 125355600674856) (lf 11745468587) (lf 11745468587)) (lf 7315497029) (lf 128108608413863)) (node (node (lf 118207768879251) (lf 3178833) (lf 118207768879251) (lf 118207768879251)) (lf 8855234388183685070992) (lf 134705007239381) (lf 62129856929871)) (node (node (lf 1286299) (lf 3408249) (lf 1286299) (lf 1286299)) (lf 1581237) (lf 138003676373211) (lf 9445818463007429755056)) (node (node (lf 88253503491431971867082756) (lf 12080701492) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 46734412128323) (lf 17248788697) (lf 1153061709118554302)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 17046757502) (lf 56627600613411) (lf 56627600613411)) (lf 56630687948871) (lf 15369789635)) (node (node (lf 1543675923) (lf 3244331) (lf 1543675923) (lf 1543675923)) (node (lf 1450157) (lf 126456722931776) (lf 1450157) (lf 1450157)) (lf 14966972615) (lf 1080992019110461608)) (node (node (lf 84626873552489231146975240) (lf 3277149) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12819308695) (lf 119311441748119) (lf 140203907735783)) (node (node (lf 14966595743) (lf 3506559) (lf 14966595743) (lf 14966595743)) (lf 140200686117039) (lf 6241820749) (lf 25233924184))) (node (node (node (lf 1368199) (lf 3244301) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 15302008932) (lf 1384489) (lf 1384489)) (lf 5973254153) (lf 13134568224772871192612)) (node (node (lf 46730922074131) (lf 3211583) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819243183) (lf 128657222615126) (lf 12819243183) (lf 12819243183)) (lf 6107619411) (lf 9224444023324234301610)) (node (node (lf 7969822186296669536392) (lf 3424615) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953443865) (lf 5973401625) (lf 9372026984762097385646)) (node (node (lf 12953329823) (lf 12885426181) (lf 12953329823) (lf 12953329823)) (lf 1441187618644951072) (lf 12913148743045081579550) (lf 1153058410180968632))) (node (node (node (lf 1286277) (lf 3227927) (lf 1286277) (lf 1286277)) (node (lf 128105521160359) (lf 119856968712216) (lf 128105521160359) (lf 128105521160359)) (lf 129206509461699) (lf 9003074083391570215076)) (node (node (lf 117110136348821) (lf 3162439) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446953) (lf 131956831289446) (lf 62126769446953) (lf 62126769446953)) (lf 51132995625029) (lf 110016382146554406048989228)) (node (node (lf 14698111123) (lf 3441009) (lf 14698111123) (lf 14698111123)) (lf 136901614280873) (lf 1117012018962530456) (lf 141303419363537)) (node (node (lf 11476983971) (lf 16643981317) (lf 11476983971) (lf 11476983971)) (lf 13624713411) (lf 140202699579599) (lf 2089087))) (node (node (node (lf 1433735) (lf 3522851) (lf 1433735) (lf 1433735)) (node (lf 15772000427) (lf 136350717116456) (lf 15772000427) (lf 15772000427)) (lf 5436465223) (lf 1071984270166999206)) (node (node (lf 10671546515) (lf 3391829) (lf 10671546515) (lf 10671546515)) (lf 1378130076700524562) (lf 8117540287063797563540) (lf 62129856897071)) (node (node (lf 14832378013) (lf 3506553) (lf 14832378013) (lf 14832378013)) (lf 1482909) (lf 122610245066955) (lf 203416228479026)) (node (node (lf 95119098552483) (lf 14228185172) (lf 95119098552483) (lf 95119098552483)) (lf 6778626117) (lf 999920078052524192) (lf 141304358969585))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17249067201) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 15301640199) (lf 99517413531813) (lf 99517413531813)) (lf 116561454579844) (lf 1859683)) (node (node (lf 927837191354318982) (lf 3211559) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 119858847760436) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7449731147) (lf 136904835916005)) (node (node (lf 1253401) (lf 3359063) (lf 1253401) (lf 1253401)) (lf 31339638464533) (lf 1761367) (lf 61030076833839)) (node (node (lf 2214846487) (lf 3391869) (lf 2214846487) (lf 2214846487)) (lf 69823350956079) (lf 8191345281055680184474) (lf 2056403))) (node (node (node (lf 1122437) (lf 3449251) (lf 1122437) (lf 1122437)) (node (lf 96218610196643) (lf 12080021521) (lf 96218610196643) (lf 96218610196643)) (lf 127008023109831) (lf 15772442819)) (node (node (lf 82814444134824463330082835) (lf 3309873) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1433647) (lf 117661971955796) (lf 1433647) (lf 1433647)) (lf 5436465229) (lf 61030211084363)) (node (node (lf 88520954929301) (lf 3318163) (lf 88520954929301) (lf 88520954929301)) (lf 12752191638) (lf 122609976533143) (lf 140203773485287)) (node (node (lf 14966579351) (lf 1106053) (lf 14966579351) (lf 14966579351)) (lf 17114325167) (lf 121510733455517) (lf 141303956283625))) (node (node (node (lf 756683911430455428) (lf 3211535) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786647049) (lf 16107044881) (lf 26940786647049) (lf 26940786647049)) (lf 1477229061658427400) (lf 130307497681093)) (node (node (lf 46732801187861) (lf 3408193) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 126458467762266) (lf 12819226791) (lf 12819226791)) (lf 14430150867) (lf 7584194667)) (node (node (lf 50029859659795) (lf 3391851) (lf 50029859659795) (lf 50029859659795)) (lf 12416622761) (lf 8120901657) (lf 1657386792662171728)) (node (node (lf 1335331) (lf 14362386518) (lf 1335331) (lf 1335331)) (lf 141300197744801) (lf 14967070879) (lf 17114816731))) (node (node (node (lf 385041) (lf 3473689) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 136349643374616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 128657491845314) (lf 1612345298024710182)) (node (node (lf 1237015) (lf 3457353) (lf 1237015) (lf 1237015)) (node (lf 132503030849705) (lf 139653681234026) (lf 132503030849705) (lf 132503030849705)) (lf 12544200349672429731908) (lf 131957302051044)) (node (node (lf 6241361947) (lf 3359091) (lf 6241361947) (lf 6241361947)) (lf 136901614182553) (lf 52232909840411) (lf 141303419314353)) (node (node (lf 29139809902627) (lf 1105937) (lf 29139809902627) (lf 29139809902627)) (lf 15235342531) (lf 17248805085) (lf 1720444884026638398)))) (node (node (node (node (lf 1204359) (lf 17248952513) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 15704342535) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1630279) (lf 6778806307)) (node (node (lf 401425) (lf 3408169) (lf 401425) (lf 401425)) (node (lf 7315234853) (lf 131953475846196) (lf 7315234853) (lf 7315234853)) (lf 14027448523) (lf 136904835915945)) (node (node (lf 18143619768329) (lf 3490135) (lf 18143619768329) (lf 18143619768329)) (lf 1387137825643986964) (lf 52232641372183) (lf 69826438291503)) (node (node (lf 4228112411) (lf 3506557) (lf 4228112411) (lf 4228112411)) (lf 1581247) (lf 9224371956382669815962) (lf 16712114389))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 14227767313) (lf 127005338443943) (lf 127005338443943)) (lf 1035945575865442438) (lf 59930162520133)) (node (node (lf 10403111059) (lf 3326259) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 128657088397396) (lf 3154468903) (lf 3154468903)) (lf 16174948559) (lf 131407546245347)) (node (node (lf 119307817394327) (lf 3391845) (lf 119307817394327) (lf 119307817394327)) (lf 1515577) (lf 999917878962077846) (lf 140203773485231)) (node (node (lf 35736342749209) (lf 1187973) (lf 35736342749209) (lf 35736342749209)) (lf 1581121) (lf 52232909938767) (lf 136905641238713))) (node (node (node (lf 237573) (lf 3326223) (lf 237573) (lf 237573)) (node (lf 10920724715757726105608) (lf 17046683665) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 50033081278531) (lf 134705812644037)) (node (node (lf 86321931657363) (lf 3547567) (lf 86321931657363) (lf 86321931657363)) (node (lf 1450033) (lf 139652607492186) (lf 1450033) (lf 1450033)) (lf 14698602707) (lf 7315742797)) (node (node (lf 120407194837147) (lf 3342701) (lf 120407194837147) (lf 120407194837147)) (lf 12953526425) (lf 16711885015) (lf 1657386792661942320)) (node (node (lf 2886000675) (lf 15301910628) (lf 2886000675) (lf 2886000675)) (lf 1597507) (lf 17114587343) (lf 2056411))) (node (node (node (lf 647199) (lf 3195163) (lf 647199) (lf 647199)) (node (lf 1342097980676988962) (lf 116559507521576) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 6241787981) (lf 128108608643239)) (node (node (lf 10256524826167014998022) (lf 3195211) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 132504104607917) (lf 12544200349672429617172) (lf 1957999)) (node (node (lf 10478164982626875818004) (lf 3506547) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1400987) (lf 12765570287405265141786) (lf 8892402629997261095088)) (node (node (lf 55528357437477) (lf 11274616839) (lf 55528357437477) (lf 55528357437477)) (lf 1613893) (lf 17248805073) (lf 141304358887615)))) (node (node (node (node (lf 1597587) (lf 3195139) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855876) (lf 16643981319) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 6912860231) (lf 7181459523)) (node (node (lf 1450129) (lf 3522857) (lf 1450129) (lf 1450129)) (node (lf 1417387) (lf 117660629778496) (lf 1417387) (lf 1417387)) (lf 13893198023) (lf 136905372803241)) (node (node (lf 48932092846103) (lf 3178845) (lf 48932092846103) (lf 48932092846103)) (lf 16443187381) (lf 12617996333166656798742) (lf 140203907735787)) (node (node (lf 10805829787) (lf 3408255) (lf 10805829787) (lf 10805829787)) (lf 12953575599) (lf 51133398294557) (lf 16443416757))) (node (node (node (lf 581639) (lf 3326217) (lf 581639) (lf 581639)) (node (lf 15503515811) (lf 14630469649) (lf 15503515811) (lf 15503515811)) (lf 5973352519) (lf 1603340847750594628)) (node (node (lf 1220629) (lf 3473717) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 119861129461846) (lf 7449600047) (lf 7449600047)) (lf 6107603027) (lf 9224444023324234498250)) (node (node (lf 6789122479188201341064) (lf 3539301) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638497305) (lf 66526426882133) (lf 9372026984762366017710)) (node (node (lf 10805829789) (lf 11275378728) (lf 10805829789) (lf 10805829789)) (lf 1441187619047669792) (lf 69825364451359) (lf 141303956054201))) (node (node (node (lf 9887797121271134814212) (lf 3277077) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335525) (lf 105563317338136) (lf 101716168335525) (lf 101716168335525)) (lf 12175328513094859710530) (lf 9003074085041039229092)) (node (node (lf 117110136283283) (lf 3178821) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737416605737) (lf 136354743648356) (lf 35737416605737) (lf 35737416605737)) (lf 14698569875) (lf 7584194605)) (node (node (lf 10671579283) (lf 3342703) (lf 10671579283) (lf 10671579283)) (lf 16711622809) (lf 14564368537) (lf 132507192107217)) (node (node (lf 11208532131) (lf 15704563818) (lf 11208532131) (lf 11208532131)) (lf 5033746499) (lf 122610245099679) (lf 25502253148))) (node (node (node (lf 1433745) (lf 3211553) (lf 1433745) (lf 1433745)) (node (lf 129204361732267) (lf 126455112319016) (lf 129204361732267) (lf 129204361732267)) (lf 7315628109) (lf 131407143526567)) (node (node (lf 10671562903) (lf 3211601) (lf 10671562903) (lf 10671562903)) (lf 8855301943827497320592) (lf 134705007206597) (lf 62129856929839)) (node (node (lf 14832345243) (lf 3424633) (lf 14832345243) (lf 14832345243)) (lf 1581229) (lf 122610379350171) (lf 811091)) (node (node (lf 88255274378863047984037892) (lf 12885426183) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55530505150531) (lf 17248788689) (lf 1153061709118423230)))) (node (node (node (node (lf 73733) (lf 3260675) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 10200743953) (lf 56628003282983) (lf 56628003282983)) (lf 98531217821735768159698950) (lf 15369789603)) (node (node (lf 1812111379) (lf 3309867) (lf 1812111379) (lf 1812111379)) (node (lf 15906250925) (lf 128655746220096) (lf 15906250925) (lf 15906250925)) (lf 16040714439) (lf 1117020816129425576)) (node (node (lf 84628054252200188107210772) (lf 3342685) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12416508055) (lf 122610110881943) (lf 132507192058063)) (node (node (lf 10671579287) (lf 3539327) (lf 10671579287) (lf 10671579287)) (lf 140200686117023) (lf 6241820701) (lf 25233924152))) (node (node (node (lf 1630343) (lf 3260685) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 15435874321) (lf 26940786663461) (lf 26940786663461)) (lf 1477229061658427460) (lf 1603340847750348836)) (node (node (lf 46732801122323) (lf 3277119) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 131955757547606) (lf 16040468655) (lf 16040468655)) (lf 5839151171) (lf 9224435015574619766954)) (node (node (lf 7969822190145161576584) (lf 3457383) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023593) (lf 66526426882073) (lf 9372022478413690945710)) (node (node (lf 10805813401) (lf 12885991488) (lf 10805813401) (lf 10805813401)) (lf 12953575609) (lf 12913288357382577569822) (lf 1153058410180837560))) (node (node (node (lf 1417349) (lf 3277079) (lf 1417349) (lf 1417349)) (node (lf 128105521160357) (lf 125354526933016) (lf 128105521160357) (lf 128105521160357)) (lf 129207314800843) (lf 9003074085041038983332)) (node (node (lf 6641530511650192507012) (lf 3227975) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91882494582086001678942224) (lf 136354877866086) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 51132995624981) (lf 132507057873125)) (node (node (lf 981871590655615122) (lf 3457393) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280857) (lf 1794139) (lf 141303419347177)) (node (node (lf 15235080355) (lf 16644087928) (lf 15235080355) (lf 15235080355)) (lf 14161584323) (lf 140202699579551) (lf 69826438225983))) (node (node (node (lf 1695879) (lf 3178789) (lf 1695879) (lf 1695879)) (node (lf 11745452195) (lf 139649252048936) (lf 11745452195) (lf 11745452195)) (lf 6376005711) (lf 1044962122311188646)) (node (node (lf 118208171532435) (lf 3424597) (lf 118208171532435) (lf 118208171532435)) (lf 1482805) (lf 9003002018649834406036) (lf 69826572574799)) (node (node (lf 1286293) (lf 3539321) (lf 1286293) (lf 1286293)) (lf 12953493677) (lf 122610245066907) (lf 2056437)) (node (node (lf 99517145063587) (lf 14362001415) (lf 99517145063587) (lf 99517145063587)) (lf 6778691653) (lf 1153043565163249824) (lf 17249067257))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f1c3f24c3f8a22122c3f04c3d8dfe1f82607c82f13261f925bcc2f1079901465bc81130222039c02883b3181d30ee12489b4981f0e140118021003e303c3d089dd185a26e418888b3104a223c12489b506aa0c9a607c3850046008400f8c0e80a32e8c5bc81130222039c011802100a2277461d8c3113720c44011801f116622e4412882b111e240c61b89c10f1e15543df8355049e26d2618c0250046008400f8b8306961e446184c3b90121ffc4ec89e1186630ec4dc4c338046008418888b1116630cc45a4c3b97060d2c3c88c398ffe278440489d90046007c61a8c37138215543e08c39136a093c16e8893076a20a44654c398ffe2784118869513a2273460284190c12266c59d8666986f00940108c2e986b23ec47e88ff186720bc41288271326231c4c587e3076a1d143e94c318f7e15544e084b509d623f4412888f11c62fbe1278445136a106411889d080a301445f783a513c130a6257877080a32e8c0738111022630a44f0818d00a2013c4d48025004600844d08bef13ba30b44dc8311116222cc45a88b9105e2094413882b1326231c4c589030fc61f941da87d50a1616e42d882ad09d601cc2d088451302245a617c4b509d530b61a5832697df2e8c08981110286009401087a112e625d44178825132623f43f2850b0b6213ac4e489c109921f3c5f74c2b9052224a614cc2913ba1f243ff8c2a985330a43e48c2b9356268c3fb87f50b9e174404382c9065930a6011802110061e844ec897512ee209441388b311920c9c18883b513720b741a389b4984f174c22f858e984b103c2224c238d1e30861b187bc983f0d341954c1d8e3a1fd260dcc170f4130662128530982f1f5460ac975182726244c34c11904a261c3ea4c0f92ea25ec41288291166224c1888249137226d41a38326981b153c605c80d0f7530263c7854b0f81301e2a587be970b00940108b84980b20243f186f913b1300e57b85cd0a5530063c7854b0f752ffe2d687e497fb2fcc4e04bfb86b21ef25fcc4c70a592fde26387e50a9216b42954bf5868a0c9a5f9c4c70a92172c2954be98046007c5c8cb91049d2ed65da8892975326a44d087a112e620bc4c987e50fc612345f44ba78a9214aa5bcc18d16f22e9c5d44be789922fb25d4c0e716f226d410c8bf301ce063408881130432013c4d4800113420cb40a48ba9074a21bc23c89e11032211c3d0807312e60ad45f34bf393ba2fc61aa8328974f013c001800113420acc5d3822286470d1c1914bef8fca16b42d889c917db168c2c44beb862226e25f4c70f00e522ee41688ba97cf20bc4c987e297cb20945f1c9750f412f864ba898911660c325efc34706512f76415890297b718ec5ecc4eb17af24cc4b0890097ab240c49588b897a7262447e4bd18fc62f144704bcf8f220d743e04bcd966a22da5e5c6f90f4a2f263f18bc792e62f164ca899297870dd44dc4bbf8c0e18645df89cc97832dd44b94bbf804a008c31d8b3f0f452ef64bb897912b92eee20b86629773182431d4bb791ce2ed64b0897a976722c4188488992e222225d8c3510f792eae0398845102a23d42564b79843204440c680e70046008400f8b7913ba2e0c4dc8bab175f094c4478bad904a22cc1884bab84320aa402789a9000226845ce847917532e941964ba79736221a5bcc1130222008c00f8b7904a62e465c8889296f32e8c0898111035a06340a180e71356268c02789a9000600044d082a9029221bc40c884710b6221c3d28073044a25cc23c882f120e24e45c38b79139227543e78ba506e60a0c04385c703552e964d589a307460e840434ba3831a013c00089a101e22e6c42d4ba186a21efa5cfc8e911292e76039884717372064437814897330dd44de4b978d0e1eea5cac44511d320ac4744b9391ce2e46414897b0f492e3e20e8511091a198a5c6c90b171725e44cc4b8986b2202c3de48df92e2237a5c3c4bd0b5e10742884b85896e13aa59ecb3d11652dee012801f16f52e0e1a583289703153c5bfc68b16fb20243dd4b7b888a11f42244b79800600044d080f1044a107430887050cc52dde4588b75932a24e25b9c4ff16e3060c0314b6f87fe18ea5b6c6090c712dae3ff8b698ab61efa5b3c0d709fd2d96263854b0a552d8e32b8b618dca018a5afc4070cb52d2e24f8b4a96bb0a143604b5b8c161b143554b5984561a3c33f4b578e2a1b025aac7910f152d4e30586cb0d512d4630586cb0fa61aa45a7c985169b26544a24b4b8596021a5a4c7fd0fe52d1e312801a968b24e44ca888c96870db42c54b418c3e1e2a59fc92f167b26244ba4b3b92c224fa580cb01000d2ce61d485df0ff52cde0ae8588966b20a44994b338a2613a4598cb29120d2cbe310878a965b209447e84e8965714cc2744b29905e23ea593c65d0caa1a541074b0b800e07cc5854b2589ae135400d4b238d720a940314b21858e078a58fc057036620ec4c18876963b211c58dc057103220ea58cc6f10cc92c5e40a80bf162b204c0034b138c4e118435f4b118c4e18a400d4b0f817e031c586c0071617015c409898110712c2641784191272198a583c45f0bb21612582c6d30fa52c0e22d83ec960301cc40b8983108d2bfe423807295fb1f4457dc82713152be61f083dd0d6d2bde26884d300352bd6115867e95e703ec2964af1846219fa577c0db0a01) (ReplayFast.packedGroup 6 0x239c4348125030e03c442e881d10922ea44e88be91382315427585eb09662e8c2984bf788fe31d25f4c4c717ee15241c2852b065a17245fe4ba997520e144dac32d064e08641a38be9136930165f989c10b960094010801f12ea25ec412882911fa239c602492193022482602c4eb09de12cc2c88bef8a62180420784a508812e8e012801f18492e5627584b3184a14c2427c929104701cc411884e80a3014408980e717460cbc5ca8bef19252e561978b9513720ccc6494b9598622e546168b8319120e1419e89b5046227443ff855513c227046028b29186d30c63c88c30972b2e54618c9b9066632225cac32f0f8230b45c18b95136a0cf41e189bc972b009400f868f17292ebe49c899511c12e8e028811301ce2e8c5d78023004215544e08c31186626e25d7cc9518f226e40118021175e1e3c4e08c3398d230da5d7cc791372008c010801f0f7e1eec1aa89b5175e008c01082dd0622276445b868b0d2220a44e889cd126632625d1c80d10121ffc4de89d913c22e8c61989b90f2230b45c1834b070a086461c4c338046008400f8311186622cc1c283b3104a223c193832d06aa086461d4ba3901a26f4010801f024a219441388c91746322a5d9c15d0b1d2bde2678c6a80a32714073805115ee153c1978c8095ef153c64489ab13460074199833d137226d46168b83045a08a457b852d0a5612740d4808680a327142a78050831b1dec275405181ce014408989c5031a2ecc4e08c55004a008400f88fb11fa20bc412891310c6238c0928445089206b420784a50a5e14b430285ad0b8212cc2c88ca098d3240c41588b906212ece01180210f1e1efc6348829116e0c445d94c69898e14b42078025003e317e473844497870f6c215418d938a153c0c68c889353262c3ea418d994a2f0c0c88385138a039c4d4800113420e1c0788c2d10ba0cb44dc881d03192f0e5e18c88986b1f2c3c54bc3938a153c65289c50226039c5e189c11012276461a8c5498af0d2c3e04c55804a00846364bc3938a044c07384c716ca14b42d6840f004a007c3f28993105e23842224bb3869626e2089c53d0225225e0ae83728227044c6344893905a225a08bc6df0edd044e4e2853301ce044c4de8c5f06a23202089c9c5022e044c29980e7135200044d0889318f226e462b89e117860e140c8838701e2217440e832d031b21240398bb308f20634417899317fa2744621c70d0fc12ff64d589a3003a08e411b8bfc978714cc6408355136a310c5e189d0988714cc62187bb0f1e3152621c023003e1a2c64f489192f222425e1c5330cc22f0c3c1878d0a5627342d68c990fca300e5e2892c978714cc63c8107134600742a189c1098e2d9429685c90856005c1ed850109f616a406f4893938a045c08980e7000226845e1819101e2217440e8849194a0e1461689b90a6626a44d0838700e62ecc4178993031a224c3f04bfd9806021a449c6ff112506362d685b5031a14aa5d9c02300422eca5e1cbc317fa27825e1cca317060864011801f178626d41278c431121329e46287d4994b1ffc4f04ca39372202461989d8994315ac4e44c9f93b20b741dd88c91897209c4488252978714cc0128023179e1a5c34a868f13b227344e886f90c121f8c4c9882f125a18ea5d1cc4b1859063626789c880a301445d1853d031a2f0c4ee4c9b86760d045cccb9913713266012802317712f0e64d89bd19320cec5e14c99803e008464c4c9d87362fd264dc021003e0d0464cc125192f21a4433c82b12fa1e820c6c051174614f4073818d070a30b44dc8867192b26f4641c351191d231657d88b490cf0ccc641418d9746014429e80e710ce0cbc0c689e1118a2fbc4de839b064d2fbe1978025003e0ccc19e89b9136a2e0c3c882310f7a2e564e88bef08322e544a048c590ce20044de833313720e94616486f95f623fa0c6c0e7031a01445d1853d10ce0cbc43788c51927323c4de4c918df218243314bef843208c434a89d1139a10645e8c6090ccd23161978025003e0ccc19e89b9136a2e0c3c882310f7a274434b89d908321be45e8844490df32244338333067a26e44da8b83185a08c44e88c05132620bc462804f135200044d08149174a21bc23c8819108e01cc1dc82d5112720244ec48678042007c09288671052224c4738bef1915323e1c78326991b08c433e4bef804a008c00f8b8304322fba618cb83043230c2645cc831371322640689bc990f24bc4474c858e621fca5efc23117bd320e0118021003e04941888c6f10c532064d589a30f7e1e0c295852d06520c9c0d4849d18ff0b1c0434c7d92061f54415898e96532ca44c94c7b8d161eea63cc34b18ef1e443df4c7589021f82639c37906ee018a638c79106b21efa637c989116531b62758b8509662724635c5c10a5531a62a389dc98cf238c497c989125d31964be8c63925621a2630c79f0df22f225c5cb8b0fc5317e2a3880d13b931762e587f698b71be43f14c598e0619aa62bcbf318ab150c4e04c538f3e3146413897690db26044364c4f876e31364bb89791191311e4c9882f118a0eda5fecc470a8a2ff2625c385076d31263f2848d0fc5311e3ff89dc988b1e1c2954c43904e23241db4111930621ba028c0e70222044c02889bd071e26f462189dd06a20c9a621c9bd004600843d08975104a22cc5fa8bea9883)) (q (ReplayFast.packedGroup 6 0x358e5d189729ac31dcc5244d5f80ea0164059815e9abb01d44f480b10209219e433890e9ab720bc48385129ab30b743a44d578a66026404a87ff0c0216446aac3ff09cd354e2e286009a871b2c6a14d51896a139a6a7c6ef0cc5353604b809306aa330a6a5c6f30fc1352619383850fc932966528b6e9a8f0d743de4d45896a13a26a1cd2f0c71350665286389a7f025c049832f198534f659f86389a7708dc3414d33846e19fa696c4650b1d347652286cb1946291430586391262209c4c58d1c9a5733d41ff8bd89a27153c51a48cd8c561e2a416c82d1199338e381866299472914305862d09ea026404b805b03ca344c41288631276265c6518a4d1a5a28b46718d2b144a07c45148319016e1bac2ad8a21067a34cc0738327070a0e9452887e30dde1bcc5248d3990121dc2671cca3149a1ee43db8ce307fe34de2aa8a309a6b1f243fa4d338a6634c6020812099c72914671860b0c6e34be57d8cf09a5b328c5268d2d06c60d6451281f1145134b66518a4d1a26209449d81e5148a182c6958a2503e20dd45144d2b812e024c130826b04321a5c3478a491632290257dcafb126134a604b809306aa09aa651c5331946344a693c4190ccd349638186649a470ff431b4d21897e205268fc4b909762c32671c099012e1b0c3628ce29a3b33c45224d1b93ca26ac04480bd01862c3268cc3a514a1345e30586c50c6d34560038887102f260c40b4b1d963a01ca689ca45130e33c2688c4b51469343e04b8095066a337c5164d0d81820c2a617c0c5185d342e49c882f12e61e72684c3a50fe9341e0f286c316d9341641c80569a070d845124d0183e22dba67fca510de6292267ec32f0f4133ee1188cbc99f312d467bc0c509d133d61ff863699e70ffc65286368f530cec3d044f589ea1ea452685330f3a25d44128987148a016c02c8cf1147a1e5466786c71492203c1c14cf18d961f4a27ac533148a13d4526878f0f221e342a7855b146228a451e8a351442182c36583ff096a0314677cbd90c6d13d6522853309ea28c43c987970aae28f45148a210d96339619d8cd78f46333e4ba8b15904a261c3e94815902a2c5227ac4f50132025430085ad148a14cc04b805b199e165451c85c514a21e744b9882f13261f8437786f314921dc43b986490dd5333e2d68533199e28d42e085511472288425b8cd719ca28f43ca8a28999f14cc04c8097096a335c51e8ccf0d861b1c3ce8a4912e61dd44178685120e33b65208cdd8832144227ac59109ea28c42f185f519b933ae4ba8ce9904a339e4c387d895fb2bf447f4ce58f3a0314670cce112f9338e3ba8a4899c32f742744cdd948a337466b8a3d199f14cc3c68ccf1499337e1cd83cc99bb291404c80970d861b1c52487750efe291404c809700f201dc66b8a3d0d0a19243b8873f19b70e943fb4cd9818a0c2a66bc60b0d9633561ff8cd38c6e2bf44984cd18d8e333e3e88ccd9946261a665c3ff0c6e2f5c2734c278f96133c6134cc980e61c44426892712a923b64c088ec88170f742054cc789921622662c34d198708c41344cc1899e131c2d54cbf8e4208d433e4cbd869a0c9264bc427192d32ee26884250cf614c4390871f0206021a65cc7210ee532de04a8099146a153c3014cb58c32196a659c337196301040924caf88420fb2656c49b091e1dca4a2c7d9130a20bc4a289670d5215943be4cab873a1c943fc4bf98a9a2fe2654c97b0f3d329659f879c986f14dc61b4ca3904a32864ba879c993f08a41944c9b933231443ce48e792c2239a64bc71f0cf532563618654992708643414c8b846e0ca2644c5f1027d3206207868298ef275436589cc98eb2f4c4ba4c6d8b221f52635c6210cf52ff65fe89c498d320bc483851098ab24c44138c3b93162c1261cc7d118672f144c24c31905e24e43334c058ab61f0a5fec535186d2fbe38b8b4897d72e8c4464be9971a1442485c97912152efe3338b45049d2ea65988510974726544834b9986be1e445b44b9586be31da5c2c023003e26d616e825291672dd4496405191662742000c05113ba326c00048b39932273240ec0730716212c4a988be903308643344113894a1802000c05113ba044c073800113c2008c01087a112ea209445983a5136a2faa285c61100071064331400180a22774089802300421e844ba882511660c44089805113ba20743d08975104a23f461b89c112e620bc4c980e713721e5c00089d1136a0e143f285b1139213243e78bbf0f150006089881d00a227743d08975104a23f461b89c113721e5c4b9882f1326259c07580e71752211c40c88ab000226d41c287e50fc6142c2d887030efa27244ea8607099230d2000c00300020bf240ec11300a2277440e833b00460084414c7a1175a25d240ecb9900a227741a089c50226039c010801f172a20744f08c97024a06b460287a0903b2e5402889dd068226e44e2811301ce0094010801f000226843d0897312ea25ec4be882f104a20a4415899311fa239c4348125035a061c078885d103a21245d489d117d2270427784eb170a164425989c90b822fba5cac05113ba0d044e2811301ce2e8c4f08bf31382172c0128021003e1e7c4ba897b104a20a447e88e717292e8e02889dd068226e44e2811301ce0094010801f000226843d0897312ea25ec4be882f104a20a4415899311fa) (ReplayFast.packedGroup 6 0x180c4f480790a5214ac0738e39145a20446d7842b098e1e4c1f383db0a0202dc06d8a210f3e151c4ba897d131224ac4c388690fa2048436180411bfa195271cc4c70f26203c5248e3907ce0f6c28080db1442151c3c58cd10f9a291271cc9e900f210aa71bca4d098e026404a86030a5214ac2128d8d1c6e28a26c6c7d5131625e44bb8d8d0f3d38de5268e37101e28b46d78dc29c6f1f7440889af13d20d14080801b046e38d61e1832498bf258462f4db3898e026404a86030f2620245b28529081e36ca719c6ef0fc538b61c283249b671f5452487dd1c5a29046d98a451c63186c717c7cd0f1536ce37c898b12f224f46d94e2d80ee01e430c86870f161f043e6831f0e7619f2715c6870cf938a62a387a49b7b20ac04c8e0d012a016430185ab0f2636f4412c82514a136f651c882b0132383404a80590c0616ac2c88dbc9c4f384c5204dbd946a16c43c9805b00b21f544c5898512f226544bb89930fca1f841c28de3149a20244068a49070637dc6168d5d1b79389630c867a9c4712f466e4e2192c2257a70fc79d1c3b31d42734d6b9ad628a270dc40f1c33131c2944e0d80b2383452685550b55385e38e8727149229146518e158d8a383a709c6f9083238465f487e089b3005400c84d89c1f182c31c4849909201ca706c5331c1716447034e0988321452703cc170f3938160b281489c071a1432a4cdf99be28b2700c0e7026d37fe6e487a0872b0e543fb4dfd8d26289269fc3431a7e2892412c3a5104937ee6f78a450c3628f46fcc6d30fb537be36387d09b7f005c0ae8d2c9a1f1b1431c4827969e1aaa412c05b00b220944038382904b0dd451685f50ffe200c52687c9105601e402c87fb104a16ac6df80590b5628c4524859113d226bc6608b250af228d41b98537050a33445224825949a164402c87d5130e262c412882712ea24c46878cc11bde28d2687ca4900f201dc3c58d0f01ae14041f78df9148a1ce468b8619147937e63038a490c3628f436986369b7f1e2c687801702ba163c1b986b308c9343e03c807713d226bc5a38b110e7120ae2f38dbf1a1e2934415855518f136fe6df8dec9bef0254049835f0ab237326fac0e70a2d37ce65383089be314446eecd75120d36fe6ee8d0f149a200404b809507360d441e64d0f9be228b41ba8a291b9236fc51a8ddd1bca0cbc2f38d0e9be336fc51a8c6d130e20944ba8df114520cd46f24df198da261c41289751b7e28d441585e31bdf37946b5c3411afa288407980db1ad537b602d8059070537ae3cb83829bd30d241c14de78fa2261c41289751bc5379629d87a0905f24e441789850fa1378e29d879c9bc307741434ddf8e3a1c5c5208611148937766df882b00f201d42d185e0980f1e3c6034ddb9b8629326ecc79f0da633aa6ebc9750f3d37565ba89849ba7264c6e8c99512b1373606d81409b7f172c528882b0b5a16446df8a4d1b9a0cbc6d78a2d0bce025c04a83cd070a373e6e087e49b9b37246df879f1499372e61987e09b93164460b4dc799d61e7a6e2cc531315370e60b879e9b7f20ac3c7854b1b7e179c3df4dc1932635d64178d749b7f016c02c835106960e0a6decd4b0df229145208dbb8f9a2cba6dcc095012603ec6dbc357027d36d63788db38c22198a6a7c40f1a9d36c63a486ef0fe936be04a8093065e0d0451080fb0a9a04fa6d6c0fb17f136ae1f785009b5307c45b64da783e218ea6d2c5531729368e343873c9b431b0c31b4d9f96ea23ea6cec0c50619366e4cc8d9992f224f26cbc2850d7d36560f88309179a2dba6c9c0950126364607d834f027d363e2a280c519c333843d14d8d812a024c197833b1b0d362e37c86f3148229146c4c6210d6d361e51080fb027d2f962a283410f412cce02c89af01f60404070482b905601642e085aa905728c42c88a350bc62ccc4158be5149a28b429b8d7d1835361600a80170c55360e1ca87f49b0324244c48968966312d420c83ff0a222cc42734b4793d226bc3118b469aff18643c54d7d812a024c19783411aef04fc5104be58bce28c451a882b149a2ccc2c88be5144235dc6bdca351af314dc3ce4d778a6e025c04a8975104a23f46a280c514520d146a4c38f0799337e04b8095065e337a5f2c537012a024c09f8139065e02dc6a28be511f920ae2f38a351462024c5998095105604fc51085390b5a164402c87bf0f2228a42d580c50b8a351452888fb105e264c6a44d75930a1f52415ca35146216b42c885e71056359e1ab8a20975314d46a2490397523512415cc7914520cbc25a8539018a351447d88fd120620bc412882b120e223c45c835106aa28b45128d730f76359c2884d738f1a28f46b8c1f10621359e20c8a410d0e1a2c51e8a49008207c44da4d6585ba094267ec903105622e41854b3381ce28c451a84b50b5a164404a80930bce359c5148b33149a14dc2898d65120e02dc062882f144225cc67e4b33946216442d685e71ace28a40738a35096a35c45108539018a2cca6b8c095012601644d780f306ae038c0a04d6f8a6a144a6b3cd671ade31e45264d6f81ce28d425a85370a26241c41788fb12e635bc2734cfd99fa05026b7ca350a6e35ac0798a2119fa0ffc51e87950632082c5128d6d86861e8a6b5c095012601d44f481051ad30d240a04d6781ce28d405b8c79149a14dc6b2c4b51665))) (q (q (ReplayFast.packedGroup 6 0x31fa73dc7251cf30e9c3fa4e77805200b42804e7587c61192739c6910cbd39c626785889cdf131c2a584fe9cdb0eb42ef87f69cd706942984e658b12162c1f484649cbf18243058ada908b26044224e5b87ba1192459c663116618da6c0c77d1b0214426bac029005a140a6b3c4f3149a28f458888250b22168c51884b50a6e35861ff8e1e9073015c388883912a326044a84d5780e603bc425895310bd339e1dc83850ff52c262738bd70c75264e0738514927f0e9419649338d961f42483c6c30fa123f616e875089e720942d184f2905f304449d44f3905e2c442798a41104a20ac04c80950b2228c425a89070c0614cc2ad8a21083224cc51e8993149224fc58486690cc6181c30986150c2229143e588fd19b6294247ec219161212d404c80950c0614cc2ad8a21083224cc51e8e6b0f7223f44c48909132e14543f180e7070a0caa47ec8fd130e139c27487d107f61b5c68d4b098dde1bc437c8a4514a21f2c3f9493f896a01dc4f4893b127e26244b088fd121a13a428a80b7018a039c5148b8306961ef418c8695040a08ea4c9ca41096a10644998a3d0132025c34887750ee61b0c36f86ef148a184467389891276198a499c099012e18241ff84e711f623f448089951312258449c88e31266198c2228e410dde01045248a250d2e1dca483c7ff101213cc5208a5114921be458884b50b22106429a8d75120e24e44c985150cd21f8c073821911ff0e14196482f962213cc520882b0b221e3451e88ff14a22c244048a49083220ba584c8ff14a21e3451e86090f2228a43c78a310132025c04a86030a661eb42ad8a21018a10646a288fb132a24e43318c910dde358247fc78d147a18243c78a31096a1dfc04c80950ffe180c3f98d570dde2c2447d41178132025c38a811689e72c4441584f3104a1f2c2d18a31096a397c31085070132025c02d89e900f2164429a8e650e2a292472c8a3d0f1a39ac2fa87c10faa262c4bc88ff1cb6359a735c78d01320254301855b144231f472dc9af13d213a427380c507de396c5144e598da63962734c86f09cd399e4bc88fe9ccb18843e5867b0852135423086b70f161e343768e6390121dca72fc82516221644343868b147a292436985a31462397625a85351cb30ffc4afcafd09cd24c63a38ce912b513ce52284f30d0e1a2c51e8a490d8a182c41285910fa2262c4bc89310c6e0ffc72844f389e63964404895e9cb320ac726c099012a180a4afca4514921b1c2c887d10ffe20344c68a51145a2584379895f1a9a356451244f380f220ac41284f30f121e1472644f39cb217d42794b2595f618e2279c4f5148a2094415805b0f7a397452486e91cbe1f1c3f988250f8e2c44415805b135e27a42798a31096a398c51e86550cae101c592801907b6083c12b867e9cc7385c5eb8d5689e716442798655147a37bc57d8e169cc325e44984e5f80b61ba403b80790e7619ec27a8b110a0e27a403c842907b6195472b4e5d89ea1ef42998b11104a164472785a30ab628c451084b50fa2262c4bc88ff09d203141a58a289cb7196c592c205164a1e2a72cc6871caf347451e486592f22192725ce4b1335394e40087be9a53202c63d4cb7901631c2599c2dd07752c4651a8e53149a2094267882b0b22168c2a78cb7146214ac2948db9101a04045998a21145a2c443d387911452031419987d5131625e445a83111ae607946948a24962328b44d789e91cae28a41a583190f821f3c3c58b4716220f9c32281db0c55395e06283330faa262c4bc88ff116a0c2c3bd8e558a8613a26d3c6091b4d20be369882f192123964bc88e49ca728d47058825099e20ac299852b01f628842a28e518b4628c2727c099012e1b0c3b887750e2a1a1452286cb147939366df8b469c972cec3314e4981f6288235ac6b506e5391e37c86f3148218845224e458c32390e3ca878a9c8318243698cf49c7f168c4124e3d87fe13ba412c059104a16aa71dc1f10619383615b8b9c9bef10646f3c5110cc636f659d890c9b271e745e3cbc70fc1363652087031489362e3778d8a92ef366c3f04825904a28f47068a391056026404a85910c0636341978d6b14921b4c3e8898b12f224f44bb8a4d0f1e1ffc4068dbd14a228b451a84c70a521f042078c9114821a3c512833d066228846fb8a2892ef20ac04c8e0d012a180c4128a3d0b2236346b58a490da61f444c5897912ee379c51a8daf145a364c51085470f39379e4128a3d1c1a20ac04c80950c0636346b58a490b221b4c6f34e3992f225dc6f14d6b901e20245168a4d066a36bc6b54ddb827228826c6c82b0132383404a8603147220942c88d8d146a376c6dec4bd147a016c40487ff14921bb452886d30b621f444c289951226264c2b487e11a96112c37786f9148a29043e68d889b1b16446c6878f1bb53636263882b0132383404a8603104a28f42c88869149a20243ff880d16ca29245288a2d0a521b4c20787d1131626344bc8961126224f44af894b192236345204db3845619f26c6c4c7147a26bc4f48425081214040548b4700361e2c3e68a450c161bcc5ad86390e9209b40f282dd03c608c451248698b22370a412ce0d1056026404a80590b56180c3c988251c1a01642d58dbd105616446d98a4d10d2363451448698b2220ac4344e378082093a434ce37149a1f742638099012a) (ReplayFast.packedGroup 6 0x2b9c3658ad89df32b9c5758ae11def1bc43544ef595ce3ba456c4ef39cbe1b2c31b4eeb92a62464774c60b0c6d286650c8ae30d962b5275ec02b00520c626dfc6290f1532ee26586270f152cc60d38104943b188c33d40478126011a50cc6c70da62b4a50ac4630d812846313862900352836280818109f52826266878a940b04041934a0187ba37424f8c797002a27c24fec03f007a1a0a4d3c1d9134d27e61ab8a5493eb0d5c52f49f181ae27b618c82a1042127a626484610ae6279e20484fa939711841f649af8d6e0a6436049a7852a083a4d1c1ef16d926563118cba93131ffc77549838f9e36fa4c0c5351661006e4ed801a92df271c4b7496d938625b24b5c9bf12d525a64ef896892cf278c4b3495393ae254a4a6c9bb129924ae4d9892a924f274c4934919939e246248ac9b71229244e4e58912810f26bc043490f935e243a478c9ad11e100e60138038805f269401748c3803a230a4bcc02b1d7925c615c8ee8808f009c0234045804e0112021c08b0062010a043c9a7010d004e009808680230044043400f801e021a00dca15003525be500801a92db27f400d496b93f2006a4b4ca190035259e50e801a92a7284400d494d93ea006a495c9ed0035249e506801a9233282400d491593e2006a489ca050035243e4f4801a91e3279c00d407d80fa006a03dc07b003500fe01f801a807b00f400d40398072006a017c02f0035230e4d1801a80ff01fc00d403b8076006a17ec8c305f9015e4618056800f230c003487b918621ea41bc8c3106d01ce493807291df249c478483f92a620fa410c9531041207e4a9881e903725c440d488392e2220a42ec97110b921564b88854906b25c441a484b9306212a46ac9831299234e4c1891891a3260c477489b9306226a440c9831101214e4c188529087260442148999302226242cc98110b122a64bc88a8919f26244b443d993120f62457c989122922864ca88a090a3265442848ad932a244a148c8cf0521075646781d4814f233c053486b919e21aa439c92b10e505be495816e915724ac487477d92de1df2454c96b0ef922864b3877c90fb25b43be43d991a60f62439c8d507b1214646883d885fb22bc17e484d915a0bf2425c8ab05f9210e45482fc8523228414841d590fa07520b7c87302dd029e42880a680e72134039483f909601ca02bc84300ad20f641e8056904320fc02b40079042001a40fc81f000d206e40d800696bb18a43e68b5c9d371f3474d4e918a763a42459c609116532ee0098cba964f1e345934e8d807e3a32778c33b1b1d36fe26b8dbe9ae70cc46b948138046204a744c6091d113bbe378850a98b3184462c4e8b807e3a2a4b0c69512c139ce3c68e729d0b0d3c7424e7f8f2239fa655c805195532fe3128cbe85c3023c1704b578c422d5a16fc08f05bd06d604681b4836702340d940cb8042032a066c021019907e601181f883eb008c0fa41fb804607ea0fbc02303ed03c601980f081df00cc0774223806a088a112c0350449107e01b841e880700942014b078f962c1a5acc62516b1010e00f8042895b024425640c98042032275ec2951d793ba604b8ee89b73154c6dc4bef8f8a2fba08bc685022d39be3c78e6e978700fc5e14d4d8d1e3532214c03f085110b601f842c885f00fc217442b807e10aa023c039008d2ce63e48b388963026425840df8052037a070c02901c1038e01480e285eb025c17a42f3812e0bca0e2c0950389011601c8044969700fc5a5410580760412203c02d080d039601480e485ef025c17b42178056085a11dc03d04752c4e3e58b12881300b4204440d805a103210ac02b042908460158210842700ac109420f8056083a75fc0291d7d3a063e78e80881700b42054eed8d2a3ab2775c54f0f7e21fe3c18528902718243098615000e07dc409898110fd3ba614982f69dcf117c2c24ee5884e1a0a771c6010bf6070c2ae4ee19ba61f8a76fc45f0d6d3b7625084930ee53b6e3b684950ee93b6632f89969ba31b0435b827d0dd925861b18dd0929725844a54ed78432103c33f4ed5841209aa610c77f184122d64bc88b4928f16c455448479312251a41dc073108e260c41d87d30da21b3c02b4ed3897a2a9a768c6e100c53b3e0b687d4908b21140394ecd888e11241e884029083015c49388409d9716c425e85109d931b1c3e94ec798262422762c40f0a513b0e6a58c33986637ba760c6091555205e40b800691b725c446d48d993062362754c1e51d513afe055817301c53af60ec82149d77103c33d4eb99ba61d2275bceb31a953ad6667879c9d672c544cb49878dde1fea32fc989130e2c1232cc6590f02197a758c7030fc13abe2d687e09d5b1e343e04eab8baa1fea754c21904c13a8e75186629d4f1e3434a87bc9ba31e343de49399ba224e2752c4bd15513a8e3bb85149d431d2474fc7d31d3b304c4ad4c739462270c6394e9b86e605d459148dd9302237274cc7cb0d713a5e30486f90cc93a5611883249d2708dc1964e9188321e746b185169d1f16ec3f24d338c4a34ca5c5c7791c961f8a49ecb8b12793a362148491093e1dba745c3a3169538d61e48e349d131e7c5e086669d0f0c640bf80e09d0b0e64741c0f7064d3a063e48ace96bf2d7c016865a999718246654e7f8d2e351a4b4c9690ef939f6100865698cf319c2224c7f807a)) (q (ReplayFast.packedGroup 6 0x1de418449e98f96132482c85a31fca16244f4858ca19306740e2487d90fa18da863c20b0dc60c640bf806296e31e0c3bf8b710b11431630782f91151430e199831121462c2e0f58b0aa1831f8c10c8e2c9ebb18847ae50bf8db61f4a85ec60f05f2233a85ac6d30c121be485a866321772c5449d50b986960c9285bc037216d42d685a86d31d3d42de58d90aaa16b1be430486d30e8e10c4859cfc10c6d24e649c874897ab0c2c5ea84e8a163177439887faa15f201c62e50ad8c4618944a950ab891242a60ca8afea14f12fc2088514a14b08c41aa8266a14702ec17d830aa1430ccc45a8e6106220c2406080bb0ef20be431c863b0db21b6c1f98b0ca13f202c7de4b198c222c6284ec011002600ea84dc1c3028142662da8c42a12f1c5433e5095805200b428250938a5a424624e8bc2a11f151c29e8ac09f7315547dc508d87de13ea845c09101161122844c5b50fc1421e2d88ab8a10b070c1a78140a1070f6c2035081896e15aa83fc0a901bd41f61778770a0f7216c43b80f1036a047a83cc545018a1ea459ecb3d061541de29b8f72a0eb1bfc708c4151c2141ce0e681f6a0e303140904f21901a3c82488c12310d62442837c78f0f1a2aaa835ca2b20d628ea836c80d174141ae406878d174141a63698746a04312d405f84e32041419e4c288ad0ad141965da8250973f2e7c221506389d61df65ee877c99b30ccc66c5061896a29ba82fc48f09614176280905b87b6102282cc4c90b4613fa427c84f0b79415e1f18497085138560f88e14a0ab2f5427550538fc2352c37c8adaa0a317342e48f6ca09f345c826cc031a9521f659a887ca09700c401a8a0703e2093a824c091011e1d3a823c09501322c4430050458e021f8a821cf8503e228ea820c187036940fe0bc86049c9b0fec21f482b9c9a025404c882b0c0940f626384fe9b23070c2a88d90a07700dc0198514a0731bcc3f1503784a6093c15482e0a06b1844467503380ae23e258bcb171a0940c64cb8d4aa05f14ec052502d86720cc4551502b818a13aa814c6630eee1442813c6d70fa5409614787d2a0471b443e9502181de144a7eac3991fa9407e30a821d0cc9407627d901b87ba102280cc511202f401421f4f7d83ca3df280ac4b709cd402e208900aa0270aac1284fed9fda06ca808c8b50615403e3c684070cb9403619b8cd89c971c3420b8e4b1885402e25f8510a0130b6436b8748a00f242c28c500597462382801c6871d59400636d8b1a9fff01047ff4db781f6154c6db4fff9ed2111c1f8841e9fdf3fbc2c24ffd8dbe19527fdc9a70d7d3fe60638d449fef181c3324ff589ae1e2a7f9cae50c162b5a364c4ab0d921d1a640c21919013fc602084449fdf068c2c64fed907e21e27ebc0411fad3fae11c86829fd3112c35b4fe784660c92635cad118d62b4a7f2c1730156037a7f1c60f0c1a11dc5864fe188ee2c6a7efc40f088d3f760f3830c9fb725ec59d86689fb3133c7a54fd797ee122c22349a38db6268a7eac3971fa728a40078013002225327e8c5331e4d3f3e26385009f9b1be45584f258f1e3c927e5c04102453f260c8818902453f1e2d0882112393f1600889149f8700444b440a58a2e144405280ee9f832bec3e94fbf813a13042894fbd8f1a1a445d84fbb8e062b7a7dcc3510f1e1efa7dbc021003e00040904fb593ee27ec79089ea9f6703ec09e4fb183ce2c327d7c40509f53eb63c686569f57133c2a98f4a9f5312ec05f84e89b2b18246ca4c3f8b7230fa7d3c48b0a212fa62dc8be918853e9631086829f47100458e4fa18c162a327cfca8f0df22a2a7ceca8d0de62a3a7cdc0c302493e661ff84449f2f030c05e8d0507ea205a7cac60f0c1a205a7c9c4b90976205a7c8c3ef0cb53e3e30d86569f1b1e3430c8f2d084a2d7a7c5c4b515853e262a98f229f0f08dc2138f6c9f0b022c04782529f070ffc2738f818eee2dba7bfc2ad056a092a1fac4b907ea139a7bec3ef0cb93dee1ff863e9ef31be454e4f7795aa1bcc5694f75953e1bcc5504f5b86ca3d6a13dc62904f63a627b9c4b50a253dc625a88a89edf031c1854f6d8026003c01e4f6b808209427b4c04108913d9e30c86850cad3d460f886091b521c3c7a84f6583e218fa7b1c4991cb53d86150820e9ebf1bbc7574f5d8e2a19ea7adc5530f7d1386186877709c218ea7acc12110d6250a5e6cbcd06193d5e3438cb49eab12e425d88149ea72a6c3438a9c898b131440d4f518c762bfc23a8b1a9e9f28fc5058b1c9e9b131c2a68f4b81f614aa7a4c4c3119d3d1e10f821d16013d165e3879e9e870fbc7a0c65b0caa0a8c1074f3f85ba0ed279ec0fb064d3cee12982510392089279cc49b08c531a663489729e6f0fbc0f28cb49e6b129421f4f33971a1f82798c6910cad3cbe24f84289e5b1864343867a9e57186432a4f298d161ef2793c7bf06a20d5c52b4f258ab23c8e1ab87be9e431e3c2ac8f20947328e4009800f0022244a790c3650f7d3c7e1ab87bc9e3b08641284f1b8802139a78cc11115fd3c5e25e85129e2b3c5419f833514d53c56536833915013c4e13b86bc9e2317742ef80129e1f3bf41f3852c9e1b0a1474d4f0b982a33c2784c1a302bd3c1e1a1804104a53c1616282c903c53c0e11a86829e030a1476886b89dff3b4435b4efd807e00ec2964d258c22349277acef51df7) (ReplayFast.packedGroup 6 0x6c3ce897b1c422cec8f991f123fa271c20c8eef12a6186c32e86c3069a009c01591f704c208648fc8668a3fb15248c451f180160034004914b12d60d348c5892722e21e744b98ba30f36270c8fe8e0123e247ee07d8c8ea3e30034004800b2316249c8a5896b069a45c48f8894d23fe006c3ce897b1c4247cc4e18b3b12ea2f4c49580c5067647ea700c9c30052009c4e3855d096a10640e18e010a2947f60058009001a462c493914b12d645c43ce897317460d34014802723fa26cc890813d138e039c900c4b51c1147f6005800d0012452c4b591ff23fa006a8ffc34d0d2644f28fec00b001a00248a5896b22e247c44a6918b124e1ea44bd8b3b1c4225d45e9833b018a0d348f991fba3f244141a68027005647dc13082190cca438c3348777086213aa8fcc00d0016002437786f10df2254c4f188070f8a360a8fbc2cf04b61d2465e86f923eb0e6c4f151f3801a0024005918b124e00b4013802b0cb2196c13586c30c360b3c4eb86f10e9145c61a6800d0016002429991eb224246248b851eb8a66271c29f91951365452e0058009001a47c44a6833523d614cc0168029005647cc349865b0f12452a8f9c00b001200348f8894d066a006c88291dea3e300a401591ef868e0c628f6c887044547ae00680090016335c361918f220a006a8f4c2b323d147260e891c8a3d30aa41da518b805a00ac8c551e788924796222847d0959478e1f88b0ca3c30ffc67a877709d547768828cd68d671f24396872f0d66021a882c00d001600248824df98f920034005800923ba37e43fd85910b2a1cb4397891322f2021a882c6c70da644144a9861b139d477e667879ea3bb003400580090b8a474a8a1c5cf2285046e4d689a5003a199c332848b15fe2c6c2008bb90c6e07a423b8f9309ce046c27651db8d221eea8ecc00d0012002c63d89271f9e475e20c89c6a3ab1e7c4b451d3922647462ca87d4a39f12dc2ca84e8a39b1bbc34051cb83da0c228e4c1c906110a2e14583b4814f02fc05351c785060dca8e2c4890cc5455e3989156a387304446351c185821ae28dfc283074e0dca8dec5910bfd373e2ca85b11b9d46ee4d689a5003a3ec60f68fb0a373200c3f94c4f989e1e828dbc5b9082a14428dacd6319b93f8e4d689a5003a354431f8fe30c7546ce1b391b18d1e1f0284ac02d005242528d7c02d0052152426384fca35b1704298840f1f3146ae3f28c49109d46a602f805d0705329e653830a9f9f152c7e74cfd818a14e467e8cf89f9f00b4014878f1f9d38f62a18e3ca34f26cc8c3c55b230d41560f89054a34b1a5c89e51a3858219f2775c9cf001a002c00489d70d963baa8d0c15b18da16228cfc79f12ea304c88d519d8e1221128cdc6d91eca466623987d0a32f12ac58e519586c2426a8c9c7a12323358c28a518f805a00ac3498658a31b1324281518b8d1232d28c4c4c71ced461e1b2909aa1db003400580090a9e156c4e390ed125546162ce87d0a2e345c44e151838a6600b4014800d001600242c884e312da425684a878309f9426e0148027213546062ad909a88ab1b4c66b43c187a611521dfc029004e0f041df8136a2ff1e1c3f9517d8f921fea8bdc42b0a611ace0ad858b0d660dca1cfc39f0ba245aa8bcc15b0b1145de59d8ca8a2eb1e7c8b9c8a112e545c62a2892a9d7b3af44dd516f8e8e1e7421b8662a2db1f241ca516b900e1fda8b4c5490a51459e1ba89baa277039c07d913aa2cb25fc8b1c82d07694586236846f1aa1129e4d689a5003a06cc43a8877108a129c58d515f876e05ac0b48d44a2bb0b6c1da50758b7241d28adc5c50fed456635c8952a2af1ccc0435155845a0e5c1955105805a00ac882515385061ae28a8c777135a269400e859d0b3e137431b863b0db607a468f514f8d86335a8a6c02d005214cc8a5c5010a82270a8a4c7a112d1451e19a8c1aa27b009c015913ca28b15043d04d3d83e234f43cf51438ba2021a8a0c54112d144fe890896ea27b0bc4135513ba0ee271a89cc7250e46021a89bc589122544d62a79133901a31c2898c60d0c1e2052897c05f004e00ac896c26704d60aec17b505587fe2dbc186877720a9369e006800b00121a2c34b89271b4e2452895ccfd09dd44a6006800b001220343ff8809137e278c00d90b50da61f4c4e9898b0d1e449e86b8914a24b1be475051239c82249a890c029004e3eca876c3ff21d9447e30087b30bf9447618588b521dd36563488d95139d446e36187d2a2331674586511783e20b7486788c9076944561ff81f11611444e2148682a223199c0758f46a21f1b4c00d4d95801a002c004868b0d2e249c6ca8914a21b031c885c40122130fe458651078da6273a882c6c30da619744e7510391422612880c6111bcd43fe24c858c837300a401381b901ee04da81ec5492079383e0f98e0ea1fb1b8c03150fb80c21baa87cc5151b7b36f433350f7883201043338baf975e111a87ac41b083a2c02879c37321cf0a84873502b896a14e481550f182aa1632877c98b0fa543b625a8539018a33f427550eb897a22a2874c5910fb5439e0ba8382a1cb0a5c1b950e38e8e43865de879ea1bf1e3c28250dd855e073c13750db8f2a082c32b50d985ba1d3a86bc33103e2433a846c6070f12423431b50d59ab2434e497895aa1a306c41de50cf9cc222d4866c6392197)))) (q (q (q (ReplayFast.packedGroup 6 0x3400580090f1a25a43c989c30f2a25343cf897517a6304c8ac80fb125603142a291cf1226175463686b3917e44143bf87fb0f0600342c2849b0d6611928acc00d0016002445f878d12d24414192832f22b2249c19680e70f26270c4e384b50a6e457e20c9192a26f00340058009117e1e344b48793138614dc3ca894d0f061dfc07b819f1256031467c91cf0b2244da8acc8bf220a0c94197832d01ce003400580090f1a25a43c989c30f2a1dfc3c09159138e12d429b91dd232625cc2078ba30cfe1a0c7b9868922ae16b407b87f7100e0da28acc8bf220a0cb43bf87810206455c34185270ff544161c2800d0016002445f878d12d2129c00d8795129a44141c789bf066a456448a82dd22ca1e7a8acc05f229a009c015912f063609928a6c2bd05ed44161c2800d00160024882838f12d54416006800b001222fc3c68969094e006c3c989c30f2a253419a879f12ea25fc5e98c6f105a0ed41db82dd05b606b44db8689124e45344b79159125641e485181b105f21dec45f87931386002c004800d0f2a2534062878d12d215044d689a5003a3bc488284eaa2b300a401380fb22b14536006800b001222fc3c689690f26270c2a084a700361e544a68335076a0b744db83b7035a0b6c0148027096a457c20c919301ce45344d9915986a604da8a6c8bf0f26270c25a800d001600243c689690a821e544a68335135a269400e80c520f233e407484eb05f244162ce91e2894f22fc3c989c3001a002c004878d12d21e544d6801d220a249c8fe914d138e12d429b87a112ea25ec4b9897f17a6304c4738b3b174620b48ff89bf2236463c48a841919ba464c0c980e722b20cb4194838506d20ed41db915f020e0b5c16884a7036610fc43b83fb1635456600680090016249c3bf8781043208ec1648667058218448ac52038ff61d643fb51ff871e0034004800b220a249c45f878d12d247fc48a8793138645344e3853723fa1e844bd8b3b12ea31bc25a8795129a10648c980e7064e0cb41a782191256199c3bc900ca29b45348fec00d0016002445f878d12d21e544a68335067225ac8ff89b6a3ab03148e751bb869e47ea8a6d1d5001a002400588bf0f26270c3ca894d229a25d45e98c1318de446c8c789150fa61f5423b859f0b2a244c8f8892b018a403485183110ef646ec1f884eaa3e303ec2a88af6a3ab22fc3c989c3001a002c004878d22814536006800b001222fc3c691d4a20b22fc3c989c3001a002c004878d12d21e544a6802d00561a1432c86c3229a26fc19a9104a3bb14dc3d0514d8016002400688bf0f2a25343c6896923fe245419c86850012002c00688bf005600b432c86c30f26270c3c68969220b150466b4fbd838a180a76ec2c7047504be097854f020922fe0058009001a22fc4ef805f005a00ac76e89e31f7a006c90191050d2a1a1c48a89270df248244b58351071e0c9410c823b010a0b2416091dd0cba1ba48a68e310d820dcc2c18462a3bb181c85d86649f7b22fc4ef920700be017484f83829dbb22fc4ef805f005a00ac8f889db0ffa3ef434887bd0cb632d41aa878523ba0eac1d682f3010e44e476e8b48a3e30e940068009001622fc4ef874124061a1c49391fd122a4414016802b23e219743c2861b13ae1bc4904896b06a2200419287f524170b2411d520985ba3a82903c029005648161a58318a3e3480c34391fd00be002432086e90f8a1e2c8f88325065a0d5c3da87f70a462cc28f8c7c5001a002c11d808505920b043fd91f10d81480e02f802d0056196432d861b0dd147f61aa8ea70d2a47e6400912ea3ef1f4c8f9cc13118d47c62be8462a33f12cc341832d081e14948a5c0e70a2a271a45fc02d005622fc4e986190cba1b0c006800b0012452c48a8ebd23bd453602f87cd0dd1438e10c832c917f452c3cd802d005619848a688bf0d861a8432c48bf801a002c004914b122a3af43cf897f105a25ec71090e3137e453400d82dd135a26943a483bd076a1be437d86fd031220fc1c6c8bf07194536006800b0012452c48a8ebd005a00ac8a6919f0cb945363c4914d0c36275c3c4860721c626fc330800d001600248a589151d7a26b44d2802d005200743d2897512f625cc6098b3b178a47c44f187030fc61f846718389070e12244228cd70faa1b4436785911a0a140c2cf89c2a3e30e9440191dd8f0a002c3fa87f722721c940d3918b84760cb28c1c325065a03ec1b45171874a278a871c00d001600248a589151d7a1e7c4bd897312fa2cec5e28c632306438c8c586070f12198c332841912de45c41c2839b0fc6278a8b8c219001600240069171129a00b40148325065a0d3c073892b00820484062896d0a9214028c5c00d001600248a589151d7a460c016802b23b9438e87189db2306002c004800d2296245475e802d0056462c8eed14f0cb9462e37787850c36275c38189e3100a360a8c1d1830a76271a8c1c5332312270c2a289b3069e4482871d1f92316003400580092296245475e9171129a1e7c4bd8b3b1c4225d46378c13005a00ac87186690cc6181c3bc865d0d861d2411f87d123060c32871d18b086e438a8c5c00d001600248a589151d7a4772871c00d001600248a589151d7a44148715171805200ac1a283189d7b0cbc19c8ebca29700b4006800b001200ac8c58927229625ac1a6917123fe) (ReplayFast.packedGroup 6 0x47d64d689a5003a12f48ca859b236e0e1c8d3c389163946562d887e4a25f0e1419349899bf246a20dcc00d0016002419781b912da26244b48df9129a44bc19a89bea25f0024006800b037225b44c48969065e37e44a68339136e0cec4d98557232937e6014802b0f2e0c624c4c32f001a002c00491d3129a096c4958337066626dc4b588bf234a249c00d8fb9077f129c4e78801216a278a12dc029004e3c942ac81410bf242520dcc1b9131631443ce89df04b644bc197800d001600248fa89b7117e37e4493425b80160024006832f0372262c628879d13be474c4a68d991216129c4e7892b066e0ccc4db896b117e469412d89270036483c4f141b9865e129c4e7800d001600241df89df23a625340dc893b1312278c8d3892b066e0ccc4db896b117e4694493801b241f3a5c903c21924030e3c19251a7837224241df89df234e44be1c7912ea3f3154c890512f80160024006832f23a625340148027137e0cc489789b6a34f002c004800d065e474c4a6832701ce03ec4e39187137e0cc44db88bf2402249a4c4c00b0012003419783bf13be474c4a68989137e0cc419989b7136622fc4938df90052009c897d20f00be009c015826104ce1a5c8a64df9894e273c3048327064a039c07d8219138e12d4602c41921f126260dc8909077e277c8c3825b865e0e6c19283271002002c004800d23a625344958337136e08b4903825b079a066408280870bba262424f87f88373002c004800d065e0efc4ef91d3129a44bc4f18c0512d60e6c4008327037224ac19b89b71bf230848d381a70fed06e6197800b001a0024602896b07360c94400892f23a6253425389cf0372469c48a81f122ae1fd43e289d70c162dba8abc00b22ae482a8d3c32f001600340048c0512d60e6c19288011bf2308411687f70fea12840434c0580160024006832f23a625341988333136e26cc6fc91f9180944be0058009001a0cbc1df89df23a625340148027005644bc8d389bf06620ccc4db89b31bf2099c907c3210ab604f28d3c38f225f002c004800d065e0efc4ef91d3129a44bc8d38914a25f0efc4ef832f064a0c9c25389cf001a002c0048e951bf208b4493912f241b42d400d512f80160024006832f23a6253425389cf227a26fc199912f13661e043bf80f7010e1f4c3ea86c30d9616544a9891308be1c6435b5207865e0c9c0739207138e47e47b987bd0b5a1dfc3fb51f98ffa47e2903c32f064a08b4193800b001200348e9894d01f6040c4958087066617744b5880118421fda8fac32f0016002400691d3129a469e1988337234e25aa8e9c02900561e4418c512f90121ef2852c0270056099c10c84a7139e00340058009003644bc74b91f49bf3129c4e7800d0012002c45f8927125e1a5c720801a917f009c01588378d1e42921dfc79d12ea24bc4b98ba30f36136c197800d001600246fc89db077e249c41b88bf12d520de25389cf0c1225ec59d88e7065e00a40158335067e0d044dd89b306321e0c67a83ff0db24414331843f088a12042568043106e23e2882c00d00160024207841912de3af607d85510a590efe197802700560efc4df833f136e1a341188266877f0cbc88283970732021c38f83bf136e1a3489e43bf872e0e64043832f1d7a0d0c3c089b3237a0c841df5105865e00340058009240d37e65d1832f001a002c00487411bf2274c88291d3240f3a5448a833922cd474e3a0838f220946f6194868301ce103c21389c7226f12d428a5105865e017c013802b137e0cfc4db8e0184623a548a682609bf3129c4e7832f005200340058009005638044df833513760c643c18cf1216a254c4f183a51bf138063cd84db065e00340058009117f1acc495833b22cd1ace0138d911c02426a253c00d0016002445f87950f1a1e4c4a689691386441489b84a7065e0cd419c833b064e25ac4db89b301ce03ec11889c723d6249c25a879d12e62e8c70444a7801a002c00488bf0f1a25a43c989c3004e129c2a28537136625bc6c891bd137d129e006800b001222fc3c689690f26270c3d089751826474c0058009001a22fc3c0877f0f061e344b486b30f4225d460984a723ff117c3d0897518261f5466b85910d8645e62c28bcb89421ada253c00d00160024253801b1d92275a359c8bf001a002c004878d12d2129c00d87a112ea304c35989e3204e25cc5e2897b167644dc10c8793138626b44d2801d0faa167c2ce8b1b22f2021c1538239124e1be45e5866921561f828bcc009001a002c45f87931386165448985910f061dfc2e391788d67002c0068009117e1e344b487a112ea304c35987d4a37b22fc3ca805f00ba45961d78382a2b31cb42ec87fa8d6722fc3c989c30012002c00685910b2a244c2e286b2a26f4414006800b001222fc3c68969094e1e4c4e1832d064a039c197915922ca271c29b91dd12ea25cc5e98c1317463dcc2d69137020a0d3c099812d102246f43ea51658012002c00688bf22b2278c8828325065e0cb4073878d12d2129c00d879313861e544a6862d135a007407d892b018a15143d0897512e625f46098c6f178a318c813811f22ca167c2ce883d1636220c43b918f036a0ebc83c918323fb0c4417c823d03ed463e0c4818b0fc9459645f800d001600243c68969220a0c9419787931386151460d5159917e4414192832f065a)) (q (ReplayFast.packedGroup 6 0x340058009077e25a43d28975125e0fd422a832701ce03ec49588bf13c642bc3e28eea917f141c1fa83af117e459a6d3c2c9238122fe25389cf07fe06e43d2897d18c625cc5e2897517a624bc4d6801d018a478427784eb023e11dc3bb84bb231e05ac5b7907b03e62c6a22ac38f07e900ae0dc800d001600241df89690f4a25d4609802b0a9210d6636909480570fd40158557213500ae006800b00120efc4b489c7037200ac3d28973174625d460984a707ea10d422a80e7020a2cc4190819f1b4e278c610891318da22fa6d3c7c90fee1fec40286730d31308625e8e00917f00b401484c9198e1dfc2814455991e0fd21dfc02b07ea06e41df443580120c94194839902090efe25389cf0016002400691d3129a461c406892b1f72270c1ff80c5077e24d449b8bdd117613bc275859109661dec25b84b5061a244c4b781f10b82153c4db85290bf622fc248842a877f0034004800b230e24ac8e9894d101a3ee44e180c5094e273c1ff8da7003604bc4db88bf224504be0f890550ef22dba015c3f50372129c4e7800d0016002421a89df23a625340158915025e202c3e187bd0f1e270c1ff91870a9e24ac4e380c5096a13ac5e9888f11c6240459a9150825f0024005800d07ea00ac02f801b077e274c1c78c8f064a08e417a880d00121f0c1e68199025d0efe00584a7139e19841df90b513c60e3c69a920b064900ae25389cf004e00340058009005622fc8d2826b124e006c16783bf0f7a30843c789c30da642d472089e3125e0e6c4ad8db0886b0fd40dc84a7139e009c006800b001200ac3d2897b167610d44db8267045a08c489e8219124e006c74b8e890c1242944f184190cca0c9c4b786ef0de2040c4a980870f8a17743fd443587ea459c22a81b9094e273c3d2897b11ce30ac4ba8c6f125e0fd40f89151219a129c4e781f10d8610d44c451718e061f8a21ac009001a002c25389cf07fe25b48b88927071e0c9410c8e89086a093a8b8c00d0e2a18847ae867d0432092c12782cf00823a344d991218a9a44828a8c4a7139e07c4006800b00123d9431d8bb90d86181c30589d312a61c547ae867d081e086421f824b22871294167876ea20f0fcc306863a9b2b269400e82fb05f2205222ac00d0016002400d81b90f4a25d460987d3094e441a1fac1b9094e273c006800b001236544b483f508aa006a89dc3a30742021a882c21904cd430e2078e889c0316c428949d7895e1daa1fac00d001600246ca8969094e273c0dc83f519ae262636589d687eb00a4015805f00ba0e0c18c87810efe1e0c3a083f5001a002c0048d9512d2129c4e78989138606e44d68027003a00ac1ff87a512ea25ec4b98c1311ce2f1434d87d30db61f542c885950b3e244c02b8e0123fe23e44f18843089210fc2078f5d124e1064882896f1256170402085890a6226dc0cf8267045a021a421cbf709590fd6006800b001236544b484a7139e26244e181b9135a2694014801d00561e944ba892f17a6304c1fa89bb06321e043bf878319e2254c34d88430fa61f5436186d30db616542cf89db122634148ff83ff16de1ddc307860d0c1213ac40a89d3017a1c544d986b906d60a0c19380f7010d38064019142908700340058009037236544b487a512ea304c015802907ea26ec25389cf063233c44a987830efe1e044c489c3094e273c0dc87a512ea304c34d897b16762f4c4978973135a2694006800b003a00241ff87d30d861b4c31889db0faa16442ca859f12261b6c682884309d6454425a8f55136e25bc0e4868d0b82249c2c4866506de1bbc74c484389be228405081cb10851a6e36c918487eb06e4006800b001236544b487a512f6239c4ba8c6f17a624bc25389cf1312270c4d2801d0d36276c58b89b70d1a249c1ff86090c6e2dbc14781eb1c0202fc06280c7218611c423b83f508922054876c8310085430e4d689a5003a2c6c6828833102a010c20984449c0331bc5e989ad134a007427584ef0ef63d5423b8f6f1a092c5e25389cf03e226b44d2801d07fe2dbc7c18f650eee1de4307860d08ee13ac7b791cb162d1a6e0dc800d001600246ca89690f4a25cc5d1897b185625d449784a7139e26244e189bf0e82380448a869b03e20b7470a824b12a60864310832507460e840438729237938063a081b9001a002c0048d9512d21e944b98ba312f62cec4c489c31c02249c8618327064a129c4e78609001a002c0048219045a199474b86ef0de2278c4a987c50ff616b40d3913b010e177459850c3801a002400587411c02249c4bd8b3b094e273c02f80270056453413082191d2e45c2700c05f004e00ac7004d958016002400691d3129a26fc90889e31b2a2024909801a9b2b06e44df8989138648444f1800b001200348e9894d094e273c4d689a5003a0ffc6ca90ed0ab6153c3bd892b138e031427588fb120224147338ba311ce22ec4c591b70faa2c1485f859d0b3e015c86188f90822452e256843e9b2b129c4e783ff0016002400691d3129a00a401387c30f7e1e0c90989db1b4e3654345892d126a1dec4938ba317ba13ac06289b323f204f4882914aa427129c4e7800d0016002485a86d3160a274c4c588bf224d48463ff9143874a1f2469a83250fee0b248a151298f1e002c004800d1bf2253425389cf0aaa44a43e0512f81ce44ba907c3a51a69) (ReplayFast.packedGroup 6 0x245404389bf0c1200ac0dc892b1dd60d2c4b4879d12ea25ec4b9892f17a630ac59d8ba3171e11ac74b8665023603ac0748fe310e607a4127824b02123e8c2cf8d449fc71bbc38786fd13c6276c3e385c52371046e25389cf0372021c4df800d0016002448a802b1dd60d2c4b4879d12f630ac2af892b1d2e41ec1fa89c70c122cec33286ef08d612d44b98ba3171e25fc416897d18c625d45e9892f1ee616b48008fe30362046c38786fd13c6276c3e391b8a0f70b5c0f7824a9fc70fd44e384a7139e00340058009122a021c4df81b9135a269400e811f0246030c05e8fa30776092c15b81e921e93e8e25389cf135a269400e82d705a2091c7d18fe2a00306bc0ca83b69d2f11ac1fa89c7096a129c4e7800d0016002448a86090f3a25ec59d897317462e3c4bf882d12fa318c615897517a624bc04389bf0372087c10e88731ee63a5c0d78195024609141dd4e97843e087443984b5094e273c4d689a5003a2bfc87a80bd09d6415408f8401048206c48008b6c90e726b44d2801d1d2d11ae1fa89c7096a129c4e7800d0016002448a86090f3a25ec59d897317462e3c4ba892f12fa06e44d689a5003a1454744866301d603a410f8f4715fe0fe443988d10c6e11ac3538458a0ab129c4e784b509d60fe430489ad134a0074090812501d603a40d88f47049e09440f782d102353bae0068009001624ac6d8c3f5138e24540dc84a7139e25340628bad11c635d620c8b1787fe3fc24c4c5a3212a35d42aa85570f2e0da21fac087005606e40168029001a002c00483f5099e17048f88b17131225b43cb8c298b46140a4c4c4a7139e00340058009005606e404383f5099e17048f88b17069625a43ce897b11ce24ac48a8989008246b24c4c4a7139e00340058009005606e404383f5099e26244f185c123e22c5c1a589690f3a25f46318973178a25ec4738975125e42d449589150c1226b400e80e707fe2dbc0208cf51ed20a3c09086d91086030c8194b17801a0024005892b122a25341b48fcf0a9e270c29580c501ce2eb44318d3093130fd43e7800d0016002448a8661074a175477587f70ff61bbc89c801b010e26fc25389cf001a002c00487ff12d21e74369897b1c4235621fac009001a002c48984a7139e24540438609005606e402f8db1070a0e9489d83a113c611e417983f5129a07c458b8b6d1a7a24dc4ef88bb13112c5e0058009001a253448a802b03721b0c58b83571f9e24ac4e180c5175a265c3f186ef0df2276c4048c28975b129c4e781f117592c5e0058009001a253448a8087005606e44b483690f3a25d44b9892f17a631bc5e287e50b5a3d3458b89c287eb00ac25389cf135a2694006800b003a00241a589690f3a25d44b98c13178a1f943f185b70e1e21141fa86db0db234147e5c59b0fa936c6004805d0cc23bac0af800d0016244c01581b91f9625346d888b918de2f744ba87a513be0d5c7e7892b23aa270a7e5c009001a002c489802b069625a43ce897518263f2a6d8c00d0016002448a802b0372129c4e782ff03e236c44c4c3571f9e26244954db1810e19840dc800b230608ec1608db106e53f2e3ea85910b2a46bc4b64eeb80160204081918a9b63129c4e7800d001600244b48609129a245469e84a7139e003400580090d961f344a94989938622fe0628310810f0024006800b037200ac1a2894d069a245425389cf06a225a43048d3d1312278c3618661216a1b2c4ed89531dd622fc004800d001600ac1a6838f1b6225bc330823b010e3d46081832c917f0d341a884a70e360ba434f876c810f0024006800b00560d144a6834d122a129c4e7835112d21e744ba8c6f03720e3c3048d3d125e25ec59d898913c60ebc1a7892b12fa318c4b98bc51826198411d8087065a11e407388bf231e3f2a775c3c90055262677584a7139e1f144c44eeb8736129c4e7800d0016002436986cb13b6254c40287170fe936c625389cf001a002c004802b06a225a43048345129a06e41a689151a7a07c43ce897512e62e8c4bd8b3b18560d3c49585071b62278c7a88eeb12253d461cd84a7139e003400580090f8e3d442ed87f7100a443a7a8c39b001a002c0048915094e273c3048105065a08648ab866504961fd43a2880513b53bae1cd84a7139e182425e90bd119e0bec3e48f510a2603ac7754f51873616b48b54eeb8cc226b44d2800b003a144c28880e721ea0cb4153823a9d2f03ac700c0e921e936c6006800b001200ac1a889690f3a25cc5e283af068a0d3c495834d037225d422a8db1125e25ec59d8c6f182622fc0758e909b630034005800900560d444b4879d12e62f144bd8b3b12ea31bc609892f068a06e41a6834f12560ebc2dc85bb117f129c4e7800d00160024304894d122a26b44d28da7117e19943f1821f1039369e25390bf139d22fe4d689a5094e273c0f8801d1ea21ace060831088ab16e462143f58372335a1dfcda7047500ae01589c3001a002c00483bf12d206e43d28455138e25cc5d183f5117e1acc4e9800b001200341fa896906ea129c4e781b90f4a25d45e983ff096a13ac0058009001a253405f8d5102da304c49783f50fa60e3c74a86db122a07c47f148bf8056270c25389cf07fe00340058009077e25a40dc87a512ea2f4c22a89c7096a13ac1fa892b018a459a22ac4a7139e00ac4e183ff0372))) (q (q (ReplayFast.packedGroup 6 0x3bf201fc009007d27f600489fc9617002478749e380122d824efc0091d35276e0048ed093a7002474349cf80122d8a4e3c009164d018e00480629387002459149bf813202546a949bb82fe13fa4dbc5b10fc126ce41683bc935b1bbc34149a58da62db2489c0091225262623f90a892271bbc37c89fd124d096e2dd83890fd1091620083f91615090628a84890a2506e610f8f7f0cc900b60f781e9161900a61a6838f1d29009e0f582f90619007663a84ea801b031408d400b86aa1a5c3e14009801a002c004801d0a6600b44dd802706960d244b4892b0a8a14fc4b6896f0f2e4622013c02d137600742998029004e0034005800923a637e44b489c30a8a14dc4d98fb312dd00b600e802d065e06e44ef82451366096c1204245848a271c0dc89df001a002c00483330a7225ac4b684a7901a3ee2122c1b913be0cbc7e782418482270a0dcc32f0a6600a4013800d0016002419a8339067625ac4db89b31f6647aa016c01d001a002c004802d228200b400e81b9048314cc006800b0012150c29a913f136506e6016801d001a002c00483570a8624aa016c4a7139e0074299800d001600244b690950b2200b43e8898b0372277c120835106aa449c4df42418f1e44a43df41b98012002c006801d12da14cc84a85911b8e00b600e8009001a002c4b68533094e273c36989db005a07c44db805d12d214ec2a3896f13660d4c890405d8d2e1e3c5be402d8012002c006802d12a606e44f1805d12d20024006800b12da00742998869212906e625389cf0da6276c38b810d874a200c69a405d803a14cc004800d001625b484a8591094e273c7e7878f138e39dc25984c9122616c436987d513b6262c40488b512163c8c8ec83111256043428c402d894e1b2c4e7402b8f9a18843959152803b00ac00e89b306920d3c8d4401d8012002c0068241037200ac02e89bb069625a425389cf068e24543d2897f105a25ec473897518260d144df89ad003a091401690d10fa61b4c36c863516361d5e47b862f808247947b4402d801a002c004802b00ba26ec0dc834b12d21e944ba8c130fa600b44e9800d00160024015805d13760d144df81b9069625a425389cf068e24543d28975182633c44a982dd13b61c5412282470c4225ec47386c30db218d47b4844508fa103c341831b0eae25b43e6862f0d6d1d5e25389cf0db209040dc800d00160024015805d13760d2c4b487a512ea304c4d6801d0faa167c81984ac8c5f00b44e9800d00160024015805d13760d144df81b9069625a425389cf0f4a25d46098cf112a61884120897317462f143cb878b098e13244e3891308c612643ea87fb23ea278a122c02d13a600340058009005601744dd81b9069625a425389cf068e24543d28975182633c44a9862112e62e8c4bd8c2b125e1f4c36186d313b61c54122863b07fe01044b6824f0f2e08643e6878b0d720dac8cf4245837200b44e9800d00160024015805d13760d2c4b48347122a129c4e787a512f630ac4ba8c1319e2254c31087d30da6276c38a8f0711ce18bc71b8219048a30943414241837200340058009005601744dd834b12d2129c4e787a512ea304c85f405d848201744c58da680bb00ac0dc800d00160024628805d12d60d448a4424180ba0902235c19f020910d62d88d4a80bf1d5c300405d80be017417f916487eb1a3464642418012003400584a7139e00ac0dc89ad003a25ac1a8834d12d224540f887a512ea24bc6378311061203043bc86390c7611d468291071b29046e1ff8bd9025d021e0f98310805b021c015802d068e46a2016c087137e00ac25389cf135a2694006800b003a002448a802d06960d5c4a6892b03e209044b68555212a164408d4241801a0024005802b005a0d5c495834b1b6100b6006800b00120904016892a84830034005800912d21e744ba8c13125e11ac21a896c805b0034005800912d20fd44e38087137e09040d781b1083200b425984a7139e00340058009122a18241fa89c70f3a25ec59d897317462e3c4bf882d12ea24bc04389bf037226b44d2801d1d12145410c821f01ce03a457f832d1e8e0e141da82d7047e2c6c1fb8bb8848300b404384a7139e0034005800912d21e744bf882d12e62e8c25983f5138e26fc0dc83b7070a0904744851510e708642c9c0e7065909061fa91d6823742844d4402d810e00ac006800b0012046c489824112da164c4b4879d12ea304c0168369086b155c21a402d805a00a43cb8c6d0a05164e2aa878f1ced090625389cf001a002c0048915005606e42c98241126e2cd445d897b0f4a277c1a58357129a24ac0f888be8b2700ac0dc800d001600244478c2b12f61e944ef834b06ae253449580c51759090625389cf07ea271c25e800d0016002448a8087137e182401581b908d624ac4c481f103d226ec1a589690f3a25d44bd897312fa25fc5e98b3b1746318c4168b8f10e609047448665239e26b44d2801d017a43d416882b704a204641dd4241894e273c0f481ef135a269400e821f04822bfc422905501863e5c2c98b1a9313129c4e7860916dd21ce07585b31ee511ae25389cf001a002c00489150c1200ac1a48d011299046e25389cf001a002c0048915010e182401589891386046c1ab834912d225343ce81f112ea24bc5b7411b87ea271c25a84a7139e157c006800b0012) (ReplayFast.packedGroup 6 0x30ac4738ba3021628c43f287e1056e0644637807700ea01e45a38fd31a7e120437f843f14920fbc34684fd144a02dc71d4d3f93ca02244d58aff1092205c42e81eb205e18ec19d83ef004e02dc27e484d8646290451e8de312e62f146b38dfd12ea21345e38ba30fca1f8415b86ef032231bc4f2808900ee01d44d58079236e1444424840f08222d1c3418fd3046242f4512881b067207c404e82fb06192d1e1918a41147a378c4b98bc51ace37f44ba8bc717a625ec61588e71746042c51887e5070a25f463180e7065a0c9c5fa821904620cbc1a48a2d144a28846b4804104a202dc1d981248217039c04a8093096a0ffc8db84e709d6356c05b816d145204e4510810b01d60424224846f13ca02244d587e50fc20e1415b832d17ea2bfc10c8231145a2c6c83d8a24909b2f1c0738323148227944d586070f021e2430c8623168e28f46b38409013637f427d8de3146225d44b984b507fe24bc5e98ba30a22233c6ad863b0822072c40f884c9a072f1c07383231482026404b8d3f0f4225d44b9892f178a340c30387810f12188430c8623148a28f46b384091bfa13ec3f08d4b14621bbc52490fd19e9340e1918a41178e039c69f87a112e62f145d1897b11ce30ac4ba8c6f17a6141c04a809300ee01d402c80791bb628f46b38dfd1bfe28c43f086ef0cf6103c2148511002e132c1ed877b09f613f43cb80b701be3f4c09f830d214a07c46814ebb8b1a0dbc35f4dff81ce279404a8093011226ac25a83ff0a22139c275840f082202dc0b68fbf02722884084844908de19fc10c8231144a00b41274ddb864629045e380e71a7e1e844b98bc51746376c6fe87e10dde453c6fe850700f237fc3c98655080a10a433d4dff946212d475d85109bb70c8c5208bc701ce34fc6ff4d5b812a024c25a84eb016e03146ed4d3f812a024c69f4bc78f3a356c4ba8bc71c4b304c8884d5ba18e28c46ad83230f3a1bbc25a8a4112e62e8c28985151bfa103c7128d66a18f38fc86350fd8d861dba863cd5b0646290403b807500f237f489085131842145c25987770ef628e42078de3178e1bbc8e682310cf6289430c90c69ab743f46ad912714621e4c71f84fb1bfa12cc8915127896a1e744ba897318262e8c289911198da37f26adc3ef2222449c5188e1f0f3a16444b98dfd1ab5449e8888e3f1bfa448e2899121915625f46f1511180ee01d403c84b5097a28c451c91110b4637f2888c3231482378c4be8c6312e62f1487e84b51462101403a807700f212f451c864f0c961a1452486890c322f1c6a586ef148a3a6482c8a25016e444451083431a61444606990ff850a243a87ec323148201dc03a80791ace37f46f18bc712e61bbc5d185170a26308483b840f09661ddc3bd8a391462431c512868d1492391c866c2310d05431e51e8de31ace25d4637892f00ee01d403c90c709f613f43cb80b71fa638ee19c8e3aa18f28f41f784090c760f840f88a290f2e382e3e7878a9aef0cbc1a18d769bfb026404a85ad0bf934fe197813f1a7e2882191ce0b1bc625ec4b98b3b0a760c8c5d18bc513ca026404b80891356106466e85170c2e1ddc26084bf0dde1be4381870d0fca199c5248a4503221b7c7a38dfd0edd382e03a807700f216c451c80950b5a02642fe85a3146214dc7054323947a0c8c41550af83223a42700c4b519b935a63cb862d1ad228848578e011c7e13fa700c9e5011201dc03a89ab00f212cc26684c9099628e448785b1232a30840e3851107120e1c70050af8a0e01dc03a80791482359c27f84cd0992132c6ae8a39121e46541c28e929ad302540498d68a1531e5c06d84fea13b18ec3bc830ca1372c145244323864642743ce853714610c8e6e48973178a115484d90a914522e8c4bd8b3b145a18244f28099012a02244d585fd0b5a1f941c28389070e20fc42f84190a763a44333902f129e039c10c8323144942a684d90a585fe37b284dc80f213542763cf882b1ad6426e85a8a48a12b127c1f650558d2e0d543de50518d8a1aa2822caf9081140ce3ea898b1cce314445484e906061e8276ec3291dba0c9a814c181080e400600b80e09b2f1f346cb4fb99f720c627f1c37b06fa018a7e7c7950c3e0c6432b8fb982fe2c8615280628d6318a435882a31642277a7d9c2ab20892f3e3478bce929f2dd45d186170a22145c3868777097e1304888461796ea2e8c81441cd851e0c1402b8d05119e253c31881cd0dba185c40a4fa387e21394188830b051e072c17d8b0c9f2f14e467c4f878a7a37da7b6c6c519e93c362638f0c9e1f1e3430f865c9e1b1e3c2a584fa898b060c03144c389861312706c71f0b92128a5cec8af0ad242043f28487031e027c0b28e0c82cf15bc2b4818f02ce2e72780ce61116a432c31d4eff8d1a3bf6117867c9a471b64691439d8e660e743fa4eeb8fc631248c782ad15fd3b4601280230c7d3a6e02b894f0db93a5e31890ca99271bbc6494e87899243fc6634e7781622cc26fcca210022004c007892a9b630c9419481a50209369e18c80ad13a5365616d8b1c96e31d141de400980122dc26a9c00920a13406004909c98eb002487e4c258012431a5b9c00916e52f660048f86975b00247b64b6380123c025b0c0091e1901f6004807c964f002477f407b801201ea01dc009007501fe004807e807b002401e4b238012)) (q (ReplayFast.packedGroup 6 0x3b3c18841d593ca02244d5883d1a0a206c44c82f904e2075269bca41121e1e243038097012601e413082190856199c20c8a35020214c23edc6af149a1884520879d12f62cec4ba8c13125e189c314890f01361fb43c487850f02181c4f280970126022403b8075135601e43ed8d410c6e36a40f981eb07de11cc51282610432199c1e888151a0a167c2cd8a311472140c0558588994728f43038a451946350a3f6c6af149a181c3f68d370a6635a451e8d8d0c42291465186cb1a8136363578a4d0fda294469b85331ad228f42d68099012e290485a879d149225d44b98c13178a1f84377911b1b0f17ac3b84d698d5e293452885ad1b0e364a69bcd3714921abc52687ed14a2030451a85ad0f121e0430380791ad225d44b9892f178a1f843778d7709f628c46c38a3d19ea1b2c52286210c52189c215890f020214b26c3c6190c3636326bbc099012e216c32186470edd35a63578a4d0f3a1e7c2a08a311ad620aa69bc6af149a1fb452880c1146a16b404a80931aee2664628879d0f3e151c1978d869a1f1c0c66acdc10fc11fb63f68d0f1482335402d86e90c361bb2687c05b0c4218643754cd5900616b43578a4d00ee01d403c85c519aa086c51c8533097a33b68da879c8fdb1fb46878a490b5a1abc5268099012e01dc03a80790b9628d429d879d12e62e8c2e2880314721dc425e871d19d9343e3c487811a6e13ec5188d5b0d5e29342a08d0e9ab701dc03a80790b2a171451c4d378b5a1abc526807700ea01e429985cb146a1e744b98ba30b8a28e425e8cdd1482188430c8e569a1f1abc5268ccd1bf51fb62e587ec99a71b4c66947ed87c21fb42044cd5900620aa3f6c6af149a28d42d6860700ee01d403c86190c36190c5208a450fda292437885c5147212f44afc53b1bed1fb604c80970ede1fb43ba484d8d8e257a357c6af147a1864520861b148a335452486f100f218742328d5b0a6613cc3c487850c0e01dc03a85550a9e28c451a84b51a1e10646f385eb0ffe16144268a5099ab1abc51e861b0c3229046ad853309e6026404b809500ee01d403c869119aa1b0c2aa88090a9e18045188773146a16b425a873f19ba26fc4848a39182634762ca87d099ab026404b807700f21dbc3ba87fd0e7d1abe6ad85551462335452486af0d2e28946ad87b307fe34dc52085330c0e026404b8d1d0ee21b0c31b893511d2153c2ad8a351aea288268ec6af1ab61ecc69b8a410c0e1bbc687c53309e6026404a854f0c0228d42d684b51bed1abe66a8a491ab6026404b8d1d1a1e1abc40487749a1f026404b8e6299ab18b46ad84f30f121e046878a2910b6335451885031cae035c3148627121d335669b86d3148242d452884f30c0e01dc03a80791bb633542ca89bf147134de6ad86211a3934464c68cf09a1f356c3038d111a1e188469b4d0f948a328c6874d37948234446ad8e411a6d359e3698da89a270cdc1884d119ab634442ad8a209a2313cc6ad862d1a22359c51883ff126a2f7429980c509d612d46894d678f121e045fa4d11926a2f746ad855500b20bfc05b8533146203941ff85531a2213aa6adc4f30f121e046b38a3109f60f846ad84089acf20ac6b38d5b147a35a430383ff2165376e3ff90b514a135de72387e09ad3356c3698a3c9ab720ac6ad8d67901229226adc61b148a20ac2798099012a1b1c2fe87ff0b5a3adc5284d0382ba16325e3c419178d2fd642d8502978f0ffc2888637168f24bc484485b87c21022426c5b114710c8e2a7882a85b3155c510421b946a172c823410b8dde1c9c3a486c71489030629d80c081db025c049823106a609a2060c32314822f1c0738d0302161a245128b470f4a25f445580c1109a402a060cd03178e039c1918a4102161a245128b470f4a25cc4bd88e718561a1452489e5012a024c044807700ea26ac03c80ed016e027409c8a2101d60104426850d10b622245fa881b1fa6086c06080c5108a3cec51882d90f2638fc2828d0507de12ac7b44d3f8f9a32ec3c584cd121d216e1918a411a06042c3428a49178e039c3448a25168e1e944b980ed109a14340498095016e04e4510804101d602744bd8c2b13ca0224424821b10b521365e380e71a060c8c520810b0d1228945a387a51c4a25d2076cd03178e039c1918a4102161a245128b470f4a25cc4ba8bd3109a340c5e380e7064629040858689144a2d1c3d2897b185625d463786851492279403b8075135601e40768bf51fa62ccc40d80a306152fd644480e713ca26ac69f8a2101d2010440d821b1e760b74516838f17e903b61918a411a06042c3428a490a1a2f145e380e70d1228945a387a512f630ac4ba8c6f13ca0224076885b166628a469f8a2101d60104424821b85a6086c1284d3f812a024c1a4813e96670be47ee40ed81ce279404a8093011203a40768a21109204fc380834f0fd20e1c516485b978e039c1918a411a06042c3448a25168e27944d5881710b62cca5a3c095012635da599c3231482340c0858685149214345e28689144a2f1c4f280890f4a25ec4bf8c2b105a2ccc075804110921c0416987e905660942599c0e7012a024c51080ef027e06440c3834f166628b2426cdfd0b2238fc6a28a308a1b2f1461e410b978e213428684bf09821dec3bb84b3064629046818a3d1bc625cc5e28d671bfa25d44978bd312f6) (ReplayFast.packedGroup 6 0x17142ae85fc9cc71b5c66b4e5781d616ec2894e51891a3e9a61fcba3178a30fa6fecdfd14a138ee26b815d0f9e1622713c9e501120e1c1c48afe9bfb136c3cd83230a0e157406043c394420f0c5248809101e29345168c1717c9362e4f2808908aa2bfc5cec3870e1e1f8a1e1ca21182e0f0c52888070ffe28b45f28a4c8787305c03a807700f20f0c51c8323096a288429c84db004e1e7472c8a4d147a13cc406878d145a2e7464a8d1b0fa2262c733889109ce33e41f78a290cb6082c0f28a25136b010419e89b49a37009c36186c7148a1f2c32a840709aa11842c28d8b1d5d2e7627987b30d0e37f471343c394420f0c52888070ffe28b452681d517c90f0e1918a210a720f0c4068ccd14990f0e19185b1096a288429c8a2d078628f45ce8a4d101239645244b9d93ca02245f2834117390f0e51083230a72394451480950abe209404c850700f201d43ee85e10bfa16c426d855d0f2a0c8c25a8a210a72141c01380790f6620245248e13148232543f08d4b0dde291479687cd16aa0f9421443239442026404a807700ea01e451a8b11078629342a783230bfa1ffc40485ad0b8229445248a390b2a12dc71d8a3d0a8612dc2ca8e511452395c34386951482289437c87e11332266c7338d991c42473c273901f20120fec1f88d1a9caf1e3462b4c959332265c7338c1309ce1f441f78c949ca31654723c0c510df1f5443791ce9c770c8c4048a490a8639621e1ca210a8a0f0c51e8e3b068228b47288a511c8e3282728c8070435391e6098e3b068228b42a28b110132025c04a87d30f3a1b0c369897314922f1440786011ebe1dc271dc545146a2794044807700ea01e471d85ad0b9617045288a390b2a12dc3d08b9d99c225d44b98bc5173a1f8271dc5451c7601dc03a807907fe1e944ba897b12e62f4c60988e7178a394452887d30db21b6c7238e57194a398c51c85952029398e51a8b1107fe2f4c36c86db0d96291436989e5011226ac26787cb0b1216142308fbf1c7a13ac2cf84b9097620f4731881a9f7f02244d580c300ae210447c888510863da40fa8e63838e05744874e578eee18343078d1b09d53946401909a9c931f3c01387e11a961bbc52286b908c243fa723c5450f4225d46378c1317a6279404489ab1a6e1f543e983fb0b3e3e8a71dc545162228d404c809500ee01d403c86010b821a6c51c43c3944215145888a350132025403b807500f238ec5108545146a136c013807700ea01e41e18cd70f4225d45e98c1318de47443ea8a390b3e16742678e4714521e547054e478a8a279404489ab1f4634da1e1ca21065e0cec1a1834114522894516879504160f0c50289d29c7718042e08a39199b33348e84e2588fe12343a34dff88c216126fdc68915e1376e455897d0f39363616e83bc9afb243c2148d3a9aef21d40d94d69813202542fe85c1018228d269fc0270f1634fc6ae8e929a8b35f41a08e489a870c6405489d29a6f0cec83c80c5031934661f3842a9a170a341da4ca3865a09741934bf58f3a2cfc31d47ed8a76342c77746af835e0eda013c6af149a009c2c88e07104a2c4429b8e508fb71b2c31c40278fda025404c85fd0fda1abc52687890f0a1e0403b807500f214cc013861b0c3a187c232890f0b0a28e45fa8a350fb6288468c8a3101a6140c69b8ca317821e8268cca21097a187430f890f0d5e293468c869b1a6f0254049832f01e604da68cc5950d5e2934303807700ea01e406890331fa51f6e5fa80270c3a187c48786af149a1e0408387db065e0cec1a18a29144a082c18c80d70ab91f6e03a807700f21e143c487ed004e186c30e84650b0a28e45fa8a350d5e293430f890f00b60a1c299878100b21e843ed897b14622cec65185030156035c1b9838f0705328e30c8a410c36291430384191dde198c52486ef1aed2fd63f680270c3a187c48786190f1201e4080917a8fb71abc526869b8f4207564ba81b998264742013c5330fda1abc526807700ea01e451e8ca30c4218a4313890f0f3a026c4ba8bd3182606e419781d51fa62fd4518869b004e28d43ed8a21018a473c69b47db8f1203d48bd40278d5e29343ce897517a631bc60990bf004e031c25a89e5011226ac68c82450fb53466063892f0c0e279404489ab0c6e18ec36981cc804f12d44f280891356009c6a284eb0b3e16748844bf580f201dc03a8ca30c52216c3578a4d0a661884520879d12e62e8c4bd8b3b0c4e243c3f687890f0a1e0428180ab0152331c51c8d1917ea28d268cc6270c421e248bd4bf58a66181c25e84190cce144410c85b11a320cb20eac6af149a14cc651879d12ea2f4c3138629121e1e243c081d517ea189c314890f0d5e29343ce897518261fb403b807500f2350c5184d379a6e28e26a1cd371a83474451c4d378f121e1459b47db8d5e29343ce8975125e181c5b741b9947a1abc526879d12ea2f4c49786270c52243c3c487810c0e06e40ea831903ca18ec1f7850316de28c20eac7ed0f121e1403b807500f202dc05580d70b1228c48e78a38837328f43578a4d0c4229043ce897b167630ac4ba892f12fe189c314890f01361a943f687890f02181c03b807500b601e47e982150fb61b6436d8d37144a08ec19c81f10c7606e41f7827103aa0fe4518850301520ca20eac9ab011220f44f281d5043a206a138cc6f1826))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fb267cc9e5011226ac1c38e271092205c42e80ef214d338625a832f23ba25cc61f8ba3178a25d46378c1317a6041c4f2808900ee01d44d580790fca0e1c1a488491fa621743ea87d32042167c2ce8fa309d5143e0038a5109e629341d7832300ee01d402d805900f203045888d691472165425b8de90a1d2dde2ca8dc08a1f030451a8d45012a024c0a080b70a823382279c0070646136c0138099012a024c03a807909e6156c2fe8b7706be1e440a080d10a1e0e146dc83250bc21f3c3c5857f09aa0dcc0ee890e8483001c52883890a1e293408582410fc9143e04a83230ab6024c26d800714a213cc04c85fd0b5a2ddc1af813f01ce1f944cc89971216143c51a8cd1896a35ba287cc130a1d2dde1ab8095012601640a0813f0152038a514c3570f81143e04a84f301320c8c2ad85fd00ee01d403c85c11a8109064cc8c51043735ec19185511a8a4512085c00714a20c8c03b807500f216ec2db8a35162228e42a88d68800f0c8c08380270132025410d8803100e1ffc5248a2d149a28a45bb84b519a216442cf85950b3a356c2fe879d12ea25ec4b9897f125e38845d1882d000e290428790770a2a0904207810b032a062c1dc82dd144a08c433f86830d12385c51e410b80ea01dc03c8a390f8e1f7467c85bf021624843fd83851ae5143e6688d5b00ea01dc03c859514721f1c28786ef074a1fea6b9c87503660ee267cc9e5011226ac673c2d51b29143e0038a41043628a41918b770ffe29344018a49012a33442c880991ab617f43ce897f105a25cc5d1897b11ce38844ba892f00ea01dc03c859514721f1c2ce859f096a201c51687dd020e009c04489ab19be341441e8821124220d443c850f0a22103c20a8ce70322061c1dc82dd144a03b43448231147a385c3414ce793ca02240d9884505aa042c673450f8326143c2df84a9088e43640214cdf8dae0b6c3a44007843628a41918b770ffe29344018a4919a21e744b98ba312f62cec473897517a6165425a8807145a1f744f289ab0832337428a819319f2198c66f86150c2613ac21f809d08fe001c7574cdf88321e744bd8973174612d428a80e712ea25fc4168e2118de337a67cc9e50112394437e8f5e99bf01d403b80790b2a28e43e38d5b0b3a167c4f280891356337c51282dd067e33a43fd83270dde0d243a48fa31fa533a61c283b499bf0d4c1d2832699a3086c51487ff1c0e29325bbca350aa226fa514c21b0ffe29342998537137f026404a8a351622172c2fe421b864620ac10d85330ab612d45268cdf137e2924668879d148a25d44b987c5182622bc5d18a29148233742d68cda94531f14013807700ea01e439387f30b5a171451c85690fa2112c36186b6937f337c10d83231056156c52684b50a6626fc5148a410d0a358451e4a29937e337c191882b0ab6293410d853314522dda66fc099012a16446ad860096ef025c04c87710d8612d46658a3d0d262894674890912ea33743d185ad067e1fe41cd8a2c94530c8c415821b0832156c52684b50a66026404a80930dde377c6f386630b5a24ec4a08b3b0c022f4c455897b0b2214543d184e901ce0cbc05b8136937f086c41584b50a66026404b80950eea1dcc36186ef0e3a377c52084191bce198c2d6893b0c02304c87448259cce0f0e4c591d086472ddc52883c314420c8c29c8825137e29345f28cdf0f4126fe5bb8a5107860c8c25a8a210a72026404a807700ea01e42798601137e16b46ad8a390372242466e8a410faa262c73384e719f20ffc5148a3d0f220d2c6a4c6870f7920964ba8b7714a20f0c04c80951a9218044128d5d8f8e336a6a4cc1316ee294403b807500f217146a04b77878620ac191850709b6026404b809516ee29246a486010b5a35743f086ef0ee615741918a210a72279404489ab0d221a5c3458a3d144a29046ba8419129e23826aec323013202541e18d490c0216b45bb8a49096a288429c8999132e242c6098d4d99ba290472787d29a93136c1e1882b0646141c279855c98970e147194b7786460f0c415850709b6157419183c301320254279860116ee28b404b809506a235225bbca210a7212d42d68e131482141c3ee807900ea178427984db00ee35747e98333018a353451282dd0082046c5bb8a3d0f1a1a1c6254d5d8fba141c3c8807900ea178401380590f9e2d5426b84d51aba0384487920503ae2e0a68dc4d50f150f0e6fe8a4d078620346f64b778fa6262c73388b521ae13ac1888d73147a0fbc0f28f56878737f45268809149220345168b771482353451282dd14421ffc5288fa700ea01dc03c83c30b2a28e42c883230a0e009c3c8834b1a3628f43698ea10fa61bcc4c88a45105a1f2c1da878b070a3f7268dc4db004e1a1c0208c4b1d421f4c377898b0cfa224478e4c4b804e1b0c68d8657133207946254b77944237f452687ff14a22034516880914923e9c03a807700f20f0c2ca8a390cc21be485a873d147a1e345bb8fbe9fbb35741934fbf944a292401392090d861b1c3e78a450f161ae426b84d521fd2dde1918a21012e024c03b807500f20d5434a826b04d2079410582191fa61064062866916ee0c427d3c09701260cbc19e8333144a28a46a68a41216a28f4105869504d53d7e4118eaf925216fa6fec3230f3601d403b80790786165451c85910a0e136c04c80951bfa) (ReplayFast.packedGroup 6 0x28c43778a010a1d28b60778809149a14ec04980071462200c52880c10aae28841a087a112e62e8c2f58a0101da01dc03a8079182e28e42c28b1108c228b44874c17897a16c466e4b1182ba331a516c0ef1012293429d8093000e28c44018a510182155c5108341004e0a148a786b88437001c51886ef1402024c1d780ef1492086c52887ff149a26fc42c850e937f001c5188a350a9226fa500c07909921334265846316ba243a42cc53b0f3a25d4609800714621e4c5828a3c905705b47e3450f804e1e2a10dc0ef01da001c51880270132025403a80790fba20442aa878f0bfa086c2f084f389921e2a10dc0071462009c085c4c70f15024e0778093145a2034526810b0a8e14ec5108d91146907362028a00821703bc516880714a2203c524880d149a1e744b98bc5012a03b404c80071462042c51a85490bfa16b43f086f914821f941c287010dfe25f463180931b22288410d8cfb144a0d0c0208fc8821703bc516880f1492201c528880d149a1e744b98bc501da001c518802700ee01d403c8507018217ac08585b1147213240e687e30dde1bcc37c8a4514821f2c2c2846108521a0c33d878b04621e4c35141cd800e28c403a807700f203bc516880714a2042c2d88a39099216ec2dc880d149a03042ab85eb0a0e1e7407687df0f9e1614663815d03990c8e7648a448483106475141cd8f9e0e144b98bc512f638840778a2d100e29444078a49000e28c4013807700f2086c7d987490d861b1c3698a45147a11843c9890f1a7e0a140e6421b93ca022440e41cd8e7a3a62085c007146203bc516880714a2203452680c10aae28842f5880f14921e744b98ba3178a2794044807700ea01e43f087e50a1a1c040858a39097a395c40e410b81de201c528880f149225cc5e28d4b148a25d460980ed000e28c426487cb0b12161488d815d1c9103be07680071462026404b80951056180429985550b5a293407785c514a2042c524879d12ea25cc6098bc50fc21bbc88d87708217026404a80ed0c0203bc2e28a51000e28c441585490aaa29342ab85ad0a66016c02c879d12e62f143f087e51a961be41c28a4514821f2c0858deb1a7d042e04c809501da180407785c514a2001c518882b0aaa29342d68557144214cc3ce8973178a1f941c2897d18c625d4609855f012e02244d58c17079a0cbc3e986d50dae3f1c0b6816b024a01041a68a2481df001c518882b0a9228d42aa8a4d0aae288404c809501da18042d6853313ca022403b8075135601e451c85e1097a03bc524879d12f625cc6158ba30a263374288900b01ce03ac0748a41082a073410c8231144a0d0c020824f0216094451682d3193a2bfc7e981e7102d07360038a311056152404c809501da180403c80750bc214cc51a8077147212f42d68555149a1e744b98ba30a22103c66e8a410a26039c01386830fe20cb2085c219046228940208d6481df001c518882b0a9228d403a807700f228e425e8099012a03b43008555149a16b4299879d12ea25cc6098ba31a9903b60038e3f1461001e00383230132025403b807500f212d425b8a35162228e42a885c10bf9001e0858241000e2944191821b0ab629342a88a3501da28b43ce8973187e2e8c5e2897b185638844ba8c13039a136c4f2808900ee01d44d5807909e616442cf850f14920d3c8138d0510b20e3c1ba8fd3108a1c047d987e30e9e0acc0778515083210e45208e95144a0ce412840ef820e0254049805901ce03bc09b809b01c5042e12083230436156c526800714a21e744b98ba3178a154451a810b19c31f944d9c1910a25143e0768a2d04820c8c10d855b149a001c528879d12e62e8c5e28551146a136c04c8097012a203c77185ad0fca33741c28a41079a393c1978cd689e70c8c10d855b149a0904703421b848203b4516800714a20c8c04a809300ee01d403c882b101a29340608b111ad228e42ca84f309d202dc10d814089e72f4c650424181da0904516421b865e370a0e6c0ed145a16740e687d11316261473388ad04360906299882b101a1504526421b8b3a0c8c04c809500ee01d403c821b146a2c442a885fd0b5a170451c84b70ad211a4273421b896a0fea0e6c59d01da28b419186d508ea2924407882b0a66156c2a88a4d146a12d470f40ed8646143c2998551146a12d410d89751826045c5e983fb01d9045e2cf87d481db086c4bf882d0646143c2a88a350a6612d40038a5109e629344b98c3f178a090408389e5011226ac0e6811710422c6c42288791c4e362c0d987e314821c041568a4907760cfc512868d01d9086e287853309e61e74526411793ca02244ba897318262f1461f87d3108a1b6c36886d7070e28f45228a490fc6045c3878a40839b0734191850f0aa228d4299800714a213cc5268241020e02244d5883110ea23d468281b313660cfc512804319c2290410d8e9501da31441c2868d14920b6c4648d7299c310643ce897512f625cc60988e7178a1f4c22386d7108526ce8ee8cd712fe0a344d943fb8b3a0fec27341cd8646001c528824109e6293428785330aa228d467085ad096a0cbc8ee8973187e2e8c5e2897b185625d46378c1317a60ebc08389e501320254044807700ea26ac03c8353069228947e987d50fa616442cf859d1f4618042758811017e1d040e6830905f233e43f18c4f1efe)) (q (ReplayFast.packedGroup 6 0x1e4454184b50f1a2a243c086611d6e2024345867d0cf6103c24e89f90b8e3f4c15d8773094a14d41ff901893f31e443ee85ad0f1e2a0c25a8507144e1e3454489f3150e17842ca818519922a34499898b12161444299853913f21f0a664c5950e821a94664898523a133265e288ad0fca1f842b482b7090e332275bc7911de616b43c78a83096a1e34544877f0f022a3c3698eb7151a431c54385950fa22614456856908963742863c7910b5a170c2e38fd3218e26145e287e5070a40ca863c7910f1a2a245828a8ea1571e0411a81e29d6f1e443c68a890da616b475b4ef38b5a1e3c3c88a830f1a2a2437784a11de642ac54987e1132e304c8638595150e171c7e987210e5643a650c87d2a18f1f4449986d3151a1c5454750ab894217443998fd29de712842d6878f0f222a0c25a877f218e2a4c2e885c50fe242ac7e98a87151e0b143978595151a37bc4c288ad1de615aa863c79115161e3454486090dde1f84859c999215b366400150ab894217443928fd2a14f1bbc38f871915162a3420c86cb116542961ff909b883222ca665c4b50a6a332a5a4c7910efe1ff45a487f70e4a1c8c1d48fd2a0f7440c3e85079892e0f8c2315051800e003c68050478c1218da822c22d064940ce00387810506277a810c27d202f05fc1c14fff83d60c227eec35506e6077411d4fbf834e3d1a7c6c3ab1f193e9e2ee8fa38e5a1fca7c6c72f0fe93db680b8cdc9b3f198c6cf8d509eaf1ffc3bf8f5718b93d7e36186b714313d5e00387830efe153c2e5852b0fe621fc7a7c1a516953d1e1648bac9e3b040c2954bad800e2eb238bc6cb0da62af438b8abe9e07001c2ef8f110022003c01e803b06593bfe45690811de7050c1b94ee3867641e2707c6871f191cde3528ef28d9b1b347074173800e05cc03147358e6a021439b4ee18a863ffa69bc5451a6d3a8e19891169cd31b4c750402d804600b2122c0230489394601b90f49c9f00d47a34ca58a823292724c53d21ed34f619c8d3c839b0f840e64e3f93a23d3a713c60b20a1385e19891ca99c718446714b0b8f122c2a5c4c7911711382e3058f6c9c0f1c8477f4dfd8f9645626f6c7cd237d262604889889bd700dc8554de98c4a3c0a504c7971411377e3e48e7a9b2f18a46cb4db98e4e3e926d7c34d22a92e5e3c68b9680b7125c02d46478c8e216a6cac6212159362e0038011001e004c4934d7d8efe1e045a4868b093a19ea6bdc0070022003c009896a88d702bc2354d75800e003c009801113f935ce53e823115bd31fe0038c7e975b00445d64d6f90d624126b5c34507360c926b4c5930a29357e3ca8015040a274a6adc3df098e101a6a6c69321b5351673491d09a8323a421f4d3f86120c4417d80ca817702ec18640599f66016268ac51b0f7533fe2a98cf986be1f02654c0fb06920ca2629c2d707692cf600a80de9623274c6a180151db9294659e87a0949b036c1adc35b063129263e4878a948b0ce48ef4a418f2e140a51ec2850d7128d686b90ee94632cd46544a2d84520c92512cb3d0f3d288600a80e294030edc1de82ab05bd279600a81d713a526fe68a822293570e94192490f908a216638787e3056603b241cc6ff0e9d143e3c790df09fe13d626584088647005c06f42d99b821f8a10dc28d077903be1c487e481db182433240c186ae041204cc4cf0f15025619f879e80f33acc3f140758de63b846ac405b87c610aa02cc7010e9d009e0b583b6800f0164077802714a21ffc5268803149226fc29d879d12ea304c3e483a5000e28c426484cd0996243c6af8373050a0c8a02cc0ef004e29443ff8a4d100629244df88590f92143a013c09501da02640038a3100b629342aa85fd0f1e1f74013807500f201642f080978992382a02cc09501da02640038a3100b629342aa85fd0b5a01643f089971826001c51884c701de2024524878f004e1e2c3e6832281271b1c904405b80b2024c07680071462026404a805b146a15246d785fd0b5a3d12044cc531331016e07787dd01260ebc3cd88110e8201640038a3113ca0224060853b0aae28841a087a112ea25cc4be897f18262f14631882d0fc21f8c12d85b90b620e1c713884511a6228c02d87d508ee168402990d102da05ac65882de80b7001c10d8a3080b3024c077800714621bbc02c87c90f9a294452286f30e0629245208809149a025c02d8a35018214ec10dc55714420d0466b40978132025c36186cb0ede1a1451e405b8126001c5188daf23bd01660778059148a016c52687ff101233fa02dc059148a024c0038a3100b6086c51a8daf0f3e001c51884c7004e25d4609878b0f2633c451e421b81de030429d8a511006292403bc6c71d69016e02c8a45012603bc0038a310a66155c51083410f4225d4609805b14a2200c7648a4880b7001c518854900b213d452286ef004e01e43818a410f1613342658d7c80b3024c07780071462086c4048a4d00b20d0416c8d6a80b3086c0778809149a1e7c4ba8c13223603bc10d8809149a1bbc4018a510f3e25cc5e2897b11ce30ac4ba8c13125e33e451e8741000e28c450086a501260ebc04c8097011201dc03a89ab00f21dbc82280590a66155c2a48a21146a28b45888a410f2e1a347e98a25217e3f5c0f8919b1efe09c441c405981da001c518805b00b237ac27d4cf9800e28c43c98b11800e) (ReplayFast.packedGroup 6 0x6941b94d7d8f222a2c3c68a890f1e2a0c1ff884b151a27e48558a8f0c121e0c3bf87811012153c295887f081e016c35b86ef1afa1c643318fd3128203e40cc88e914aa180c2a18f34a2131e44545878d15121e3c54183ff0c1227e431b8b350a9e263443f87d100b639d2855c7910f1a2a2488b8a8521562a2c85a8f57152542ae88480070f1a1e44544878f15060ffc88b8a850da627e44258a8d0f061f44669898b0eee398472c8f7b0a66150c0f2852b10fe295407a80f9084e10946808b23050242aa88bc79113f2212c546878f15061e0c3bf9103222d44862c890fea22f1e443c78a830f1a2a24888c4b50a6a3962884c7910efe27e44258a8d0f1e2a0c3c191038b22165473a8a8721ff33242c450f78f5a1e9c2fd50a7896217ea83dc3a90fed2d260de85fe93f31e444258a8d0f1a2a245a48d7d13f1405671087489afb1cac397871b15162a4c65cd0b5151d2d3e0d381a9064d2d263c8884b151a1e34544877f0f022d3c36186d30d6e1ae45a48a8f093232e47e981a71afa0c9c3d7835106aa1db477fc29305e535f63c8877f0f02212c5468b4f0d861adc24c8cb91fa6069c5a48d118f560c9a65cc79110962a343c0877f169e1b0c8a94b4f8f2243fc549907b0b5a212c54687d1130a2f143f28385206627e25a6c22d19792d260d4879110962a343bf87810d6e1ae424c82c31fa52c868198fd290971e44590907b0f1a2a243658b490fb21e44590884b0942344454787251fa6176c54387f10dde1e3454486cb0c1626344c2894b1dfe09b43554b498f222d34542884b1642344454787fd0efe1fd40d48b490f22212c590878f150641ec2d68d11151e1e345448d7d13022a2a5a6c79110962c846888a8f0ffa17742ef8b499bbe3f4a590c7911a222a3c5a4884b96421e44549878d15121b2c305878f15060ffc4258a8b0e0618dc4968b35169a26345a9844b1cea1f42425c7911a222a3c404878d15121e3c54183ff19722c845499015150a212c85386ef1fa643dc543815b0f061dfc2c78589089616445a98b4f126543de2ca85b1220540563c88d11151e2024345878d15121e3c54183ff19722c8435287830efe1e0464b854f1fa614ac43f819f033203e421285ff14aa16442a184651266163c4c58a871cce405265ccb210f223444547878d15121b2c3c78a830f0632e43778721151622cc2078419150a35062a7852899731e446888a8f10122c84549878d15121b2c3c78a830f06212c542854f0a5214ac2078cb915161c0c459c3ff116532e620787911a222a3c3c68a890d96182c3c78a830f021a2c212867d197e253415d83ff01ea32e431b8a55094a24d42a18d409643001c3c88a931a222a3c352878d0f024424888870315161a2c33e89f9057620243b690fb164127e63c889f921ee2a142e48fd2a22341ec2d687910f1a440c5445109a0f616b43c8878d15121bbc8814eff8f1e1e44541907b0b5a1dfc77f51039b9624ca83dc7910f1e41ec54150f78f2227e42e68a849a2343dc68886ef0f1a1e44544860b0f1e2a0c1ff8e0b125a334c5a68e7508962d4a87fc7911eae27e45424d119a2243de3c687911512182c3c78a8307fe334c83dc59513f22a1c2e08a849a231e443bf8d1115261ffc3f94d118f221e3c541878d15121bcc6888b53089639d4499898d166a382a73ac7910f1e2a0c3c1877f0b2216542c28a869a231e443c68d1115113326003815d02aa056c3c0845f08c23f4c031894d0502332474c82a11e09212e3c8878d151243d400387910f1a2a24365860b0efe27e43f98a930f1e2a0c25a8a2713e61e0c73a893320f626344a5884b0fc21f8c5a986ab0b7216c42dd844b05622a1c57f85851136169487b828900c5212e4258e758d4a39d42c8878313f21dfc3c8878f15061654543858508961e345a88a889ceb1e443bf89f90fe62a4c546878f15061e0c3c086f30e062a3c545868b0cf6212c2c88595150e161424b8e7490971e443bf89f90fe62a4c3818a8b0f021bcc547868b0cf6103c384870b0f1a2a243c78a83096a289c4f989331316242c87e884b15fd43f62dd87e503221462425c7910f1a2a243c78a830c161b2c25a907b1266262c7338e6121fa212c0e58638a1fb1e3c3c88a8301422ea287bc6ab03a609ba688c94b1a2143d64cb90c7982633c280cc2c31de7446c35c4cc9800e11840aa815d00c61ac403e42778efe1e0c3c8878f150612d44fc87f315263bcc5438cc90b221624003877f0f0205d44e1827700c533263c88cc9203240cc54650198f221e345448781126626145e287e11a961c0c5478a8b0d163db611c867c9de71e443c78a830efe1e042ca8cc91de626145e288ad0fc215ac0a19033151a1bcc3818a8f15161a2c8d183729de71e3c3c88eb7a3a22a0a664c7910f1a2a243bf8781070a0b0c3f2899718261f4449986c30d722a324fcc7910efe3bcc4fc8a930ffe173c2e887f5074e3f4a5e3c44b0d8127e62d68ef30f2227e4545878d151242d454788090f1e2a0c6648bc71d6e3db480c8fd29edb16b42e18f6ca0331e443c68a890f1e2a0c2d689f91516171c7b6ca870b2a260275bc7910f1a2a2485a8a8f05d20af41718eb70ed640cc3c8878d21f60e0a75bc2bb057a1ebc1924bc78c1212d43b886c30a6a2f1a664c4b5094a14d41ff84191ed927e677985ad0f1e))) (q (q (ReplayFast.packedGroup 6 0x1c0098fc2a2771f2c35b5139902e2c6c17c8e16a2531fd47a3832ca24f001c10587951f72436a891c5410f39448625886029fc7001c7f1485390a621da88bc6230c4a24523aac00700c5017e3aa805e9f8b001c0098fc49e9f001c194867f1e9e19f2884c0070b52018a881c01517060d2c05489eca1ff1fa46cd80eca1571e0c3bf85a50b11406600c845d050d3f56347867c9dcf04041964e0d84023c126f8c081010a10a4664c0170209316e39987fa8ec717fc3b185fc878f109c2578e0c83ab07546648973178a25d460983a515260e143c1877f0fca16b462d86c30fa216441e38a8d22e22a2c6f88427092e2a142c29195150d37c61d28a93070a33244b98bc50fc60f1c54691711516316c377897518261e0433d86491be10f1e664897518260e945498c5b0d861f442c88973178a0e143f285ad03aa1e0c3bf83c71dce2a1a1e3ccc912ea304c1d28a9318b61b0c3e8859112e62f141c287e50b5a07540418783232a34745428a830f26152429585290842124420485fb0bfa13f41e381271cbb05e40e24c5b874a2a4c6648973178a0e143f285ad0fc61bbc0ea897518261dfc3c08c5b151a1adc22f8497150e4654542887f0a923ada62dc153074a2a4c6648973178a0e143f285ad0fc607543c091710de62a2c5478c5b150e46545428c97084e21fc34285490f31316e66489751826316c6f8ccf11511316e1d28a93070a33244b98bc50fc61bcc547917115161f942d686ef03aa1e0c3bf87810d0a19ec24b8df10b092ffe3638a8c83ab39746648973178a25d460983a515260e140a9877f0f02075454390190f321f8c3e886ef0b222ffc0d08fd318fe0b0c62d86b91faa3e7280cc6c303aa2a1c6648973178a0e9454983850f061dfc3c087e30fca1bbc2d68fd5151e1b1c54686b9058640647e94fd5874a2a4c6648973178a0e143f285ad03aa2a1c3c1877f1faa40660d08df10b113f560a983a515260e146648973178a1f8c3778e5d0f321e047e98c7f05863a64546917115163b7e342867c9ceb15041ff843e83ab332472e81d5150539766648973178a25d460983a515260e143bf87810f262a243f186ef19e22a3472e90191fa539760d081a5074a2a4c6648973178a0e143f285ad0f062fb45439195174e2a125f6c7830efe2fb262dc78118b6192433e8a8a97ff1e0c3bf8bff0b1137c66e48cc897ff33244b98bc5074a2a4c1c28bfe9aab09f435c4c5b874a2a4c6648973178a0e148b88a8d0dbe316c5474cc982a62a44664879f02a62a446aa854714aa150429d8a83150a17247a64d5582a62a446aa853302a62a443c18df1035206942958bee9be30cbc0a98a9118fe0ca407d8bee9b3f1c0c5464d5594aa0d047ea8a809993054c3ce8a9097df14ec5424b578386180a590cec9151927e62e7884b8e461fca13bc2e30ee1054e3c890ab151e20240a940ff81fe01ea0a9c7810f2242ac54782770d16212c54687150cfa1e3c541878d1512054c3b587730d860aec4fc8fd3192e43fc72e8a8493f3001c3c890ab151e212c54682770e2a1a2c0a9876b13b61b8459089f917de2a4c6f885b1150a153c0db860282a7001c59087810f2242ac54782770d16212c54687150cfa3d744fc8bef15261e3c541878d15121e0c3bf849119921b0c4ed81531cea2d5c3e882c113163f4c0a68e670b1e2a1c2d884b7150a367c6aa4153800e1e444258a8d21562a3c4ed82770d163d7424889f90f061dfc1f184631dbe16240a781531fa632fc4a64edf800e1e448558a8f10962a342d289da9993001c3c890ab151e09dc345884b151a3d7424887810e2a27e43bf86b70d721db41f18293199135f60d280b496431e446be8a850a9e2c826f8d109150d2c860038b210f2235f454290ab151e212c54682770e2a1e043458f5d084a27e43c1852b01fe06945b08b22964309dc3c890ab151e1e043458d7d150a325c4258a8d0e2a19f463f8b209b3f1e448558a8f10962a3413b87150f021a2c7ae8425192e19f44fc878f15061e0c29985430a56295407a80f9164608d47e94d7d8f221e3c54185350f22212c54689f90f1e2a0c3c1877f22061e444258a8d21562a3c13b868b1eba103c3c78a83096a37c213bc7911afa2a143c78a83096a212c54689f921562a3c5f78a9315161e345448609144e27cc1ff853508322fa413b8edf1fa606146cf88b3199618dc387859d126a208c47488f92295367e3c88a8b10962a344fc90ab151e2fbc5498d7d150a1e3c5418535096a10645f4878d15120ffc51389b913e61b0c6cf844b2242445c2ca8a869b3f1e446be8a85151610643c78a830a6a1e3454483ff10962a344fc86090efe1e0435b8e750dde367a890c78d0f222a24545884b151a27e48558a8f17de2a4c3c78a831afa2a1425a8be9144e26e44f987830efe112c8909117896a18246a88b0911f62dd45d188a110a2199c331851503960ad40518b009dbf1e446be8a851516212c54689f921562a3c5f78a930f1e2a0c3c68a890efe1e0438c90ff1302332c2d886c31dbe2a1a87fc9f90f22212c546878f1506165473a845f150d09de003879110962a344fc90ab151e2fbc5498d7d150a20243c1877f0f021c6c13b85b1150e445c36086b913b6169487f51178f22212c1418a8c9993118c6648008a213053c0044d7da2121b0c6be4f35833e) (ReplayFast.packedGroup 6 0x140c27d80b70a662942933c7190e364142932cdc5160949663939258a4c71e0418c526198263b2292fc5951099497630c868904022d7a92dc2c10d8149663e287faa2b31e5c06d9158a4af1a0c34086190d45495630c86890cf9490e19f8f3ea47303cc1b44fed83123fb2916c3ad0ba21fea86ace150d8a43528fcc373052e0a1a788c239065a48b42938de88cdb172c788866d19b53c4600a921d1e220eac1d691fe9e2348743fd86791dcd19b633687fb18b648e4749923b1e221fbe01e832c8cdb0eac1d687ef23f247fc336807f0c46490c19086828cdb3404336525381f61544622852f18ba1fcc1d68b4aa4a303ec927c34f065549364538a00a49708b419640df8a02283406f5249845a0caa923c5eb248d49061a99240a48f179c27d5245846226aa921c01308423c42920c3ad247f03dc195523d88c244ea91dc425007d48e608191b8a45b3d441968ee723724754916803a9ea30eb47a8523786a6011c09c523587420042919c4271d160e841d1866ca447487c91152319e8e19fa6fdc6191bf548be0818399065948b62128682a45718142e484b0a45304048ea5227857a1dc2912c44b0ad1488e0d484a105964886007801312cd487e25081a9059600427cdc1b11f35487608084d30a61486e1cc8c7f068a0e5c8288328a4331cac3949050a42f1c7c3909050a42b1dcc3b5829f05e5484e441883ca42330ac128520b8bbe040c1d680811d2619e4788853109a601ea902c3471d2947fe2128427001e00fa8fcc2370c4a00443988ee4a3eb05ec0e251eb8026003c008896e8cdb45946ba866d0f1214c280ac97b0d8e40528f2c23917b214c2755c7c71d553e3e3618f8ea3c320b479f42f784d2099c14d82f6a3b31f1439687faa3af0d1c82251d58c4a188c01d40e193a603848e9c061042131961a180410f4a319409051cd868601045c851cb892210a28e0c2f31d1946fe2ab8b72a37b1e541028318a3731cc43999050a33b011c09f4f119e221344298517d874a45f28b0c70b233939368b08e4ca36b1c0c308895ea32314dc25a91911af146be6ef87f50e4641428d6c231065146a62a287a887031e7c6bc833b157247c452f437f87020dfc3aa51a582fe1d528cfcfe10b1145fe6638fe182aa1d52775c8c9131626641da83b70fa61f541468eeb02d63f828abc4d509ae249a864c54b1c313cbe30290c90bf53c2638189771a493bce33e8f2f0cfd0a061408010930f08dc11486a08e2f131c2648ab7146627fc4e287870f12455c4ba897318262f144c38ac30e2e0e141b587e318921f9437785b70fa61f5436184770b361ae455e86d10e162c7238bd15712ea25cc5e284c70e2e2ae47798987158625ec59d8c13099a132c4b78a33138a1e1c3c187891e1205840ba83730fa61f5414281d90d8611dc55e86571ece1b443498abb163629c43818d2519c645c43f0821f1bd53c268ab8975098e1c5c55c8ef30992304c26684cb12de1e1c8cf837302be3c240cf81970faa16448bf81d7065945fe4f187830f12273c32e917f09e2468e3b285fea33f09e43aa517f8f061e242fe860109e219743af865a930f0e94263871715723bcc8ab897b167625d460984cd099625bc26487870f061e244c3818302ea05ec1b987d303b21b0c32e865709e2200c69a875b0c09261e4b789e30eaa467c1018297157a3d9c0f18373157608647848611130e1992779d15712ea304c88d87870992133426384cb12de455c4ba8c13157e3bcc3c4917f233f0a148cf518986f20ddc3aa4ef3898e2afc8ab897518263bcc8bfcec9157911362268b1c9de7131c56184c90e2e2ae48ab8973178a25d460984cd099625bc3c38789050a45fc1c287e30dde3bca8bfc96f050a0dcc0ba815f18ea020c2318d968e2f455c4ba8c13098e1c5c8bf490f854a1bb238bc4c70e2e2b0c2648ab72312455c4b98bc512f62cec4ba8c130f0e1e2451989ff138a33c43e987d5157a1b0c36d86d90b361ae468286ef0e2a1f8c3f08abb032a16d4487519f8d72365c39684628e2f455c4ba8c13098e1334265896f09921c5c8bfcb05157d1c5e8bf87170fa545fe6788abd16ba118c24c880322fd46268ab89751826131c26684cb12de0a146788abca30f1a9c0b351838c1633c43658826a2af455c3cf51738f0e1e2439887fb093a1a0a8abc32f098e1334265896f22ae2a1419c833514e22a5c1149200a2af0cbc26384cd099625bc8b98329064a36c41c780db152e455c19f8a70a2e708a41ba8a71067e2a5a358c5b11f0d001e00386b0898b001c2624fb9800e3ee27e7c0071f9d002600380089aa7001c6a94d01800e340263ac00718e930960038c2496e7001c5b94bd9800e2f625b1c00716c52d860038b60964f001c5934011800e0042007c007001d004e00380129e23001c78849e3800e278a745c0071d15277e00389de93b7001c4ed4995800e26524e7c007139d011600380449697001c5a549c3800e270a8b5c15315221e5456b5167896a45cc8ee5165800e2eb40078013002200fc3404063800e169c0315159898e153428051578f2e132c266831903fe00ea8aac3350f3d382629d8e088fb7182c3ed5151854208528a7c4c70f922fcc2e585490202040c3fd8529093e41441628373229705d40af514986a63cf28a0c333214544fe4018c5ca27b187430f89689f87)) (q (ReplayFast.packedGroup 6 0x35e29b0c4d7269902be057803a97ff2ffc547496391d2258a9afcaed15ce2b843ce861112f62cec693535b834e4d6a9aec29703c54d6e0cf85869f173e2c55a414f8f96171c663814f032e4d663ac875b0c0145e63e59178a6af03648df517988be45e29aac03b007a307a5e5c7cb08be2f2a9a9ca93066a2a927bccf7915414d4601a8668a69f1f2c22f85c30b094ad674c8f47256a1cf29a6c32d175a4d0c01e534ba5062b04559853914cd4a0e9418aa70a7e29629a4ca9d1b1a29da9a3ca71157e363454b5345883219a29a1c23306594d0678292c483eb484c0fa4e1f803a05b470f52bda57a29d299fcd751bd227f299ec0a900754cee35b82c50d7d48360078d8b002248349105339844e078a99bc1fd03c54cd6040873ca63f4c7c966c22d064a0cb41a992cca667170470c5331a16a2a82997c4b510f94ca624d8e5a82b314b40548b22829f053c0ac93290ea948e61968325247200ea996c52d26571e2c080862900754ca613d807aa64f0cb419283491ced4c961938325007608cc82853238a76296a990c23906594c7e0078d01175a0cb298ecad915ce3bd457d8932a6374c6c37c86f315b54c6e56e870315c5102e2e184a2812f025c20593198c9e1f3c26a83e10f154c265598ae515d22b0429a93088817102c2d1840ca62f09f435f531586da163a951c4a3002513de321878a812f102c20384f70812190c04b4dd59baa3bba2eac5d525454c4e3e792b304fa3a6435f845f0e794c461b8858ea61f1b1c986c6f12411489e25a9226a61716943aa5309896a2132961caaf25862ad2983ca8f1bde2a32982c5351aa14c064c5898518a22f143ce87e315d94b764c5898518a22f143ce92f9250e1504961d17115594afe16587f2a56b078c03e52838a8a14dc52d52278a6e387a6d1ca7d15d2024c55147f186920c62279c2cb244d102e279840b0c9e1fc42648e308fe34ad40d484f30f96102c32192b30fe24a0c1c292f7260212840098da323691fc6205864f09e64ad43f893010afa38c295ac4f325ee4b0a911cfe31fa5102e982840b256a4c1c2799283257e4c0c2d684c90f960e1480d93010b1a1bbc250922306e2004c35f91b50c0e18846c587eb1332366400192dd23d54c1695a84f30fe24c12983c4f305964c1680d9300a56b102c27987cb06da331a205c4f30f96102c95a836b0d7d4c063e5913b0d761e241b8858ca5871f2c2c285870f120dc435f51b5801e46d26d1c6911b454ae60d0807b09ae16222c5cad715da4ae456f44f3a5861f3c321864f09e6162a8dac96700fe16b44b487e5133231443ce853b0b8247aa2c5d2832586190c327858b0d221a1c34a92f71a060e948da52db9b3645c28dac7cf071e1e2c26a915712d6259c4a9801b122a1c0c049493985ba1bc436389388b174a0c2c592c296871f3c59b92db0b09162e9808b430b160e848da5303801e126468151b58c9e190c2d687cf1a36193c321809925ee340c4b4807f236a1a1497f4d038f9e135c68151b592ce25b44b78953236a249a04cc7cf01314c062e28b438f9e2cdc96d8b42a5d729e456d8abd25d6298a8dac4b523694bfe39d8d74a5fb150497dc53b154d4be69788ab49f3b3e7454952f787ba101a968c52b25a24a8a97ac54115294bce55f928d0a314bc629a8ac2a5df1b1c55e52ed95ce2bac5618ae1083212d430886f11bcd4bae20c8ff0a5d3350c19452e795da2b945608adf25cb45c420c8d9b19c526c67db89b0a5c72b9c3638aeaa5c32a5c54e8eef1541162e0418e5b0b154b7e54f917115394b0e961840ca5bb152c59152db9cb60f7403f52d98a924b4a6cfcd9f15154b5e3658cd6a5ab202c5d052d38a56386482892d18202108401f4d878bd2361a95fc083257d4b3e1ed8428a59b02bc08252cb896a379a964cae715d63bd45618ae1125a2dd477747a78f4e1e2a963c4d509ae01fa962c4d509ae01f295cd0b515d14a1e2a08aaea5074a1c94192bf00221f3c95c928325871f3c1b69268a5833acc3f24c5595b22bac62a8ef4a57f06a40d08cc70b0e1f2c72d52bd85ba2a6a95dc78503c54ae631492b2a56f09fc0f152b58f9e1e241b6858ca5670b2c16186b8a563203c3b85277a4ee2ad22c5c1a90342161e2c387870b154abe1d683ab0021349e5618d2715c14ab65458a851dde2a3200ec01d0f394aae09e813f02f2038a954c6110cc94a9e55884b5157d4a96557861115594a8e2678528a543397c94d529f95a62ae4568929d8832338a94dc63b0e6e2a340f88a7898072b9456b8adf22e2300c39b4fbb9f762b9294ccad30e062b4294bcf150f494a563ce8adea5272bb45528f15189d4a46312878aa51f2afc5758add15c64a34880c70322014a3620c8adc9cbf397c569861115a14a2e5718a7b15aa2ba4547860b1a794a2664d87e496871f3c5a152878f9e4a0c1b68e86a50b2a2c5428a91151e1fb454652838032101a940ca191629244e48986f90de63654493527f865e0ca2906d20d12311af62ca8ac68d771af43c286baa4fb0504776804696c71f345b1527b83e20cc41274b57901e2d5a93cd17701d949de29b85c1158537fe3e584d51bfd2cde26b8b36a4eb211c49d52738f121864938c52d0a56127468c526f843e1c1e3838664a4db17342e4922180224882172c2e524d70e5c1e6526989923a1c72d858c94a3) (ReplayFast.packedGroup 6 0x2b6c5568a9d27362aec3e986d10d9e045c25a8389070e30fc71f53d19a4a2af49e887df26894ffe192832d06d204cc09691a2a7fb4b7c9fd9171147e282c4e88eeaa7f7290c50789d51dd54fe69bf8b37099e4de402d93f90f2a14c4984878aa7f34dfc267858902b64de402d8b370d2618b4298852901ce4c24299855106d2026432893f904320c941b883a103c6414422d803aa7f34fe456f8ab314fa45ac5768ae514ce40b46928041018a3d629fccf150f3e25ec59d93fb156a29fc54993f914d14fee9fd8a8d1a4a2a2a9fdd3fb1a4a29e455793f914c54fee53b8aad14c24fe60628c64a7e70a841c1537fa3121a4c9bf8fe30b224fca9c1cc5127064f2c20c8adea6ff3f8c9bf4bb380b62ecc01f537f8d2616449bf840f270626a29f2c4cf0b1e057413c8275007e108432753839b3231449e592a315d94dfe26785a50eaa1a4c09585290a6214cc2fa85f30aa24dfc0d284f320a204041909309013219449ae8b0300754dfe1b48591064a08643ea898b1b32314494b938325294c2630e861f00754a8e56f8ce315c9193e26a801302b6163a095c7cf27ca103409585a30c86193c68d8406812f4f9404b840c8ca73a149b745d58f9e15e4872457598ba17d42ea40978f9e194c321864f27ca025c68d900e812f04ac26293e50256025c3e786430b220fbc97b93171fc646242ba9309250a4dfc901c7d5066a37122bac6430c9e026204bc7cf0aea025c34892031fc6190c327809927ca190c97b87cf025615d420384d50b1e05dc3aa93170d2616441f7918925461bbc9fd93f915be489c55653fb95823c549fd53f9a7f224ec59d8bd312f64f2c9828ab2a7f7370c56053f98a162b949138aaea54704ac3e7857509aa163c0bb875502b60f6c2c8809725464fe40098275059a08643ea898b1b3231449e58adf27074e0c57653f9895e102a951c76905c64a8a9fbc60900054fd601f803b0a5d4fce3ea898b1b3231449e58adf15da2b0494e8ae4a7e31a4420653ef94de2abc5558a9521aa2a0a9f6c2c505821a0a64dcaeb15624f242a08c9aa7d71c9413b53e98a822ab22bac12b0b4a1d542bb8575012e43929f3cafb0fb54f962d1812aa7c709e41b953e186ae4d6a9efce5f27bd4f6e250873aa76f170c2e38012a5c34b8454f44f785820c92095c4f709aa1f3c09593db276d4f7e7308d990c6e4a7a9dbc4d50f9e4edc20653dd943226644cb8e6118264f5c9ee8ad4a7af4f5c7748a8ca7bb3b2456953b787c24eda9edc3e127b31e3c3c553d79dd23d9453c53d594f22af45468aaf14c612d429a800ca01b2aac2a18a5e968722d4806412b89ee135409580191bfe2d0a9ccca79239a298a8d1d1a30bf93bd65728adf15662b0430887031de94c6655984b515814b2e23b87d29deb106429a92ca9a5f2a0c0f88a6e825717140954c559e161e72095c4f707ba0f843e79179025634bc98c86a307de16b450c83e107b61f4c62a8985178a1f8437790cc9a5f04ac27b83dd07c21f3c8bc85ad07de3bd43b3d31909ed04ae27b83dd07c21f3c8bc84d51fde163404b812b1a5e1d9c3ac83dd09aa1f3c2c6836f1fde170c9e680129a5f0dbc98c8fe307de1d9c3ac8097231234bc9e385ad2732170c00993d3845a0b329e8caaf157a4f3c6b18d78a79f2abc56d8abd250e3802098c53b152d04ae09584f709aa0f743e78fef0b1a055404b813100261c841b78755053a4f3611c82cc826304c414e875482573f8c0954131892612843b8412b89ee0f7426a87cf1fde4c642d685c30b82004c27b83dd07c21f3c8bc84d50b1a055400c8017012e0fbc34f93cd22a24f1c69782e7045a0b34377875b1e8a0cbc195826126b604ac0988604a79b09d43aa517989aa3fbc8bc933b00254bb697c92eca77b1ff46ef5303a6361f84940d281132d1ad63e785810d693aee3e78ebb0b024eb42d6837304fa0a0c3aa817f277a4f3498153bd92d2249c00d8967277a1be47a24ebb8f9e3aea9e6c1a7016934be56c8d2f15cd4e669e58975125e397c94d9398a7973c543cf4ef5a1d2262c4c28e61178a3bd49e4d31b0fc14f1e5728d2f15ad4f1650c91dea7872b0c29d935ea7831f3c8cf53bf930e4d729dec03b007a0cbc19553bb82b60dca9dcc3391e894ede327878a89ef13dc2044eb99a961bcc75c53b18c4a4adc11a801089ef4ec43e7864f09ed209e36388271d914ed603e807f00f64bfa9d9cec915d54ec62648406a75f211c3554d8d95c62a7c6c68a78a75b0a141b953ab95361b2c54f53a9966a26348744d2f9a5e1cda9cccad714ea2a6c94c9398a74f004411992b6a74b056c2e38586a7474b1414353a19316366458c539f9d922b729cecae725c64c3295bd2b700214e6e29d8abaa7330cfc7a253978f9e365c03f9395a2764e4e99d873ca6b74d6c082539180fa01fc03d920ca71f08e4192538da67a3b72976d2ed15694e2e37c8668a7131ed41ab8f2ea70f156c89941db86960c643c581db13d94e1616e8e68a2b71f1c3ff915aa707349457253818f3e0cfc9bd537f952a489c54b537d81ee41429bdca711af229ba9bcc4cf0b8216129bbce4f0ccd4dd6192812906594c8e8479322a6e7155c854537182d60ef29b7cbad20a20caa9b6c49d08554dae5db8f68a6d31b1c3a4536788de3da29b2ce5d0bfd4d8e7a287e1066a266454b8a9518a2)))) (q (q (q (ReplayFast.packedGroup 6 0x112c2c2524f82ba2cdc872930a9bd705d43aa4187913637aa0b9c6a1001304ac34981730c360ecc1ea80092442171c30d83b307aa4884927861b07660f54910815b07464eb47b090ab0cb900260b9861b07aa0ecc00481870b8e4d9a0c3c00902e6186c349812b24ee186c1ea83b3030e0a1411d85c707660f540c382850026414447f91b4830f2c4c74c86bf0dde16040c381a906e5061e2d68011001e3f4c9dc8914801305cc30d83d507661a4c095818726ce0024927c7950cba08149af51a1834a4682004c61b07660f549b3924f15824ddc32e8793156614d41d983d526ce056c3c185890b2200241d983d526ce056c13e90e51d320e1437793010fa94dde0ad82a1041e0e8c9d6524f8c360ecc1ea936702b6133c2c4858f00b64ddc32e8e6b249d4dde15084c4a6cf003c7e1418782e6186c095818724ef1e5432e820d24ed4d7e71884d509ae01ea93bc37d0ea946860c080b4976712d4704418782e6186c1ea83b30d2604ac0c391a124ee1e0c3c98bb3252a056c2c4930b04fa439474c8bc9870a1bbc5e452958a7647aa93bc61b0cba487493b8bb2a343186c3ce8975182649dc32e878323422eb482892950dde4bd69758e98a52b23fc5e45277934e3a643778bc9070a4eec93b41878c36133c0c38533252a4bae13e92dfa616467a94ac4cf07662c4c215852887ab1c6c1418e98830f1e744b98bc50c360f540c35293a566100a93bc0111ec10f5626783b3249e0e1495987e307aa1bbc0d286b700b614c2927c4cf08060f540ad90aba1563936872875488071c6c81943d5802641448bd43b388be1c6489d4187899e0f520b9c3b30d2629fc5768ae715c2278452781730b5a04ac20187930b822b0c9e1921d08323a4410c879d01ce25cc5d186172016337438284c11c9e061c075819114d22364552833f189d23661c7924e88072bb457085ad24ee1e744b98ba30b822b0c7c58cdc876705cc2d6869302562364949879525be16b4726921d080629dc55d85ad0f3a25cc5e287e10dde1f944be8c630992136c2af85a30b86171c9b984fb0a06362c5308d87016e0d0c02082e91f920ecc0924e4d8b5a170c2e392eb15b62ab49cd8abb252a362c25a897512e60a9c61f8bd318262f145d183fb0fca393483b52eba5fa100a949c8d902e616b43498bab0f264a4c96fcadf15ca2b0438192c392ee142a949c12b0b5a2eac90e840314ee2a2c55d85ad0f3a25cc5e287e10dde1f9419c897d18c6132426d855f0b46170c2e384fb0a06362c2ab8d87016e2984174804119663f241d9521d899214cc77ac5a309f5100e3ce897b12e62cec5e28ba30fc21f9462187031486275455e8a7920161064748840319b92eae5d58ef49bef14d46fb4bab976625d44b98bd318262f145d18bab0fc21f949e78aad27362aec15b8709096a3dcc1fd8e4d83221f542cf90231c7d2ece3ce937b0f3e150419c8a8297572f145d187e10e064f3a46cc5c102e511ce7f18a92880706443bb84c126ed0f5604c861d0c3e2ecc145d21d1c9905ce14587930992136c34987410256157c2d18be7166e13ec281815b0a66155c2a480b7020a3f940b983d5149e286c5708ae714fe2b0c534861108320d0c02087a312f625f44738b3b18c6111c222866324de0484240846d01d62eaa0b9d13d0cba08340b943d58d2618b405b87410f3a25f463183d514ee2aec53083430082048409280eb06ea0ece020834315b6282c51f879d12e62f144bd88e7185625d46098a9d03621f541d99161122e1684239936687671f8c3f08387076616e442488891e750f564be8c6312e62f144bd8b3b11ce02dc9498a43141e275455e8a7925d6298c22a84190082253c223846d108623d447b88d908060d0c0908193108a0f543878662a52725cc5e2897b167634948b88219070a0c541954de78e06379a757c2a10ea9393698485308517462414542fd8aa2070c8d1428ba6fe2cdc349812b0abe4fe441d82ff27024bd44ba897b12e62cec5d1828b15c22b9c97c8a7f26be2b0c7c58611171e087466e90351c12028c17e81931d5d0a2e349812b27024bd44bf882d12e62f144bd88e712ea304c5e9828b070a1f8c9618c4925be1f947268a7715b64e6c55d8117067e1c2c25a85bb07f64e0a726c7e518921f8c8b8870f1486283c4ea8abd14f24a1c08b84190b760cfc7268845252634129c0c795227a1e2c32e84d5040a25a2145c69325ea25fc4168973178a25ec59d88e7185625d46098bd327fa08649c087e32586312496f87e5273229dc56d939b1576045c19f870b096a16ec1fd8e3f05160b5c12553999a4a1c3c5218a0f13aa2af453c9287022e10642dd833f2322393442280e71a0a0c9c145834927314e069e88a7715b62ab454e939b15760cfc25a811707120e1c61f83fb1c7e1b4466b52f58f3a4e0497a53fd864a0cb41a4855d020a06648d153839c7e4a4e6858cd690774a4c1c2883aa5274b9c96e8f15279625d44bd897312fe31445e98b3b178a2e8c41693fd2586293c4f08a1b15c22b9c97c8a7f26be2b0c7c58aa52526045c3088b8f043e1f4c1fd8cdd031621146858d0490774ffca0089dd142e292c56f8ab315ca2a8c9738ac1096a14d41c48387270610644c58be9022e20ea9ffd2f926be08649ff5401a79625cc5e2897b167625d46098c511e2a4ff49ff821927a2) (ReplayFast.packedGroup 6 0x133c97d897512f625cc4978c1316762f1464c93cf179223c44b6896f0a8242fc8cc8859187e4e625e4c285275a2f2435c52038f9616b411e87410abe09f4589918924062cdc9fe81fd8c5207f411481e2a83f18a41ea8010a4071644a0e8a9524062a0aa0ec7d51316506e6289122a7fb253401788c311e225ac4b6833527f94bee89192fb0f39506656f8ae527071c0c9c1531189921f2c988924f247a1c6438d9367282f056c8728c32a47b2d844b4862724794c463e583a307424d9c22f871926221aea613c7cb02ba493c61383730bae0a0c0074b618c522d82a0ac98b28273bac8d3c387234d5046386841d0cc5503e10c8324a81b0e8c1d09366a817268ca04cafb217d1a7e004869ea80f07c4a02c16d062145fe031917e9f8b003c7e25403853a0bcaa00d18915294ffe6099199234d3dfe7bf87e305560acc12553fd8f3e25cc5e2897b167621644bf882d12ea46646098117217e4f0c4208b1b1892229c57f82df03160eea4e5c62713954fe610f870f01d94fd61bf8a2aa7a3023c04683bc804f25fc41689751826009c3ea5199982624bc36c9199208d4f3e01b80350ccd4f0e3048975125e4e544b98bc512f62cec42c8c9918261f7c0ca80ed0cc600d42449399109d4efe23a87d09b430fbc6d08096a7730dfc54f51a7822e469a9ccc5bb15fe045c58d539588021b6431b538d890a0f029c1d0f50fc14e0673087daa6ff3c2c3cf537b811a023c1de8a2aa6ef463c1db5363832e4d7e0b881c4a6034374356527783e21f6a5a9c847182624cc93b8b5280131f3c00452f581ce048a860c703131626146cc8bc521824aa2975c5410a8e2962973cadd1a4a2b8a96ec0830b8e3992956c94b1335309610587950c36309432e51a18f2a468291ac0f30075487651989ff109d46d63ca865d0632187430f938ca34319347dc51978c26198a577c4c915dd4636712848912ba3664671513d904623e42364fe183263f8289dc5a305f9425619c834314a9404e10f90129fc3062c091446d888a111c23684ac9f9b06c458e4ebb8992168c9b94caf8c96025a41dc3370241002600486410c96192441d8caf18ea462404c81610d86060c75d89dd142e292c56f8ae915da2b0455186f90fa644944c6898505b60b547108bc50e8e096c22a91969d773f8c3618ebb26a62b0c29d8cd69d7720443618ebb0b5a1f4c4c5898518a22f143ce87e10a8248747e6939a9d7705542c3845f02f612c43004d01908e1aa2657c00910762eae15286e890770024324864b0c821b7c34986e513c6462441d8fe30b5a026436184c502fe46345d58aed26a64be466b4c9b9e2a477a41dcfe3107530ce0318cc6979705ec300483b82aa060c2c48cc7099e20ea2c0c4651a0515f62c083ed00f9097639187f882e70e8c91a4009825600240b9861b1a02326c12e8c3312ce135c6578bcb0afa4acc0d49220986713546194c9b99362f2c2be92b303524d9a680c61b1b2e0a1461c845f1d32080c3aa873d02aa4acc9d64c9b9936135426b8968993730cc657896884bb3f8c0b9861b001209745e5939508c215f41c292b3035200448da457d97964e54230857d0ae63aea12ec25d02e6186c004879d1936135426b939708be160c84a8fe0993700243ce879f02e6186c0958c33195e4e5c22f8c9b1a023f86299807b00fa4fd494a4c9b8c3630e401d803d24fd09760b9861b001204ac4b98bc504ba326c26a84d7272e117c2c18fe1212b0a149d68e9925661cf27f0c4d509ae4e5c22f807d0076249c00d873d0df23a643f189a7070a328a64dc12b001205cc12e861b195e326c680c20325bd32be0ae924f166e163c98992b308be1d548d0800e993704ac619807f00fa1cf497a425d8c36097432e4c3388c20fb489d849f2729097661c87831866097261ccd97050a078c22f8e9905921cf2619c975182631b459b425d84ba117c03f9095227509769ca846100f64bac95a417382e600245768ae715c22bac378861125c6498449d895b12ea45ba0c3cc390fc505ce7f18009025605cc3c081870b5a4f244cc8d9918a2326c12e921d0f39061e98d818715d22b9489e924f166e0e142c88c330fc5061e98d8187249e2cdc1c2859105b1061e30f861d0f124c2403f892712a600fc03d807d003614c4657417382e6002498d812b1a02061c1c287e31332265c6288c13108e3f8456f8ae915ca4b9c30886c71bde133c93b86a89fc31e747f092ad0cba08049858b3725be1354264854112d94ab63c192de9fc31e74104865d0f061e4c943836d0b1216442a08def156134062d693c9133236646288c9b0f3a097429984c90f2613ec32e820900c5326e56f8ae915ca3bbc2e08ac084bb16b49e4899918a21e746cc931b1936170495693630a8231ca0c3c173025609740c38d0104024c2c59b89690ca313548cf418784ba2b7c572861100122ba43638a4b26360a241bb8ec91d42209c551898b130a0b546cc8bc50cca36d49e487e3030e437212ec17304ba4b74100865126023f841b95301850e4b143c552dd84ba04ac680c65d1fc242aa657c7ed23d509760b98009025608249df90e50cba05740ad87830f260dbc14e8caf04ba00f410c822d26de116c2c283ed0b22108496e87d4995f1cd41668ca3064a340401d835308b632bc08252dd93164b746cc8c5127a24e6c3ce52778b22)) (q (ReplayFast.packedGroup 6 0x1f94377870f070a09ec29985572312299c5518333071220fc4118073123a23e44538115118e238c484846d19ba145c08781090ef6280436d911c822b136c2af892f1826348c3ea87d30b421b0c0b093111ce21d52052c009029e07f434f87410f9605c45688a07147627345938ab90a761064748879d01ce25d44bd897318de239c59d8bc51746185c3f28c4319ba402c3878385032244f43bb877b098220fc42486671036217c10c81c9014a042408a832b061a0d1c5444e7185da361a593c5a326f2406c73845a789921f2c2308b2702aa169c2c6414f82e213243e581fd00121a7c2d18fe3012e39c40a7899918a21e743cf85330a764c8c27e8a8501b20cd43aa8377152d39c62d184c90b8215249bc84fb1a3f016c43f414f8992168c04b84db047a1d042af87e10fca1bbc1c282b704f614cc2a485570f3a25d44bd897312fe304c63788e7167620b48c4814f147e282c4e88a8b1576298454e90bf06761f543e984771f8e347c686877b187d053e609892f0fca18248cc8c99184e42fc0a74c278122022c5198419088d053e1c285a309924d3c26d87cb0abe1f4c3ea86c31f8e05843aa8b2721ca053c98f40978f96025c80d90f113b50bf67308c511b4214243ce427b899213ec27e878113be462481041718d4a07f4004855f04f6277450b8a4b15be2b5c55986091c963f8c54889511212265c3f087e50dde0e1455987cb05fa38045608c270b8205c491e495187fe18244978c1316de4e5485f811703d6341441e88ed1eaa116446782fb1036104c1ec427b8d4a07f4004869f0e823f8c13d8a3f13a22b4455685410f3a25d44bd8973125e2f4c60988e7178a42fc08b87e10fca0adc1c08d0512a21c4424584811ce90e06691877707f509ee3e5827b15562a242a0838112ea25cc6098bc517461f843f286ef070a2d847008ab9184e246431384610ebf446c35b427b8c1208f43a0855f04f625d44bd897312fe24bc609919911ce2cec5e2882d10b2310c3f28c99279e1d7c5178c7315062a5485f83351a3f1f541c48fc7182301cc0b5924c8ebf24bc64c919918262f4c304854107fe329467a908b051e4ffc3af8c03a3122a023afc11703d634147aa88a10e6f0c14275427ba5f6170473841fd8012157c0fe8ad704f61cdc559875f15222b943668adf0e06292c50b90c71276265c9518d250fc61224159819500e6227c60146cda8121b32601d0dd23051d7e26485ad06f6018c9e0473795be2b943818ad70d96292c50b83ff1166300c39b909b09120654496884f16ea0acc692427b83fa09ec2d694210dc24c421eac53509d509ee0fe8ab30f9616b47f1827b02e31d7c3b086e102e2276a13dc27b07a925a615987e287ab0f543e5930b0eaa467c59b81550f1225a49d6828527fa066c9ac8e9884f72a440048ad707fe2b7c3048a4b142e2774144827b0faa262c7308e671a462dbc0f582fd09de139c0638d1e85fb150c29a8a6723e22b0213dc3d50f96164459b896904f64ff43ac875b02b618040cd90e483fb16b4004855f03fa397c60882fd1476281c568929915a63bd43ce853b0a8e2ae47a68a5e9deb25ec4b98b3b178a349467180031e150bf660881fd1fb20bf426485ad0f9e4b7a17ec79f05fa1e72284c53309921e5c77a42fd8b5a1f3c1bd82fd218e24ec4cb85091266262c7308737243a2a2c9cd8547066a298489d8a9ca43b10cc67145098a6613242d6855f0b22161402d8e192736338c8b88859091214240ca921c85fb2a3429d8547066a168c55e8a6305fa2a7a7ecc5ad0f9e45fc4ba90c706f625d46098adb151a27545078a430512136c2af941d06ee2a7a608c1fd0012157c6088a3b140e2b4494c8ad3155615043ce897b12e62cec5e28d2519c6142c785d171056612240ca884e982307f434f8c1103fa002472f85ad1e161f3c97d84cf25bd3c2e7ec8f0b12ea24bc9ca87cf0b5a4c2c4b98bc512f62cec609855f1486283c4ea8adb10b2329467a828f278631249cc8abd099e467a608c74118213f667858aae98230a242d6823d0abe0dec738897512f62f4c6098c1111ce3f643e986cb0db2290c4ea8aaf250e0ffc2cf8d371636507e41988f70086479a7ecc973178a2a2c5468a83144e4f0c8b84e718f3a4bec2998fd925d505c698585fb0c0206fc0b88e710ab94ff631483b3283d353e2ce8e9a964f1f2c313846107da353c59341fd8b5a07f45e5c75f0ec21b844ed8b13a6162f2a0fec5ad001207f458984c907aa1f2c2d1814f166e4d3ca0f8918962700240fe85ad155615043ce8973178a25d460983d50f964ff49858755166e467c0aa8b1312314ff61ea87cb04fa4ff43ea8591166e16249a7891902b6507a4a6c1810ea907f64a681fca8431f2c8bf494d8992136c2d683d50f96157c2d18be7269e2cdc8cf815b05120deca0f8927005e230c4a688f106ee25ac19a8dc5283b18243e983350faa1b643cf8fc712f6009c59d87df032a0e1c33180030912213a9fec7890f963a6435f86ef0b061f8c901c38506e535f69278d7d001d0f563e5862708c20ecc1ea864e979305542c741fd8f9616b434f9203155a15043ce81fd26161d546ff8b37233e05544938b138f122f220fecaad0f9609f458993fd166e07f449353fd8b225072901c7cb0b5a1a7c3048fe324064c2c3aa8dff166e467c0aa87890966) (ReplayFast.packedGroup 6 0x19127c6c7c51f190b0e39387c50ffe1fcc2e286210b9e1fd40d48c7f0d0635d416190790d813f5e2a38fd69afb05746be4b1380c22c4a9c4c3512711076e3c881daa4ff2eb493f450d8b721432846c78121192fa620e8be893a71e0c4e946418c321902966c08125994b4696392d0a5a7131c96952d9898e4b62906c01324193c463998f10a39b151c8e651af8f9246ba781c5dd1e05001e1428006844318541104c478026311a59bc7c9166d15d63e385748c9f1f3c32752b983524ae29b0c4d526c100362a1800ca4bb006492e526f8c2249ba8cfc7cd233d48de91b813aa2071e44881514f874a453a053c4bb014d2dce3c98b7289c30d242704c998f963262700c5351c014eb63ca8b4092ef1cbc4bb46458cc21912855c77f21552bbe3cb8aeea62f1f3498b428b8f120a2a999c549266534ee3128d3a85cb0d3417252538b96494a706c61f1c193e9e3e28fa696670ce45994bd984722f625b1c62916c5490e3c79242a71b11a49c653418f9a4eb2991c789268149b63cd9322a053172c9365019810a40621e0c469078113e627c90289cef148c73b43dd87ba118a262c2a50989088637e82210cc94f0637e91e90cc94ee637d8afe8fd30e1c38787e8a7331e2426a8b5ea707154c3e04d21898234827e7c2051f9d4dce3819035132e1f8a7c8c55b26b130be06285391cce22d46178f91062122c6185911d116222d436a86d7187e5052514c55b14514d7e300935f0b0d3fee3e5861b0dbe195432b92f71ff54d661b387c2a6ab0a6c3ba49659126259299ac20516bd3e460f28f90a62320342ad83650f852fee3c88bfaa5f71e441a587bca21f2aec29a8abb151629dc8878a60a5bf2fa4a0a510f896a003619b800ca20b0bc4134826b03ae4542808cd9921422f440f2910483fb07f45554db1a0223baa4e9c4d709aa36c488789d28efb18241ff877ca50f4a1c56e52c986962c423bec77d09cd44565498a7f1f164452951c3ff16112db657386c51ab2434c5b652a194e22a5c0498abca527414400792aa92c7258c22348b3a52642d432288b315694a4e5758ab1263622ca946c171216a07f494688b2a50f2afc5588ccb15a947be8f78ad8a49b2b5437c8ad8a36b020c99a4645a6361bc457346418c8a19048da52438992168c2aa84fa975f2ebc331523d80762e0a90ed33d13d947be55a83ff25912c9e0078b26a2f3156c791513b8a6a14f452c510f83ae00f2830d06114e143c61a587911b7e076c3c58edd0c4e4cf2847d0c7127540861ff92a09fb32b0c3818abc9f87367c5494f71a5322b62789caaf0e062ad2785c53715613bde7b88ac09cd30b5437e8e689deb082c8f74ea9951218245454e998692041273ac49f09360fb403f47398106020439c4e71900e0e526cec8770365364e1c292429b0b184477b4c9988be26ba62ac19b034a04fa1e8c3d10cc5311e0078011221e246260fc7c70752493c03d43b393b60eca5e5cc27147d2cde1d291af22512c9e00880131231294655693f7154d272e7f0804105bd07060e0860092ef0e9c5b0807c92a3189c2309178923b17143f9485f89aa272a34fc0f500751a6662391708b4f1dec6ce45739b323492284ca9d066a2a2a270c4cf1e9632a479e85d30bae31fa031c2a500c50e465028a2d2721025e14281e28013025c004869885fb18a40f1427b866a29520fed0b5156105c685a8abe812f1a7c04b82fd0b86171c91082e715da1704561853b0b5a002456c8ae10c1205c4407839103fa1e8c19783cd03860dd4534833b152507f61c88ae1158610644bd897316762e8c69385170432039c60f41718f9e1a7c04b82fd0b86171c91082e715c21704561841915da14ec2d6800915b2182413d81710f3a262c4ba8973125e2e8c30b8da119ba1bbc259877b1f1607f454993530fa629443618efb08db1e0494941fd8f2e4dcc27d80451b0e1b0c1a3846c82e3170c2e392210b2215cc2d2930b02e207f2236cae10c1225d44bd892f167618e47548d2685fb462404b800915b209ec4c58cf115ce31b45e58cf115ce37fc3e58b3712ce0a1431493fd0d72056c3ac875b06e6066c300427b8012025c56c8ae10c122bb4628879d0f3e4d4c17e8541156907f65768efb263a07f43e883ef156a262c628879d0f3e14249a941fd95b20ffc98e417193b61c6c789414f925e31bc27088ce822b36143c5410991324372052c34d145a28149aa4097801207f404b80a528322b5a052c0090e821a7c0fe8097014a042494c8977253d04260848adb27363152084ce5f047a392c084853b08323a443ce80e7006625d44bd897312fe24bc609919911ce2cec5e2882d193242fc613885919c62f443f28219070a06441958c1f00e62bfc1978a9f114e2c6c3ea810f82d62802084d383157902963e7809703fa002459380a52532042455540a59cbe029456d8aad0d96150467941098a82364a052c4cf014a26644cb8c510f3a4a1c2e0870316a5029672f855f0fc21f9462187030e1e290c50789d5155e4a1c3ce8975125e254467a8a8d0db64ffc9dc40978d3e029456f80090f9605c45938ac10832168c264934f03fa2b5c30480971fc604244cc890b1b32000c2d386ef021e145c073940d1945043e299908f09f613f4533878101a603645b1807b00fa3f0a084ca910832168c3048e4b1496285c11e87410fc2))) (q (q (ReplayFast.packedGroup 6 0xa949ad869110124bd497d8ffb22f217b41c283a102e6004c00789532442362c97291ea8bdb1f3c9e187ef020a4d822bbc013001e00448f58d8b12a612d420c9100854b46241524571901a41b41c783510bda0f3419282bb26dd0a9615285c30f9e190c2bb930b0ae2515487245718c864c2c15285e70b4a15dc2b885e30f9e2d1a5d2c61b04fa31d435f4b479e4631e43df8e3121ca039418e80b5247924ae5708ac31f164bc45758ad919ba2d1c7204735960a2b72321c735054a16b4321930325d9249e1aa8bf118fe0c9a321c735054a170c3e78bc928aa190c35a86291a064e4239ac92b054a171c2e18735174a135426b8e7726c20e140b98926974b1cd415285c30f9e2d043c5861d08ca340c5d287ee92570a942ad9429008e156c2e385c30f9e3c8c1ab85f1027e03cc98490510f160e847f392c48e6b186c321c2a50b8e170c3e7878b1fea2f242bf892a82770d940e1855b027505c60b88aba8817298453290b514bd0a968c482a4800f1f3c71d8585269e467c2058011000e0a8461c4583a616467a2bcc4611bfe4c2c262931688174e443138461081a374442f8e75085d0a96152935b0c861cd450c91ef26363be426a84d72722429426b87cf22ae160c2bc840aa2af0dcc13f81dd1fba0304192440b89aa10b426b87892636161c0aa9483081612943aa82a121d24d744c5898d04323664710874725cd3be632182a523de4c6c77c90a5870a403e94087e29df31f3c3c58643054a04548f7873526b63be49c881e103be0dcc196948106493be698d8a1907ce0fac2c785850b224a1c3e8898b131a366471092e11df2356494f928d14ed3be61aa931f064e102c23585f722f1190e15281fd0f9e2f241b6878909ae4e441428643070a515422f93970d821b0c377807916872b8456190a515b125bea128a9c8c87135c9c88789268205542c19397289a42e41a582290c861a74514436d8f9e2f246df939102ba493c2c7845f28a90a965a1836d070a0a949858ef90f12135426b896f040613148074ef986da0e14152859116861f3c5a0878b0c0e1874493815d0b1e112c6e08f0f15c22b0c5758ae725c63be493a8eee9e1f4c6c3f1436d854a4c2c3e793c30baa1fba152cb4326260a9471d838512de13543c4817306da3c3a88fd31b00f13c3e2c392f7091e3c3c0308203201e3f8ca264f0f8eaa1ba432a817b223d25be26a84b322ae254c00d896f12ce19149b9841917150a969898b4326b6135471d939902aa51fc3aa840704060a947875483a64a4d34a40c35708d551fe26a92c728fd4e6671d87cf0b0e43941b993a304fe07640ee80111fba4e64192848f020a04b488f53139c762d0c3e7923d96821e2c3f7861d174b0e14493c953124e25bc97289668fdf2d043c5861d26121fba5a1c7cf0c362d0c2d2930b18ea4c5c13e93130af60dca5a1c61b1c7637fc7188b4302aa160c63a9396968737fc71d861b26b6161c22f892b8f9e52041c2817307422e9491e801b005e25b4493896f12d623c44b3944712263f4c20c832f06aa0d5c7758b8b1f8a2d0c4955481a68251fe01d934ca8fb196c1518654a8f750ac0ad93c3268201eaa15c081010650aa96ed0e526164b72a14c3671dd94d6e0ad80810f9e0e8c7ee837321ca4f0c07b930b26b650a496e530d94324c3456a4cb995162a4c65c8a88a8f3018437654779e262ab2a3ac9d5141e290c58e5473939a281c51d8b1ca8e300fc01d8530a8df0d8c40586970f79512607d835728923cf2a36c2e7045a09a2a35c79102a6270451789fb20de296469790a0a8d30e842015467a1423baaa32c6cb1519518e0819050a8c30314092545f93c61952a2ec367270533fe3c88cfea7df2e0c63f8c2ca5eb0d5475352c9a5ea14c286ad3ef15612db65708aa515b22bac53f8ae70c8a43545b68a9303ca4b22a2dcad11e122b4a822c3a120894b6e96d8ce2a8b32b44569893d19c5515e53f8ae70c8a4352a2ac3a107464832a29c2a3042d5146267852900b61612a27c155289b0a941c14c9f81f6327aa25c2a1042d512663f8328a88f00ec01e8328a88b154c2678fab01f602642e98d190a59176e3e785daa8873564863895aa61b2b4454d8a75261a2b4aa20c3a5145950fe54a8aab15622ad4557807514dd240e25a890283fb07f4556523d8f223fd45e4803d247950f603086e8a877186c1028096a873340c4b354378cba04ac32b543595f2101a49fcbad20a224fa8cbc41b232d50ce1f784449fef08647fb54318f1a1a447fe507b82aa0dca2edc5db20f550be01b8033006a43e260fc3a9183d25de4bb815d1bd9307e0ad9341183d50b686b8a76983f02042ed8c1f2857118432749778f9e1cbc14189770c4e11843604fdd864e3f741964d1b8fca1f841c286ef16c12f263138d1a87671f3c22f8bc9076550a6230828500f505c60b88ab883fb07f455a5427a34e1f92a12d33115353ff630d8ffca8470d4c9245421971a38029acc69726b144161b19104a83b2a9466c8a68a8333e5c5345409801e004c008896ca7ff0a743b853fd9a0a20f440a8883017e0c2c187833103ed4e2606384e8a5bf12d496f4d7d8f9e35f203ac6c500e949fe3dc938893a7414493f4643899e274a320c6430c813c461d58f1098cb151c632446d8efe11b2328c7cf0ca14f0e3e7924e814f0bec05346458e82) (ReplayFast.packedGroup 6 0x4c2c9f285a50b22103c295878d0f223eac0e2836d101222cc30184af085e0e4454a946b13510e463ea898b1cc236648108e5f15a23dc4331436d822a1dfc00385c10f06350402d858f02b6153ca28930b27ca1644207852b0f1a054c3c081fd06da0e14a2a8b4b06424b444d781e3266e397c50c81e50af21f4498d8b2528b10db63bf85c10f06350402d858f02b6153ca2885910f1a1e441b68a190fae262c730839120424c321c8c355085e10841c84007a31204541d985c30b8e10bc2d680070f1a2d0ca3483a10bd22b8455a8ac315b22b9c70090c7121117a63c687910bd22ab48378aaf1e26423c52845e98eb626643f087ef065e0d5c2f485808fdf0c9c19280e7043232b2217c92b124d0ece00381150f1a10bc2578c3921f60ecc72f88090f221fbc2c88fdd022a001c3c6842f18721e441d990fb095e20243f7859110bd1ec629a8b08885f04540a9878d076643ec61c895307424f0c855800710121e0c3c0842f180a2cc49b1846b0f6217fc196857b046610341f6803c980b10bc61c81150f1a054c1d990fb12a60e849e18e5f0f061e041ab8fe71dba4c9419280e7043210341f6844b1a322b8455a8ac31f164bc46024d19822a1e343c88cad155a41bc5578f1316a132b672f875b131632b4810892d16ea34646788ada9a332f4433284191fb132b655c8ad1096a14d4602495380262c9c8288d7b002248845d6800f1f8a254c461802f11e20cb40f883310d960e148678eea9873045487d800710121e343c187810d2e24ac5b68927095e30e40ae936308d618045f8930b045210341768e750ee530e63c1877f0b12163c98582ed19592cc6855846b064d249e82889268767001c08a87830f020ecc5984b6d90121a5c7c84b318f1a1e44a3490fb20a22eb4493832906ae3fea495c355208915e65708aeb154a515c56c436d8f0242ac9e181550af251349f98c392721001e08a878d03fa001c2d685c30b8e24ac9069303074240cc1418f47112e0cb419283571661001e08a878d03fa1e4400391ef143205c488f84b5070a1f4c85593c31316056c485875b06aa0db4193840f01ce14d428a436d822a1e343c1878106aa4c7c516939108b610341f64007822a1e343c887830efe1e0487d80070b4a4c2c13e836d28aa4f0ca2693f30af24ad21b6d30b04fa169422f944d0d7d045608a854f20da04545b68fe306d92db63e785c1099e350402d858f1012153c04c94451a324d8c25786029167499c4ed86ba86db04542e0910f099e350420787cf0a9e51442c8836d143222cc1c28dc1233d22ce08a85c1099e3504207910f0f9e153ca28859106da511450c805b0b1e057465c915716da4c3488087d1131622cca16519f95c222cc56c515781320d5451683e7288d0db608a85c1099e0db4887c4cf0f9e17046a0854f0a56016c2c7815d2612026244bc7cf112d441630886aa9b8337047875101a6622a7287dc5c726b541ee30e861f00f91ba632a947d0dd13be69cf8ada8dd750f4a2646438b8e51ea2ead30b08ca1752315d44d0cad0f1683d93f285df12bc2e1877305de0f1498586008bd34a64381910e8bab1f3c13f836f274616322c0d3d515a50f2e40482ef261618041e587bc822b462408a45778b86171c7fd42a590121a5c8828f91008904567f18581054a1f3c4048115058a0b2c16490fa822b16041d0862b0b02021421782a510121bac25285e90f7617542bb8e5f0b5a160404080851df20a943e7880922f21efc321832f022a2cc4196821922022b845618a7f1c9229a2880d45b27aa3c248878aac8dd718ac2c08085085e0a942bb88090dd6175404080850f9e20248bc8643022a2cc419682c105760dcca2787708bab1f3c14193f106e605742ea46eb8ee61dac15c82e30dd61f3c83d89daa1f745e41968ff588d60dca315c58107421604042842f0aee4f0c20685d5054a15dc72f93c30b0202040428ef90f9e20248bc810526c20cb43c582330c560fac2c2859110be3f7655a92f11fe9217e3ea898b1b321d6c94f8aad1e2629423adce611b32408494f45d596c2217c03e45819fc60a942bb8ef9168616047ee875b0dde17541c2880922f24d6c7fd849b0e324d7c72f85910b4a0714301853305b22ad47fad11515b1175615285771df22d0c2c087cf10124f0c7ee875b1fea1fbc98585d522f21e2c082832d03be08ea7eec2a50aee3be45a18fdca14b43eca2647ef8fde156c2fd4fdd901245e49ad94031ff612bc3f784c50ee12d0e2d685c30b8e4edc0078fc51af6004459391eb2812362c910940b118600bc478860913023804725859d1212242c6098999284d16067f182a50aee3be42c0880926b63f741c28ffb095e4854377871909364d7c2c882d916853fee6fc8fc5164e47aca048fd3096a00327eed35b0f9e20249e18105065a3f745d68155095e51341c1829d0ee916062c082a49feb020ca3d873e9df30a94681c80920a91946985865096872ad477d8b428bdb1f3c2f68372968f00647a047efa3ea18022f6ce3b04fe09d4328807c8b03202478f4577854a1a44404917925ea4bec3dd8ffb0a6617b42d685c30b8e178c2bb83a10b02190e73b93608b031f3c3c587ef0c3a16022bbd4090aee48822f6c2a510124bd48bc869126b617b404284af242a126c9af85a52616278c3ba829b1ce6273c1f084068bdb)) (q (ReplayFast.packedGroup 6 0xa5e55f92a70a21030614b813b0f9e001c06084d5099e15fc163831b010206a41b9934103ba1cec889431b802209fc1b982cb085237a2163c0c109ae13540038d1913fa006c34786870c85030614b813b0f9e001c5aa80c125220b1c3d78b4f000e04ec14b87cf16aa0304948878d058e1a3ca2593b0858f0b1c040815b03524d0439d87d6858f1f3c6568011276209fc1e240c1800e0304343868f052e04ec163831b121e00aa18dc5c7276e003c6bd8d751f8a006c3778c4724110b1e09d85c7000e03043e7829725fe0b1c33a878b0f5e0e8419242c78182001c34386e702561f3c14b813b27da0b1c44b857d06e50b1e61c82c68183001c14b813b0b8e15e4656831b06e203021e5c55b28510dc63e7872b05061b0444b8461007d0c6e2e393b7001e3012060c007052e04ec2e38cad0b824bfc1778897271e030499042bf857e0aec33e42ef85820b1433e42ab8bc6179c3dd42978b8604ee003813b0f02188c31286210c320a5c34588090f76153c2ad82ab28de2e24177898300fa01ec7fd42ef8f9e01fc38f82ef249d0aae40487810d161eec2a787bd0c42186431286230f121f3c1558983085247546ca803d12ce246434086ef16a6265c47f87e28557202434587cf010a01fc38f84af249e485418d831d17e10a5e003813b0c42186431286230f121e043e78297101a308c1b889831b2a26bc03e807b0036230c01788f112ce25b448c891523d6244c25a8b5312b6265c9b490090fc6352c29a911120ea1b2415581950b3e2c721b8c7cf00fe0e3c9274297800e04ec31086191432189431187890f9e0a5c4c18d9500fa01ec00d8967123225ac39d891322ca2d4c347895b1ab23f1214bc0070276188430c8a190c4a188c3c487810f9e01fc0ae924f1c76163c1c285910936125c14b868f0cde440c3ad87d1130a2f144c68e21143222ca14bc68106361ef42fa87c082771f3c003813b052e1a2c404871f095e0ecc3b9876b053e4c2c2c286010bf6161c3c1855b07964d8a14bd1891fc6001c09d885f168635f458186870d1e133c14b82371e26161c0aa8953070a0dc40f181e51b8219c47ce8a190c9e2bac5528ea314fd193e50c92810fa6262c730864e9b8328648078aeb154a482453f4953846e00541928953092249fa6bed30b054208dc9ae4c9995aa29940068a7a8fdf1fbc5584b438f9e217c003929102762c0c5a18585091e43da5a1c00716061a3c3e7885f25221e345aa930b04f208dca2581e29607001c09d885f046e0e42528c4271a81217e8c480070f9e04ec9638b55052e217c34386e702562c0c9da80070d0e1a3c3e7924f1c760e142c88a510eb719c4a1f8a190fa2262c730875a94a328643e8898d130a38845e288b38fc619463288aa490bf001c3e7813b258e0ecc2c7815d00fe108c1f6878b0f1a1032328caeb1ab229fa2f6ce610c7a0c144544583956a506456142978f9e3cfc22f872919324b1c985858482771f3c003813b0d160a5c2c18019197e00440ad8d2d099e10a46994583800e04ec3458d19052e260c5a18c050ca2202414e84c50eda1dd439085f300261eec0ad83a321550a5e34587cf0e2a3d7411a85830ca2133c214423584fa1b8435c413b846a133c14b8019000e10a409d85ed2762020439d8d3a8eb70ffc9eb45ed846a133c14b8019000e10a409d8783002a075c1508683261630e42f64235852e006409d87cf000e2d54948878d1a5a056c9d882350d1e512a327d43f0fc63dec33842358f9e0064696815b002208d49d892910f1a2d5465687d7057e193c1509311042e0d8c02282688c9f00643e784650b0a163c2d2815b14a10a5e09d80071b82193c00387cf096204ec3c587a70f5a1ebc87b912126160a5c3e7875b06e60c949c7815b17591d6e61c83a1033635d2327c13b000e1d6c4c1923b007e0f8c3278081195a08e4196832506ae37c2338cf7715b10e4e3c68f408277001c09d817328f622ca09dc00707261a3c343813b09aa135c4fe801b0c871bbc26a84d7122a24649c2918912d504ee00383930d0e1a3c3e7858316aa12c403086431f22038c42f8d7d0e5619c490c8d4102763fea7c8ce3b001e13140154d7d90be1bbc3958d7b00263f1462392090035217e4fe84611ba1190e2c180610f9e2d54040942b0c8601ec6be819b01ca1e9c2ad86028727001c68c858310be190c1c98f9090bf1f3c65693c310be3014371846100261cac6e84f91800e34643e78b550b0601847c88cad289a217a7c8c3a30c853cfe22f872916b93c4e24d84971a7539d65528f3f14fd370626a84d72769346626a84d7180932b62bc8c7f169619f261cc2cb0e750b1e1638682980b00f401f867e96871f3c2c2858902b615e41f1803e9607108c5814b3184061d52592c013002251c2528d3f3276126be311862528e126a655a8a9314fe29a40068ad892a708dc69d8e93064a126c9f0485fa78651ec0158013002200fc42f475b8cfe19ec164873a8bdb1f3c00393b50f161d6c39d85ed2646055475748b396c21cac008485fa4624cfa3f7c6f3155d1f5e3e7867d046a07749dd91648eb71f3c341933f03ba4eea2f4c3551d2915e633f8f470cf50ece24d84970cf50e4633e849f0cfd0db624d9314800f001c1d2915a822b0ea41d3893e800f462408a877f000e17043c18d4100b6163c0ad854f28a2) (ReplayFast.packedGroup 6 0xed244bc3330b2a33f23e3ca970a6e2a522bacab507fe2b621b6ce5b156501de1b685710aea01da2e2c72f112d15d62e289771bf90a5e34490da80ef15d46d1829700ee2b944018ae915823dcc56f8dd500ee2b944018ec915d101de03b85758b8a3572053c6cf0da220f203bc0771b2a133c05385c502b62c9414bc5c50f8e15d203bc80706da17143e38da31ee601dc5578abd15b62a7c29b879d12f62cec14b832f066a0cfc4d583a522fa2a3453c82190452493c37780ed258e01fc60d8ad2852f0db45578abd0a6e200c571879d12e62e8c4ba8c131486275423c87dd0abe045c7318ef91a0a2484700908d176501de7b9880300ee254c55d8297157d254e401836d0a6e2ab455882978d8e477c19789ab04324e84764407790060a5c03b8abe852f201c401829700ee2a8214bcda3100617143e38077052e0cbc19a833f151e29ec1d2917d2882493c37792c700fe254c60dc61d1c850a5e7b9880300ee2b744ec8a4706da368c23c907b096a1f742af87a112ea25cc6098ba3022e306c2ce8cd70da234144908419052e464c846c1930b7d41ee03b8ab09ee7368c39885c522f93be636a91849d5706cc1dd4e65955e14dc55e4da3814e24fc3e383a902b64b722bac3a522fa126c24f857526f135f69858e6495df4afc62e40a7814e17143e38aee814f029c6be880315d22b9436385c50f8e0e9c2be8ec91d562b7c4c5898d0dde18446cc894b0d52112c9bc8575081e36d26cac4cf0b8a1f1c2c48be10bea14a26bec3ab014e1f1c2e2889705923b9c37791f1099e0db4403880313560cbc6be8ab1148e2b8c55089d914ca2f942a28cd712ea254c36586cf0da2304c637907b022e390c41e8a8f06d2220c6ca4d7d90060db405385c50f8e0eac44b86ef059226ac1978ee723e2133c4038d7d155e2a7c3cf897512f6304c6378e2119be298c08b8a4313aa0cbc3e990e90da61b5483d883d1c86220c54683691b2b3b8c06291fc9afb0db43638c37a5d6335a053c7c70b8a225c16482c50dde0eac6be88071006020492789ab065a0dcc6ca832f01ce050c0aa92cd07060a24053818b9b462b92053c0a725422afa053c36d211a0a9c29b84b523ba464c4ba897b12e625fc01b8bd318262cec5d1882d186e2c1c77c8f73014e106c8528a431b1a29e40c5901f1ca142966098ec9206a1f5408b8a4705f24462846caaf155a2a54558930f14dd411e4c58ec89afb17146be50218d1e1b22807c3e308513f769058f509f571b943b74f918c321a1433d4b25801e2c926fec3a51bfa51ec49f4ef58f2a3bd279fc7810c4a27b277ecfe315050a5614a82869dbf08c492a4ed5806e00cc89b89fe9943233c6504eb9806e00cc8c889fe9d47189411583909d330ffc00e4e5b87fe2b5a6f4c6191dbd254e3e38ad512a61e726e0c9cf04121d526cac3251d320cb26bec7c70af935d630c91129a8f1a1c30c85789a5b00cc6ab4d198c421a3c3b94cbf865e492478a4c8595662abc96b8aaa97c32f842c74c5b87564d0a623ca272086288a61cc6cb15b5307e17393d2949b1e5c5264be78756492a5f0c49707c634b20d0c73903421fea5c4cbe10f3d1bc656f86110de2209a524c61914912c1e5468ec9151d0db6264836d0b462c1c60f836d0b4613245838977127d25ae10c8bd086db17144b584c90f8e168c2c2805b266617141b688070f8e0e521b6c36d06f617143e3917e96a718042ab936286db13241b685c50b461f1c5f3858502b645f41d2849b26523d1c192931f065a0da4094855709f92d0e207843925912cfe1758ed49607187c101865695df0e9c3fb49fd8f3a2cfc82349af93c64fcc32c42a385da09ac151876e8dd318641d98e5b0dd125ae2e2896a93071e4c6bf496b8f8e15f48be83a50e62505c49f495396a625d248ecae50d962b5a48ac22f24a922ce11882f6912f0eac3fd485f8662294a3d7c0b70b2213fa323c92f182642342c8893286db1ffc1b645db81a61402031c559099242a403185590f1e0d7c577812b0f810db61b689770bb6191c6fe893e8c8f1f1c48e872d0229176680d86bb2036191c360436d89921f1c3d785d90fee0db43f947d78c8e04aa3d7c4c90f8e168c92185c51cb616123b9c72b1df91d6e21485788d931e446a3464f880e0e4a321c79118ad178e11883551e9e3a522eac6f322222af2070c0e113d915fe3618655143100f601f803d00fa301434086210e7515f61d38c5a8ae303048ad87cf000e17143ff8c85022903063e780070276030431286210ae2056c0d483c48aef202c5d84571800e15c434580c10c32188c3c0813b0b82170c4048a29085e4bec2bb84290e4208e434045718afa03043c0813b0b8615c22bec007018215f434786210c4604ec2d685c30afe1f3c0ae800f0742225c87285d48aff186431286231b2a445c00d8967123225ac16e86c51d7115f600380c10c421894311813b0b82170c214857d18fe30e4340457d8afa4594340807d0582225a2bed3db058a225c03e43c5810247e21b8ccbf00210c6e7c589a88183462409d800701821a2c163831b197e171c008431b800e04ec060868b058e0c6c38a8f5d0b8e32b41b891648637001c060813b0b8e1f3c3458d1916aa0b1c656831b180a003c177889686371a2c163857900260f6c7038721057e20241c990a50ed90b1e24e84a10cf5)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a282cd530a6113f627e87830a0911be23788fca12f188484b505194b629c4553800d157140fe89d851085eb3354576429385260bd27dec3491e792fce88c8bf30b9616a40818fbc9ff73b2454f4fc58b9a003a7d1c8030b961fe2799c53b23253b5e81f8f2e9bf348542fd4df7949a081c8df4de78a8233326c5d195171a30826bdcaa500ee2a626a3c8ad13092d2e76f8c05046237ec5a581a50651178e30c85e296f31f8415b87e486c30d845bc4ce9801e173c7d14bf9896e16c46fb4bad8b62379a59bcc2b11ce359476b8444964f20343e14b2386aa29e2577c3ad001d0fae35d89c30ee20fac257846294731344295496d9de60f9433f493f8b962bba48bc59d0d9e1f42489cef9163523fe020913c91e3310c38684890cd1230e3bc82f905f6206c72788490e1e199201cc6890071003e007893f2441003e8288bad11fe003a017c91708ee34142d0828f117d004625e85b102ce14441eb8456801f244c628801b26ce46246bd80110026003c47888c3005e488c493c3351dd524660d88a009227006c9b38bf90f3900e630c867e8037414400d93ef1fa5006e493893f244200e46bd8011001e004c48c801b20a22eb47e282dd06620cb44898385007f00fc3f147e799d20cb201fd163133d00f61aa87be807341445d68b27007e2034008800f0026246401c87bb007a1e349c84039807e0d4401c47b9984216c479940e1897a2cda01cc80d0fce24640098011001e00e489987bf0f1a1e3c90692930d1e3fea01fc7e70022004c007803f0aaa156c51c87b90f5a2c8c910896d1a8e1a3c0708ffa964728e43dc9051175a2c8a51cd051175a2c9c48c80130022003c910803d12db1f9c8f580110026003c2aa896d096a246400d8bf91b16001c51c8b378b62384a3f3c54f0fcd2c9e1a88b2387360caa3f3c0110026003c01f90510a5e172c009800f00222c8c2678a39007e414429785ad0f062c9c4b6891900362fe491089130fce35ec4068f5b226a37e47e980c50fc22664585ce67239d1f9e009800f0022488448c801b122600fc828852f0b5a2eb49a68329070a0cbc1aa87e71f8a47844cf4919a0a2320c8288bad17063f4c0088013001e23c4461802f1af6493c6fc833316161e3c404855520aa1eec7e28691123207c459b9221065a0e14a334b278a964922585c0110026003c4b6927506aa41445d68b831fa6493c6fc80c51af60ccc8ab91eb1616001c0088013001e25b451c84b71f8a41445d68b831fa62fe408d8b2725031e3493fc691226d2c2e0088013001e00fc8288bad0d16153c58551578022004c007927f24ea0d549278df920a22eb45c18fd3007e141c94091571ff54a0691080110026003c4b68d8b000e28e42d89281018a2fe420c8902a503001c51c80110026003c2ca896ca4ff1ff459b524f86ae49d25fcc0130022003c5fc924f1bf20d5ca23524f801e00440098533249e492429e91eaa4eb004c008800f288d499e0f890eea49f0044009800f12da493c29a91eaa49f2fe42a194491bf149262638b2297f34d9c0088013001e00fc82892950a82151c4b68bf91bf12c2e585867e9aab1b8c6aa4b67834e1e5c0828e7716cd48f60c185aa92f3155c7d7497192f225c4130523181f203d41b8803aa453149c0d385789dcf1a3c5ef92290bc538363bd833b061530166fd842504621a2430c83911dbe3b9c6028e931c1a518a301c5fb0c0648560be81c4a4170d5477651fd88a21c143544faf8f263eba8f7c9512871470e51b8077149d1d9e3b3924295f71f4457d8f64a1df433c877519f9e5a109430c86871c1e075c12b864ea0b3155482c4d898f8a36228c2c6ef19a945fe3e690790d6d02a64f680a901c13e2e7c580771d4b3a946fe8aa6a2cb2b143658ac89d4b37f4752515b8b2a2a528abcf910e3e351a89bc8090a9e1eea88fc5cd0a9e14aa88cc5cb0bf5405e8729016a22f1f3c66350eb8b223c32849d05b21913e062a584c721262d9206fc4c70f1e140406f80a9002e2d949b6852c8bb715643c784cd0bb5306e8758ace831b2ad40c6941b15d92c3e2b88ace831b2c3c2ba8ab515b20bfc730818d222e2a9457082a50d1629fc98881f11f0226a2587cc1b0aea2ad456c8e671cc2293c50d89e115d60e0436986370c7e1ddc307860d03e62c3c2754c1b9cc2306c55a854314d215d456c818d222e2a94570868b2621306e55a854314d214cc2ba8ad915d639043698ae11eca29fc0608c1a831b15d455a8ad9075e22d4730818d16da29fc19881f121962dba0c6c8b51cce29a4a0e80c50a86063288bcab51cce39843308609000e2dbc56781f1096e29fc5b68a69222703142a184eaa21f03ec95551038f0a006487dc1d71de543de0f886d3219d42ae2098417160142963c18f4b06520c9c2e685c918fd423634787bca0f71e047b94c0f930a0e146074fcd816e27b27b9c68f0bc511961d98464876f0ed41db82d11f990bae134826705d6085272dd0b515952c665748adf16322b92004c077001137f625b84b5156d368e0b88ac29b2b1e1474a82311e9d02ee19d82fb0175357656c8f8b156a15d49788cee9a331254250860292cf132c266896681bb03741af855902f6050267ec4b7159d306e56c8aeb159e0d9c8d887830b2a444498e8ac31a3240a45288b258a5603e45924977848a13aa4a9c2dd2386) (ReplayFast.packedGroup 6 0x99615f8264a14f188c312807a9ea7109450e4df9850a1e240f1864d25c930ee0c68c3b15b1134e29292d109a60d9c64f44d38a4a011c2694afb87fe2bea269c553098e134c1ab910e9a8f0cc458290f7131534664068f5a95f71b4c57d4b5998fa13a228dd2d10f062d6428d91b092e3351c2b545258a9e01d43c1906c80eb01d42e485cd1cee134c26892d102e64d320bec4cf09a64b44140921f22964d0203ad2af098e133c96884b30f1225c433082371ee647d4345868702fa0e140b984271dca34ec37789a91432429c2928a8d15022a3c03a8a888a4b149454a8a57001a3d4a292d0e92412262c86b8ad482fb1a2c96882370a9e3a4c192852502061ed469d817d1a3212546fc51f592e24b44699852524663a4a7b9c7891ee525c62a792af008a131c26792d109661e248fa880926ce0d54114920b12e2078c0f28cb903fa4e34062929512de0ccc2a1831111722f7427591cf07fe2b129c6c40b14d14d9e957938d14ae29945308a6914a61be416e8ea10d861b1c9b38a62a71b4abc9c64b2d9f36165c5968862a6cf133c268936725a14e3626792d1098e13449c68ab1152a2ad45568a6f0df2482436186c726ce2aba9c6c4cf098e4b440e3938d096603149cb8a990a86456c41284e8a72f133c26392d1038e4e3426884b32722165435e8acb159e29cc37c92090d861b1c5649367850a4d9c6cb5391818a1f544c58e671ca94e3651389f313722a2c5408a8f150e2a0c5498a6b1f3e165416e937f23c623ec7338bc5131642643f18ef9234d4dfe36b912490bf4dfc52b885f14a94dfe9bf8337066629b29bfca81067a29aa8fac54f09a24b74297810323e905f6890817d038947d62a7937f23ea17fa9bfc4c7099e48f296ec42b0922020c30152afa5a21e1c3c192dd0ffe153c2e587f3255e127c297831d0f7d212e2ee884aa5bb1e1c2e5937e85034b443c3828125b94dfe3ff87f6a6e71cb4397800ea6df05341b94d15a5a21e0c3478d1516b148ae91585fea6cf4b942315363816e3bd29b0caad220a2aba226c451089936f620c8dbd19b9444e52983ff22254d7e66d8357074a0c9c8d7c1a7235d4d6e56184bd159d41468288a84a67f020c040873e9f4329e494e8a70816b02d403d40fd9f422a2201dc0fd007533f667e8ab4a4bf2aec2d88ac6a10f421c5624d838f9220046c148ef890a09bc44f88ef00e616dc9c650a794f629d45298a6f14e629e41ff854324bd05f6890817d214d30d62678c34a66f29e43658a74a4d7462478a4fa785d249aa1cfc8a1125a23ec5b7830709d50e561ca839f1f4d4cd630a88cf03a2199a994c3ff14b144b637789c2a04332a49924fa78b9e003a736cfa71f1a39b4007429f881e4ca214bd021008a2034135c61906ba082c14b826b053e44b2756c54f1d5917c62a98da506be1a543438db701f632a47de91a11dba077462a8c7f0be24b94295512d841644b2999c0190c3e4cd2998c54f0f7d4ca63778f2ca64b13649d653238d2a1b2298fc29b05e5380e30c8e02a607173c981531589b22d02989c35f0ab6400a986c5330ffe153c55a80e1154d2fee4068bfa9e63186c36f8f30a6131a3ca2e53038ba2003a97fc49d247f069c00752178746472e1d0800e80fb2b647f1807d05460d54576832f241a4dfc57342a384621a3474a91ad034a3d3c90b91d50c4a1a0408080f323960114151821504cd01f6118868d0c4601f41a38f4f240901f634682310c4619f43908ad9003201f41d18aa5152648342f492ff15d945461a9923e80fb08c41a6915100f94bfe573833526fd4bc600c86251de54bb63c7855516f947ce8f983bca2bb2b641aa83dd8f1a38c4264896707ba0cbc8c48e7487bb0a1430d865525ca0f746cb4e758d861b7c63a8aeb0fa626444168e75070a05d49a040cd8246049404e80cc968f0e4433f8ef3259e2d1a38cc7190e36003a6bfd2d11afd066e0cd81990659419e83387d0922723244c5915d022e244a1fbc81707ee2c6a972c7870f121ae424d86be9dcb1ca477252dd8f1213442678a14a5af1e3471852d189a6134403d52c9869a323a8e3c7cd0742471a963c55906be036c09e4d5d95d62b6457386c51ab94b1610c80e717054afe7308e6711522dbc18284eca56b0e1474a52ab8df226da950c5df001d445e2aa875509fe3ebc06ac0d500f538ee2d191169bff37fc71d807aa52b001c5708acf15b22bac30485950aea334a949c80927921f3494987810f1a1f943f08d1b070a1bbc193903301e603dc007807b08ba3742949ca290ab620243f287e11a360e143778325064e03cc03d86270f4e277c1f482c104763bb46e84ebf9d7e405a946c34b1dba02040d2823b2171478e25b8543239e139c1fd80c3017a478a0e0c80f03813d2683c86ba8c27184c7a449f990061e1c4fc528794ca14fc55f52758c461094936c5290b9248a629692290a51493e9368ac10a7a299a924c1990bf9488e53486f314c5488616385789b4f1e0c6d35215a5d6299c2a18ab295fb473c2ca8afc9cd71ca4395800e8e77165455b44d78cfa0e4439d44d589ae135403d4263835239aa03fc6f315d101f634682f104c501ee03d807f00fa003a906c2310d1a425a2d3cab514fe29a454989a9066e169a8f5c3650aa61f0a8f0c55b16fd458e55a91578b2a2b3a88ccab30b2a2b32390c7210e3e)) (q (ReplayFast.packedGroup 6 0x50020c3c6df008e0f7409d8fe30f1a31d4361861b0c96259c2ca8d1d131626344c2890b1b3238845e282d311821be40c389b7200e29c2460c0f314c9061e37c818685a729841ab855b037e36dc09f8abb01ce14d46104187a41241243a482d3030e2a74530855b20d9061e84c81870fc206541c588c100e600dc9a84967959629cc5638a5d0df2156c904906d1531192e36186df02760f74062854315fa2b2c5398ac70df24824240d18915310f7609d83a71fc61e3463a81610dbe1b0c5498acf07ba33f455a8595090214cc3e8898b1cce473c062855b14d11206567859515261f444c8882d131a38845758ae114fe293c50d906d154a355c904833105ba254c24086fd27223fb41de43dd8f1a31d41ee864b0aaa28344b390df17423c9442f8e74a1bf1e3463a8a930aaa28344b38a7f101a2a941988e7487bb1e341ee85550f81429e0628543239d429632783df0725401e2698e2e9c3b05349a04ce98f1a16a488b43a78f8a1ffc70e83a9074e33a27abc20503c538763ff87c50fee1fd439793029413282465d807a9b9b17f43db86009aaf23f44988f7915491af635e8aac995f080499c4c69896a14dc63491dc827704ec63a81550b8e170c622d1c7001d30ce9a0921f16b92c4e1c292c0827731d40aa81830b0e117c3e580770dbe1b8c619813b231220442588b1296d712d429b8c3e8fe316744bf882d12ea31bc6289415108a086c43a802f03650f0e29b84b51c3a4772079c55b01e50b0e95f83c281e70304079800715962ac456e8107148e284c3f88abf058606e43bc8535083212dc484893b1c022e1c28a80030cce16cc05182b51aad0b0e0798ab10fe22afc29a80c115ba0b0c0038acb0b2a12dc3be8ad50f1a1ffc7914a39904a473a3f8c2c306ae3d5c99845db81f64292161c0c115ba03cc558800715962bac2ed87f1157e0b0c54780fb19522dac2d68f4b147214bc622878925a2103c02d842b093e077496d86c115c52dae06080f31562001c5658aeb16ee1f923f8c5b1284246522edc2c3151e0d7c57580f3156203040038acb096e2b741c28c2d18f2039c07d8abf083216c428c8b8d25250b0e57580c101e6001c5658ab10b2a12dc3ea898b12160d5c1618385064e3cf40738abf0b624bca161caeb01e62ac40608007159616543ea8985178a0bfc6e787e5157e16b42698f4a81e703cc79285590f1e0b0c6e68abe85871fc457580c115ba106407985db0ab21e3c1ab87c11e4a490c56585b116d626644cb8d991826338c3e98ae30d860b0a5b5caeb06ae030494947f186ae1e3c5b540f38f1e0d5c5b580f289eb036c3f840f39e4a03042ac878f06ae1f0427a8caf1596401c55f8aeb0b62192c34a8add252603cc4cc82c31b322b8c98d850a89eb1e3c1ab8b6b15aa03048038abf07de2b7457584f514324c6c84d44f58f1e13d442d8e2ea00f03ec7c04e53a00e26626e6c4c7248e3d2a6a8c4b711520f0a683c3651ca620041cd877f064a1fdc3fa8e8509423d1a508c7c913560e943ff87f71a6a17442e78f4693e3443418842c38f9a0d5c060878f1e4a32ec16143d38ad615a40b283d316191e9e68381e281e700540798edc8587284403d87a7050a4b9435c873d02e63f9a060c0c1140a2afc161853515610b0e8ea80c10a6646cc02382c3151e0d7c98980db1b9a17e428742c38f1e0b0c9d093b115a90b0e40691d4818327c47338d511562262c16191d1018135468ea855b101a354454793a127462b526a8d1b313e223ec5d182c315d6281455f835f00c6036c0238acb276e04f24f8d1d505862bac5028abf273e054c547835f0ab64c4c8d88ad5008e354403180db13e24b1c6e68acb214e1fc407385f903ca1ee485490df0dde1e1c1f7901b1ebe452a6a8d39f151e4c4c56a82c3140a2afc55883ff247635429dbc0e718414e7e8ea880d273d01b6036806f0e214e7e9cf8ad5276b1e349d8c68714514e8e2ac835720054e7e9cf8ab127432a848d98a7b066207c43c7862d06ae43bc3618a190c421f3465d878b099a01ec11b8285064a4b940b9539f87fe281455f84b509ce136c161923aa3ab0b0c5028abf06ae3c946458ab1254e2b5429a83ff23aa139c91dc595018147564ec8a47140a2afc1618aeb1e4a2ac41ab8c8b15aa0ffc5cc8a8f22f241ec53d8535254e284c47d89011cce2e8c59a898b236e3d9436c86db23aa2a841989412a3ab0d5c6458ad517322a3c7928ab122f241ec53d81f112022cd45b78779120a22ec0239181016e0c3a161c7ff0ab60b0c5ca8b9715c628645478ad50fa6262c730917920f649dc53d4d498f1e15643df4c8b8f1a352207ac0f523a928161ab80fb140a322c9684a0586ae154c7a58af3273e281491d539f8aa62bcc2138f4b035251229ccccad07220b1c19091e4a47748ec2938e92a72f06a465653318ffe4cc2060c0c1159501762b8855500ba4e32978ceb125e2338a957cfe5255d4e362b885550dce490c095878f26cf0d543e0534d9dde2b82978c5ad081e43228a5cfc10c7d0bb65738ad927ce33c2175d2f105d509a6347835522950856134826725e20bb410a53099df61f4a957c7cf24d14a567f29016a3671e3c2ac91b29fab1a3c042822f1faa1a043c08623261210a28fac68f06aa41ec6ca9291008a452e41b8cc305360852887c35520f646c215fc3552361) (ReplayFast.packedGroup 6 0xaf400743c7811234ec96883c71aa714c4990845b8b923f121e3ca19011235f42488ea3123a1e7c4ba8c131a76040c08086230d063fac6a9800f25b20f1ca10845b23a245925f0cd3b1ea604045f04ea38d1644dc3c0867a9afb1a3411886808113022450c87211afa341c2e681030a624b441d18e928113286438e8efb1d4624743908d7d1a0e040c377867906520cb4197838501121f8a751ca190e4235f46838103140a3f8c292911e9afb28646be8fe327de1c7477d85070e421bbc40493bf284212d4751835520f64232751c0471d4603dc2ad8357037604fa6beca190e3a3bec390871f0dde247429d879d12e62f143f189b70fc20e148b285ad0f9e35f2751d421266e4fb4006857122ca421c2ca8cd497c31a0411c85048fcf286438f80851df61f9c1fa94028fcf4eac48e853b1d461e844bf882d12e62e8c16780852806188c31287890f0a286438f82310d0212743f380e7015e30845f091648fcf08c43f34ea394321c7c2488341066a3a8c1fa93ed27de188c91a8bde9afb056c8728d7c9db71db476d873e987330e45684d4997a6478a3fec3571a92508400391650b2a4d7c1ab87fca6bf3bec7b88cd505b2421c1c28f3c8d4f1a9c2b447fd94321ff42ad87bf0efe4d7a6a4ca1910123522a12c425084e040c1b88100a4430d4ca0c4af58a821a6a07acaf50a5a14a407c80f524412bd63c48af525a148c621284272461506607d91aca82f4fc456986db28e94fc636886cb28e533862dd8ce09a0f2af43658ab88923506499b941727e20cbc50c86c327de0ce448e880b1a0e1a2c79487811d0a1c843b58f6d0cf612440074d07a7e2505c50c933727de0ce448e880b065e3524a1080471b22397c00391651d4a16543d88ad315722b4429a8419175a156c6838efa8f631b2c0f883ff0f622af2a10caaf0d962aaaa0ec3970732003a90dd21b1f7950661bf9417a66e5064a0b8a9aa837202450c5419a66e1b2c54f941786623f8c9f7541390123c929f8d33727da0cf49d5933727da0cdc1ba93efa8ca2a229f6ca630d96297a9f3d3030ff14f969f2819f00294f96057819f02bd4f862a484270a514f6e621870d238930464b98bc512f62cec42c897f105a30444ba4f4f9e9e0c92224c3ff0a821ddc5fa8cf503e207cc0f58f551062341423b847109de11240628042982b1e7460a8116a7ab1c345dd53d38aae13f2077c5b701dd49e6387896924f10d860e1880f06c147d61a785da832306443f24cfb8f0208c467d834d1e9d3b9e77391f4a7870d545a54b2786a22c9a9dfc78f0aaa2dfa605c78f0aaa302a9d1c34b046e4e8a9ddc78f25221e2c311807aa76f190c1a5878f1e1a13ec3c380d70cde4e8e1928b83034b069408253a197b20cb29cfc53d166d3cde0eb820e966f0cf4020861918562cdc79b89b4990309446408444a3fb26344cd90bf23f94d9607480bd09d635bc0904c3d8b7230f29a8c53501c12df63c6869116f94ce60809272a663449c77a8fcf0c3a01ea586c609125e348c8838b0ca5e714f420c84bd11c6242428a8b8701d644f2586c92f18de268c35990a316194a4e1f780de9617031458552758f1e15643e044938962020c2499364a4c307ac0a790bca477070c1a783cc855b12341568844a4574b4465490df045a354a90fd1dd12ea304c2ce93bf0785245e08b89171a0a469c8b087e29823304458ed19910b22c728fed1ef163a3a3e1c48e8ea3df1c041c387e2a3ab0cd493251b18b5a149c4d687e0a2bf0404298414f8eee1dec0a7514fa6061fda1fbcf950c7218dc0f583f6a22f188c312933c829700ec0a580b4a22b155c27f80e301a510d621a9261132d443625884910b92386286fc5511e954296218843709cd19be3378237200f035c3c54fed8c1236f21e9c02107a50ede19e83b69f5f4be488a4b2d81862cb27c6c0d721492eb63088bac9ceb01dc8f74505a5a214126c4c0d7222d254e19889529aaf14ec8af41a183460682674c0d719d122fe19988be986718448fe43c582ae0f120acd2d102b113462689274980701dc8a744cd8e4e3622071c4cb1f5d035e26580e280f7035c03d415182a201ea0a5c14b00f5055e0ab807a8203040403d40cf819e01ea069c0d300f50346068807a82bb057403d40b3816601ea056c0ad00f5038e266807a815702ac03d40b1816201ea04dc09b00f5005e00b80e282bf005c0af4015802a057a082c015020926ee539859514dd177e8ad8a988b071514062801c891f0804130c04504c10a06297852d0bbe177414041798b5240f40bc922a872b1f144038f8d07290e9e09d86df0d86186c7f18187091e259c1d386950f1a28a434a92f524162034299858315622ab49868aa88b071e344dd8583118229a453080e114b9160e4dd8ea51866165460187d11526262c733858298672a1c54c87d3066630bc4c54c038b2a16c457e8c95018a3e7c3f049bb956e296c57e80c51509259e0c3864b8a9e482a247c48f0f1a31d42d485551375123e0c386950f1a186c26684cb00f6080432d84f124150b4e29e80e0830f1b7c63a81870f1a186c2aa85a90f9a1e2c65d84cd00f605ec16985fd0962123c24a8b5c85a705d49a08c33093205ca0c3c3dd02763f8c36f86c3030e2a3c5438f9f14d62a0c68e898d1c423564601418787ba1b7c361818715622ab453786f92412))) (q (q (ReplayFast.packedGroup 6 0x1c0c94c87e50db60e2423f8c11036205b4658411f859a24742a3804f23124eac3cf897d18c625ec59d8491096620ac72f85290a56103c07386630dde45f477d8f7119c61b6c23f81b102da047a248c4b3059a24742489165096e50846e184e1859a24748c493ab009e0d0419a93ed27de3d2c5df915889230b3448e91892756370c1a0833527da13849f7447f9056013c166891d1cbe46249d583411c5225ec59d93d5279e25fc416897d18c625cc5e289750a8e31dc20a8a190e82290c5698b1b163a49e44528389035e1f944e583ba859b11fc683804f10de1ec424884d3059a3d2c5dfd09115e50b368c493ab10de1ec49f7847f1a0e1244415804f1cbe31dc20a8a1927da0ccc4048409081a1e3c7c08bbf0f7e41540738103063a16b42e585c9063e4cdc77d800f0082392c15382cd02c216a4a0b8e6f00ca01ac1c481af016e3bac432811c859b1d5419182e304ea39bc166859123092efe86483db25b921be23f854f1a0d124623f8d0714321ec4269849116da3d2c1ab80fb15e6011c09f849d033a5122248c7b127de12448b2847f1a0e013c9f680df28421ff606285950a8621ba3d8ca190b5f202463c412b8256490a248c04f000e1e3c361941b2486155409587ba88ff11fc9f7834b02a632dc41584190a0e46249d5804f1cbe105450c88091732415463c93ed266e12442aa80412842001c7528b1122ca079459687b10b5e16cca0b821f177d1ec62ca804f1cbe20aca178c77130238046de8ad31476242410e86d11a9111fe3fe86cb1486283c36d847f06aa286434b8cb7105610648c493ab18ee10544048b6d20aa4fb4022878f06664044a1092df0f611ff623f8355196e20ac20c8507009e2864569941b20aa1e3c0038ea522ca2eb43d8ca111df511fe65b882b23124eac50c8741266e124423f8035043e08743d893ed0ffa2b4c51d941b18723bec3e493bd2606336a61cc41919c64b6c4a08b3b071223a44cd845511fd1ff6020882b0832013c72f8c7714321b0c36581f114862c3444788e31276094c2238003059e12943778d388f63013c2838a190ffa504c02793371cbe50840038ea50f6216548b2447f809e0bfc65b882b0832397c333893b125e30e4a0d847f27da3c943fe942107fe4a6a23fc04f09224cdc41584191cbe199c4a1889320960bfc623894111d2318c8c493ab14321d040208e491fc2094423f82d111fd32de50c85350a7a5084a0993ec987320ac20c804f1cbe199c4a088ab14323804a10878f187214f49f6880922f130e60278491266e20ac20c8e5f0cce250c449904b05fe311c4a088ab127631bc6098c77082a36f4805877b09820c241858ecf1f6130762a58cb696f717749504b1f8b5a20ac03b85cb22ca388c68349d78da23ac48b890b719c5210e0b087549057013c61c42478e3a04320b4cebb22c903c62cd8dc2811305ac659404fa31203c468381691df610549d58263266e1244044891d0f3e25ec4b9897f18562f144168e8f009e4fbc123806705a20e1c1dd80270fc6314c15a870b04a227540208b1e848f091c6e144158db21b3c56942478f3e25cc5e28e8f12fa318c4bd88e712ea304c29d8477183a45941239417022e05ac0b694211d7632c49f64247978a14ec20a8b6b17ee111ca1080411d764fb2027c79f12e62f147478ba312f6239c615897518de304c29d87d5208611dc4eb8387183a013c5b591b716f61dec5128e171055013e3cf897518261f5423b897b1856410c825897f105a25cc5e288e714321d04422941711ae23d4027811704e205ac42181f1077a091c7664c1d88ee12f42cd8c3f282d275e4ba8c130faa11dc4b98bc518a2009c9fd8c490fc61c2ca0b47e7881e1f3c3f3842907c64e942c2800f0b5a0e846fa93208fcf127424b858481131f9c50c868b011203c4683826313ae188c7b6800f143a0f9420780191fc64fbc0b48efb0d8630743bf87cf22ca16c49df8b7f1452508429993ed018a16544814c1d87461a2c7b6878b280647e43b6819f1a21275e34584291a7619ec34087850472003c1d183c48fcf286434580890d8620244eb426382d203c4683808914321b0c34683f51afa188c74684290fce3f8c1aa82a282d30e9450c87c910063072078c0891b0e03c477d917d1e223c0a078c263084a361c0788103065a08c499b86751d264b442078089223e040c196821925a20c9c1978a190d8624743cf897512f6304c61588e702d24fb40ab83c5016a1f3c069916523a250820b4c547008209448a1844681e303c46c38263084e103c50c8bd9001e0cb419282a701ce509407d832f0d161a349f6891d266e151c020879f18ca25ec4b9897d11ce2f14631844702463f242388bf702d103c66c38263084e103c50c80f117b2003c1968325054e039ca1280fb065e1a2c34693ed123a4cdc2a380410f3e31944bd897312fa239c5e28c63088e31243f2812308e23f840b4c169282d03c66c381031d264b4488f8263084a361c081832d04624cdc749809b25a20c9c197891d0f3e25cc5e287e50b5a055c05a80b701e1361e1318427242d0f1e1d1800e81e3040c2958533030a141c86f911f0a924fb448e94210f4231944ba897301e22f4c5e2885d239e31243f289250b79098e3618a19011234ec96883c704c60af669d81010642188c341426384c614c429685c91b0e) (ReplayFast.packedGroup 6 0x4c744c583ef0aea39842aa863924ee07947ce84f5163e4eda095c6e7025615c2713c78f0aaa04ac3e04bc9a776076a35ac7cb0f1e2f2435a4e2381b213f235ac78f09921f2c7178dbf1bfe05748e3858d1d0e003c95c86b49beb1a1c7954dd3a7863b9a113c085044e4ada6dbc6f31c4d369e81290ca99db14ec676439d900e0e748a74d8786620b441c3870b007d11360f381ed0662291c4ec8a13089a16642cd8fb11a0a114c44c826f0c56265c4cf8847105a1ab48b086af87121aba315c0ef108a4584844444d948e276450981f115aa07b40f28331075e1a9417f87d5131626144c88d9918a22f14456882d01de11340b090d1047e4b9c3cf861915d21e34343862a889b11342b68569029216d478c4d498aaa1e3c8368d491a322b2a6a4cae315aa182c46085550f1e41b455083330ba22bac0278cf11316261473088b5178a428c077863707de352428080b7062207c453d8355057e430456e4d49915a2f145758a4713b2284c25984c7218a2afc2d89195136e2de43848aff02ce114c40b4d418a162afa69ccabf1a6b14f460b4d1995420bfc07985710f9e1e3c68c88b50aaa490c2d190591a6a3f9453d9269241627a269ac5710f1e13243e788c106660bfc07992430b46416405b8fe5062249a43c581f10c362b5268cc5710f1e01dc57587cf1542230419982ff148e276450980f31dd60e14688d29520b10aae2a58d110a96131c295852d093a0aac7c092730d0e4e5c88f9321001d0aae263854b0a561e3427d82ab0a961a1c06f4d11898e1e346888501141a0c8c99e4d11880a0402683cd07041a2dca683c793063133fe3e7857109924f6265bc6ff0b6a3d12644c4050cb931de3e4837298bb06e45414c399f22013a166d3030599272e26385f10a9e3f8c4e58c390bce16a45b290c920fe417261ccf0d20b630e2627c93f152530e62f88fe3207a153c0bf8b3c972b42d46a38a76927f2a9456c893f15d5272e2638b951a8217342e4800f0a9e14b460087bf1fc617c42e884e106aa0c7c34e89cb0b2216a459e850107de216c7f5872b27ba46c498e4b3d86462cf40ac49cb8be2153c81e8e5d13952e562a787bf1802131c2f88b9509c20d54035869d1cba109c33a9121001e149c5dfc3a106592e56263854f20b92c7e1bd91088be3153c2178b9506be17c426390a922b2036c2fc85e724fa424a2f8c42f0a9e346458f9429008e4c4c003854f285233fc07985d101f630b46db85f1070a06b45df8c11954a29fc9ce8ae0977f4c6c78782d9133e26ec2ef882d05ba0ee258fca05085e33fc1af8a110d392bbe56c8ae10aea2b3c304859519a5284664f922a93974434302442f89a6272c2a7806b21be172421749cb945224e4502869c927f351c53f49399452153ca14804709a645e43da80fb191214aa466c65d0542271a428c9391ddd1bf637e93b890570b2c3918aee8fff02cc46645d18ffe1f241d28a1119b634d462e83570ba220aa056c79116aa27b46d380ad23a64002425c5630fb120ae98185cf058a1f247fa91288f6316548f1456194ba031455444e18a9e41b2248c68f191905ce310878f1c5e1f3401580d71b2e0a147898173001e3cd4749447f9ab210566e989b6842b3f8c1aa823104290b3657787f682d324bc60986370fa20fbc875413d890a4c0462c411f816202b409e40a385f207da035c5cd1e39013e166891d0146013c29985412842131c03584e10f3d01ae166891d009e1504a10854727da124477d9189275631dc4b98c51023e2f14032806b0712249c3f293ef0b6e05a2027c0a309223bec166891d23124eac3ce8973178a047c1c487e50b6e459402791f127d9013e248804f1df60b3448e8973178a46249d5811f07121f8c7b886db105645c41a0802708fd047e41591892756124477d8973178a2e740278e5f12f62cec9ea93cf12ea304c0518507082a505c02481170faa50842cd84c722ca213c2e085491e9613843d893ec8147124477d811f009e0b3448e9189275620ac72f8c77082a341c6f1853b083250bc4ba897b12e632845f488e716762f145d18c27266a21bc94f8ce31d1e38247658aff0146234440b845907e62142248c11f009e0b3448e9189275620ac72f8415143201dc8b288030922341c6f1853b083225ec4b98ca111ce2cec5d18c2700062e3c4378e0919ba2c7c37780a30b661fe4a0b8d2d070a06c41a08c4e8923286440187c9227e24fc4258aee823f124408f85611df601dc8b284b70a925082437c667056a198a2b0c2cd123a124408f85330f3a25d460987d5059a2474415804f1cbe46249d58491023e14cc3ce897b16764f544b98bc50ac245945ce93cf12fe20b428391f127da0d043d893d1109e20d61c493768923013c166891d23124eac4158e5f18ee28643a08d071bc614ec20c84bd097e13044ba897b12e6459460988e716762f1403b8c27279e000c3338efb056a3dc49ea8e8f0db6393c424913d106a1f5402183411821047e166891d23124eac2489421096e45948f885c127da0d0408f4491809e0b3448e84b309c21e7c4b98bc512f62cec24885911056397c6018efb27aa15848b287cf0b8251422b0d189275610542cd856116f21f941c494168f630b3448e854723124eac027879f12fe20b49e88e5f105625ec59d93cf12fa318c4b98bc518ee28643a093d50fc2)) (q (ReplayFast.packedGroup 6 0x1fbc00288c10fba076c7ce80c5263615c40148c8f028a039c09585330a9e473c55f88fb17463082095c0f50fde15c40a284b70fba076c7ce80052636400c095429181ea1fbc00288c10fba076c7ce80c515c61c2c98d8f75066615c40a284b70b2a4744653898b0ef20bec73388b509d222fc299844d221e29ea0edc0b90c86153c07a8291143202e432185330fde001498d86ef086219ec34087850f1208c40ed80b715fa15c45654431800a03cc98d93a301ea4a9c1488a1908622b8c3ee86710c1602e4321853306964bec3c887ef101a011421483ff010a22cc4f680b719dd10c60028ae30fba19c430580b90c8614cc1a587910fde4c6c37780190c463d4c24892a713da02dc69542918172190c299834b0f2203d4002931b0dde3cb430c840f1d5a2afc14883db0afe1f4c2b8898b028a242c7654291800a03d43c880b906963ab49538abf0c864bec2fa85eb26361bbc796840f1f9e1ba429987ef08620a446164431a636186407a87ef01720e142b881450b2a32548ca429181ce02bc28a8587121206e40a240f5817203d46058f7481eb1f7407a82911f3903d62aa878f01721f041aa83af000a1e3c05c931b1a320514460833305fe2b8c384870b01e6291c4ec8a130dde352479686191c56103c11b8f4105560f6c55f809b097a16c429e8ecb1212242c60988af1dd6461c3e94005a63602e4379800501ea1fbc93a91b30ab20d9453c85d51eea351c28d8f7681eb0014379931b0fba02e407a8a790862175448890030ce2351c21d491186ae00122eac7dd0172054c67c8f9c8a37001405c878d145110ee9888f7481eb001498d80b90dde0d9c21d8f532706154c28d80f50f023f54213867d001e08ac07f911e887700143ee843128521752218c55b000b1bcc98d87dd017200143f78431087629e45e7854f052e1756338938d0baa16540a2443b81724c6c379843117f63dd400287ef0fba488c52189d5141e1bfc380866105ba0cf432185330a9e2af402084b50b0201cc21d888b070a1f7c79d8c2d111a039c5d18cd08b033a3c5c68e5688770b740398aff1116244c4488f3a886300143f786f308761654218443b800a1fbc3ee92231f3a031498d80b90dde10ec11e83370b023dd43ea8d471316329c7bb8e670ef61e3430c8e2b09da08dc7a14581817220342c083510f851606379880d0fba488c7ce843b066e08f400280b90a9e16042b6c78d176110ee00287ef0fba488c379931b017229e421d856d1eea203464587c30ce2153c2ea456d818a0ccc3ea8ca713161dec8878e67165510ee3798b22800b1bcc05c878f0aaa1f0459186ff0e021bcc5078a430fba488c05c931b18163dd43c785550f820cbc1488f9d000a1f544c8882d0d5e20fc438898b116a428c4c288ad0dde0b746a3895321a23ddc3ef81490c3238ac67f8237028a0aac2b584bd15790a4605c82738f1e155462b40058f1e02e42aa87c1069616443c780b90de615543e0832f18163dd43ee92231486275450786ff0e023e7421d898b132222d441690a30ada24440a285990d5e166ca3a8ce700e62bfc44f8b23227207b40028273052124463c79243255e41622b6c7450daa1b5c5b890d1035e51d221dc6f30f1e4c6c05c86ef0fa643a436187431e5a18646fa840f1c56195c1f7825703ca29e44da8041173d10c62b88ac885db103c76541ef922230820a2cacb0de62b22095c0f3193102e63228687025619143438a190d1e02e40a28a7903de298c2e88ac915ce2b8c5698a791e424e1c3f78a8d0b2a2bea0f7cad303de2a340f8833721dd07be5718ac90ba22b9c89a91330aaa1fbc2ca85d4828b1bbc05c8d83017219143438a190d1e19c417686f314f62b2c0a28b35131a1f442ca84a71561051693b8ee9151e0ffc8998555156103362aa91328173174405c8f75154902e632286870ba219c434784310c16286421d8a1313b2291c4608a7b15962bac19e8041146a1c2c38480cd131626144c78e61178a1f6c7748d2301de18ac0f481ef07e62124682881b0b3606c40a280b902dd03360a985d115d6230452389d914261f4485f8d1d0b3616645588821163634144e5885715fe18ac55f81af133214f443280cc8877191434385d10d1e10c437982ec886317443388a1915c629e45648a9f15ce1bfc38087d315c6351c0a985d115ce262c4c689851cc2242c7108bc5115a23f425584310c6e18fc0f7843b0b3603bca3a443b8c1a1ddc52189d5141e03bca3a882315fe23cc7ca8457028a15b2218c5d115ce0ffc21d8431155e3b2c4e58abc87fb010419e82dd0c16334c49983fd07fe262c4c689911cc22194710882d0fb623f486881ef0876208458d885715fe06bc0664645963e191498d85d115c119162e88644963f4c6c3d6c5d115d50bb65758ae70c8a2b84347868714fe19c4023860b05da1e3c3c881530f5a24fc70a81f1126e22ec2d38d91210a02dc6ae42ed95d6191457086870ce21a3c58f85911c9232048bc880d127e3e7474684f503ca0bb2746cae715d62ad49d48e0a9c93272c55a8b0f8b2a2c3a640cae70ce2182c575864515c2320418d8d5d06964e8c7e64c8194d22b0c29e8a7f008219c4575864515c22b9c37784a70aaa2a9449f82dd067a3e749db90c707de216c44788e319012c7e5738aeb0c8a2b8434386710c161a3c53f86c71266) (ReplayFast.packedGroup 6 0x1042a78f8b158614cc55a81cd15d6293c4f08a1b0d163f8c549831b066e1e3430c8b4707ba0ff44828e6707de21ac45d898b26ca15dc11b8aa50c9e3e6c45f83cf03ca3ec47b3859d120d073653f87410256073456c878d0c3609cc4068aa5072614cc2a785550ab61ecc55a8a690ca22cdc4808fe307bb2b0c3c68a93168e40ac1f783fc872709cc4068aa50e8204ac0e68ad90c361e3453f839300323f8c37185d90d860f74343840707fa48243778e2a8bb31b8c1c980190e8204ac0e68ad90c361f342b885d88dc71d0409581cd15b209cc4068fe30726186c37b83dd0dc6269c3e68d970d72126c39e82cb21ce4d0237bcad90d0e457480146e3872600643a0812b039a2b6430d878d286e1f342ec43939fc60e4a328c65115490e4e53f8273101a2a9416e87410256073456c861b0dee1b0c1ee8c750dc61a1c674864f07263a841ed86ef14391bde3a0812b039a2b643c686f70e5623343d68acf0ae2244482c48cd8e8204ac0e68ad90c3609cc53f880d154a2a4c37b87cd0f1a011c466891112a60e143388ebe92231f342b885a312a2034a466c33105ba1e343ea8991105a0ef40d681410f6a3d8432b47ad8b22165455a80d7080a1eae06984fe8e571d040e68ad90f1a04ac30d88cc8def29a43a0812b039a2b64549878d0dda035c71846ed956a15c4062854314722b3a139c7410256073456c861b0f1a09cc2aa8b9707ba1eec3b386718f9a38bc65d80d70bb30a1420a4273839a2b6455a827314d217642a78b97000e2b3c67e859518f24e4454945d984e6073456c85d9154a2b0c55a8a690a861d04095861b0f1a29fc328868725f62d1c59b8a9307fa24041f7902a8ca329a453f8f8b15862ad42a1878d15c2001c20c8acf0b2a4e44549834b1abe2c4476e81e501ce26d45f585148bb33e2c5618ab504e629a42a181cd15b21e345d883510d0e2b840038419159e16542ea8a931abe3b740738ddd0a2917562ca83511f2e23ec6478ba3132509ce0e68ad90f1a45e2056c34b274602b20e6c7410c5a04ac0e682730c42175456186810bb21cac33845d982561f34316878f248617642178a091976018414286ed082917662aa878f0c5a194454942738e821a74374855504e61762338c7410da618b4377867115c21cf4250849f0dd2432456190bb27ed1ba655a857115dd19c62ea8ac30ce21a0655a857122ae4442338c6ef0e8229fc2aa8671152644cc9c28aa48ce315543c7862d0ca341b449f45d58c5a1d042ea86458f1e272a2eacab50ae233f456785951cb2150c5028a68839b18b40e6840c8b0f03e488f41cd87de1d0409587cd0da618b43c7855513962b0c2c3827d050a442406b84ff0baa2b8434e909b0dde073403d85d9964e313a2eac12b050a035c3c78dba8b0f04ac316878f13962b0c1f787cd0bb21bbc84d8ae10c4210242658b551526462449f457f87de1f3431682830bb21bbc395909b15c110be50482851385105635c8f390d7d0aae2ca82978b623352132c4150e9d063604280810bc104ae14b8a930b0e2634710898b1b32399c5738aeb01ea1b1c0958ac304ca2ad40c68eef0f1a2b8430c8687055610bc55283552006156c5348333185d10be406896085571a1c30c878d15862a4c53f8b470afe0ff498883ef205629a2132c5550f1e41b40958ac315d62b9c2c3898b1b323bbc57085550f1e1b1c4c68e2101ea15fc15f8a7e82572b9c57586c7052e161c4c68e211316366407a85d50f1e272c21780450256191432886190d0e0aac115820104ca135a322c5d50f1e2b9c2c3898b01ea36644e5812b0a9e2bac9058c108257153c4068b9702562b822eac2970b0e262c2b88acf156a2a4c733818d0f1a24e48538a68852f161c4c68e2115ce2bac07a829714fe175456c86c506ea15fa2eac0f515ce161c4c58d99131a388414b8a7f15d61e44363857f17f604ac3438ae08aff2bac6ac8aa4852f2b9c2c3898b1b3219142bf869515d6156c2a782970ba919163c88587131639845738aeb15b2191470589cb15691916573858715d62b644c58d991cc217545e78aeb1c16155455a45d5a69a2b0a2c3d3b315cd15fe1ae8eec8a3703ac0748b008257142c2708ac281eb17440958645000a02e407a83512622302c4068bfb0f7a322c67d831a81eb17440028ae70256191407a80b90dde2a9428d8153152628a497d864314d214cc2aa85f5156a011421d8a7f19022cdc4c68b0f1bdd146e764898b131a17445528ac30a361e3c2aa844d221e29a449f939f14fd146e2e892f9031a1e3476f8a2914fe2cdc53444919d922b22226c35724e910ee41b823106aa330c192829b229910c630c90da87fb196c0eb839285231894311807b1e7d04ae0958351025602e440681458a9e1f0a095c645025605140edc54f2005051605c812b181203d4002854f0f82054c2e88ae7031a411a095c5d10c8a02e4377812b0f1e272c30c8f2d0cfa051418f8b64828b17345ec412b8172001432280f5028a29a42a7835503b61eac53f8ab525c62a943778543025618647078b370cfa075c4c6919f25a21f4472285951d0104ae07a800502560514534835514fe2ad49718aa5149e278450d86f50dee19c449f8b0f07f9076e3dd8b97127e054a0a2c35f06ce00142e88a93127e1e3449c412b800a174457340f58f5a0016148835101ea)))) (q (q (q (ReplayFast.packedGroup 6 0x269c0f28a2706b61884047808b011a46245158331077a2324448824904321f3433e867f1d1643ca46ccbb51f091bb67f18a268bab023c045809102a61a2c3c781f1148e28bc36983ff1eca24d449b892f11d2224c4ad8443049a1d2c2078c9286b717541ad8a4b0dd30cfc19c868194560dfc513435b80960134032806700d201241ad9473011e024434045d580960134032806700d201241ad9473011e02442ea8a4b0d031a2c52386d31d3e1d422eac35b047a1e7c4bd8c2b0ba919d608192188bab3f8c623457f989a4f422bac53f0a6e28bc06d8a1e86b70d6c3428a470d0e292c310808f01163f8c51383390aea1e8c4bd8e211856094410c89ad209115d6525823d011e022c299853b0aea28cc294852d0b9a48643cf925712f6086490844738c421a0c90c832886b71a1c52586850c42103c33a8473144e15fc1ad4473881e292c19c84730baa1e4c2a08a2e86b7103c3ca8e2f06b60f9419f8343016228ac46c8a1e8aff292c340857e88e7103c5258621067211ca340ca4b0efe1f143e58473149e28dc19783430672287c513832919520c940738a33070a14ec6c5457f8afe289c19c85d50a8215d451787930f15175604580911726111a2bfc08b01221e5410293ad0aea111c473897b0f460cbc1a191bd2342287c06d9437204115d62a0853b0e2e28ba239ca471496023c04580910f3e25ec7108c2b11ce1d447c284430d863df21adc795011602443e6943b1c5e28249688a2f146614dc8a28bb7088d09ce50189b713fd099e2dc85b5156d01f63ea859b0b32210200dc47300fa09cc34a878d003628a4534401b80361bb203ec27304ce0d6c03e8aea86b715d41ad8a928aeb006c56c827304ce2f3c2a7868115850d6e00d8c3a84cf099c561854f0aea0d6c575457584e6202400542678036001c67e8acf15b22b843048575156a09cc29a84190baa20245b686971cfe29a40228a930b2a15fc8158b0911f607945ba896b04cd1756570801b156a001c5678ad915d616543698cca86b71ba400dc2730aaa1e3c9b38c570036306c575878f04e61a543478ad913962b843698ac326b626fc5498c67131617547308a69134a036c0f2835a98cf306c5828aea8bab306c3c782730d2a272c561853d00362bac62b8ad90da64d6c3478ae1137e2a4c30485d51309315e2aa878f0afe1efa60dc5550f1e09cc593c8090d2e1eea4dfc609083209cc11e89e1143620345528b150fa624ec4c58e6917a2398460d90c50c6e0bec1f989be8aff0d54139412b8aaa2df200dc55500362b642bf813b025515fe13985a30afe1554593812b96fa04aa2bfc78f040208246c4401ba48613242d182730c5a017480d934f0f963fbc9bc801b158615fc3618d971ce9313e3c989e30dca4d5a608c54726d635b2604c3ef09f92fee5ec867c977b155c2a8931893e318444f84b9f81ae46fa5aac047026d2cae022946c964f186c3c9943696472b2c8e88ab0963f47444fd4b0f955616545624b0d8c122ae2580ca1713ba2c0257bc55714bd194e1a7839b19561fe43918652938f0a3c90989c695df0d543e14a3989321aea50ed09f153127c620c8703175d27b65db8bca93af25ec473908a938f18c48394947928e1f522bdc0610b550f1e3e785a526162e9413e857b08be0f1c1b949a98056003a072c4db0ae1005e0728017246a0c9a4c9ca0d0ea925465de8750928f164427e493f8c3a034249ec6d31d69244e07d832d1d2608e4489800e92734e3c9be832692671f3c2d1815b0b8e331a489c55125a201aa488c0d30a01105600c86290829241e36789d6919b0a848d248b7a7f21c3c1c3893c912f421c85a925e8f671be466a44698da61f444c28bc51316399c3f087e516f21bfc0c78aff11a21ecc23483f908ad1ece66984ed013e3e523d6d0b5158d1cae5588ec3155d1bde5648595155d1b8e4a38aa68ca34e4c35b43c7a38e0f1a327c1f106621f5451a8df313161b6c17d82f9116a27c478045d993ca02a22eacac315c210645ba8ba31a4e4b1428a45a781b6341a2bbd317138d143e3e690f08727152c3c78d29183a037a139c1cd15d62024139855518f229fc0e68aeb04e61e3c4048a930726143c8bc8a688a1f2bac9df8ae115861064976869115b218240f88a4f13c2286c020853d066e0f741f79243159e15dc18482f9161a24ec2874577883222dc6378b3b0a1f21bc97943dd98ce2ee21c9ca7f15260734575827325da1a4456c81f1277e2b842aa878f1012131c3df832f0726037c1f78bb9126e2cd445d898d10b638bc188804f016e1f642c8850e872709cc0e6941315d509ce0e68aeb101229fc55a827307261a2c5cb8c7b1fc62b643c0877f0f06054c0f883dd0aee2dbc49b88bb140a169a2bbd26d192e134456c87770c1626a457392310e2a425c57b852b08c6496c81443dd839a2bac404827307262e5c34587c31fc60d5c18d439384e62ad40e68aeb10122b840038acf0b2a0e4c1ee857715b21e348ed4577956a18247d743dd8726001c67e81cd15d609cc4048b7d135245e41ab85da8727073457585af04e72ad40e68aeb101229fc299854f0ab62b0c7c58a6904e62b840038acf0b2a0e4c0a98a9325f60d2c3488b1115b215d40f2860916110e4e2ca84190082293c50d85d51f2e2a9447d8bd3112e2dd4979877910dd09ce53f855b14d2) (ReplayFast.packedGroup 6 0x25fc416897b1856293c047808b04a208646b5937a8aff25fc416897b18560d645238a4f00ea292c047808b0672094410c83a5065a4f445158805235e45b21acca4f00ea292c04780910afe289c19c8359135a25443cf8a3b0432290c4bd861b0f920e94710874f0ea20cb437786c30d721adc8be8283093248fa2bfd3f500ea292c19f83b98afe1e7a03ac0750dd904760328067009601a4024804d1c7e1064047808b0122174452786f9209209944ae8a3711ca001c92183ef088501d608e8a4700ca019c0258069009201341098e3f011e024403a895d0e9e1be41adc5d1149d01d608e8a4706b228ec3c6806500ce012c0348049009a084c71f88e500ea0d6c51785f10ba90d6e08e8a4706b228ec3c6806500ce012c0348049009a084c71f835b00ea0d5c3e083b91466023c04885d10ece293c51b85538df209921dcc11d148e01d41ac8a3b0f1a17c203ac06500ce012c0348049009a084c71f811d148e0d6c472886506b228ec3c682ff011a287c1c98a2f077214f451984a720d601d49878e3114850ee6845929317950e4e062854319650d6e47288650426022c04685331796154c2a58a1f145e0cdca30435980ca019c0258069009201341098e3f011e02440f886d3134a434c3a8411d80ca019c025806900920134109811d14560d643c681530f1e51cc5178007146e12dc2ca806500ce012c0348049009a084c71f860903e208f41ff800d16de011c50f893506ca2f7427680b723010d6608e8a2b1016084c0468359144e0d6c1dc908b17960fbc7ad8393143e28bc00380c5146e32cc6b791ce87730194033804b00d20124026811d14560d6451388eb11260d4484f838f064a51cc10c896a86b714cc96a4359823a28ac1c7806500ce012c0348049009a084c71f909f28e6182496a853306b208f485c8c2d04320d6c7de8c1d0bb10d6e5198c27083230c4470411d80ca019c0258069009201341098e3f011e02341ad8a27023a0cf450f9413145e001c51b91d113162644472882d07720e147de85d4823b4f441ad88c911ca22444328153144e0194033804b00d2012402682131c7e023c045808d1f0a09440f2821906962e0c18c80e7016e047450f80db195228bc2eaca330a6a309a1adc23d05fe0cc49e888c91122311c1ad8a4306624f4446488910f1a3cc40f28f8486b70cc49e888c911ca22440328067009601a4024804d042638fc045809114121b0c9f886910f1a3e140f286571ce6187430f83ef2116110c2998419267228ca124c80b1e51084e025804d00ca019c034804906b651cc1098a4b0e9a07941249475011e022c52287db144e24dc59a889312f63e1412683430432287c6548de31465084e025804d00ca019c034804906b651cc3a681e5049251d4109815327e2175436242138492012c026806500ce01a4024835b28e61d340f282130d8b012c034804d00ce0124032947510c63e12109c04b00d20134033804900ca0924a3a835b28e61d340f2808f0122084c3458a4701ea1b143a5938112b9084e025804d00ca019c034804906b651cc3a681e5049251d4109886390c6223a109c32f06b61d340f2823d011e022c126821911b218943118213243a2e0a46cc32f0f8214cc025804d00ca019c034804906b651cc3a681e5049251d404580910cfe103c22388e310c724bc3ed435b8e9a0794124808f0116024430c88d906b6292c3438863148e03d44b28f85049a0cbc10c87c10cfe14cc20789632091218e1ad8a4b0d0e1d3446c86191fc6289c4d3886323c24efc89b8a2b143e28bc5198c2f11924f424d3cfe3144e0cbc1988c8b101628aa1adc74d03ca1ba41ad496592ca412246cc1e50f1a1e543c98a4b144e28bc19c88d916111d360258069009a019c0248065049251d47f18a270e9a292c19c8a451476269c3c98a2f161225ec61588e7009601a4026806700920194124947512a2291c3428619011e022c12882190cfe103c04580910a82111a584c3392289291619c81f124ee321c7c249a7809601a402680670092019412494750e9a292c7f18a27067225445238f670d861d345258fe3148a289a4a8c08f01221b1c4a8474d9fc6289c0258069009a019c0248065049251d44d385d5141228ac047809110c6291c07a874d12ba39847338e1514761a1c3c68cb52622302c60683ef143e28bc8158a328bab28245158337143e4c44406855b22f241ac3c085d490c71a2c045808d26224efc50f8a2f018a150c092886317a6473c2b88a3694130cc48fb93d0934f01a40338065009a012436193f10c321a1c7d6435b91b21e7a124cfe3011e01a40338065009a0124048804b134e291c12494730da61d4451389a7148e012c026806500ce01a4024824928e607c4369835b0c42023c045895d1122435c821824d14560cbc10c8391283a0c92124c249144e0d6c310808f011a2824525878d0cae1b0c63a837914561f4c19891f29413269c5238a2706b61884504495192a21e7a504c3390f3e26b44bd82191c4219f43779048935b023c045833920ca1e7a4d3c249144e0d6c034806700ca0134024804b135a269ca3949ad8e2a1b7c32c8f670efe1e4ca1a49a786b6425c10c896b185625ec4478c130c42269c5258cff135a28da4dfd189145526b63e991d10d8605cc51749a786721e7a4b5c1f1011e022c1264249847a)) (q (ReplayFast.packedGroup 6 0x2660a68a17006a00dc19a8099141e45dc62c43a7829a285c01a80370df23f6c3cf4099806e00d40a68a17066a3a24503861b001227fc0e6897518261f3404c878b1406131c58f41cd829a1e7c50b414d829a281c2e88a1b101242d4509414d874e07340a6880d13e627bc4fb83310772284c004928113fd0ee601a8031006e1be43348b451ac907360e683a78ba2286a0e6c14d13de00244ff8035006200dc404880d142627dc37c866912862cec449899b1aca1f8c19e83851f7a27aa0a6c0090c9627fa004c1cd140612f40048661006a00c401980370772285c0a68519121a239c59d8bd10cce19a450386070c221bbc3c68a0f074e19541f785d114361be450988090ed6129422144419ca64aaa21dd18913ed07360e68a17077300d401980371bc625ec4b98b3b1746199c3bb8e08840f0cd44f941cd80ee286c0048661006a00c401b800724860fbc0e68a130df2081c4f58669128223a429e8444840f002422641cda5da001a08ecfe313e500263308035006e002450b811d140e18245e8893b128224bc455809113f607345018da1248507360048a17006e00d408e8a0717a225044558033097a14640a6c5b1024b174400d411d8012285c3488a130d2a00d401980370ba2073437c8669128222ac04889fb0ece280c25e85b10a31024628385351da9023e0478a13140e359c4f7408f940e182401a80310d2e27bc93d904b066e07c44fb8b6f10163ed2004c53b0cc21e6c0048a03097a376c81d408d8c3e1874488408b8f46358c81d407584fa05343aa40698faa2c1458740678cb60f6c5af40659fc62a1a026c78f200d012e2ce8f1a8093047451b8207149610ec003924307de1e3c82c80b70aaa023c3418a3300ca019c02580690092013471f80751446022c0468091083214f422088e311d624bc4358125065e482c3e094730c12368208ec08f00ca019c02580690092013421d8e3f0d0628cc1038a4b00ea288c2e88a4f0b6204742aa8a2f0b2a0b4c4c08a4714760d6e40492f4823b081c52585d1149e04741038a4b00ea288c34b8552823b081c52585d1149e0194033804b00d20124026843b1c7e01d4511835524161f0ca3988090ca5023e0328067009601a4024804d087638fc3418a33040e292c03a8a23143e023c5178007146e16541dc8a4f0b622db43d98a46811f081c525835b023a081c525807514460d9c0478a470d2e49d22a9c08f148d04761038a4b0ab201d4511836700ca019c02580690092013421d8e3f238604743e193590d2a1a0208ec43b040e292c3418a3310120474523408f8d0628cc0328067009601a4024804d087638fc04780910aa51a0e03a8a23040e292c1aa8683040e292c0328067009601a4024804d087638fc03a8a230ba220242a78a4f148e3bb485a94728d07081c525806500ce012c0348049009a10ec71f807514463a9ca3985d10a9e293c3e186970ca51a06a398653a16a291a21dc0751446081c525868f06aa443c83d908d0ab62034404804508750ee610385d11495081e4df8207077117563c4878325a2075c32b4593895e003a2bfc78912d915d63e48803021a377c39182cc86b305443aa4345893a5072109c57f0425081e1038a1f06760d043404207840e0cbc03a8a23068a289c19a8a2b03860d64523879d12f6388447390490dde15d4527880707360b949f345758dde01d4511808b01221bcc37c8a43147e08c43108fdf0d050d661978207068a289c19a8a2b00ea288c1c78360868b01d45118a1106b21e242bf8a3300ea288c1a28a3b0aea449a2bfca4d03fe035a1acc07514462844519821306b20d1451d87950aea4ccc49f91268aeb01d4511868913da1e721acc07514462844519806900ce0194026804900963bd4a398345945e378c1ff89d68427036c3cb8df6840f0cbc03a8a23231228ac1a08335143e289c5088a330a6e15d45178797149a07fc1038b9e80eb01d452586e900ea292c3cf897f105a4dec1a2821300ea292c3cf8a3312f6175450f853f11ce2f2a1a2c35900ca019c0258069009201341098e3f0b261c0c52186ef011e022c03a8a4b0afe1e7c4bd8c2b04a2086411e8653068a311c36f861b0f9a0e3c5b089df0d6e48bc196810105061b1622e800e8ca7023c045807514961e7c4bd8c2b240e09422eac08f00ea292c3cf897f105a023432983bb14560d3c2ea91fb1465175603a8a4b04261e7c4bd88e70ba9194e0328067009601a4024804d042638fc047808b00ea292c1ac879f12f630ac1288593043225fc41683850fbe4f443298a2b14660d3c19580e71d21164e109807514961e7c4bd88e70b261756283853b1795164e1ac807514961e7c4b98bc50fc60e14047808b12f630ac128821912fe20b451985d5145e194c50f85450b25194e928937a8b27023c045807514961e7c4bd8c2b04a208644be8c63011a164a2eac08f011601d452583590f3e25ec615825114663d142d68973178a1f8c1c2821912fa318c0468f4d143e17542c9c5930245175603a8547149515fe1ac806500ce012c0348049009a084c71f80751496291c37c90e120910d6603a8a4b06b21ba43cf435986b2291c52780751496023c045897b12e630ac5d1857f144e175419f83431456287c64e88051ad603ec32980e7043228cc2d6824d20ee079451785d98f2e13d22eac57f144e) (ReplayFast.packedGroup 6 0x280c1ab8e2720060372066cba3178a02642e88a1b011e27fc048800914161e3c01980371a96146450784b31b75018e0488009141603344f5878f2762174450d8099019a27ac048800914163c844fb91b313de1d0404789ff0066281c06e8d4713e6018c50187b902e603d206eca070122002450591b3008e27bc04c87410f1e1b9c6a3862113e6037496380f70f9a486421740cd8ba2286c04c874101221e3c04789ff0012282c0188033006e041c08e85b11406490c82c855507de02dc22288eb10d6224c09080cd065e389c80189e90dcd0476097811c819b02640488009141600d401880cd0aaa27dc5e789ef067a3592097c037011e27fc0198517121a30ac04c80910012282c01a8031094e15544fb910f066635944f740998122002450593bf1425024604789ff006200dc4fd85350132281c1ff809118be243204cc009141602649da89ea813300245058107008a0264197812f0d0e322c404880d13ee0cf419989ef04d627ca097c099065e041c022808f0012282c7f189f306660cdc4fb89ef0d1e08c41754099811e27fc4fd8535023a12d40188033018a04844308ba32075023e0048a0b006a00c401b808f140e05344f5814513ee07344f7833d025e1e4404c89fb0a860ffc22288eb112635945c08a12813304bc3c880091416026404781da825f05144fb814d13d607344f7833d0012282c04c808f140e00d401889f324f6223c497812f13f61e3c0edc54b18f6272a0e6c14d0012282c04c8d151ba505160048a0b013207343478363028907364f7854f0132023c503814d13d631c44f983372096223c4978351180e27ec097c543018a04ba0a6c009140a282a04cc08f140e2024406854f142627dc04c89ef1a8e047204cc009221e282a047c00914161864343808f27860d2c1a884d313de27dc04c87b7101201ac9368a1327322f6433e832d0dde486490486c7141d02660048a0b0a9e2e5a047c00903b6282a004c00913fe053404c8661006a00dc04786070c2218245078a0712ce1e340e686690dde094450d86f924fe284a128c7c50fea1fcc9598b7a811f053404c800913fe00d401893cf1276250c4978893039a281c128825d13de023c825927b066e27dc8f589ea84bb4f3c0e68a07128223a449d892f029a026400489ff006200dc1aa8c0713f60ffc22285330f86390434b8a1284a34f3c0e68a07128223a400489ff029a0264018803713e6054c128835d180e1efc4fd85331f3109460a6815313e64f3c0e68a07127624bc04c800913fe19841a5825d180e07945b789fa839b250c449800913fe053404c8661006a00c43c681cd13e64c8c4f78251049e079412ecda50696301c5884251813200244ff814d1b4a27ac99189ef067a44d44fb41cd9286250463181cd13f6053404c800913fe1e3401880331f124bd44f589ef018a150c41d41cd9126053404c800913fe00d40188c01180e1a4434a832f142627bc6b2835113ed053650b81cd029a15d450d42078bba09720e6c14d1436284c10381cd13d610ec1a0879e840f00244ff8099006e25ec59d8db5141e1f1473641cd829a286c04c800924a627fa0a6c00913fe0534128820725a20d144f78047039a0cfc6c889f6840f053400489ff040e0b3e2e490de840f081c16789ee840f00244ff814d01f6154486f806b0b5a003c10394230f3e0e14620434586a6327a167c251029a00244ff81cd065e0cfc79e941d13ed09460a682510a6600244ff86610a8227ec38b87931e9a36b403585c91786081c43484fa84a314cc00489ff029a00d401b8a070a8227ec38b8f4d00d617247448207801227fc07d8099001e081c7de8cbf24a20aec91d4207a83a31fc4fb8ca9040d05364f5814d13de0d0c2a381cd813200d401880370f4625ec61588e7167609441dc8c5917a219a41678a13141e281c37786df0ee21294223414d93d605344f98547067600d40188033006e3a243d48a0712f625f44738b3b18c60ee462c81211426283c062869313f61e4ca198ffc829b151c0a681cd0f4105364be8c63029a07361a0837f13ed053601a8031006600dc744812126c6281a04cc14d01320dfc4f9414d93ee02644f9814d142e00244ff8035006e07341a28e88839b27dc04c89f3029a285c00489ff068a07344fd814d142e0e9c03b8af514050e9e04c89f3140e00244ff8795039a27ec0a68a17006a00dc50d879f12ea25ec6098b3b279e31643038a0f186a474450141cd829a02644f9800913fe0e9c0a68a17006e00d47448a07039a25ec59d80090e2e02644f993cf0c0e184472187cd141d110e018803304163bd452680b713d6151c09043a793ee285c1a2c32f06820cfc4f58a1113dd026604c8a1b00ee280c00489ff029a285c01a8037068a27dc19a8e890f3e281c4ba897b18262cec9e786070c22283c3e283a702162c7a1d3c793163d0d1604c8807143502660a68a17001227fc04c8783074e2cec4bd879f0f3a0cbc19a833b0a6627dc4f58f3d1e960d1457943a7874e31bc609814d142e0ee45098037006a316404c89a117a24f3c503879313f6110c40789f68887012408b83350faa1f4c6d38d4e874f053450b8099001227fc4ba879f0f3a0cd419d853313ee47d44f54099829a285c00489ff013227dc1d3832f067647ec4f543b9806a00dc9c543a7813227dc1d3880f1425))) (q (q (ReplayFast.packedGroup 6 0x29d203ecda30b62225c5654049809201f2402c04916011fd602489c68893012474d400980120124224451b8012012428d47f38092241a3f8c009009246aa315c009009218aa327c0490012193a37ec00900921bf23f3c04900121fc23edc009009247f21fbc04900120fda156c04900120ab23dbc009009220723d9c04900122c721e9c00900920f4a3d8c0090092245a3d2c009009223ba3d1c04900123ec23b3c009009242aa3a8c00900921ec23a6c0490012230a3a5c0490012249a008c04900120042376c0090092442a374c049001225da373c009009236c2017c049005d0ede0048049076d1b06004804911fd07d602481f4814f01240534683809234b2340c0091a41196e004804927f9194e0048049116117760048049282917660248009109d154e0048049234d152e02480092279148602480091dd5145e004913089e70024024916089870124004913882cf0024024816688d300242614443809200244a7402d80120124016424580120124122443b80122622217c009009242821dcc0491ca10e9e02490b6873700247c9439180123d521bfc0091f290d8e0248fc686bb002440f431d8012205a175c00910350ae60048814852700240248afe84e70024024884884d70124004884484bb0024024882284a30024024883e80e700240248072849b012441041db8092210202bc04900ad0736024883c834b012458d414d809234120a2c0491c9d04be0048812824f106429a8902824712842f0411d8e4a3e8a06ec77109e60bca066c329034a0c9204cd1092079022e54d87db153d018e3608499142900de15c8292806b3c2c55f4033959616545584031809200242ca84b70da6419c3e88985178a22b46a584690ad5002621d80cd00c6285c01a89eb00120cfc19a89ef042627ca004c03113fe002450d8077140612f40318a17006600dc79940358012286c03b8a03006227fc25e8063142e0d0429f808a8063002404c8a1a801303340318a17006a00c4019803701ba27bc19f811d13fe1c5c2a4800913d631948e68547025e38a405b8a0712f607c447389f3088a1e5c6d54009819a15240358009141636b416780fb17b22efc007411d80c6285c06e89ef067e033401a8031006600dc0918127140e04743d289eb12f625f45c8808b11ce318c0f884b3097a04844f98a03016e1e5c2d194330a05049e09389eb025f03343c98009141618640318a17067e00d401880370f4647344bd81e51856239c6b2844514260fbc342865a824f03343c98009141618640318a17067e00d40188033006e155c3d1812712f625cc0f28c2b11ce2e8c6b284450a2a284c1f784b30d0a28344e7412780c6285c01a80311721048e031853b142d04760668063142e00d4018879f12f630ac825824f13e607942ec40dd8012282c0318a17023a27ac91089ff0a76002450580dd1dbe1bbc344811d13d648844ff80cd06a64cc44f98063142e0cd46fd87a1024625ca08ec0dd00c6285c1a0811d0a7e049c0668063142e25cc43087a9088627ca093c063142e037408e853f0a0e00245058edf0dde37ec0668123978a2e8c13984c90b461f9a08ec063142e0024505861904621a241c880cd13fe1c5c5a58c05063a4e5c5d340dd80c6285c0048a0b019a047406e89ff1b5a27ac1a08e29024625cc4f98bc517be48141c28e33057903760048a0b024e27ac1a980dd2359049e01b8063142e14ec6f1897317463b2c50180cd0b4600cc28a84b3006225ec473844507de25f46318341024604844f980b7148104760048a0b023a2f7c4f9812313d60d4c8d6412380c6285c19a879f12fa318c4b98ba312f6239c4ba8c130fba0ebc0668009141600c401980370a8e1114223812102460fbc25280b7035a049c4ff85171d9616b450185a30c0220443e9920d04c5049e0668549128d04760318a170fba002450583af006200cc01b80dd13d60d042a387a512f625cc4be88e71746318c222844702420fbc25280b7023a109421381030a4e14840808603001e18947038810823b018c50b89eb0a8e033401b89ff08d637c40458ecb25fe12cc5018bed185103760668063142e00c4019803701f627fc29d8de312f625cc4738ba3088a111c28b8ecb07de12942d68a030aae168c2fe812709f903360318a17006200cc4fd80dd13de04bc4f58545023a27dc1a087a112f625f44738c630242033405b89f31dea0514503411d81ba27bc0048a0b029a281c344811c829b27ec0318a17025e27ac2a2814d0f39047606e89ef13f6002450581cd12e62e8c08e834d169507360048a0b0c3227ec0318a17025e27ac2a280dd13de46a43d089f3065e449a0a6c97b11ce0512097c12f01ba27bc4fd8009141625cc5d19221023905160318a170a8200c401b8f98825f27ec0319123142d04760318a1713fe14dc76a40dd93f6018c50b8eb900c6285c0048a0b01ba0d0c19c833f13d627cc4fb80fb243632a40428427046e141206ec063142e1e7c4fd897512fa304c6318fe313e603344f591d123e2280a066c063142e00c4019854520e102660048a0b01231f24336408f87361f241ce4063811e27fc0048a0b006a00c4048878f0132018c29e89eb1e4246cc4fb89ef05ba03344468d65049a0cc40f284f513e5033604789ff00c614f44f580910012282c79089f70a66174450d80cd0b62) (ReplayFast.packedGroup 6 0x153c5774267824a2aa425a803d0ba2006c01f8ac5216a2b2c5b68a5d0a72202434b86c9150e0314304859d13920ffc69582a520562fa436d8a991cce0ccc2ee4125807e2b142e88555003604944048641159504962e8801b0aaa1e3c01f8ac50f761a5c34782f6807b099c554878f024a155401e41259012099c5548125158e15548874125959600fc56290b50249099e1338a5d16da2b2c2e8801b0ab600fc5628641a16a0efe8878ac686bf2db456585d10036156c01f8ac5179e1eb2133c26700c90bde72d8ac684cf00fc56280c518fa38f20c3c3e30ca100fe133803f101a2a6201fc12504ce00fc4048aca807f194c17b8a730f1a27243a082dd0ab61b9c3de8ac7007e0cbc19887c1150e17c41af8641156e2aa4752885126fe14d456490751c26061c2dd87b50fc60e143e68325264a0efa3dac535083226644cb8e671b32304c1fd81170cd2053410f826a8dcf194c3c686f90f6900fe3a086530f1a1b9c6cc87bd158e0d5c2f88ab7083219a410c8e2d05ee29cc16e803e8f7b4ed432946e785ee29cc16e86530f1a25744c589990e9e3564804936908e22b2437387b5a7622b1a373c2f7139219843f18bf70aa60f2c554465385ee29cc13389c914ba0cf44048acb05ba194c56386f90dce47bc3f187e10f6a30ac44888cb12ba43446ac874f20121b540d2843a8f6b297417b8a7304ce194c020880915962b1c37c86e70fc60e1419e878d136a35940f28219064a1ed498792091f1e2b22373c26705ee29cc52e833d10122b2c3298ac70df20b744e4899b133e38844168d590e9e402486886d5029a1abc1da8387095209aa329c26710122b2c3298aa90f1a1a1c17b8a7314ba150c59b898d2236099c4048acb0ca62aa43c6868705ee29cc52e8543166e263477c899b0c3227246fa865707de07944da8895112223a44ae8ff11ed2103c2548f2d0dde1f8c80485528ca71864133880915961e3437386530ce21b1c56446e78d86194e34382f714e6099c4048acb05ba1f4c4c68e2111ca1864565878d1c5e2b242b6c0f526d115867b08f6687971e3430d81870ce10bde03283cb0ada2aa434a83af04ce272452e80450ac2150c199880906aa2b2c7568ab71d4a194c3bc892b11660bdc56382190df2106487c912f171515b62aa920a84cf4bd4539856d15321e341338acb0dce3e242a78b9718f22b1c292930f25ae2b22373d2f514e6099c565856d15321e3455b86e7069631e46458ac710a22b245cc85551abe4a3476e8cc90f4702c471846e78f1a4bd42e88267156e1ef400d8a73159615b454c89c9150e0cc43d187d31d92409c36186d51592186c96b86710966136455490751f1a45e42a985dd0d0e29742b086e71cce3664563902b0b020fc43a647bd8a6614f47918a5c8f472adc4c28bc51d1e47bc4c58d99116a2244543833105ba2724286807311161e8c7928a5d0082428c6b28f3b028a1be48cb47a3956e26145e28e8f23de14341358991105a262c4488e6706620b744e48aa91d4a0fec8bc8a5d136a43440f6814c84cf174400d856d15324bd4539878d13921a443de87bb1e3e4bec197853314ba2a1c095913715523a9455b80410b02099c4c58e6710ca22d481583fb1f36428c45f83f10f45099e2e8801b156e3a945548a870f1a1a443dd85330ada2a6453989c90fa61f5408b847712c6361c430896104ce09aa4b1c7410f1a18b44e48ac908921f347988289262a083a4b0cd8710c213cc708826a8adb17443cd84a712c215b45634961959a258c1ba896092c71e341b28b6892c32a1c566896114e62aa400d83af14ba158419b80410a86258c55b8419143a0d4456586f92402323c10c80e71eb219a24b1cacd0f1a1382328c4210ca115b656686870ad9256613989519112088a4a7d2a9268a2af24a1c0850e6635d24a0c61921f6195a49fcfa7001d24de20c8bac926b05146de492786aa1a3c6ca4917801e0e840bf8b3d20fe4e8421545af8aaa16ba488c95d12b236645e292f0920f3fd461648ff82023b72026c28500991566540847f15090c860cc817b070600549ae832127c50d7e2ac835f0b4d23be37c847e80f701ec27f45a781b6169c8de80d691d72f249d180d68eb70214040875a91cb035c263857f846e15fa18fc31f0169213e0308fab0536273a241c693068e4cc2154c54917e5090e64b87211eda003a03cc2430c221be41548d4b00f225244238d9918a2256c8b742a99332266c6cc8c511c4245ba121c6110df246343f08999132e366442386630906361203cc2a900f2065413988890df244143e9898b131a36646288e211a4a1e7c3a481cf0486088a03cc6f900f10aa630886f90552266c81c8fb30562213c9b442a98df2388459d874905523492470c6f912f625cc7108bc51f661d2203fc0f500fd034630e861f01a122c6458800e91b3297c29f8ab89187013c3e948b1874647e2094c13302521402449c04f0fa101fe03f8ae490d32d0471883c490c71e4c26487cf1c6249a217ec28505f9218636886cf0299213e9d7895a90931a7c2954845a17e045c0a6484183722a9a41fc1b9155920f666e8ac690772a1425e8a8690473b045564821961a2aea40fd11115a1207615c814c903724ec59d8c131336045c077881784d6053240aca85150e34d452a481394e229cc53b8a7b05a6294a405ca77216a)) (q (ReplayFast.packedGroup 6 0x1eb205cc00d02a61e3426d8a5f201a031405c8e67239e237a05cc4db1316474446f400d89b602e415f80e5007a16542a1800d14be4034723400d8a86039401e8595096e04944049055057e24944c58e611cce444c0f88965001a3e0c3278fd08a87039401e8595096e0afc05c8a8914aa0ffc2a18d44824b136c2b8803d0b2a049415f80b909b6178c806854314aa294c57d88c08bc700f42ca84b7024a0afc05c85e30b2a12dc5448e59151d178e26d8c9900d239644c58a5f1cce33da092c2bf008a02e42e8801b09b615c4092803d08161ff465c42bf8172136c2e8801b0ab645e440480f30be2178c2b882bf007a05c42ca853501c2207a2f1d179101217c4079855b20da28a405c89290d39049e07289248173039401e85d10036049c34386910172178c5428a8f26a22a2a2f1c5d1024e1a1c05c86950d22039401e859509b6006c2f188c10c0e156c1ab906d0fa247444c589851322399c5e2882d01de20748e8898d1c42262c6cc8e670b2a12dc29a8a711576254c16e86f9070a1d3c19290a51031207625b84e91f5202dc063927d103a06b45388331268d1f4654b93511539181e52d8a61227603822f1c03d0b2a12dc2e8801b020e03144098337130220341a88ba1191e14cc07384e9120a21ac69840b9824e1a5434880e5007a134c27085f110be181c05c8a57018a38c42f140b98d22165425b91d11316399c05c898914c902e68e88991105a263471086950d2216542e8801b1c6202e466f87d112a60b74904838707124da43a783bd0daa298c25481b128e91f463fe8a528c0f049c34884e109a61a54072803d0b2a1f42093c0e5007a16544bb81270a9e134c89b920b0c0e1f465358a81151e0b747188a8f0ba2006c0028a8d260e3a749b44607a26e25dc2e8854f241628a400d8e31000a1ff45298a571182024c53145e395422a7c363854315f9049e4bb8a2901ca00f409389810b2a4bd440488e90ba2006c5428a5505a6178c545412781ca00f42ca84b70ba2006c42f8981137229ac5408a8514aa150c02085b10b022cb409380bd103a23ec4c293050fa20fbc1f886c31bea1954545860717d224d240ec5b1178a22b461f88cb173615aa093c5b1096e049c48184e91516103c40e4981807a165425b85d10036260452b8a970b623e5c4ae88fa9303165425b91d113162614733890b178a03bc4c08989818a39524c0c595096e136c52d913b1b9e46dc6108fa9070e1a0a4bbc80d176123a655f8a8f01e623a453249298ba2006c26d8571007a165425b87d5130a2f14456896d0b6226dc49485690dde1f34310844b106e1ada4b6ca8512d72ae45388d47152d259e1a8838f064e0c941bc93e52682471c11d43778efe0d441c78327064a0ddc1bc93e506e60b046f04965804a0084276496388f6121c498495d978a22b43f287e116f215a42b5818f090e1eda4a3c09f1c0924a607a8dcb112524968e8803c91d331f47cb48019b0620041a887a72402323c2508fbe91bf15c401e41259ee6249c092449389263b5a465c0ef16f20a4a464c22905f922560d9825110f121460d48c7e909705cc41bd4792899207679688fb0dde2f144db429f853e26da14cc20316060a6495d47f183ae08ea3f3c3a516c11bc657286f115d10ea63e48081075247e21c6c25107191f6e44d82928f7b1b1c4a4898b109636123dac17527c91eb605f80c710391e9e3e48cda8dcf086407390f88d931e1c3c493f708321bbc5e886b904321e9a34bcf9f136d02363c4808c87bb0ce41ee46538f021e2427f465186a648d4194464183b6229a2f4c85d04e50f760f88b88811b1e4c04643bb8622432c05b863b07de251a168c2d1159e00f4566833f0f4225fc416838912e62f149bb42d1807a2b3419f87a112ea304c08b8acf12fe20b44b98bc512f6239c4e483bf0b7a1764494892505a22e741c3887b11be314c1dd8057036616743e884711dc10efe01e8acd067e1e845678973178a27245bc806506fb1e844ba8c13022e451c3f387d286bf086c66b4245a3ba25cc5e28e8f12ea304c08b84b50a6e30fc62891470e961f4c1c387e6807b174401e8a73007e2b141228fe3150e462454c8d471596202451a86c306be0e8c1d08719001e12bc9ff80dc86bf462454c803f158a3f8c543803d14e6351c5658a350d86202412287cd06be0bdc1be875504fa43941f5841527ca1c6c8c5437d8036462454c8245007a29cc01f8ac51fc62a1c6a38acb101228d4361835f05ee2b1c45b86d90db60cc40f889c902c205d40d29341238e08ec192835714ba010421788c913161abc3ea829306c6105c1ff854307b90d7e14e9403070605d48e342f78d161c543b642698f9a0df48968ea084cf0dd454c424580ca00fc8b28ac9007a29cc5628fc124ed085637f8292824b4a44134403d84ce2b1c01e880d20f6308a01ec03f158a085456586d3024a00f42e88267158e006c554859f0b3a272454c8245150e0d7c5e785330a9e2adc752804520ea1f6c59a8f7b03ca20da122ca9904ce2b1c12282a58ab6443a122c215159600fc5628125007a17445828991105a26145e2898b116a399c1338ac700362aa42cf8a5d0666450445f86af048a17a481591ef070a1fc210ac267158e1a3c01f8b6d054a153c0228214854b0efc133c5d1003600fc56290b515961a5c4048267156e) (ReplayFast.packedGroup 6 0x6c2aa82ff0b5a0d9c8e383b309fe1ad406a9017070a0e8c3aa92c1001e048c13e86c314710ece2c891090faa303c872436782860574055803d0ca612f42c889710fa90b6e003878f0aaa2c9c2e8801b000a0afc322817108320d543e082c3007a01f425e82db232a4aac1c28ad501e6299465183250c1214f437342db807a12f420c878f1332265c4858d991826305c28c87d30a7a039c36188c117e219c437c8ff68587168c35a4005857e001c2aa878f009e1f4c4c28bc5000a2c9c02ec05d0ba2006c9e4864500f9001600285d100360afc02787d3130a2f144c58d991cc2001c1618da914f24bc47d042c395a64bc494f4005857e013c3e9898b15a250b415f80070f1e340c02e803d0ba2006c02787d3130a2f1400289b70c8a368a15fc0070aaa482c003812b0ba2006c17f82bf037e00fc1e5800505860b6c1b389d514f20cc416e80e5224a1b541d989971336267c60988af1c4220b43ea874f1b1a0ed42cd8389070e09340e6947510e221e42da847b0366266445a8d99203e11a42b7914102910ece0779099136e47bc3f09475157a16b40b08e6f1e9a41fc5b243679d924c3c4c589851b322f144db92f114e10b6e00382bf0ba2006c09582ff037e0f2c161803f01e629944ec8a7b15c6217c6c38365035e366416d41af835e0e2434c4365931626643ea87d3054a0d6e2cd886085b703cc53288b5121634e43088a7b13b239bc05b830b19c64f54209874c8587174400d812b000a06fc01f85550b2244243ea82d919aa0a244c5898d130a26441c483870b5a16c42da88911b3238844a58bc5105a0a94149889b05862afc9788ae285870b0c5388a791c321b1c3089105081e437433542c386622e1416e930f1ab20ef455e86d51e9a05340d88a62857f001c09585d100362b7453b81bf079600140498ada837f15543c785a324861f3c264886301c62d040ae411f8f9a2e92005c2850829001e0068007155a06fc005800d152a0afc537878d0ba2006c55482ff05b61a4401980470df24c3c90482c3155e1b0c2ad85f106ae38c430d87cd262a047c1ef83e90aed0b6e0068a6f0f1a2aa42e8801b152a28a452c82c315622df489b8533154e3a94371858117d2305c20c8041121a22ac4ce88e70fd2152a161c00d14b229bc3c685d100360bfc9878aaf05a638c42928aa6857f0034554835b00664bd4986920a801717440068aad000e2a5455581fd057e2db452c823d101218242e8801b001614cc2a78aa71d4a1b8c2c08be908323fb47c38d81056a07444ac42bf801a17445558007155206fc2cc859b00362ab454a89c105fe29bc6978331116e502c126814d10ae0a944cc88b5085e34fa152c0ef213209aa0dfc5d100360034556800715522a544e082ff0faa262c4c28e61121636645e280ef213206fc31681fd10120a940058a6f1a5e0cc46f991070e9906fe006906f155606fc2e8801b0faa26145e2898b12162ab40038aa905fe0a945be8ab125561b1c5538aaf09a638c2152c5d1057e006a0dfc5d100361f544c28bc5131a38844c5890b001a001c5548aad037e2aac1528ab116fa0afe299854f182e2a9a152c00d0ba2006c37c92ab1ab22a9c3258a6e837f262c73085d10036003455689c10c5a42d46d481fd14de2db452c898b116a45041998e611b5218244c8882d0c6e10bc69183f303e607ac15c88a3123205320c3ca8d018a298a093c3b3201d039616d937e81731e2493840698506480a006cfe30172156c0348809001a1a2c1ab87c2801b136c00687810f061e3405c80e5008e01a409381871012156c3bf85d10036001c01e859506ae1f0c09f82bf054a1c6404284af0586276c0df814103021812161c6b91dfe1dc2152c13f0bc2003c15281bf0e36276c95984f70d710afe0278893131636649ef83ff253d0a960a091a30af6253209fc1bb01ee04fa0c3c8090ab64c440e18365027e061c1528c55034e0f343b48b56854b0d940e18809127d061e2ad81c306ca04fc8c08809095e2d5c3028499093a10340c083ed144248d2093c0b901f600343c180b90b0e156c29585c9289104962e48a5080d301a405c80f301ca011c2ad800d0f1a136c1ab85db125248041c79181046e0de400b4069817203cc0728107001a054c3c684db0ba2006c003869d101600f4988859500d225bc57d898512a627d45688bc5070a4aac79e896a81cb02e42ad800d02a61e3426d857116da0d9c01e80f3096e165407286d31a3a262c09283ff22224afc2ed8820824b0a9405c40e581722db407984db001a1e342b8803d06ce156c2e8801b01ca04948878ad0824b34744c28bc52556176c55c40e581722db407984db001a1e342b8803d0ab61e0c3bf87810ba2006c361804f20f62b449268127130a2f1495587e1157216b443f852b00b6061c6cb869e817300340a9878d09b615c401e84b70b2a02e452f900d018a2d6205cc0b901ca136c2b8803d0b2a049c4c58e671c79039605c84db0ae200f42ca84b72652209427640b989b6003405c8571007a12dc0a980c507fe039468e898b0bda182483d8a6081cb0ffc0068153017e031c01084db0ae200f42ca84b70db61b640a68517058502e600681530172039401e84b70b2a04944c58924824b398473388b5222607c409280c51a2504960f8896509b64ca47b284ed16de441c36d86d90c1e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b344e48a11156e3a9429b854307fe378c9138e1f12ea25ec2ce8c1311ce42fc0d2941e8af700f45668a73067e099a2bbca5d0682099a240c481150d13761598958890300f45668335090110be55b803d1bc62b321aec09d1aad04be8cb812f0cca072418e91ec83f70b248e387b5065907e63a78749051e11c40d241f591460b7a0e5c35d10f1032601e8acd153229745f2897509b610bc54c8475007a2b3452e8be512ea304c08b897b11ce0d0454387950c5a304c3a081e5007a2b344e487d519ae1b0c1478f67034a076c2248ac711ee221430881fb03f2072c46784dd0c5d02864e4828f049a215c0d288f7029a00f456686350c621e844bd88e712ea2f4c0fa839109d6233c050862f019115a62ba8ace8ab718541754475807a2b342ce8fe3228e2a1a1e1c5370b3a0cd41e187a108ea33aa2a1c6d3156e00f45668ccf1af1144601e8acd0f3a1e7c197833506822a1c52e821314222aa429b8ab689ef2b1403b8ad8819313ac70f80c889d31e844b98c3f243e205a272cab3228e2a5226fc7211bd1126e35f86b9236a126c7a341798a9205e2269c1a7249101ee06b879700f5042e3c9810a895318245e8886f12b1123610c91cc82cb0c741bf83f30c6d04463ea88c51be60c443bd82f90ad615a466a8165090e04421e9c2f905f622d478088ad07a60c42222c59d034910c601e8acd003e29cc554859f0b3a272436186c70dae1b4c24684310dee069456286bd0c36221c3cf897512f625fc5e98b3b105a110c23d8445150e082c3ca865d07de1e5410583471dea02dc27587771d4a1994508821925d111163cf897f105a25ec59d897518de0c2486582f92782088c3324431891a2aa42cf89c90b3a1b5c0d288330da62b14361803d159a007c539868908622a1c3cf897512f631bc4738dfb088622fc188840f00861394222448d9552167c4e4859d0dae073444186d3007a2b3400f81fb0fea07dc17c8a2509be45d223dc74508161bf2221c03d0a822b32205c40b076910be55480c5007a2b3419d8c6f0a822f4c21784e909d60fc42218779061511be8208c6488872aa42cf8c6f182600f4566833b1392233c0e582fb057200bc3e9442f98de2aa401e8acd082b0314706435b86b616542cf89c910c10d6e4e0835b1551103662982d7070e22541de43ed92fe20b44b98bc512ea304c2a9814d034a1f8c15688771d550fae39d8aa6803f0cfc3cf82dd12fe20b41da833f05ba1e7c4bf882d26e225ec71083ed1856007c1f5900921b205340d28877077a06240d984a904d60acc16d43eb867e1e7c4bd8e2107da0b74615801f12fe20b41f5840b83120ef21f6c6d508dd007e00f802304a50fae15b8385067e1e7c4ba8c1307d60fb4135902702990fb6554848d0df61bfc24586f50d7a458c63486f724b2172c55b43eb867e1e7c4bf882d12e62e8c4bd8e2112ea304c2ca83eb07da041c47e86d70d8e05340d286f704d61bf465b848d09161af48b192590b963a9455392830a210fae4e08aa90b32166c1f583ed11fa1b5c5b881a51b390fb63a187d287d70b7480481a510ee0ece0d983bc85b70d0c7b540d181a2498a161c2c3037e2b7a161c2c315a211dc198879f12ea31bc49781f113a21b6c18490cb06220be417d863b02da07341f982ea858728d456841bf875e00120bdc72f16f504ae556853717c6304c35e87d882470d1496841118faa261445687e507122de44658273022211a42b5808b928e329c17d814880c742fc0a6403f9276265c978400785fe174400d80070f1e15540028a9d00c62a844b7920b037e00fc1e58a9f02464b842f8885f098e00142e8801b153a018c003855512de482c0df83cb153e2a84536803f0246338c20786c71ef21e3c97085f1122214b452b874701ce01040454123967636644cd87bd2791022e3c7801b25e2338c4cc8997086e219460981210f5e1f52031c5d10036001454e80070aaa1e3c095880920aa2a6c7938a6d03e2018c091817b153e022c381892d178a2dd43f593f719c616b470d8a9682f704ac17f82da824726f425984c70992035c54b803d0b62106429e8bad1d96110c54f890d125a0a1459d86c880c71e3c40485551e4e04ac54d86090ba2006c1c280630966131c26480d7152e00f42d884190a7a3e1c5d686ef16c22a7a031c78f0aaa20243df832f20aa29b40958a9b03e243bc09582ff05b6013a005c7cd0015001600382bf000a0b0c01e806313a22b442e8801b0aaa1e3c3e68cbb02462c9c1aa8add0c8a1b4c582889702e2262c4c292c1097a242c8628bc5115a0e141c38d1b0fc20c9c04d86ff01ce059c465851907ae0c72091c007057e0014161806315a2174400d878f05fe29dc5ca8a3515ba1b0c16d87890ce1018e00282bf000e15543c782ff024620243dd87bf05861f3465d82db0f12035c338828513b61d4c3b080630b5205ec6e642db8f9a1e3c65d82c3101245e42aa8e2f13ce16a4884885b13b609f42808fe506e60e8c14e871907d5048e00282bf000e1e3c17f81230f12132441b86708247001c00285d100360afc322817102460b6a1b3cb8d1d950b6e2e880070aaa0afc00d82db000a19143e6878f197636fc717836702e238ec34e803d00fa106451483b30816204c27d853d07de3b2c8028ff086cf006c0b8815d00fa0d9a091c78f1c5e1f346df8cbb0ba2) (ReplayFast.packedGroup 6 0xefa0c6caa923122a6401e8acd047e29cc0be89c9031a29747a68353156e10bc29d8e8f12f631444738521070a0e1c74a8ac708aa106416fc26b21da152a0c6d18915322b2c554818d158a08fc5398483150e00f456689c90a8e1e848a38cd712ea25ec4bf82df08ee31bc473882d070e0e2418a802f06c61684135821b051e246c5fb831111b60cae08c8ecc862b014c0d886b31a1a280417c88a5110207da11fcacb031a2b148c48a99007a2b34554823f150e0cac52e8e2912ea25f46098c63062a1f540d8816d06310cae2ab83490b4d0c662a38cb0862b00f4566879f12ea304c3ea803d159a1e7c4ba8c1323122a644e487d30f3e25fc416897b185611dc16f83630b420e2410d82d7051e0c5211fc03d159a2aa40c68ac50f26462454c89c90f3e25d44bd897f18a2304c615882d0faa1f4c29086c308ee0e1c1c4823f06c616840f6821b05ae0c5648f8f0710f606ca11fc03d159a1e7c4bf882d12f62cec4ba8c6f13924dc40b68a2506222ccc3bc82fb03ca08fc7b38ac70ece199a0c6c03d159a2aa44e4862d01a21e7c2c38975182631bc85f818d062a1e5c54392650faa1f4c5658477241a0d8ca038a72831b462454c803d159a03443cf8975182642fc4b98bc512f62cec63789c9158e18248cc93d510b242d43ea82df06c60e240b6829304d6234c451818d1ae22a1c1bd803d159a2b1c068879f139225d460987d5217e46644218362862b18b42c387cd15522cbc06b8237007a2b348c48a990c5a161c55480d7050a03443cf897518261f344e487d505be0e14201832c85bf25d44bf82df182620b468587d285bf25d40138c1325960d8a131c0d1007a2b3455b89c91bfa14dc2bb419d83e20eea0c6c79f1b8625d44bf8c13233220b485f85a105be4dc20bec0d1007a2b348c48a9909222b3c0be8ab70b5a272429d87a112ea25ec4b98c6f16762f145d18e8f16f2402c18c8a87031a2b1c41e841918861ddc2608667028a47244ac418da31200f456680d102fa2adc29d87a112ea304c3e983150c0e063428f8a73241a3b7c131418d89222b3c2d69189153200f4566831501a205f455b853b0f4225cc5e289c906322a1c1228aa912ea304c3e987e116f23a3c5d1818d0a22181c52e8557065611e4384800f159206740d181a70f9a405c91b432b8cc21d04139825d10ba255c8178711081e1a9461c431989222b3c2d69189153200f4566831501a205f455b853b0f4225cc5e287e116f23a3c5d1897b167625d460987410a22181c1958661240a29cc28f8a5d069224e423c849d04ba0c6228fc03d159a124456785ad23122a6418a80d102fa2adc29d87a112e62f1433087e116f23a3c4bd88e712ea304c3a0860700823f5c2a5825d081e0c664ab8f9106321c42195c03d159a14ec80589c9158e20f4748841918861ddc26080e70cce08640a2832b068e29ca248c575062b00f4566817d156e14ec18a8acf260600f45668acb02fa1444303851f0bd6179c06887a112ea304c24887e7238e40cc141852313be2b143c486270a8602ac27f8aa88a470a0c30d89de8a3f2b3c7408e788417082c5434315807a2b340be8ab71bc6034401e8acd0fba462454c8acb02fa2adc28886070b5a27244ba897312fe304c6378bc5105a352c8f787e51d1e1f8461e8ac90df2094413587cd16c22b1c43c8621062a1e2c06b8aa90a6e487c7318552862b1444303862113be09f43e68acb02fa0c542f084990ebd0c560689189153227245a7831707061f4c3ea8a8702c22dc401781b282fb144430385ad08b617342e585c9159e0c54565851f12e62f146a587e115921be431a817d20662cbc563451f81a20efe01e879f15990d6e3b685ef0edd0c56068803d159a172c56791891532116c28885ad0f3e3d14318897512e60e246098bc50c6a0c543ea87d30b220efc28f8403050609fc564804f020213cc071835a88071ed41b943bf8b962b3c01e8acd01a246243cf897518261f4c361851108b616b4303924b065a0c9c1b4821904720b041198551158e4b442968f091e922b2218ac51108b6172c5679189153200f456680d10b5a3d14318838923ae3ef45398a5d08060cb41938239158e1c341bd8315062e02645548545077d100e288845b0b962b3c01e8acd01a216b47a2879f12e62f1431a85270a3e148c32584031c5e189c996464b95921c0c5638e450b0d18d63c287cd15921c0c563823923620cb2288c3a10a2118c601e8631159914461c285ad23122a6401e8acd26062b3c2888a73067e18c2288d18915322b3c2d68c410a2118c6620879e8c0f00f45668607159e4c0c392872f15962b2406886c723bd181e01e8acd0dde16b40688f448c0b130446745f1869e24e2262c4c50c0917b6937861127b645c475885e3832a1eda2edc7d3022e1b4c5548ac501ae0d663c98e3080eb0a0c13e8075001e40641ac4587807a2b34068879f12ea2b146098cf1159115ee02084190d821c3c80987e28aef045c27444818db2069218cccf115890af669d82bd0a09099e0b5836281a312040688aa904ce082e01e8acd067e0d04539821314b9034626d8481065e00f4566857b0aee2b143ca820b06ea0c6454c80b70682297450880d1156e3a9497e91270d261a2400e8acb158e0fbc3f68c25159115de240803d159a15dc08384810af608f426d832f007a)) (q (ReplayFast.packedGroup 6 0x174400d80370ae2024c3e680eb056a003455386e31d4a07f45378111165e18848f08ab105ba0624514868715561b4c13487d306d6262c4c68c2d12163884073851911fa10dc2894189801a29bc5418d4715561a1c7c6411186ae174400d80370ae2024c3e680eb056a003455386e31d4a07f4537800b1dba039c07b92350c4e1e2c1f483df02221c6411a94310d6e2aac10886c3146a3ee45414111801a2ab400d8a6f15620b7495586f9133209943dc890b086e146201bc571012600340fe8a9512ce15c404987cd01d60ad40068a9506a2323c01b92350c4e1e2c1f283e91d0a092490c8f2d1ba100de0068a9506a2323c900838f0ae2024c3e680eb056a07f423591c706e608ec5978249016200dc6648199101a0f32075c0930f9a00340fe80eb152a0d448dd83750a4a38bc597826281d7003404987cd1fc60ebc5418005140a149459740938ba207f40068a6f003603ac08883af0a9e024c006880916fe31e40038a82812700345578ab10fde024a088c0eb001a138454a40eb801a3bf42b8800b03fa3a9400d800d0dc604445538aaf01d610d455840eb8ae2002c2cd81fd001a29bc4e0880922f2296489d8041066e03ac0f787b91b1630843858709031224243db8c1312c21f4a075c5710016166c2cc81fd001a29bc4e080e701d203ac0f38c8322b5079e4b087d31316261445a890b178a30fc80584c3119504460068aa700362abc53789c10e560b44404917914b244ec19e8fe31506361c3ea898b130a242c5e288ad187e402c289811103ce146a168c00d12ba2a544c2909f11250afe0418081116107ee1d081fa856b13646df42ad86ce4652131cdbf0c4e23fa0fec00d18e6098c0fe428da132232a131ca95101239fc82a8a8320f600120fec263001a31cc49583550ba207f483d868f116628a40224263801a31cc495800d152a3bf434a92f50f1a0d545148809057e011445942458042008c188423f80362bb2105c32913ca3b720e4c629147906361dc82fb0c0905f611e8369281e34920abc78b165e189431183c502024794196413581f63d2c298842524663cf41968e93026a0c7c0ab8bd882471ddc319801c81db187464440d185f60baa064c2b30f6d0196968828525c900f63148e2e802b05d400a401383460ea2005c03d159a462454c801300163f8c54383350f3e25d460984db00ca1f5205ec973178a25ec59d818c80cb10c43e94013959615a40098a73007a2b34068879f12e62f144bd8b3b11ce02f4283806515921f748c4800b15321504168847918922fdc38483851e8a12246718447158e01044898a5c8027004c05ec0651592462401e8acd00162a644e48ab7085e25d44b98c13178a2dac74790230f61004e0098ac5231200f4565800b02fa2a6456680a114ba2f942a28975019231bc7f188bf150d028609190de80cb034401e8acd001601944c58c51228901968c48acb00262b140508ac70dbe186c35280d1007a002c54c8acd1392045c0328d4d150e1f543e9859d08921f4c147828d0faa1e7c4ba897b12e625fc6378b3b178a20b46d38311173a102c9ed84e306f9019601e8acd01a246245658013158a02845638a730f3e2a644b98bc5173a25fc416897b1676239c615800b022e02f41c2838900ca1bbc38c87e101da141c29b8b6b04c615ec20640ed956e176408190e311e101963e68acb00262b1405086df0c361adc5b0852304760cb40328ab70202040c3624065807a2b34068918900162a644e4824500c902f601e8acd01a246245658013158a0284563879f0f9a2a644b98bc5173a25fc4168c510dbe186c00589c90e961f8c6298a870dde390c35c828525a22adc747826281431b7c30d871522fe3e42009cacb01a2462401e8acd00162a644e4820b0f4225d44bd897317a6304c6158b3b178a045c0098507096a012c05e8acf217e21145b58e8f0aa6028413187b10fca1f8c56382b515920ab41f6920d05b629ca05ec5751595028674787b2802700f4566918915960344005820b0f4225ec4738a9913922adc23a831514ba004c56383ff01421ddc305801d159202f4906837f0eae29ca050c03d159a2b2c0098ac70416462454c800b08ea03443d089751826045c497823f0c5a329467a8587014248340f48a7280272adc18a820b23122a640058475007a2b3406887a112ea304c08b897b167624bc11f8a870c5a136c0be8609077e103c2c38ca519ea07240f286c3014203b40e381e90dde4b445398531068e040c0808d430c4e1dfc35b845d00264acc8eb43bf8c1200f4566820b23122a64005847501a21e844ba8c13022e08fc74481c9807a2b3406887a112ea24bc6528cf50392028218ac23f150e034401e817d159a32a486f80fb0aa20864968852f046e430c563423f807a002c566854123122a64068803d159a002c4e487a1228e335c4ba859f0b3a1b6c4978c6f029a3a5c930839119420bec376801d060a18ea105c443001705f4554820b00162b3c11f8acb0483200c3d3423f9552082c01e8acd0f3e25d46098ec9159225cc5d1897b1676002c567817d180645f41d28ab70dde1c9c29d8ac70832090443986688417462454c803d159a0cd4105418d8df230f420c80030cd218544ac400b807a2b340c6879f12ea304c4e490271d921f543e98ac90d861b5400585db06c506360c6899918a2) (ReplayFast.packedGroup 6 0x475c48a8353202e1bc473b8b731f164d2c3d0897512e6304c5d187d50a260faa03dc005065e0a9c03b800b0fba01ec91a834901c63e2c00f8ae515d229f45488aa3223205cc363895320ce258c0c7838c803f1e7c4ba8c130faa007c591407b800a0cbc04080e700ee002c6648369128601ec378934b0f3e25d44b98c1317461f5478b83ea806700e403b93e502ee02bc0a187c9074a04cc16089ab065e0b14907917d0b5a002c3ee85750bd6172c40380e3259a3e2c0b9879f12ea22bc2b58033003f26ec00f85de82e7001403b800b15ca2ba488c89711d9105a6002818a82a718743c183df0cb904ce8fc828700c24f9201cc3a50f9201dc096827f007104b679a801480733f8c3e493031ce245f413c8077074a005c4d5803901ee04b40998153001d00e613685750f924c0c738917d00ee0e9400b89ab065e00e439c816902e3300c0824039800a01dc1d2801713560da400c91b90e623f74214803882d3001437786f125d601dc3d0897502d21bdc54f9147151905a64238c1300ee002c3ea859500661b1c9b04015802a0dca0a9c01b007d049632c86550f2a3d8203ac6b900ea1ada088c3a50213148c07ad3030ff503ce981925881d709744ab40df9006180206dc2830742307a060cfa3040e1c9400740ad80ee002a054c40f175d025e0ec829481271f6c137407d8212316202ec69f24e5013660988c2807f128424a85fc801b2be44c94005800a1f3c006878f007e0d441ab834b1a2200fc1a5800506ae1f3c006878f12660e84007804d1fca4162026c5a31d0d00fe00680050f9e1e3c264878b0f1e155492187d70f8100de3da91f88037060c1c140058ba2001200bc1dd0f6a31da003c4c70f9a32ec99540058036002c006878f0f3615542538005000e443c9df8017153601f453a8ad5006e0d2c14889cb157211fc377807f0f9a05cc0269479138500de56a910f00fa1f4c4c68e21006e01f4006878f0f9a2cbc2638096806f2b5453a8a9b05ba15b45694017801a129c9df8555221e006c3c786870c32190c4728e3101ea005c5a3823707fa101401f84ff0b2200dc14b8abe807f1bac06a93f30cad00de01f805d153e00dc54b405da4121b1c14b8abc807f29e453880378b623b0a00bc00d0aaa1a1c32188e51306113430c878f00d60494268926d2732245c5ec8099065a0a640804007801a129c2aa801b0016001c00b920b16fa3f8c5408a8b1f3e2a3c53583cb05ba2ffc54687491222156200bc00d094e001c002801b00162a2454d8ad10b5e493456a801714ea00dc4778d591b46131c488850f15a500de00686c3009e1f34878878901ae01340e492e503f61cf200bca890b5e2b54568801b0f1e084c4e58a5f05a605c2002c00d0aaa002c3c7862d000a1f340278017006e2c9c759805c806f18b400287cd001a002c00b8e5f094e001c027801b006e16bca098a8b151a367c52a803f150a20ec358403f82d200fa01bc00d094e1f3400b80070c5a155465c869d0c85005e31684a70036249c9df8017012600dc54b409381ea18b40278092806f03d4316804f157e29c4a218abc802f4efc32240058c5a003400b8037015202b400293bf018229ec4758a8f146a01f600686c302e6013a002c017006e02a4056801b0c5a0034253800b0f1e001403e8cb9151629ac41d8a851d52202445b85b122f2295440a84190a7a392c486858111ce1b0203ec037002e02a4056801b0c5a00342d780f315ba01f406d8ae321ea4f2206dc34b0c5a006c00690f10f12035c02680cd120e086424d838521fe51e489640ad8c5a003425385550036002c3c7910f164e001403e8171118232e425e853d06f64a3c88480ac815300dc00d80170c5a003425385550f1e1d0485a86d30152443c002925f19720dec88480ad1d66414a056ccbb00f607fc46440a98da6006c85a8741006e005c316800d094e002c3cd80a91576202c002925f08fe32e403f90f101ae3b6468d40a98da618b400684a70aaa1e3c04b88eb09ea036c1bd81e52296442460440978e82002c006879b12da024c425807e81273acc4db40378c5a00343c784c70f1619142aa878f0b5e4efc404917910b6037a00bc62d001a129c00d800b0126202455091010c8a00342aa910f0da6129c00d878f152e16c400b878901ae08dc01b8a81162642e201bc23714da18b400682ff006e2a7c0b99453012d024e00684a70aaa1e3c3df8c79065e0d545408a6d000e07c49df8aa10da643ba01bd04d24ed005e369878b165e2a7c3239030801b15c400581fd006e1e0c3c88153001a29bc8378d2f012602a454a8351071e20049008c8f271e006c10c823701ce02b4553804706f2005c8c08a5922760cdc0208c2117d6093a056c00d02060494a0440a9812600dc3c881fd001a41bc69781530f1a00345378d4715620cc41d7880921de1b0c027802b28060bda049c03702a6001c01b81fd0ae2259c1bb4037801a00dc0568093037e2a0a049c0ad022215c404987cd01d60ad40fe834b251a082c66487a3015102b608885d1003600dc2b880930f9a03ac15a800d0dc63a940fe8a6f00162cbc31080ad1fc61c5411a868b150619ec1078f31155641e435b86c3146902b60068ab1015a0d2c0c440ad801a2ac40f38a5900362a9c53787c10a6606240568b37121a266c14f903e83cf1a1c05681888223))) (q (q (ReplayFast.packedGroup 6 0x295478a832f04d20d1496890df208a116a134c26904f2004c7e14279950a1424005883b04f2004c5494279951a18442d8895e84d32a34540834114aa142403b8fc323e22a142858bc11bc5099634682311afa495464683e70545098e24f8f470e7e0b2c196424f81f60d4c194417d8c4a08e4311817c8493187430f810082fb04041964005800a05f2109c0051f75084600284e4841f0014402420b800a2ef2103c0051fe507fe00282f483fb001492741fb800a48520f7c00506d9079e0028c8483c3001448e41df800a50320ecc0051ded06fe002858a834300149a5418f800a261a0c5c0051ae50626002902c82e700141b44171800a20420afc00514f904ce00289dc825b0014551412b800a2b92094c00515d1049e0028798821b00145604105800a1572059c005156502ae0028a9080f70014533403f800a1a8201bc00515bd00ce0028ad6803f001435140178836005c8cb401b824e19ea00bc86f0e25004e3e4803f020a00140598033002601ec3cc80770f920e9400f803f006e04b41368017135609e42ba8a1901ea04341a9801b0e7205c200dc9ab065e46e400d8cd70a6602aa086c0050dde0cbc1b4810d01ee46e2059c00500ee1f241d2801f007e00dc096826d0aea00cc5728ff3016504169818e708167001457487c901ea1bbc413407b80ee0e9400f87c9007e00dc00b89ab062e004a01fc01f00260e943e4807708060b044d58317000a00fc03b87c9003e0e9420182c522fa201c2f585e7058209fc01980130f021e6408284fd00f648d41ed8feb016501ee002803300261e6401f80770f92007c1d28403058a45f403d85eb0bce0b04403810509fa02046648408820b4dd494a40b3800a00cc03b87c9003e0e9420182c113560cbc13685751432477c378407b80ee1f2400f83a508060b1403d401f8aea007a026c7a1007301344ba401f874a007c193832f00664f1200fc3a5065a007c1188575007245f43d386ef100e05a201cc01f074a0cb411c9302803f00cc1d28327065e0cb410c8575003e262c874401f800a3664628879f1631004e01983a50f9201dc0098081003e0cb462d82c1047200e41b9401f80260e943e4807708060b148be85cb000a004c03b87c9074a100c162917d04fe09b401f80330aea179c2f58a1901661e2c00f8ac11fc62a4437887d3222e188c4c584ff246a399c88c8ab31f2e299a00fc0050066004c03b87c9074a100c162917d0aea286401f85eb0bce0b044d5832f003e0d245b38104803f001400980b3006601dc3e483a508060b148be8575143200fc40385eb0bce0b044d5832f003e4b341a9901709fe04169a58cd6803f00143e4801301661e2c03b83a5080615d401f8807058226ac197827f24720da41f08129003d02ce002803300ee1f241d28403058a45f42ba8a19007e201c2d682c113560cbc13f826d0f1212cc05880d707ca39dc9938feb06a64a2c942896b0de233b4095403f810202141d287c900ee483c89482c50805004e00993030f4d004e3e483a5002601dc01b812d04da00cc01f80af0dde005201fc077074a004c3e48037002e26ac197812d03c21e2c1368033007e0d2473b917d0dde0414007810301661362082c0830e46041450c84c7186d00fe0028077074a004c3e48037002e26ac1e4832f025a07843c5803f04da07641b480f7256e45cc0998014828700149e34133800a00cc377872314321bc4086ce5f0f3e25d442386ab14f22b4c69e8a8c807f0e9451683531cee45f43778347065e01dc00b8cbd0f9204b40f0826d03b209e40198321003600fc08184d9015e02ce38b804f19ae236429f918314c502be0028ae523062b5a055c0830962134a01fd2b7020a147401f401380660e943e48077065a004c118822923f215d40d080398ffe05d40af4013874a0cb43e480130f16077c11d8677002b4c0c8be4013874a0cb43e48077002608ec0ee801506e615d40d04013874a1f2474991f901ae02cc6f583a51d260c9c19780330f9201dc005806102be004c8be86ef0e3a3f8c1ce8a1921aa05a42ca8dc680670e94019832d0f9200e40ee82c106de47e201cc575175600cc01c80ab074a0cb43e48673047203d2055c005006615d41d2803919461a8201cc0050aea0e943e4837302ea00cc193832f065a086403b803917ce08c41a98229034203d40af800f0dde128424f80b30a62493c00280ab15ca2b045748adf1baa3b22055c7a112ea25ec6098b3b01562b8c6a08adc81573b244a78ada807300142ba83a50f920dcc0ba814300660c9c197832d00ee02bc0868133034200540af8f47225200e4055917d079216b42f385eb02e6194c00f8ae515d229f4551930f15bd05ce1d28033064e0cbc03b87dd0cae1e4c7c5801f02e504ce00283a500660cb40868575015e1f241b98327065e01dc3ee8e930c3208e401c81250cae003c1f787930026065c7c587a7079212c491e801f0bfa2b945749119156614cc426410d874a1f2403b8083010a005411d87310c320b1c8be40af874a1f241b9832d00ee043400a80af010a42c411d410d8f9206847ee8b38815f0e941968f4700f7172c8be403986263d82019c3a50f9201dc2018039074a1f2403b8133058a043400280770f920e9401c8133058a483c16080331c6a26ac197917d0b5a09d413680e70fba179c2f585cb00f6) (ReplayFast.packedGroup 6 0x36648e242438c32090a106c5910d860fdc2d4910903c213847a68cc10a9214ac26f806b04920834121c685048508363c9842b178603b4280820d0645047608a811c89c31e4c27084e28483090411f44e3821a090414b823e89c31bbc2718213047e045427044e39c064b3c7c844e190061fe226fc5a9198245a226cc3fd0ea9135e3598641206d135625784090c01134e8c4812c899f15d411f44cd9b5a4db47a644cb80760cb2232c465052912461e4800f06e20bbc24844c9932a10bc12144b18462135a0cfc77f078a47e4212819f034614c2253c0c7194d128630f8e7c81270ac4049449f8f261874202865489370f2c3c544958aa645c2249c15d001512460ae83728907004c11f447f8d5a11d6225843488e303b40ae446b915a1a9a230c3e1026a03ec99083e287d7381c1d0823902e60c921f1c42f07d6003a194c33700f50b16055832f031209940af4283886e1afa09dd2ef157d033609d8012816303340588328845f04ac363812882771b0c3e286210e4e1ae41418727002903ce08880f30c4608bc16287c5245a04ec36184cd07c611747f5800e827704ec23842c58276462423080ab058a4f2a117c13b2312118454781110dde1c9c5468a8114d60b740559015279504ee0889189150202ac11787330e62003c09d867908d60d049208a5482770444079862302762bc2235c0ab045e1e7c088872708c20b1209dc111045e1ccc398800f08c22a3c05586890ce62a249208a550a8e04ea117c11101e6188c866811101e6188c211846b0cfa08bc3e4811501e911ae05580f302221094542853b08c22a3c344813b15111186123811081e703cc2ba8a8e81e704440568461151211d4344846b12ea11fc39380f324aa07541158a4901ae317223fc46b12ea304c590446b81561e7c235879c81e70c840794475815646245408a6b1e2a1e7c4bf882d08e21b0c0888741015a2ffc26684370b9e364c8ec4471a312326c055446182761184235c11123122a040558f15068229549108bee85ef172c1aa8b3905ee003a09dc93d01550446055918902220cbc78a9045027504460888a890aea2a3c230c6d323be02aa143c61123d21c1a134c6110e0a2eea088c57523122a3c08882691519044630d87c90156462405683a502221cb49b982870f3e25d4609846115061e4c65d886901ae38741c18c75086e4c5a230d1d1015909a605586a51d9209a46e242c592ea304c58342b598fe137a151c625046e3d3a14fc74908e21d3a0c8ca811e2a0cec52b82c515020cec52b829f03120a8c54e8f15056a14ec3a08de312f625cc4738b3b178a2e8c2ba8aa508c21ddc9ed886f05be16ec0c88e9088c314ec66e8e09236e064c16f870f12d219a214fca810676295c1518a9d1e2a0a7c15ac40f08320ad454b429f95020cec52b8f15053e0b1613c8a96853f0cbc5408f1503120cec1518a9d053e0a9c55082c51bc625ec4b98b3b174611ac6768e090b5a064c18b80bd15490a7e5508a5708ce2a5c29d8de312f625cc59d8bc5174611ac6768e09053e003c23085b9170e35ea230c19314ae118400186690c2a08644ac924105661f8c552429f832611e423080030cd2185410c895905661f8c14f44618b5a1bbc37c846088d71ddc25e8663015a1be4552446788b60282231cc911b364aaa230d17d1549117e10088c8889b0be47ff42a9a4a60aa21bcc53906f101d60e4807480f31b1c03c43558b920d5208fc061023d111e2af85aa8887157c23344378abe118a005c58d001510d62c2800a88631624005415d82ba002a0aac1550015056e0ad800a885f175c005440d8b8e002a204c5c30015100e2e0800a87fb169400543f78b46002a1f6c45f00150fae2e9800a87d3118400543e789aa002a1f0c4cf00150f2e264800a87931f3c00543c78f96002a017c245005d0efe21b8b42801b132c00641f9804607e21d6c4f909250eae00c8940875312dc596439d9da20fda1cbc4bd126d0df619986ae86f312ec9b243778a82358203ac7cd00e90d0e3498dc086330d0c18c437580421eb2000c0010a350dbe01286ec86db0cd4512436b88b64b621b4c39716990d9ea0e85f086af008c3fa42278102089a1aac4c727c10d4630f8cae869718847724345899625e2190c6210ee508d63e6823483931f340e440ed8f2603b218fc61f1ead0c5e3e285c4862b1f1c09642f78f9215f217ac509006d0b4e9cd803685a34d4c11f42c7a4d6057a162c2a30a122a7c6da8b3b13363c5411682a7065e0b141d58324858b0a8c2848a9f26a64b6c75884550bc50ad61a292d11d790a8e78a8a810676295c1188299065e3c54540833b14ae49149a99419152e0a8c15a8de312e62f1495a87e285831c8413242b5865e1bbc1328f7485470cbc19d8a57283208c474a9045235a11cc4e98e8b20ae108c5ae9234853f26ac552429987464542127d14910a2093a03bc5071e2a0cbc5e28ba300ee144c07391ac80ef3c54197883b00ee4d4c95a87e4852b163c00542919bc610644b98ba30c2e40bc386870f0bd104ee00a8f1515020d0452a8279150a0a1c09d8e3913310a1e1348a81068229541979373075a3a0a09dc6ef1e2a2a041a08a5504d209e454293530fc61f844db83850b5a002ca3d8fd30e32117c65c813b078e365c6ff4279868a4b4486f845b045a093a134ca810682)) (q (ReplayFast.packedGroup 6 0x128a0a9d189019a04ac36886cf02de08fc109803702a6035c1f392d101661654106415383ca05bc11f8611025a04cc0e38201040a057c05581891b0e054c05984c707960434856836482a711e43088133055222d46cc83110cc6104c1ba4003a31202a40b7812b0d9e1b44066823f042600dc0c18097095e11e40b7823f0c2204b40a985fb0a6618440998197021a0e5c20c800307964b6c49d80b31826154a0cbc13307c2131c2a880b300f6090415441538b5a17243f090b30219025e0b7823f019a00dc09580970b5a003c0d481a7065a08647844097819a05bc11f821302561e1c01b80a9231204b409986c3032e1b443678183001e077c0cf87650d26057c7f180ab1b0e025c79a8373065a056c10c857306c9025e3c387830f12025c0a9865d078a077419680f703360cb42fe810309e204120cfc7870f061e2432b80971e6a0a840e8828a83070e840b7823f030600da0cbc0cd02de08fc10980370152462409586c30da21b3c0cb83a1030718440968133030604340018b3b1b32266c4db845507960aa40594183a5a209fc9a182331fce03ec0c14197801e077c0b78787047e1e0c3c480370256067c349815f047208643f8823b1a4a19740ee893b18260dcc0cb815b23a217fc27880b28473066c19685ff0c02040c07b8533094a043403d804113e1067e3c187891db6195c32a829b05e60f7c12a8201099505be3c3880313f239ec16640dd8e420fd47b6800f095e4c7c3b740cd83c21a148c486c301ba02cc0668f670cb21dfc3c18013047e08e404083a3210634cc0cf91f9021a05bc0ad42398e42420c7c840cd83c218648c486c3054208e412180cd0e42052c1fa8de91c061e5479b40cd8d8646240f082390486043415080dd0166020404b828b1c8a081406683e7047e05be2ca816e8517020c1644243854203743428619192e090c04085cd012e0a2c701879505930e0c0ef936e8517040c2038d5b183108e63bf8e0305421a1430c823907b637ec33f8fe31e6d08e63bf8e0301ba101a0e8c313064d052e34286190e420fd47c88f6d259e108c8e040dd8d0a18643c9849f11ca3d9c15088cd0f161d5404c91031de61d6c0a5823105e6003c39084af0edd02a606e823f015212bc2c891890d86078411c821303a210242e4820c8473021438f86190d0a3e4476f876f08460bcc14d884f0cb21e4c20341d181ba462411f8591025a04ac0998037042607441fb820d09be103c96d8ce3070e36641b241d18256462405480dd03c200dc11f8213047217d42fc86110d9e1b4423c80850b2204b409980b30552399c4858d99059212dc454828b05b204340e8875100f6119c1a480fb233907460e381d125a23b1462c42d98b623802164c1330256462409680a908f2037411f86d10d9e00dc05982a91cce164410984d906f608fc0968133015607fc16c83870712176413585351ff22182145c23f025a02ac3ea82fb05f207fc16c898d0b6e0e1c4a58093041e114c35642398c221b3c368823f095e11e4041812d026608e405982a91b320a2c001810c8517164404184af047e08e423c82c907c20f24167807b063e187430f828b02ba125c14a431f87920f84283862d047e04b43c5916b066607fc16c81af070e1762164c47901662ddc099812d01de45c41c3826b10c2058422342a99316266424a4241896e18447338d9911521d440e88d24847316441fb820d1e9a1524301420d852e043206ec0a9095e02148c486c3015a200c981872303c24f9c3b8876b0d0a1a4c06e820d05360aa4076842d0886128a054c5910d8602a42f385e5047244240f0879304820c7c16493eb26050b2608685ad05910c7e34293551ecd0b2611f812b006e09d610992c2848316b409585cb0b9a090411f4239815216b42c882390b96173411f812b03c209061218d0f006d08e6054824104ea4c0c38e81e1047237a213ac0a90b5a09d40868591047e05be095816f016509d62c88274848302a42d68591048209d605684d904ea08fa120c12b006e1844059810d0aea08fc1098bf8815302a4120420d80c2111a054c20d015204340598591025605bc26c87d5025605bc13a85b90b76262c733813303be0f24872815b001e0a9c13588611fc602ac15dc0c7175109d63ee81df079243940ad800f04ea0b8c0ff86ef279a084a0b7c4b502dd05de5bc862a82df16c414b87d508d62612054c0a903c1030e29783e5085502a610680b30b224624096812b0d861b44367832309b205dc0078243054e047401b823f0426077c27080fb049201ec054832502de0cbc3688133105e030c20785290a660aec055834702be010480f83a90ea22ca43f942bb96160d920c1c31f06a205ca0b7c00f25a209fc9d38183063e4fca061c611105e316466a86d10b6a16dc039826b113e218486e8117018606c44c6898f02de252c2b386ac8153184415380b302660864116823302be4b4405485f50a52103c3318f090b6a206a054c2bb059201ec3b881fb094a17cc02080a90a511386196823305920aec968852b0bea17cc3b8417782060834361918909c206dc0bb81df03551386191844709b10c8e2c880611982111c191810300d614c42fa85f309c21a142128775080e0a6c32c44e1815a4cfc9ff4323815a08fc283812d0256003c1538243006e084c3088cd505b21f541c4898b0bb2) (ReplayFast.packedGroup 6 0xebc0d087410886483438a842b06361e744ba897b12fa24bc6098c6f1856318c4d8802d02422aac5378a591a5e42fc8cd804109ad04860d0842b0f3a25f463189b112e62e8c5e2897518de2f4c60a814f14ea297c55c80c5205612d46708b3307e204820a7c1a1182a10ac3ce897d18c626c44b98ba3178a25ec615897518262f4c0a79113217e012c82881f1029a338461f8f7f04d500b60d0879d12f6239c4ba8c1317a624bc2158a89150629545428a6b06320e04020811707fe103c20883791f4a00b424644438342011422182f10d1a3312221c04f0856335a1e6c3031a55053e83081f1029d0e6601980b303de4cba0dec1bd07320f32220ca5906762a0a219c3e107c6090a216c5910861090e121843102b6003a215d095058d10962a08ab08633295458b8a6a85cb2f8433a8d528503070c172846683972a0c25a8a84836b12dc769412180820c6409081b501d2072a0bdc28102f614ba20bc0c717a90076182801c8247184c2ad88ce804b0dd4091830c8047154403d4021804a0084011909d13710f06423892f1a2e0f046db43ed925e2f4c46787370c790f9606291410dd220a21efcab91ee226da1edc4b70b2e4e22167c2cf12250f1619780e11e2a46b407b82c087530fd411886ef0e420cb48a880e703421ee21cbc15b081a10c21bdc453041d0d965568a8b1dc629821a8c3e108061e2c124852a869304b4199818900f609e40af434781c209e478a40c9832a03221a0c3e1080614a219ec1b304350cd625a87e319c20322198c2f912b10c960499170857b0e840ef8729084e0af41a54323925e2f4c467873716dd0c7e206800e86272b443528c6b1f4a08c400f40eb81d61c42165c6190d123b7c60282cb09610bce6bf8c05046e0bcc74942ff87e20342179c32501f605ca145cd4b20721bcc71281950515054e1f3815281a30be406842e781e60cbc198818b13550b360b387090d5109ee083817282af1e2c312815684bf14a4295842525221a7a0abc78b02ae188c1d083a3020247fc29842418482056c38c41e386a628b2070c191068209ea058c3cb021a04a401980b101c200dc20c846281c300cc1e580d701c2266448585b1096604a44728237003e0d4c74a91ad0746039c6108519081e10cc239904f025503862d889b71a3601fa058c0d7003204341e585b10f1204a40fe80e1006e239411b801f0162097c46481e3000604ac103807f04da1aac9568d4a85930e8c0d542af95261a5c54242a1866a06420bfc4030796407421a400b879605fc0ba800b0a050a6e1e584310016491a145c09316b509fe518863e8017002c7b1843084eb084c9fb803684df0c446b881e5119229fa12cc1951365095616781df1225090e1f684348483055411d8b6302b908ee1e383e90c4e1ada115c6251b6508162a882048403080411582fc81bf154422d92d101be212211cc7cd2676365c00783e7081a10d208ec7cd07da047c6cb811c80e301c42de42158e0208520e3c6210e52071a119c5ad0869083611a8754840b116c59241e187961e4c24f84a102a5074e2ca84d483a316c425e84190881071e1f686b6838b186464b41a989b21d540aa8430832f1b540d2411d89b20f9c08ac3ed081210d2076c7930eaa036404c40df8aa21342066c1550015030617f8339058d02a620d82b8812f18646fd8689259e1952042c4db00f607ec0208f9a8007000c1174061a71e518c19340038d86462405480cd00060784076819721be038c05981a91006025c3c2877f00c204540608103023a14c2030c80301060214257872301be1dc43b581c50d260184179411d822a2f0c215811d065a197432a801904b208ea071d0df0f26152481e806b01c614a472e842b095e17f20d4c0cd047e084c8c480a900060784076812b0da2065c86f807b0d9e00dc09681a9038e36640e892a9026608144a581d2840b26344cd81dd8aa61f8a0e9c3c9086a112c30881d30d5a227c44e82af039e22240398223067a06ba0e8c12b231204b405480cd006e000c0f080ed0da2065c86f807b047e084c0d481c71b32184409981d1132e304c423811710c2226420b8c5903a743741e4847e827b1844244813c83a304ac30893da838f1b3c3688611026625244c589990552045c3f187e100e2121443083a70d5a22641e490dd04de10c462c81c703a624ec0ae8c6f0c3a336472180aa835308fc36786d1025a04cc0d4899921320aa20d4d0df00f604cc1204197806e04ac2d685cb080608fc758899702b206e405941598b92116c2e687930a9240f427d80e3178613342968159049208cc95b8205122d03b606680ed032e120a0cfc69305ce1db20cbc10d006e16b413a812a830704340a989b705562664059890b02de305a076c0cd02561b0c8c480a90006078436786d1021a00dc009823f04261064086812d01da04aa0b7c5330f5607f20a9c3c902ba10c2076c6110266198c96d893b167636641c38389108e266c22a89b705520a4c1e48435086202cc44d844b02ea1ab413781c702ba3abc07640978fee20ac684400383c204ac36786d1019a05bc11f82132312000c0c180968007000c361918902de04ac36786d1019a08fc10987830f1200dc308812d095e054c32b865d0eb2065c26383cb021a42cc4db419788f20214308813301664bdc1548d990cc6142c207810d08b6)))) (q (q (q (ReplayFast.packedGroup 6 0x36bc23341d393821e7c4ba897b12e6304c8638b3b178a42fc55793db028a1ecc8dd80fb03a62a5201eca83007a31cc150403d8e8227045418aad003a2a9c3ce8975218e2abc3e6897b167625cc5e293db182642fc473919918de05140f484b30f1600f4313809b089a010a0f4c79d12f6239c4ba8ca1217a0bec02141458f9a05847e589db08060f846e182410859010e02b814d11f20ae425683f3082610fa00ec79d12f62cec4b98bc510b24f6c4ba8c13217e239c20c801d097e13045e8877b03ce1ecc135854b028a00e4418833b0085079e2dd90af251103a685e8859182642fc8cc88af0b623f2c8ca814d0f66059c15c83d721f900e66e1816d144900763ce897b167625cc5e2885927b625d460990bf174631bc65090bd19c20bec1dc87b30a2a12a434181f106721aca004c575005a00e40048ad90a8200740748a5f199a03f2074c5410f3a25d46378bd3139a03148e7840307c20f2420a8ef100aa164472f843100c705544ed824080ab0cec2a0879d12ea31bc60a8ef10b0632841f882f905f60ae40178cd6803b15043ce897317462f144bd8b3b12ea31bc6098bd318a22b444e68ab9096a10645f48ce107f64cd4000801d23122a6c1508da70bb90076437801c800315043ce897517a612d41fd897317462ecc20c897b167631bc6098c150676160c07483f1057200040a68da710dd007629b84b519420bec17c8d7912ea0634341919080131d04016803900c6002400e879d0f3e07ec15080c1101e0a0200ec60912ea25ec49788e700a201542a0801c80ab304c08b8bd3125e079a004c9d10a820ffc3ce800912ea1ddc307860d125e2f4c6098e99070242fc1ba40098a821e74652897512f607c40f5892f17a60c8c473877b00120e4402a883111ea479c771804280c74bf403186090f3a30544ba897b125e2f4c4738051003a079e00490bc80c72aec4e884b507fe35e460a83771d3225d42ce80bf18260c8c28b806283a703bc080415792ea498400e404d8c124f6c3d9401d8f3a25d460990bf125e30549ca814d0722328417d836f003a2fd201cc02d15122a4c545804d0a821e744ba8039037203f620183e121bd00e65458ea90a821e744bd8b3b27aa2a2465280390a820ffc4fe86c303ca03f40708121085503f62a0879d12e62f144bd8b3b10b225fc416897518260ffc4fe86d90d860a3c0f289b90e8203f40908a810aa6045c9bb87b28243203c178834d037a098438c822d0b264ac207eca550a821e744be8c6312e62f144bd88e712ea2f4c1ff89b914d60c640f48c110c5e1d4447a840307c209ac8c783be807300e43ce404d93722a140e585371af22fa44ba897b12e6304c59d8bc51746045c67090bf0f6500b6123804d016602ac019802d024203f209bcbcd16dd04862a88133244203ec0af8047020236442ca864f025903f602680b3021a14d402680b3015600cc016812701fa07bc38a810d096a08fc906815f03e2048409b80b709d624044828b3511762dbc3bc830e824304cc0968a350c9e1b0c2ca8120826f48340238715096a203c0e1834f1f4e04dc07380f7001e055c27388fb12022e8c59a8c211ef61b0c09041578b22074a07ec04d0166043425a80ab0066000c10380fd079a0e6207ec04d040e000c059810d096a08fc0558033005a07bc1f6899701fa057c0a7c35304620b041328c4b22a103f60019267006501361238127009a2a0c55580fd029e055c3cf414fa5fa013455a8a8301fa2aac09381e7042e053c5534217950603f43d08975241a25cc5d18bc512f630ac5418c13217e31bc49789c114de34bc8cd82711efe11340a68681236e338413540878f4225cc5d18bc519c213a2026c541009a00b4093879d12ea06e41e382170aa2021a10bcc1303721c5488d8121878e071c11d84291a760f9c597404d8a820132043c40307c2097a026c08701fa0132080c40307c214aa07ec2a106f20302043c5410f3a25d44978086805b091c093802d029e03f400180fd00f602cc016812703f602ac0628afd08060f8408040fd805a049c0fd80fd02422aac52c87a902af25d4863814f155d0486090814f8e2a18849068dbb046a4b4410b823705f904860a7812114bd053e027812114c6182c6794121809e3392080c3c902ad03f601681fb0a0e19843a08a89150629541ff879d12ea25ec4978bd311ce0e04043920d0c421c545358319182218bc207847d11ea3e947f58d3b11ba141420f83cf0201021e544804f01fa33d2016c1a1024e00b4090812d006602ac059807b021a0ccc06280870d86000c90687151b76057c0e48d7107ce22e45ee91ce810f031419987d3223a262c17c82fb1cce22d47cb902b010e167c1b74121834203843d0897512fa24bc6098c6f18c626c418d920d075e04845558a591a5e42fc3e986b301760c2436c82f9039a441c175412186360ebc0d080e10f4225d46378c1317a6045c0908aa515b23e2c1f28a688243068407087a112ea304c637920d022e1a944be8c6313621d040a7812114ea297c55c87d3117e0f0c0f68448875f48340d080e10f4225f463189b112fe20b44ba8c1312e62a045448a931506295454281cb14d642fc2c08b6b243e154c1db431b83420384026402d805a02ac18d8379901e0bc41a681bd05810c6e059810d096a01ec06280330342057c19b811a805b) (ReplayFast.packedGroup 6 0x48a204fc8ed0f3e25d44978ed112e62f144bd8c2b115e07c469e8f7f220e1ddc3bc8517013e09aa025c79f12ea304c7e5892f1da205344768973178a25ec61588af14f24f5c0f88d3d07e63dfc3bb87790a2e115ca3a804b07b9089622d8e18842f18840358e6b17f507b625e85b10a76465412c8b790f6d065e2d8897512e6304c5e28fcb204e1f4c61e8197119500860f6800900420f2c1fb879f12ea304c3e990e90d86082e1e381ef03e7071c4d441ab83560022066c01b019906ae1e583f703de1c841e481f307ea15243c0817e8337056c081842f0746066c0d541f387921a341fa8d7d0456188c82b849283df0f241cb41ed8042477c00483f70d86013c1e48715038e08ec01581c9063e054a08dcba3178a338461f947281d750141b14021804203ac56a80090236131c2a481ed009e335c2a3922114bd046e56a8ab91bca046c4ba40eb804203ac575920d1b8a4c22075c79f004225d44b98c5118262f145d180eb023642fc7e589d915421f4c29080ef21d21b0c36c8385070e00ac0d28e95052608c41a984790b6a0cb400787e10206122c55f92871d9507b634684d10e2a3d74190822b23fe116c07f852a8237304c90688c281d700a4010402597462f1425e85b1136e30fc6708b7901d50086047802115b200948ef411980a607b416b8e1706220ef417d81b310a6032a020cba3178a14ec25e811b04b24652012cad5009e1c5431086a50d8629d44e680090f3e25d44bd897f18a2304c6378c2b105a01d43e68fcb0d6e009454d87d50a4216442cc83850892086c0f682d7202e094c188901b09fa046457b4025809e18843618ad50e2a1e7c11a802b12e6013c3528ad50cc244244078025157215241aa845b1692003a010c08f001200844f08a7f03e21e7c4ba897b125e304c6158fcb217e466c0ed88a703de28d469e8dc704fe40dc3bc859107de01041ee8a69016e4f4a0f7ca7f0f3e25d460990bf13c224bc8cd8fcb039a31bc0f88e97061218ec093c3f301a100868ef808f23121b6436d86610f3e25d44b9897f18a224bc6098c6f115e2f144168fcb0042076c0d2814d114e21dc43681270a4203bc1c28387052611e42da8f45090e07bc50081b3020e428c0b9814900c215bc25e8a7083df07c46b88309128e1dec2b7412794da1b6c3cf897518263f2c36c81db114e222c4b98bc512f630ac63781f11efe0b84125844d0449023e5449265011d04868f780ef04d5023e3cf89751826023c3e9411b978a009427989b6811f2a243cf8975182642fc4b98a8f1372002426d86c3009e1b2c36c86210e2a023c08d83631b85046e0b0820c811f2a4c3308025150a1c5c2a4835500d626a2018c2e9001d00965d18bc50a7612f48ca89b719c246dc15b80ea801300240128129006206fc05980ad0b2a00cc01b860903de334a018c11b0242023c0188121804a00cc00481290da602cc055812d03122c14199815f03de262c03d914b1cc2399c91083070c6e04343bb83d48063009401980090252049c582898b1cc200c4014832f0156057c93b83c9240204ac597823707cd00c6012803301660024014823f065e04a4055813302be00c419b8c8f0b6201ec07d810c823700940198009025202cc08d80130f8a02b42ca866d2222043208dc025047e00cc00481290da602cc05581330236231c4ad8997024204b458290ef131607ac0f98e611cce082c09bd1ef106a04da105c39b0416167c063821709da0bec1fc831c841711140d2839d080202fc2764121804a00cc0558009024204a20abc1f3219d04de149821517ee41a2090cb05131600a487b815e8237009401980090cbe04a2012c009004a2a0c5558ab123aa500204fc3dd08ae012e04f85b70add00960048127231200944e68a8915aa2a6c150804b15a2370c3cf859d0b2a167c4ba897b12e6314405684f71826388459d8bc50a4249345ce80e50203154c0d293db17ee23c4443861521b2088a025c04b15ea13da025cad5153627346e1879f0b3a16544ba897318a2304c5e285211186409c2a98dbb187a0f8455c4043884a451a012d18900860a842a080248087002454786d3199e448a012c7a112ea2f4c6378c13217e00944978021008500963bc80248087055c3d040258eee183c306804b004900b640781c31b223e9c2338046801300b42998009006602cc055813303f614d40868043025a09e407d810102be16543274043816614d408691bb03f500b60048033005a00dc30480b3015607bc08d857500860e7c25984b5096e043420190df018301ec19984d2808700dc30481330e8208fc02184bb0972030409b81eb05d604840f9822d0b3a0732090c59f225503063a08133047e010c25b84b5021a100c25980c500f6082c7a540438c120c8c3be80c1114221f483188e31276167449686db017e4f545b781eb0085046e30480b30242046c26741218ef60c041818bda82371824059877b064624ec9ea88e302661d0412f811b1a5613ac5ed815f0d86000c36d86d91cce07942ee812d071e0d84090425f85f60be43bd8609016604cc063830525463c042ce898b217e010a116c4bb07220dbc0a684ef17ae4e5210bc59f094d074e0f990ee8183167c20b403d99c634948b882b307710026016812700122aac411803d0aea2ad201ecaad150600f429981fb25fa074c15080c101f6)) (q (ReplayFast.packedGroup 6 0x116c969800f1c32125c5ae404f8a92131c1fb83c908060d0402d8434803f007c1c7804f08420292036c3c70229014e2a484c700d636ec1b58e6b20650146001812b0426050c3e990ef0d9a2d448c1898b130a07ac6cc8bc510b21e94758404fa5920da4a3140499cc2348c31c8637039a07ac1f9846901a222a200ec6db0901005600a801d139a2a24568804915aa1e7c4ba897b12fe304c6378b3b105a409c02780ad04563f2c0e6824d034a21e40288a9b0fa611ec0298ab9097a465c06891750612048c1ab914105ba102c1d94053809e300c0044051809e0e54009404f803a2a2400a8ad100922b543cf89751826409c4bf882d12e62f1463789cd0012136c56c924d00f21f8456985ad0f9a462454d87d523de1f4c2c886d500560f2c0298363048610c41f49371280a057495e81e50c52089a024c575002a0074568800915b201240288f711cbe2b4c02788c3131a26144a58bc50d520f7c758844b07960fdc1e4823280a301446eb405387960fdc1e3843480a31a9400e80491572462454d8ad90e8200545688a89139a002426d80110f3d013606986528023304c3ea87d308ee22bc637897312fe31445e28ba3105a1d2c22a8e8f173a0a4c13588d111a6235443a86dd00a6086c14785a1036602ec29f8010809300748c48a9b15b200545688a89139a141c0248f711cbe2b4c02788c3131a26144c8894b178a20b43548b9d1d6220d424282730bb2114c2b280d1114101266eb801d15121f3460987d50fa611dc361859118de1a940048549098e1d044e6814508920a3c188806b016e1c6432984fd20361ada010c79f1e8a371c4ba85631a01005e4678b8f002e034200ec0150012007405680f3004201343cf8975125e304c63780511f96499485f80490fa6222c36c81cd01b601b46018abe81b707c45dc8127061101a61d292cd1bd901362ba801c804315d4034401d802a007411e80210f3e25d4497805100d24994575804d231225ba034c79f12ea304c39a4021803a0054004918900421e7c4ba892f182601440348a9326121f543e6859101d20f2c03181ef08621c6420480db001d03a63cf897518261f4c36c8609125e42fc637823d1f9601240e6888b00da2b0c38b8549077607ac23488cf060a09bc035836b013f1c6406d406d8f3e25ec59d89750c1212f485e88cf01a2106c744886f044501a63cf8973178a25d43a0823d00da0f2c1fb804d218e2a7c1e481ef00c610c42d684090fca01a4007404d8f3e25cc5e2897b167625d460990bf12fe20b441a860927b621640268073114e043c6e1406d8f3e25cc5e2897b167618249ed885912ea466460990bf174600ac54090c701d23f2c54f8a970f6606142db87191a36036c1b54021a31200545708dd7002a274400484db182633c485f87d30faa2b6c36c85910f9a00841e5836303de018c0b084310eaa10248e590e4804300545458a9d13a21d04004806d1576152460990bf13a21f4c36c8fcb049a21c40248955039a06946378e9719e222bc497879f077625cc4bf8c5103d62f14416874b08d220d41c388cf1c7e0bec06885b5004101b660990bf0fa61b647e5824d10e201244aa81cd034a31bc74b8cf1115e16c425e88cf05f60344010c79f1e8a25cc0368bc50292232c227856e803f15241b48224803b008400a800909b61e7c4ba8973125e304c6378ba300a242fc00e8ae114fe18240f8919b134a1f541dd8309280a14cc2a4877b06c62b0c5c381e8803b008400a879f12ea304c85f892f00a225cc5e2897b167631bc00f86a50012136c00e809f216a21648cc8a7b03e246244b787d5005603aa04fd0bf15ba29dc3698dd903e2466ca028363029a32dc04f401d802a1e7c4ba8c13217e24bc028897f105a25cc5e2897b167600248c480f1003a046c5368145106a013208dc5490235007630493db10b21d0460990bf024207c408d85330aae09c4026801d152e0df452d401d8c120072090cc13217e29c45368e8f0faa1ecc13581f526e1046e6378c13125e0672078ca9d14ee0b0c3ea4031901e1c643b5876d095e00c2074c609097a233c17d80e88043007c00a8009197226e45498ea9151629ac3cf897512f625cc497919916762f144d188590f9a008454287170a924624540802b07ee100c21a8d1f02fd00ae3cf8973178a0a94078814c80431f34549879f12f62cec4b98bc527b629ac4ba892f134626e48c48a811d1e1ecc0b0802713b6370c1c2859b0482393200fc04f23bd005600a801f00421e7c3e287270c4215d4330800912ea304c3e98f5f05ee415c1894021802a007c123811b15a90056932801f0f3e25d460990c7048e2b8c39387d30d8600ac00a401f8042007c9328ad8803f007c01087410242066e00483f70796243c10541218042046e0f6879e80970f1c31082310f16066c1a58e6b001e0e848194029879207ca00fc0210f3e32dc4ba897318262f147e590270456007c02589cd029a00a40908a9a80974994010401f80421d040478009003e046c8ea804a823700843a0801f04561e7c4ba8c13204e3f2c4b9800903da188408d8ab90e2e085a08dcbc5097a16c429d8b79023508ae36a85991b8d07b64ba8c130e8243a2025c79f12ea304c8138fcb12e62e8c5e2892f196e1b4c6ec8ed10b32431c0a6804b0c4207b438b809f14e2085e1aa8549042e) (ReplayFast.packedGroup 6 0x20b45fe81170fa61f545ce883508ee03c438190231d6221841548899027903c67328abd089203c45b5835f020e2252054c9bd152e0c5454f84b5243e4774308870317d225d44bd897322ce304c59d8bc517460be417d811720460cd40a680a918b103a64e08a95154e2abc6f2803d92ea25ec4b98c1318de2cec5e287d30faa408c747847706c605b418582f905f600f203ec0012312002c20183e100fa274456d8a9d155a45142a08975228e335c5e9859f014e437c530836505fe34da03ec00123120f24005801d0c5a1d04074914507c2100c4ba897b12e625f46288c1318de211c59d8bc518c6437c08b81fb136201248a387d3173a1d2c2c8859d086a112c07886110e06408c75888610d5a0e9c03e40f194c6112414788be80932a7c134804881d3141c54a9477254a1e7c7a2897b12e625fc59d8bc5105a4f545ce88350bb100068c483c90016007430d86df00c6047402780db001e000455d89d1153a2ab429b91dd228e31442c8874b03de0e14044d34107cd000600e9189009e002c36f811d0792186c06d800f081a018c352862d0e8203a497e87a112ea25ec4b9897f17a6304c59d882d17fa045c0658105011200048a387d30b22167422491a3035a0d7a000cbd317fa2a5c52b8419096a2dac99a800081d31d044e08a95154e01746f240db8e36454a044c6df023a003c20680888197471c007840d037603dc164408980c60f244ba8c5117a6304c5fe80890e961f541c2859126820f9c121408987922a5c52b902b1f2e0fbc2c88ffd0f06090a02ec01112e9013e36f811d00c6186c1e4840307c210c414a83fd09b20fa4106827d0e323cd48bd4031901e1a4c17881bd0061009e24285d880170074005823f006e013c02e810d0256000c10986110fa642b44c5400ba312007426d800b15c227845498aa51b861e7c4ba897b12e625fc6098b3b174620b43e98477009e01745618ae70a760a1c13486d106c600e4013877b04b20e32005d189003a013c3cf897b167601740058a8b150a367c2858a8c80170174005804f0f3e25f4631897518260fdc1e583c909b618b43a080e903fa26c404480cb01e1022656d8a6114ee408c3ea87d308ee0d8c0b68088819725cc5e2897b167625d47d080db043e087406586110e0617b4671825b0319032e065897481e31e7c4be8c6303fa26c44bf882d12e62f144bd8b3b12ea31bc54b8abb157a29c452d8fd9173a20d46719141203e1d9a074c793168202ba06dc97b167625d469280cb80222a7a02ec3cb06b1002e1fb83cb07921e4c064804f03fa1e844b98bc500ba032c00589e281971a4c1fb83cb03de0f243c981e1016e127c2d6840902ba1f84007829b0dde067a064c793189e02bc05bc693094102be3c9911480631b7c018408d8792056c15f801908c9017634987930dbe38c425080d680a71a4c4f1834309420172028c4c70f2615340468a0d28bd01268b88eb10192349200ec575000f005411f9189000e06fc0b88009002a00cc055812d02521b4c87781eb160a262c73088b5130a2f144c8882d131a388409b805303a6252c145812b0c4207946a3815f1192012400e80510219014e099855700f645040b240518f9a16441fb9109052e16c425e906704fa1bbc5e34049802a0024055812d025200cc36981d321de07ac5828985178a2644416898d1c4204dc4a5828b025607946a3815f1192007408690b503161f344c588b50266012403d914106fe03c42d8819a80931f341a98651015e4114007842308e5007615e8052800f001c3308015026600cc055823f231204b43a08009003a0434024815f03e228d436180030d96188438a87cd014a1adc11a807520ae406c8848fa50432014427e85330aae009403d888d1c6d014605b90171ae20e1445a8520809300540049189006602ac11f812d000e0074086920d000604ac10387d321de431c4c5898d130a07ac4638997116a252c4568835029e01ec8a081ab0b6212f48ca89b716f21c241bd82cc803b131c2a4835504aa01ac0ef8061001e05f47038172800f005411f9189026600cc055812d00a2001c08680370c12002426d80a50b6212f405d804902be07c451a88b728161b64074859b003a073414688551332267c45a8d99115220b46b8941105f6032c1be8292809300540868009006602ac0968051014a12f42d880370c1208f406d8048817708fc2c891090faa07fc370827d13162614377870d0e1e1aec4548bc5115a112c17d81670fc9012611e8015021a002401980ab025a014405284bd0b6200dc304804900f607f420c8e4b1f0e36046de8581017503c63e992c113160e147309295181218da024c009002a04cc01980ab00a2029401b8609009a1b0c4ed87d303a60584024898a809b0d4c004804d07463a0a075c75d0bf901363e687190392013435b820d2036388a026c627009903a63ea8df313160f4c4c240db8a66155c5f4807b0b0210647c38dbd1b0202ee3878330815f0e8c07b81bb246e17fc0d19016814b0f2c1fb809e80a3005401b80ab00a200ca04fc1ef00c601b46224007802a00cc055823f231204b400484c70a9201ac04f815f146a1b0c00187cd0e3207241b5846d0f16001c05c409f8066013c01b827900f6027c001812b0426074c87790c7035e2d4405781eb132e1144192409f8a92131c0358719013e))) (q (q (ReplayFast.packedGroup 6 0x261435b88ad2449019609680ab047e043425e85b10f9a1b7c30d841900ca01cc03d81fd182e2fa4156890912160e1c63788af133245044db81670dde3fa2039c3a301061f3430d8557037603dc91b80d9202e01d4377875503fe047c2c88345086d019608684190f2612f42d887cd0c361b7c06d80930e32003c88481c90d6e11e406b844b08ba12640b7809b0306305c156870f121222bc0b3405b8f9a186c36f80db08b6042c05991d11316399c02d807d0a6615448e780c500f5016e3e680db0e32003c0e486b700ca016c22e915e803700dc099812b0006084c30887d3131a26144a58bc5220a30cc35480ef1d6245c415884530ac609cc0688944802f000c57e400b8002007431687412312002c00d801725fa01443d0914712ea165441f809f1569006e5498a8b00362a1200bc62d0e8202a457089e1154a2b0c25e84190a76378c6e18cd712ea25ec4b9897f0b32166c6098c6f16762e8c4168b8719ba16cc05c8273052601cc13581a512aa21846d3801681730a1c4378da7089102a63a080950152274455d82d300831e848a38cd712e6166c012804110c102a604a84db0c5a1d0404f80b903f9027e3d0914719ae25d44bd897312fa25fc05485990b3631bc4738bc518c620b47db9099173a0a9446b88f5029a12b4147809f043502e604a81070f3e02a64ba897312fe304c6378bc5105a3f2c3ea87d3048a03bc5ce82a50b3221d419e814c812b2a7400d8a9680a72b0c0298ab4811b2aec55680538a6e01aa028c3150d362a52005d1890002007400585cd00a2370c2c88595156a131c0714051800201440298af51505014e02891890002014c54e8aad27d201ae2ca914680a7014400591890002014c3cf897518264744046827b0019014e0408083003a1a4c13c81fb0f4225d4609810307461f4c193832d0d8608a412b850517861962028c00b098e1524035400d82060e8c193400ba312000400e800d1b8616442ca800b156900368c4800100a21e7c4ba8c131d6e1e7c4bd8b3b15160074263800d1f862a347a28ce30b5a103c26f80e280a34624000801d00a2370c2c8859500162ab2028c0512312000400e874100a61e7c4ba897b12e625f46098c6f11ce2f146318fcb213202540fd89b1037229bc0468a9504222e7407786c10b3245041498413098502563cf897518261f542c8800a801b15243c986df0f9a1c6404981c901321d5400680d480a7041c0298de70119024e30d87190469014e26380ed189e1e4c6d68f4d01f6002c718826308b617942f3827680a34624000801d012a0144029809280a3007402880a7955a4fa434d4095a312000400e862d0e8209e404a81fb0f4225d44bd897312fa25fc6098c6f11ce2f14631882d213226c40dc8a59152a08441be87d3173a1664135802b11ae23d41af828f095a027e1958310812b0074029c5490f26002c2d48343049202e2028c5510d261e4c26380c900a216a4202805281272ab454e8a610b2a15148a3408d952a270453780951b8625d44b9897f0b3231bc5e2882d173a03bc08c802a80fb020c2e6806b0206030a031c7930b52273a00dc53b10ce305a005c4c702b2038a000c01d00021864342800b00c6006c206804f00fa0232005c01d0002018c005801b03fa01f43d08dc903dd01f6342807c8017462403183c90d0a002c00d840d02b601f40f7829507fa4bdc4d7401b8d0a1c84049800f013e006c1fe84d913c60b8c3b685f70edd027e1b883e680371c8430c8685001e462403183c90036033434289e306b60b8c1c1409380c61a14257840900fa006c26c829d1f5501f62bf83e680370f2430c801b0869018e1e486850c32100c1f08c970992018c0ad81ef08ca0ff438a820c80c71a1430c82b50921002e3c983cb07ee155c62784ff1ece02bc06c8b30800b2dac2ee4001803a002c1e48001015608fc01b80b3231204b4002810d009e04ac00182130c221f4c4c5898d130a07644a58bc505f2441474784550fc6024c136838505120dcc0aa8382809f0f2430d86df00c6047406d81df001e009e872934109b20f9c0f74005800246240968037047e0f2400e850708060f84027812b0006084c30887d3000a26344638997129620d43f187e10d520e1c01340059826211c3ec86a90b2211d2000c00b003a00045708ab513c22a4c8c48aa5000a2b0c7c583c30a6e47748a38cd712ea25ec4b9897f0b22167c59d8ba3105a01f45738611014e218481a892101a2106c634919303262e3c2df407d8d860f2431687410d4a186c08e823901b611241f4800f0512342c2068755070a38740a94005800a25d48a2400587c2100c54989e10792304c63787d50b2210c40318ae70c22437c53480c51c1a0152000c00b000226e45418a8b000a2a140e5853723ba25d44b9897f18262f145d1882d022e33848c48a81173a13a414484d919ae1b446858a8d070a018c044809e800b0004545800b150600748c4804f1b3e2a348a2861115020f842018507137225d44bd89731826211c59d8bc5022e2e743f187e1070a0e2486f85d9000a121424486a90d5a316405381cf12a10006005801d2312000403e80a913a22b6c54e8aad1576487c29b91dd19ae25d44b98c510da2304c5b585530e9502a6316874101d202a407892fd0f4103c64ba897b12e625fc6288bd3182631bc4238b3b178a) (ReplayFast.packedGroup 6 0x25cc29d81e7178a020200cc001002232e45478a8b00f22a343c9879f12e62f1401882af079638c2008c4db23120a8400c8011003a00f43cf897512f625cc4bf8c1318de2cec5e2882d204e1f543e9824508ee00ac55d9349032e099a015c83523de1be4015807d06c60b749b8403da3120a8400a862d00022b744ec8abf0f3e01743818f450b6200f200ed18900320a8400e40118032462415080150c5a136c000823d0f3e25d44bd897312fe31446098c6f16762f14416801d0faa1f4c41a82450b2211dc2908385070e00fc0089027009201f455d850d052638fc4408039014609c203ec02b06c600e43bc82f90cca4f6c4ac40498df208545b88a6103620692008c97518de09144bd8b3b15ba2afc94e8010807f078c039401d800246243cf8973178a25ec59d8015153a2a8454b8131012a01246308c3d07960fdc0f38385003a003a00cd189054200543c9800102e2152403e801902f21e7c4ba8c13221a00fa03ec54923120a8400a8793000205c40bc879f12ea304c886807d007f31b47974019802a3d346d6849d0a9a1e4c07d84cd24e62f0c00c803e810347bc05e407d9e9a36b424e824e807f000401f8f4080eb1f346aa407381ae02ba038c6d5095624c2037c7cd07c2100c0d440679cc6021a02fc0c508de0e4a02dc3c90c321e4c24d4059996e08ac40b40518dde4c6c5b085230c360f9c4ef800f04fa1362027c4bd00de16cc0a384570add007e3cf897518263f2c115902712e62f144bd8b3b1856388463786f918c24aac65b87e1032a27140d281db117a0a4c44282210566007c33281f7219501364b98bc50df21f840ca89751826409c4bd8b3b004a00b40d28aa70daa115447087b6804b1be43f08195117a00941c582b32689011e0ed81cd110a03448b3861506ea07dc1864045917a007a01dc4b700cd00c63c984c71c6100b68138ef9022e0692012c195117a248c038838a803f1be46308f450b6e0e2c02c821f202610e4334400f83de01b4007401d854e148c3db8e32802f15243c983c906a1002e71880128007047c3aa40018002000c330800b002e02ac09682c503120ccc390815f03160a6403d40178002002c1e280028017000c0008379058e002c84a83290155002e000800306f2203c197805f038600247d38557008e050409f80d90e42003c3aa84af098a41f2001c575002e02ac00080c10016005c0868037047e02ac0009189031204b40af801d0832007c0598535096a2fa4012812b000618443e9898b130a242c6cc81d9178a43f462c82f909ba45c2012c0b3004a242416c804e804b06e4027401f803e006c1e583f70191007e3c986930dbe186c24f80b70cae035c0698209237d007600b800b021a08fc019801d0256423c13a401d802e00dc005810d000202ac8c4818902be002420c80330c12155c096823f014a12f42d880bb1c96013436187d3162a4b044c5893b070e0e24862895917a1005e00080172312038200bc01d1526002c5428a8b00021d04083918903220cfc20c8de30a76079c00b897b12e616e44738bc5173a0b7a00bc53b002d007600091890541005e0f382908017000400f80ab069202ac000832f101e00b403d833702be0bc40de801d0d2600c40058025008a07ec059946d167e031422d800f0eaa005c25784d9038100760558001065e00b403d8337003a057a00fc001065e0d1c407802d08560bc40de801f0d26002c0128441008a07eca368b3f08b6003c3aa8ccd095e0ff40e040258d262cac1b5401f80020d1c197802d0856007600f8008801708a424740018aea00ec02d800b000200748c48051034201cc03a8025047e2a4c552806b156901d60da86850c3232341188dfb1d160cb420780e70752464c11f4073836a04345428a5b154e019e2ca8d8e80a34624005803b00b60074342800100ca009411f8a9300a62a92012c01d004a02cc08691d10a6a0aac4c586ef12160bb47c840258cc21d0497e929712ea25cc62e8bc518de304c02888410fa63f2c12285b1004a05dc43040658c3232346fd83531d163a5202fc379101e070c1a78fa700be020c1b3405f8d0a1864390800f0cfa3e44257823708461dac91a89e3019e2d5201dd189003a1e4c02d800b0d0a186403280670746017c0b982a3064e3d04202803a80bf020c3c986850c320d0c6468231012e16a40db832d034e017a033d189003a002c30c805b00ca0fac3c9868511ca07f40008721001e19f476f8f91095e08dc211884f1e821d540a5815101aa1b0c05a80e700ce335c11f406799ae04343e98ec71841019634288e50f2618642ab8c4f093e3d9c1d5923501ba034c0dd923680c71e4c30c88e50f15016e00e800b2312016c031806500ce05cc0064067803a002c02d806307463012032c5cd01021a140e286190aa206ec07c820501be14bc3c1925d00ce011c0eb81391bd228840c080eb0bfd018e00e8685038a1864390800f0af232b41b88f531c0e0bbc03189e302a2101c1b9877f1e81018e34286192106049202dc6850f26131c2a484d100b61734295819901fe018c10191a50131018e3c986850c323d9c031876280b71a142a484d10f260714007837100b6278c37280d50131016e30c8e070f261582005c001003a002c055823f006e4624096801b0c361b7c3e6805b021a16c425e80650166165415591d10dde)) (q (ReplayFast.packedGroup 6 0x4a48c4812d000a04440568017001202cc8e88595131626344c88e671b3238844168f9700f60e9400f86ef26e6465c66f818501ee008c1938d51194e0d4c30a837502be0b7414f4023a32e1de417c82fb2782198c20e820e803f1f14084401b8026001200bc005015a002c008810d097a00dc0008129231204b409981110f8a0e9400180330c121b4c6a38b051cd22c540af898b127601a445490cf02ae03d417d86ef025d00460028013000a172c8c4800b022204b40568011016647444c58d99116a00dc8be86ef26e63d4408182190cca19a43bc840f19b2008c0bd401198060012005c0170016001408880ad003602340008005015a044400f87dd1f16462415091550456370c4ba897b12fe16542cd8c1318de22bc59d882d154e270481387d31d9206940a681cd002221dc476919701a2233c184812306ae450402782dd0765007e558803500d5006e0028111002e462415080ad014e006c00281110016005c8c482a1002a02b400091550456370c4ba897b12fe16546098b3b105a270481387d3074a1f2400985cb0d8600443fd831726e63d4408182190cd2103c2988505031e175200dc0050222005c8c482a1015a000457a8ab0802f462400281110542000c00a400ba312001408882a1002a02b43cf89751826005c001c0130f920e9405687931976002c06b87e726821cb40ba84370005005e8e88a94800b001400f810d002e02cc00d823f000204a401b86f9231204b4055813301ca00f44c5898d130a399c7108bc523de096c3f18c3d076209ac14f814d0b3e0aea00fc005015646241a4801a802f00140559189025a006c199807b0312057c11f8001025200dc37c81bf02e2005c086801f1332265c6cc8c130a161f54095859108be01ca00dc005047e000401b81bf003602cc0158005021a08fc0008129006e1be48c4812d015604cc01e898b130a22d46cc8bc5232e47bc12d8c3d04e603440ec830b0c2a02fc175403d800a46240968037000204a411f80e5021a1be485a80ab0266045c77c802d039a00ec4cc88b51b32465c06881d90c2a196a01dd1ef04b630f4149402b816646240968025131626144c88e67116a36645e2882d106a00048c481290df21f8409691ef015604cc072802b0b2a12dc84c829304e601c40d28f6f018e1de406883d109d900ae28380fd0bb201ec9ed877919b1009605980010fa61f548e8822f0b220f2420183e1003a0fa421a401b800a08fc0008129006e1be40df918902e2005c086801f0036265a00fc00123121f844db85ad07960fdc1e484350862417c5a985fa8037136c0558001182631bc3e987d50d8608bc2c8861b00363f2ca0283cb023a003c0f281ef274e11c48e3401b800204a48c4812d0156304c3e986d50faa31bc07286f902660d8c0e684bd255626646cc919701a20c2c091809d03a1005e002823f000206fc8c4812d015600c400d80168033000460987d3006208ba002c001231200141688a9315c22bac4f08aa5002a47548aa897512f625fc6e18c1318de2cec4168591204e1f4c36192e30daa186c0088019156a16542cf811d039a08e41f4801d1586465c02380d1203e196a00ec7cd0c36100c037843302a601d41018f0480334624168800115d627845528a931b8645544bf882d12ea304c81387d30daa0044971897b167631bc00a80311586006401c9371280a0bec16e82d5025d00668c48aa515260004575915512f62cec16889e11b8625fc41689751826409c3e986d50022465c26d81cd06c6034425e836d06ba048a008cb7108f605ac0d24005802200048c48005068e0bd41508191150a26e45478f9f03962a0c29b8d7901ca2fa44ba897318262f1477c81dc800b004400e80190f3e007401d918912ea25cc6288c13204e007c4e88a9d155a2aec77c8004803f25d4609902712fe20b44b98bc512f62cec7108c6f18a21be463087e1003e1f543e98b9d048a11dc0158117005a177421d8024803f31844ba8c13001218b48c489bd152a007c08b804c807700048c48add13b22a8455892a7157e00d45f491dd243e451c66b897512e625fc628859f18de2f1441685dd1d1e2e74017c35f051e09ac45f8d76803b00048c489b915162a045478f9f15061e7c0728c61070e25d44bd89731826388459d8bc51df2045c08040198022462400c802f0f3e25d44bd897312fe31446098e21178a20b4813801d13a22a745568a770a4220d477c802d05ba154c10a8bf70e9d00764ba8c13204e25fc4168973178a25ec59d8e2118de1be4630801d0faa1f4c12284770056154c08b8bf7004b4f6c86c8024803b46244ba8c1312e62f144bd8b3b185638844de8a6d152a0074016804501f900be3cf823d00320044004862d231225d46098c6f204e00bc4e88a9d155a3be408b827906ca073453082f9110607dc45f402f92ea304c813897f105a25cc5e2897b167631bc11e86f918c21f842d680a1003a1f543e9824508ee00ac2a9811727b600961ab90ca803b31848c48975182625cc5e2897b167626f454a8a57005a00ec01240198f3e00048c48aa100222ac44ec8add001218b44ba897b12e625fc6288c1318de211c59d8bc5105a148408b91d10faa1f4c5ce8835070a03f42ce8a6500a222fc01787e1051e2264135813d08910046000918900222a2c5408a8f00320d1c19f8a851bc6) (q (ReplayFast.packedGroup 6 0x188439387c51b72415c6e8400d800600240038c03047d001e00387dd001a00048c48171000604a40968133000a002c0af801505ba0044059800f132e266c4cf8c131c4220b43e987d523a200b420583bd0d86164410a81ad00521d3c2068112801f4624001812d001a001c005801500020044059812902be0b7408681331d1e30f48f7826b052600b44c5898d130a26444328e21115a20b41da83bd070a003c2d885950032058c840400fa312000c096800102520b7400286190266003c37787291cd6402414f815b029a032c042400f80ea148c5b084d907ce003a008c7cd000a18643c9805b00c61e2c65d866f01ae0bf41428df90c9a0a0a005c0050c32000c08680010252462409681330d1232343778065002202cc0d084b5001624244858c13133200b401d40118006001430c8689191a1bbc1188dfb1d160cb40738065021a016c0fe87b8801b001c00080030252462409680ab000a1984006815f05ba004444788c712b6265c1da840b077a47bc1c28015006202cc00b84b723a216544c58e67003609cc00c888907b6031c79d843d09d9006e000800302522fdc41c40198002462400191d1130a22b44c588b50b2a12dc094812d01560944149887110f200642b587df036607e445f40198006022c0554017a31200143e682f30f0600740b98061084e071c32482e4802b000c8c4800100fe05a2008c0031826006401240078fba001a001c0050002462400180f315022a3c5498011065e3c540709221150a14ec6f1897512e6304c5e2850d00ee47bc74780170b5a16c412e800915120f2c47983f707822a343e6904504850046001800501e6023c3cf897b12e638845e2801514d6006c0108a850022000c0108a8500022a3c0798a9323122a043cf8973178a47bc4ba8c1313722a0c0e581170a6e019a008c005000603cc549879300b60044718402180061e7c4ba8c1300422a0c8e8800123121e7c001801514d600144bd8e2100362a0454782dd18560f846dd81d5003a29540b9940f05b500863cf897b1c42000c00a8a6b003600140798031011d006e0008003151e462454080f317fe3e746ac4015800603cc3cf8973178a25d46098005011e00545428017800246240018a8f01e62a4c61e8a811372001476f86ef0fc6409c4db805b15063be42a94015800a000c079808f001b006c002400b9dbe08c46fd8e8b081e35a2001c00b23120a8400a8005001a005c001802100a6007e1d280130e4e007a001c017001a00148c482a1002a00043c9802100062b0c29d8cd70d864b8c3e68dbb1976035c6cb8f13086d00860068021002e0034005918905420014330800113b22afc29d8040802f00348c482a1002e008c0028dc30b2a024455a4023804600840064023802e00340058001156216540214017a3120a8400a80171bae000460987d3000600c49714017801a005c010c00b23120a843cf8dc312ea25cc4bf859b182631bc5e2882d204e091441a91ef00b1006e76f8dfb1d16301200bc00113b246243ee8171098e0a8400a8793000a002c3cf8dc318a2164429083850a9240f416783ad09f5003600d800d015a4624150800500021e7c6e189750b22304c3e986c3002e4b8c014820b02b60e8c0444017815a462415080010f3e25d4609800b002e3b248138dc30fa611dc3618c6f048a25fc4168973178a25ec710859118a200540028521106a0e14010802d0bba08545b58bf7027643641058a7104020f9a010caaf0052082c0ad8088802f00048c4800b0542370c3cf897518261f4c23b8c6f048a25fc4168973178a31445758ab1157e00d45b58521106a167c2ee8387005d003600d80050016462415080150f3e25d46098c6f0fa6091436180171d92008400e8173001a00a4557818714c60db4706877900a9005e8c482a1001600043cf897518de0914628801b015a00545758ab10a42008407e838514f605cc5328327018a039c632400ba3120a843cf89751826002c54a91d123120a84000879f12ea304c55089bd00162a54016902712e62e8c5e2897b1c42005c01c8005015a0f245528023152e0c5425a8ce1010e08547d987e326d21d241c28a9f0d8600a40ad80268047462415080010f3e25d46098aa1137a002c54a802d10ee25f4631801700720054002801d14ae008402f8a6c80430f8405680050002012c165401d87c204d423083a107c5002e000918915420a843cf89751826409c00b8039137a006c11581a5002a25cc5d18bc50016000c3bb8aa5003a2a5c09889b719c2085200ed189054200043cf8975002a2a8460980311ff5006e8c482a1002a016c0024017a3121de4150879f12ea304c0058a9523a246244de800105421e7c4ba8c130ef2002c54a81171542409c77c805711e60bec17c81cd05d600b44b98ba3178a25ec710877b015a2a9400b8a97062a30f46708087042a3ecc9b483f1082211641ec401785f60be48c489bd00020a843cf897518261de40058a95022e2a848138ef9039a0bac1e7800123121e7c4ba8c13154200546e18ec90b22007454f400ba3121e7c4b98bc5002a0014001879300b62a940058dbb0e2e004606b85b11a35002e000918915423dd454f86c70041001600281112312002c09680110036005c19781890666057c03d87c5074a01a419380f501ee4dca00bc01b0016004408680370002) (ReplayFast.packedGroup 2 0x7f18001231200143308003015604b40948007065e0624199815f00f6488408682e71d2a08fc1c281df0016002401980b10da62c1496089850b622f141fb87e300da01fa003c003000e08fc006801f000900368c48003025a000409480ab006600143308d470316001c11f800d0026))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398580 : (runProg 6 (evenMask 217) (s2398580,get4 s2398580 0) p2398580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h36 h52 h58 h59 h61 h62 h64 h91 h93 h94 h100 h102 h112 h123 h126
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u93 (R u91 Z1255 91) 93) 121)
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3297,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z875,Z3960,Z875,Z875⟩,Z1710,(R u112 Z2485 112)⟩,⟨⟨(R u71 Z311 71),Z3489,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1043,Z4050,Z1043,Z1043⟩,(R u7 Z1968 7),(R Z2645 u123 123)⟩,⟨⟨(R u91 Z516 91),Z3712,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1271,Z2167,Z2815⟩,⟨⟨(R u70 Z677 70),Z3866,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u94 Z1519 94),Z2317,(R u121 Z2932 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3327,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z911,Z3980,Z911,Z911⟩,Z1783,(R u121 Z2525 121)⟩,⟨⟨(R u1 Z376 1),Z3534,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u94 (R u70 Z1100 70) 94),Z4098,(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,(R u71 Z2004 71),(R Z2698 u100 100)⟩,⟨⟨Z551,Z3750,Z551,Z551⟩,(R u91 Z1365 91),Z2205,Z2839⟩,⟨⟨(R u71 Z726 71),Z3895,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u93 (R u91 Z1571 91) 93),(R Z2351 u48 48),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3378,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z954,Z4004,Z954,Z954⟩,(R u36 Z1821 36),Z2568⟩,⟨⟨Z433,Z3611,Z433,Z433⟩,⟨(R u71 Z1148 71),Z4129,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u57 Z2080 57),Z2752⟩,⟨⟨Z579,Z3791,Z579,Z579⟩,Z1394,(R u36 Z2237 36),Z2859⟩,⟨⟨(R u112 Z781 112),Z3917,(R u112 Z781 112),(R u112 Z781 112)⟩,(R u94 Z1616 94),(R u112 Z2409 112),(R Z3102 u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3432,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z4026,Z998,Z998⟩,Z1895,Z2594⟩,⟨⟨Z469,Z3652,Z469,Z469⟩,⟨Z1187,Z4157,Z1187,Z1187⟩,Z2126,Z2783⟩,⟨⟨Z633,Z3830,Z633,Z633⟩,Z1418,Z2277,Z2897⟩,⟨⟨(R u65 Z837 65),Z3937,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u65 Z1676 65),Z2434,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u112 Z3307 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z3966,Z884,Z884⟩,(R (R Z1742 u100 100) u102 102),(R u57 Z2490 57)⟩,⟨⟨Z315,Z3501,Z315,Z315⟩,⟨Z1057,Z4056,Z1057,Z1057⟩,(R u7 Z1976 7),Z2677⟩,⟨⟨Z529,Z3718,Z529,Z529⟩,(R (R Z1291 u30 30) u58 58),Z2175,Z2820⟩,⟨⟨(R u7 Z694 7),Z3875,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1544,Z2325,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3335,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z926 91),Z3984,(R u91 Z926 91),(R u91 Z926 91)⟩,(R Z1794 u100 100),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z396 65),Z3553,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1116 7),Z4114,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u36 Z2017 36),(R Z2721 u61 61)⟩,⟨⟨Z556,Z3757,Z556,Z556⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R Z2217 u123 123),Z2844⟩,⟨⟨(R u71 Z732 71),Z3899,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u93 Z1576 93),(R u112 Z2368 112),Z3090⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3385,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z972,Z4008,Z972,Z972⟩,(R (R u36 Z1825 36) u52 52),Z2578⟩,⟨⟨Z442,Z3616,Z442,Z442⟩,⟨(R u71 Z1155 71),Z4135,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u121 Z2096 121),Z2756⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3805,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,(R u91 Z1404 91),(R u112 Z2250 112),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z795 1),Z3921,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u94 Z1626 94),(R u112 Z2413 112),(R u121 (R u93 Z3144 93) 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3437,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,Z4031,Z1002,Z1002⟩,(R u6 Z1912 6),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z478,Z3658,Z478,Z478⟩,⟨Z1198,Z4162,Z1198,Z1198⟩,(R Z2140 u58 58),(R (R Z2803 u102 102) u126 126)⟩,⟨⟨(R u6 Z644 6),Z3835,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1427,(R Z2297 u61 61),Z2904⟩,⟨⟨Z849,Z3942,Z849,Z849⟩,(R u65 Z1684 65),(R u112 Z2466 112),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3312 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,Z3970,Z894,Z894⟩,(R u36 Z1748 36),(R u57 Z2499 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3510,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1079 u30 30),Z4060,(R Z1079 u30 30),(R Z1079 u30 30)⟩,(R u71 Z1991 71),Z2684⟩,⟨⟨Z533,Z3724,Z533,Z533⟩,(R (R Z1295 u30 30) u58 58),(R Z2191 u59 59),Z2829⟩,⟨⟨(R u7 Z703 7),Z3879,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u93 Z1562 93),Z2329,(R u121 Z2976 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3351,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z933 91),Z3994,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u36 Z1800 36),Z2548⟩,⟨⟨(R u65 Z409 65),Z3563,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1124 7),Z4119,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z2060 u100 100) u102 102),Z2729⟩,⟨⟨Z562,Z3778,Z562,Z562⟩,Z1386,(R Z2222 u123 123),Z2849⟩,⟨⟨Z751,Z3903,Z751,Z751⟩,Z1592,Z2394,Z3094⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3410,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z976 u52 52),Z4014,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1866,Z2582⟩,⟨⟨Z450,Z3621,Z450,Z450⟩,⟨Z1168,Z4147,Z1168,Z1168⟩,(R u121 Z2104 121),(R u62 Z2762 62)⟩,⟨⟨(R u93 Z612 93),Z3818,(R u93 Z612 93),(R u93 Z612 93)⟩,(R u91 Z1408 91),(R u112 Z2256 112),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z806 1),Z3927,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1644 1),(R u112 Z2418 112),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3446,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R (R Z1028 u5 5) u29 29),Z4038,(R (R Z1028 u5 5) u29 29),(R (R Z1028 u5 5) u29 29)⟩,(R u6 Z1921 6),Z2626⟩,⟨⟨(R Z500 u27 27),Z3668,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1207,Z2145,Z2807⟩,⟨⟨(R u70 Z661 70),Z3854,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u93 Z1468 93),Z2303,Z2909⟩,⟨⟨Z860,Z3946,Z860,Z860⟩,(R u36 Z1695 36),(R u112 Z2471 112),Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3320,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z3974,Z898,Z898⟩,(R u36 Z1754 36),(R u121 Z2516 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3517,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1093 70),Z4093,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u71 Z1999 71),(R Z2694 u100 100)⟩,⟨⟨Z538,Z3743,Z538,Z538⟩,(R Z1319 u89 89),(R Z2196 u59 59),Z2835⟩,⟨⟨(R u71 Z717 71),Z3883,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u91 Z1566 91),(R u62 Z2337 62),(R Z2998 u126 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3372,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z942 91),Z3998,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u36 Z1806 36),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z422,Z3569,Z422,Z422⟩,⟨(R u71 Z1139 71),Z4125,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u57 Z2072 57),Z2748⟩,⟨⟨Z575,Z3784,Z575,Z575⟩,Z1390,Z2227,Z2855⟩,⟨⟨Z771,Z3907,Z771,Z771⟩,(R (R Z1611 u30 30) u64 64),Z2399,Z3098⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3422,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z981,Z4021,Z981,Z981⟩,(R Z1876 u5 5),Z2590⟩,⟨⟨Z460,Z3633,Z460,Z460⟩,⟨Z1176,Z4152,Z1176,Z1176⟩,Z2112,(R u62 Z2770 62)⟩,⟨⟨Z619,Z3826,Z619,Z619⟩,Z1414,Z2265,Z2890⟩,⟨⟨(R u65 Z824 65),Z3931,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1661,Z2422,(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3472,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u93 Z1035 93),Z4043,(R u93 Z1035 93),(R u93 Z1035 93)⟩,Z1958,Z2639⟩,⟨⟨Z507,Z3696,Z507,Z507⟩,(R u57 Z1225 57),Z2161,Z2811⟩,⟨⟨(R u70 Z670 70),Z3861,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u94 (R u93 Z1510 93) 94),Z2309,(R u57 Z2927 57)⟩,⟨⟨Z870,Z3954,Z870,Z870⟩,Z1701,(R u112 Z2477 112),(R Z3262 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u112 Z3298 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z878,Z3961,Z878,Z878⟩,Z1718,(R u112 Z2486 112)⟩,⟨⟨(R u71 Z312 71),Z3491,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u93 Z1045 93),Z4052,(R u93 Z1045 93),(R u93 Z1045 93)⟩,(R u7 Z1971 7),(R Z2646 u123 123)⟩,⟨⟨(R u91 Z519 91),Z3713,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1272,Z2168,Z2817⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z3868,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,(R (R u94 Z1533 94) u126 126),Z2320,(R u121 Z2933 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3328,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z919 u27 27),Z3981,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1784,(R u121 Z2528 121)⟩,⟨⟨(R u1 Z382 1),Z3545,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1102 70),Z4099,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z2005,(R Z2699 u100 100)⟩,⟨⟨Z552,Z3752,Z552,Z552⟩,(R u91 (R Z1369 u89 89) 91),Z2209,Z2840⟩,⟨⟨(R u71 Z727 71),Z3896,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u93 (R u91 Z1572 91) 93),(R u112 Z2356 112),(R (R (R Z3076 u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨Z162,Z3380,Z162,Z162⟩,⟨Z956,Z4005,Z956,Z956⟩,(R (R u36 Z1822 36) u52 52),Z2570⟩,⟨⟨Z434,Z3613,Z434,Z434⟩,⟨(R u71 Z1150 71),Z4131,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u57 Z2081 57),Z2753⟩,⟨⟨Z580,Z3792,Z580,Z580⟩,Z1395,(R u36 Z2238 36),Z2862⟩,⟨⟨(R u112 Z784 112),Z3918,(R u112 Z784 112),(R u112 Z784 112)⟩,(R u94 Z1617 94),(R u112 Z2410 112),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u102 102),Z3433,(R (R u70 (R Z280 u69 69) 70) u102 102),(R (R u70 (R Z280 u69 69) 70) u102 102)⟩,⟨Z999,Z4027,Z999,Z999⟩,(R (R Z1900 u69 69) u102 102),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z472,Z3653,Z472,Z472⟩,⟨Z1193,Z4158,Z1193,Z1193⟩,Z2130,Z2786⟩,⟨⟨(R u6 Z635 6),Z3831,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1419,Z2278,Z2899⟩,⟨⟨(R Z840 u89 89),Z3938,(R Z840 u89 89),(R Z840 u89 89)⟩,(R u65 Z1679 65),(R u112 Z2462 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3308,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z886,Z3967,Z886,Z886⟩,(R Z1744 u102 102),(R u57 Z2493 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3505,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1069 6),Z4057,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u7 Z1977 7),Z2678⟩,⟨⟨Z530,Z3719,Z530,Z530⟩,(R (R Z1292 u30 30) u58 58),Z2183,Z2821⟩,⟨⟨(R u7 Z695 7),Z3876,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1555 u27 27) u29 29),Z2326,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3337,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z928,Z3989,Z928,Z928⟩,(R Z1795 u100 100),Z2537⟩,⟨⟨(R u65 Z399 65),Z3555,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1118 7),Z4116,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u36 Z2023 36),(R Z2722 u61 61)⟩,⟨⟨Z558,Z3763,Z558,Z558⟩,(R (R u91 Z1373 91) u123 123),(R Z2219 u123 123),Z2845⟩,⟨⟨Z735,Z3900,Z735,Z735⟩,(R u91 Z1578 91),(R (R Z2380 u102 102) u126 126),Z3091⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3386,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z973 u52 52),Z4009,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1852,Z2579⟩,⟨⟨Z443,Z3617,Z443,Z443⟩,⟨(R u71 Z1156 71),Z4136,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u121 Z2098 121),(R u62 Z2758 62)⟩,⟨⟨Z607,Z3806,Z607,Z607⟩,(R u91 Z1405 91),Z2252,(R Z2882 u52 52)⟩,⟨⟨(R u1 Z800 1),Z3922,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1630,(R u112 Z2414 112),(R u121 Z3148 121)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3439,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1003,Z4032,Z1003,Z1003⟩,(R u6 Z1915 6),(R Z2620 u59 59)⟩,⟨⟨Z481,Z3660,Z481,Z481⟩,⟨Z1200,Z4164,Z1200,Z1200⟩,(R Z2141 u58 58),(R (R Z2804 u102 102) u126 126)⟩,⟨⟨(R u6 Z648 6),Z3837,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u94 (R u93 Z1456 93) 94),(R Z2299 u61 61),Z2906⟩,⟨⟨Z854,Z3943,Z854,Z854⟩,(R u65 Z1685 65),(R u112 Z2467 112),(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z895,Z3971,Z895,Z895⟩,(R u36 Z1749 36),(R u57 Z2502 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3512,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1086 70),Z4062,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u71 Z1993 71),Z2686⟩,⟨⟨Z534,Z3733,Z534,Z534⟩,(R u94 Z1306 94),(R Z2193 u59 59),Z2830⟩,⟨⟨(R u7 Z704 7),Z3880,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u93 Z1563 93),Z2334,(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3352,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z935 91),Z3995,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u36 Z1801 36),Z2551⟩,⟨⟨(R u65 Z412 65),Z3564,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1127 7),Z4120,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z2064,Z2742⟩,⟨⟨Z563,Z3780,Z563,Z563⟩,Z1387,Z2223,Z2850⟩,⟨⟨(R Z761 u48 48),Z3904,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1595,Z2395,Z3095⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3413,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z977 u52 52),Z4015,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1869,Z2583⟩,⟨⟨Z451,Z3623,Z451,Z451⟩,⟨Z1170,Z4148,Z1170,Z1170⟩,(R u121 Z2106 121),(R u62 Z2764 62)⟩,⟨⟨Z613,Z3823,Z613,Z613⟩,(R u91 Z1409 91),Z2259,Z2886⟩,⟨⟨(R u1 Z809 1),Z3928,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u1 Z1647 1),Z2419,(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3456,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R (R Z1030 u5 5) u29 29),Z4039,(R (R Z1030 u5 5) u29 29),(R (R Z1030 u5 5) u29 29)⟩,(R u6 Z1923 6),Z2627⟩,⟨⟨(R u91 Z503 91),Z3670,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1210,Z2154,Z2808⟩,⟨⟨(R u70 Z664 70),Z3858,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u93 (R Z1480 u89 89) 93),Z2304,Z2910⟩,⟨⟨Z863,Z3947,Z863,Z863⟩,(R u36 Z1696 36),(R u112 Z2472 112),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3321,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z899,Z3977,Z899,Z899⟩,Z1760,(R u121 Z2519 121)⟩,⟨⟨Z368,Z3519,Z368,Z368⟩,⟨(R u70 Z1095 70),Z4095,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u71 Z2000 71),Z2695⟩,⟨⟨Z540,Z3745,Z540,Z540⟩,(R u91 Z1353 91),Z2198,Z2836⟩,⟨⟨(R u71 Z720 71),Z3884,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u91 Z1567 91),(R u62 Z2339 62),Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3373,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z947,Z4001,Z947,Z947⟩,(R u36 Z1810 36),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z424,Z3570,Z424,Z424⟩,⟨(R u71 Z1142 71),Z4126,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u57 Z2074 57),Z2749⟩,⟨⟨Z576,Z3786,Z576,Z576⟩,Z1391,(R u36 Z2231 36),Z2856⟩,⟨⟨(R u112 Z772 112),Z3908,(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1612 u64 64),Z2401,(R Z3099 u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3424,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z984,Z4022,Z984,Z984⟩,Z1889,Z2591⟩,⟨⟨Z463,Z3635,Z463,Z463⟩,⟨Z1178,Z4153,Z1178,Z1178⟩,Z2117,(R u62 Z2771 62)⟩,⟨⟨(R u93 Z622 93),Z3827,(R u93 Z622 93),(R u93 Z622 93)⟩,Z1415,(R u112 Z2268 112),Z2891⟩,⟨⟨(R u65 Z828 65),Z3932,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u65 Z1670 65),Z2424,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3475,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1037,Z4044,Z1037,Z1037⟩,(R u7 Z1962 7),(R Z2641 u123 123)⟩,⟨⟨(R u91 Z510 91),Z3707,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u57 Z1226 57),Z2164,Z2812⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z3862,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,(R u94 (R u93 Z1512 93) 94),Z2311,(R u57 Z2928 57)⟩,⟨⟨Z871,Z3957,Z871,Z871⟩,(R u36 Z1704 36),(R u112 Z2482 112),(R Z3263 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3299,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z880,Z3962,Z880,Z880⟩,Z1727,(R u112 Z2487 112)⟩,⟨⟨(R u71 Z313 71),Z3495,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u93 Z1048 93),Z4053,(R u93 Z1048 93),(R u93 Z1048 93)⟩,(R u7 Z1973 7),Z2674⟩,⟨⟨Z522,Z3715,Z522,Z522⟩,Z1277,Z2169,Z2818⟩,⟨⟨Z686,Z3873,Z686,Z686⟩,Z1534,Z2323,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3331,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z924 u27 27),Z3982,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1786,(R u121 Z2529 121)⟩,⟨⟨(R u1 Z383 1),Z3546,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u94 (R u70 Z1103 70) 94),Z4101,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,Z2011,Z2700⟩,⟨⟨Z553,Z3753,Z553,Z553⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),Z2211,Z2841⟩,⟨⟨(R u71 Z729 71),Z3897,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u93 (R u91 Z1573 91) 93),(R u112 Z2359 112),(R (R (R Z3078 u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3382,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z957,Z4006,Z957,Z957⟩,(R (R u36 Z1823 36) u52 52),Z2571⟩,⟨⟨Z437,Z3614,Z437,Z437⟩,⟨(R u71 Z1152 71),Z4133,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u57 Z2083 57),Z2754⟩,⟨⟨Z587,Z3801,Z587,Z587⟩,(R u91 Z1402 91),Z2239,Z2863⟩,⟨⟨Z786,Z3919,Z786,Z786⟩,Z1621,(R u112 Z2411 112),(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3434,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,Z4028,Z1000,Z1000⟩,(R (R Z1901 u69 69) u102 102),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z473,Z3654,Z473,Z473⟩,⟨Z1194,Z4159,Z1194,Z1194⟩,Z2135,Z2792⟩,⟨⟨(R u6 Z638 6),Z3832,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1420,Z2287,Z2902⟩,⟨⟨Z845,Z3940,Z845,Z845⟩,(R u65 Z1681 65),(R u112 Z2463 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u112 Z3309 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z889,Z3968,Z889,Z889⟩,(R (R Z1745 u100 100) u102 102),(R u57 Z2496 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3508,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1073 6),Z4058,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u7 Z1978 7),Z2680⟩,⟨⟨Z531,Z3721,Z531,Z531⟩,(R Z1293 u58 58),Z2185,Z2823⟩,⟨⟨(R u7 Z697 7),Z3877,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1560 u27 27) u29 29),Z2327,(R u121 Z2974 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3339,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z929 91),Z3990,(R u91 Z929 91),(R u91 Z929 91)⟩,(R Z1796 u100 100),Z2541⟩,⟨⟨(R u65 Z403 65),Z3559,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1120 7),Z4117,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z2035 u48 48),(R Z2726 u61 61)⟩,⟨⟨Z559,Z3775,Z559,Z559⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R Z2220 u123 123),Z2846⟩,⟨⟨Z739,Z3901,Z739,Z739⟩,(R u91 Z1579 91),Z2382,Z3092⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3388,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z974 u52 52),Z4010,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1860,Z2580⟩,⟨⟨Z446,Z3619,Z446,Z446⟩,⟨Z1158,Z4137,Z1158,Z1158⟩,(R u121 Z2100 121),Z2760⟩,⟨⟨(R u93 Z609 93),Z3811,(R u93 Z609 93),(R u93 Z609 93)⟩,(R u91 Z1406 91),Z2253,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z802 1),Z3925,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1638,(R u112 Z2415 112),(R u121 (R u93 Z3149 93) 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3441,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z4035,Z1004,Z1004⟩,(R u6 Z1918 6),Z2623⟩,⟨⟨Z487,Z3661,Z487,Z487⟩,⟨Z1202,Z4166,Z1202,Z1202⟩,(R Z2142 u58 58),(R (R Z2805 u102 102) u126 126)⟩,⟨⟨(R u6 Z651 6),Z3839,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u94 (R u93 Z1457 93) 94),(R Z2301 u61 61),Z2907⟩,⟨⟨Z856,Z3944,Z856,Z856⟩,Z1687,(R u112 Z2468 112),Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3318,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,Z3972,Z896,Z896⟩,(R u36 Z1751 36),(R u57 Z2503 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3514,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1089 70),Z4091,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u71 Z1994 71),Z2688⟩,⟨⟨Z535,Z3735,Z535,Z535⟩,(R u94 Z1307 94),(R Z2194 u59 59),Z2833⟩,⟨⟨(R u7 Z706 7),Z3881,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u93 Z1564 93),(R u62 Z2335 62),(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3353,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z937,Z3996,Z937,Z937⟩,(R u36 Z1803 36),Z2560⟩,⟨⟨(R Z417 u89 89),Z3566,(R Z417 u89 89),(R Z417 u89 89)⟩,⟨(R u7 Z1129 7),Z4122,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u57 Z2067 57),Z2745⟩,⟨⟨Z569,Z3782,Z569,Z569⟩,Z1388,(R u36 Z2225 36),Z2853⟩,⟨⟨(R Z763 u48 48),Z3905,(R Z763 u48 48),(R Z763 u48 48)⟩,(R (R Z1609 u30 30) u64 64),Z2396,Z3096⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3415,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z978,Z4016,Z978,Z978⟩,(R Z1874 u5 5),Z2588⟩,⟨⟨Z454,Z3629,Z454,Z454⟩,⟨Z1172,Z4149,Z1172,Z1172⟩,(R u121 Z2107 121),(R u62 Z2767 62)⟩,⟨⟨(R u93 Z616 93),Z3824,(R u93 Z616 93),(R u93 Z616 93)⟩,(R u91 Z1410 91),(R u112 Z2261 112),Z2887⟩,⟨⟨Z814,Z3929,Z814,Z814⟩,(R u1 Z1650 1),Z2420,(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3469,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u93 Z1032 93),Z4041,(R u93 Z1032 93),(R u93 Z1032 93)⟩,(R u6 Z1924 6),Z2630⟩,⟨⟨Z504,Z3689,Z504,Z504⟩,Z1212,Z2155,Z2809⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3859,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,(R u94 (R u93 Z1508 93) 94),Z2305,Z2911⟩,⟨⟨Z866,Z3948,Z866,Z866⟩,Z1698,(R u112 Z2473 112),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3322,Z35,Z35⟩,⟨Z902,Z3978,Z902,Z902⟩,Z1763,(R u121 Z2522 121)⟩,⟨⟨(R u1 Z370 1),Z3521,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u94 (R u70 Z1097 70) 94),Z4096,(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,(R u71 Z2002 71),(R Z2696 u100 100)⟩,⟨⟨Z548,Z3746,Z548,Z548⟩,(R u91 Z1354 91),Z2200,Z2837⟩,⟨⟨(R u71 Z721 71),Z3885,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1569,(R u62 Z2346 62),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3375,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z4002,Z951,Z951⟩,(R u36 Z1814 36),(R Z2566 u58 58)⟩,⟨⟨Z425,Z3608,Z425,Z425⟩,⟨(R u71 Z1144 71),Z4127,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u57 Z2076 57),Z2750⟩,⟨⟨Z577,Z3787,Z577,Z577⟩,Z1392,(R u36 Z2232 36),Z2857⟩,⟨⟨(R u112 Z775 112),Z3913,(R u112 Z775 112),(R u112 Z775 112)⟩,(R (R Z1613 u30 30) u64 64),(R Z2404 u48 48),(R Z3100 u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3425,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z986,Z4023,Z986,Z986⟩,Z1890,Z2592⟩,⟨⟨Z466,Z3642,Z466,Z466⟩,⟨Z1181,Z4154,Z1181,Z1181⟩,Z2122,Z2776⟩,⟨⟨(R u93 Z625 93),Z3828,(R u93 Z625 93),(R u93 Z625 93)⟩,Z1416,(R Z2273 u100 100),Z2893⟩,⟨⟨(R u65 Z830 65),Z3933,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1673 65),Z2425,Z3211⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3486,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u93 Z1039 93),Z4045,(R u93 Z1039 93),(R u93 Z1039 93)⟩,(R u7 Z1965 7),(R Z2642 u123 123)⟩,⟨⟨(R u91 Z512 91),Z3708,(R u91 Z512 91),(R u91 Z512 91)⟩,(R (R Z1237 u27 27) u29 29),Z2165,Z2813⟩,⟨⟨(R u70 Z674 70),Z3863,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u94 (R u93 Z1513 93) 94),Z2313,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z872,Z3958,Z872,Z872⟩,(R u36 Z1705 36),(R u112 Z2483 112),Z3295⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u112 Z3300 112),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z3965,Z882,Z882⟩,(R (R Z1741 u100 100) u102 102),Z2488⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3500,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1053 u69 69),Z4054,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u7 Z1974 7),Z2675⟩,⟨⟨Z527,Z3716,Z527,Z527⟩,Z1283,Z2170,Z2819⟩,⟨⟨(R u7 Z691 7),Z3874,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1543,Z2324,(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3333,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z925,Z3983,Z925,Z925⟩,Z1789,(R u121 Z2531 121)⟩,⟨⟨Z391,Z3550,Z391,Z391⟩,⟨Z1110,Z4113,Z1110,Z1110⟩,(R u36 Z2012 36),Z2703⟩,⟨⟨Z554,Z3756,Z554,Z554⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),Z2214,Z2843⟩,⟨⟨(R u71 Z730 71),Z3898,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u93 Z1575 93),Z2362,Z3089⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3384,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z963,Z4007,Z963,Z963⟩,(R (R u36 Z1824 36) u52 52),Z2573⟩,⟨⟨Z440,Z3615,Z440,Z440⟩,⟨(R u71 Z1153 71),Z4134,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u121 Z2093 121),(R u62 Z2755 62)⟩,⟨⟨Z593,Z3803,Z593,Z593⟩,(R u91 Z1403 91),(R u36 Z2243 36),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z792,Z3920,Z792,Z792⟩,Z1623,(R u112 Z2412 112),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3436,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z4029,Z1001,Z1001⟩,(R (R Z1903 u69 69) u102 102),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z474,Z3656,Z474,Z474⟩,⟨Z1196,Z4161,Z1196,Z1196⟩,(R Z2138 u58 58),(R (R Z2800 u102 102) u126 126)⟩,⟨⟨(R u6 Z642 6),Z3833,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1421,Z2291,Z2903⟩,⟨⟨Z847,Z3941,Z847,Z847⟩,(R u65 Z1682 65),(R u112 Z2464 112),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u112 Z3310 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z892,Z3969,Z892,Z892⟩,Z1746,(R u57 Z2497 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3509,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1076 6),Z4059,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u71 Z1988 71),Z2682⟩,⟨⟨Z532,Z3722,Z532,Z532⟩,(R (R Z1294 u30 30) u58 58),Z2188,Z2824⟩,⟨⟨(R u7 Z700 7),Z3878,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u93 (R u91 Z1561 91) 93),Z2328,(R u121 Z2975 121)⟩⟩,⟨⟨⟨Z88,Z3341,Z88,Z88⟩,⟨Z931,Z3993,Z931,Z931⟩,(R Z1797 u100 100),Z2547⟩,⟨⟨(R u65 Z405 65),Z3561,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1122 7),Z4118,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u112 Z2045 112),Z2727⟩,⟨⟨Z560,Z3776,Z560,Z560⟩,Z1375,(R Z2221 u123 123),Z2847⟩,⟨⟨Z745,Z3902,Z745,Z745⟩,Z1587,Z2393,Z3093⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3390,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z975 u52 52),Z4013,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1863,Z2581⟩,⟨⟨Z448,Z3620,Z448,Z448⟩,⟨Z1163,Z4139,Z1163,Z1163⟩,(R u121 Z2102 121),(R u62 Z2761 62)⟩,⟨⟨Z610,Z3817,Z610,Z610⟩,(R u91 Z1407 91),(R u112 Z2255 112),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z804 1),Z3926,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1640,(R u112 Z2416 112),(R u121 (R u93 Z3150 93) 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3443,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R (R Z1025 u5 5) u29 29),Z4037,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,(R u6 Z1920 6),Z2624⟩,⟨⟨(R Z495 u27 27),Z3663,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1204,(R Z2143 u58 58),Z2806⟩,⟨⟨(R Z656 u30 30),Z3840,(R Z656 u30 30),(R Z656 u30 30)⟩,(R u94 (R u93 Z1462 93) 94),(R Z2302 u61 61),Z2908⟩,⟨⟨Z858,Z3945,Z858,Z858⟩,Z1693,(R u112 Z2469 112),Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3319,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,Z3973,Z897,Z897⟩,(R u36 Z1752 36),(R u57 Z2505 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3515,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u94 (R u70 Z1091 70) 94),Z4092,(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,(R u71 Z1997 71),Z2691⟩,⟨⟨Z537,Z3742,Z537,Z537⟩,(R u94 Z1308 94),(R Z2195 u59 59),Z2834⟩,⟨⟨(R u71 Z714 71),Z3882,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u91 Z1565 91),Z2336,(R u121 Z2982 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3359,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z939 91),Z3997,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u36 Z1804 36),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z421,Z3568,Z421,Z421⟩,⟨(R u7 Z1130 7),Z4123,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u57 Z2070 57),Z2747⟩,⟨⟨Z574,Z3783,Z574,Z574⟩,Z1389,Z2226,Z2854⟩,⟨⟨(R u112 Z769 112),Z3906,(R u112 Z769 112),(R u112 Z769 112)⟩,(R (R Z1610 u30 30) u64 64),Z2398,Z3097⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3417,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z979,Z4019,Z979,Z979⟩,(R Z1875 u5 5),Z2589⟩,⟨⟨Z457,Z3632,Z457,Z457⟩,⟨Z1174,Z4150,Z1174,Z1174⟩,(R u121 Z2109 121),(R u62 Z2768 62)⟩,⟨⟨(R u93 Z618 93),Z3825,(R u93 Z618 93),(R u93 Z618 93)⟩,(R u91 Z1411 91),(R u112 Z2262 112),Z2888⟩,⟨⟨(R u65 Z821 65),Z3930,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1653 1),Z2421,(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3470,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1034,Z4042,Z1034,Z1034⟩,(R u6 Z1925 6),Z2633⟩,⟨⟨(R u91 Z506 91),Z3690,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1213,Z2160,Z2810⟩,⟨⟨(R u70 Z668 70),Z3860,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u94 (R u93 Z1509 93) 94),Z2306,(R u57 Z2926 57)⟩,⟨⟨Z868,Z3953,Z868,Z868⟩,Z1699,(R u112 Z2475 112),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3323,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z3979,Z905,Z905⟩,Z1772,(R u121 Z2523 121)⟩,⟨⟨(R u1 Z373 1),Z3524,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1099 70),Z4097,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u71 Z2003 71),(R Z2697 u100 100)⟩,⟨⟨Z550,Z3749,Z550,Z550⟩,(R u91 Z1356 91),Z2203,Z2838⟩,⟨⟨(R u71 Z723 71),Z3886,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1570,(R u62 Z2348 62),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3376,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z4003,Z952,Z952⟩,(R (R u36 Z1820 36) u52 52),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z431,Z3610,Z431,Z431⟩,⟨(R u71 Z1146 71),Z4128,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u57 Z2078 57),Z2751⟩,⟨⟨Z578,Z3789,Z578,Z578⟩,Z1393,Z2233,Z2858⟩,⟨⟨(R u112 Z778 112),Z3914,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u94 Z1614 94),(R Z2406 u48 48),(R Z3101 u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3427,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z992,Z4025,Z992,Z992⟩,Z1892,Z2593⟩,⟨⟨Z468,Z3645,Z468,Z468⟩,⟨Z1186,Z4155,Z1186,Z1186⟩,Z2124,Z2780⟩,⟨⟨(R Z628 u69 69),Z3829,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1417,Z2276,Z2896⟩,⟨⟨(R u65 Z834 65),Z3934,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u65 Z1675 65),Z2427,Z3231⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3488,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u93 Z1041 93),Z4047,(R u93 Z1041 93),(R u93 Z1041 93)⟩,(R u7 Z1967 7),(R Z2644 u123 123)⟩,⟨⟨Z513,Z3710,Z513,Z513⟩,Z1269,Z2166,Z2814⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z3864,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,(R u94 Z1518 94),Z2315,(R u121 Z2931 121)⟩,⟨⟨Z873,Z3959,Z873,Z873⟩,(R u36 Z1707 36),(R u112 Z2484 112),(R u112 Z3296 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
