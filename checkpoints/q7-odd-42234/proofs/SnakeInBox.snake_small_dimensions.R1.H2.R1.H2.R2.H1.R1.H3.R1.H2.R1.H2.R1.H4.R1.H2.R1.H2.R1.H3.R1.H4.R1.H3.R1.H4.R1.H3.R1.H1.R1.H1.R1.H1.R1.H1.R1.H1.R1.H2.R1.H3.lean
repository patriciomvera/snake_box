import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16175194349) (lf 286739) (lf 286739)) (node (lf 26940786663461) (lf 3187075) (lf 26940786663461) (lf 26940786663461)) (lf 139100905971885) (lf 52232641372183)) (node (node (lf 99516339658901) (lf 1144052860462170304) (lf 99516339658901) (lf 99516339658901)) (node (lf 8707709976289488486564) (lf 102266795671606) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12953575609) (lf 139103053717709)) (node (node (lf 120409073885339) (lf 3309861) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447589) (lf 128657222615126) (lf 103916265447589) (lf 103916265447589)) (lf 44535120437257) (lf 6778806339)) (node (node (lf 106113677910169) (lf 3293515) (lf 106113677910169) (lf 106113677910169)) (lf 106115288604825) (lf 7449747535) (lf 68726792478821))) (node (node (node (lf 13423149193) (lf 16712016089) (lf 13423149193) (lf 13423149193)) (node (lf 6789194545579406164104) (lf 92369177608216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 69823350956079) (lf 136903762043081)) (node (node (lf 10256632915856673923090) (lf 3482023) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 11745452199) (lf 116560715481146) (lf 11745452199) (lf 11745452199)) (lf 13356277955) (lf 69825498701903)) (node (node (lf 10478020867438799962132) (lf 3227955) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11437260579666835849238) (lf 131956428636256) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7969930299079227113608) (lf 128108474179749)) (node (node (lf 2886000675) (lf 3490135) (lf 2886000675) (lf 2886000675)) (lf 11584834534455804051498) (lf 16040845519) (lf 132507057873069))) (node (node (node (lf 13825851550) (lf 2089087) (lf 13825851550) (lf 13825851550)) (node (lf 129204361732267) (lf 139648178307096) (lf 129204361732267) (lf 129204361732267)) (lf 140200686117047) (lf 9150593986187843141784)) (node (node (lf 1253401) (lf 3260687) (lf 1253401) (lf 1253401)) (node (lf 11216124835161333678124) (lf 125357211287616) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 11953868503918762827842) (lf 123710025162911)) (node (node (lf 6375612447) (lf 3506491) (lf 6375612447) (lf 6375612447)) (node (lf 35737953558553) (lf 136355146301546) (lf 35737953558553) (lf 35737953558553)) (lf 129206375243971) (lf 136904835670185)) (node (node (lf 55528894341157) (lf 3195235) (lf 55528894341157) (lf 55528894341157)) (lf 35738222026797) (lf 132505178595529) (lf 9298240007368015970476))) (node (node (node (lf 29138736029715) (lf 17114800353) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703013) (lf 139649252048936) (lf 3288703013) (lf 3288703013)) (lf 1581121) (lf 122610245001371)) (node (node (lf 119307280490633) (lf 3490073) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959873587) (lf 138551887888456) (lf 3959873587) (lf 3959873587)) (lf 1026937276964864197) (lf 53332689952801)) (node (node (lf 14966579351) (lf 3178821) (lf 14966579351) (lf 14966579351)) (lf 106115288719541) (lf 7315497029) (lf 13355929156955920744490)) (node (node (lf 1026919682631073957) (lf 3441009) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 95509714830349899919622172) (lf 1794195) (lf 140203907735727)))) (node (node (node (node (lf 1335443) (lf 132507057660081) (lf 1335443) (lf 1335443)) (node (lf 10920724719606218145800) (lf 3416479) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 9298023808194401697948) (lf 1540282755446259734)) (node (node (lf 954848893111279762) (lf 1135043461647171776) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228259887) (lf 117659958689846) (lf 4228259887) (lf 4228259887)) (lf 12953559217) (lf 9298167940976811344028)) (node (node (lf 120409073868947) (lf 3309863) (lf 120409073868947) (lf 120409073868947)) (node (lf 103366442524836) (lf 139652339056726) (lf 103366442524836) (lf 103366442524836)) (lf 128106595147973) (lf 13060772240729089523746)) (node (node (lf 123705863938201) (lf 3244369) (lf 123705863938201) (lf 123705863938201)) (lf 7084382990303170461848) (lf 6375989319) (lf 68726792478765))) (node (node (node (lf 147339658756124) (lf 136904768684216) (lf 147339658756124) (lf 147339658756124)) (node (lf 8560118009301034123400) (lf 105563317338136) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 69823216705583) (lf 136904298930389)) (node (node (lf 100615582834835) (lf 3178761) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452263) (lf 125356808634426) (lf 16040452263) (lf 16040452263)) (lf 1630403) (lf 52232909938719)) (node (node (lf 14832345243) (lf 3473717) (lf 14832345243) (lf 14832345243)) (node (lf 105015642742935) (lf 1867876) (lf 105015642742935) (lf 105015642742935)) (lf 8560262142083443753096) (lf 127558718357668)) (node (node (lf 6644129827) (lf 3440987) (lf 6644129827) (lf 6644129827)) (lf 11584834533905444192282) (lf 53331750412361) (lf 139104127639757))) (node (node (node (lf 3422724115) (lf 210015244501054) (lf 3422724115) (lf 3422724115)) (node (lf 102816082649251) (lf 105564391079976) (lf 102816082649251) (lf 102816082649251)) (lf 105015911309471) (lf 190221820583962)) (node (node (lf 18143619751945) (lf 3178773) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030849705) (lf 136352327729216) (lf 132503030849705) (lf 132503030849705)) (lf 117111478853827) (lf 140202699612375)) (node (node (lf 4228112407) (lf 3277117) (lf 4228112407) (lf 4228112407)) (node (lf 66524279136281) (lf 138554572243056) (lf 66524279136281) (lf 66524279136281)) (lf 129207314800843) (lf 1117020815994978472)) (node (node (lf 99517145063587) (lf 3424613) (lf 99517145063587) (lf 99517145063587)) (lf 33539064504349) (lf 1008921229322191048) (lf 62129856929871))) (node (node (node (lf 29139004497941) (lf 17114603713) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234853) (lf 109963242962996) (lf 7315234853) (lf 7315234853)) (lf 35738356228145) (lf 139103322218715)) (node (node (lf 7969822186296669536392) (lf 3244315) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959840787) (lf 123159530176596) (lf 3959840787) (lf 3959840787)) (lf 47834057990211) (lf 1585320401457250336)) (node (node (lf 35736342749209) (lf 3342661) (lf 35736342749209) (lf 35736342749209)) (lf 106115288719529) (lf 15906480331) (lf 130307900137643)) (node (node (lf 30239724199971) (lf 3391859) (lf 30239724199971) (lf 30239724199971)) (lf 106115557187741) (lf 22817710100) (lf 1144046262788374702)))) (node (node (node (node (lf 1122313) (lf 811059) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 3539325) (lf 128104447402149) (lf 128104447402149)) (lf 1564735) (lf 14967038103)) (node (node (lf 30238247673875) (lf 3219847) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449468971) (lf 1490998) (lf 7449468971) (lf 7449468971)) (lf 7121298999747529801888) (lf 1826911)) (node (node (lf 981886983952621714) (lf 3457321) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 846777897163456660) (lf 128657491050586) (lf 846777897163456660) (lf 846777897163456660)) (lf 128107132035269) (lf 55531981545509)) (node (node (lf 1008911880453079196) (lf 3424597) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1531963) (lf 14027448519) (lf 68727060930637))) (node (node (node (lf 13691617436) (lf 25502392380) (lf 13691617436) (lf 13691617436)) (node (lf 32438613270563) (lf 119856968712216) (lf 32438613270563) (lf 32438613270563)) (lf 96111964126363120197550110) (lf 136903762026649)) (node (node (lf 118209782161559) (lf 3195149) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737416622121) (lf 136351925076026) (lf 35737416622121) (lf 35737416622121)) (lf 46734143692867) (lf 69825364418591)) (node (node (lf 12684861589) (lf 3408183) (lf 12684861589) (lf 12684861589)) (node (lf 855785096552431766) (lf 138553766936676) (lf 855785096552431766) (lf 855785096552431766)) (lf 58829979623499) (lf 132506789388489)) (node (node (lf 93469629776035) (lf 3342687) (lf 93469629776035) (lf 93469629776035)) (lf 105015911211163) (lf 62127843418185) (lf 132507057823917))) (node (node (node (lf 10109040946669330530323) (lf 17114718399) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 837765199746654370) (lf 119858042454056) (lf 837765199746654370) (lf 837765199746654370)) (lf 140200551833775) (lf 14967087323)) (node (node (lf 10330428900450345582600) (lf 3326229) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 864788446912544936) (lf 117661166649416) (lf 864788446912544936) (lf 864788446912544936)) (lf 117111747322053) (lf 140202699579551)) (node (node (lf 10805829787) (lf 3350935) (lf 10805829787) (lf 10805829787)) (node (lf 31339638497305) (lf 139654889193596) (lf 31339638497305) (lf 31339638497305)) (lf 1053962173263995074) (lf 61030211084331)) (node (node (lf 125906229436579) (lf 3391851) (lf 125906229436579) (lf 125906229436579)) (lf 35738221977645) (lf 1761493) (lf 69826438324303))) (node (node (node (lf 10182836931263069331474) (lf 16980517089) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 12684992683) (lf 123157382692916) (lf 12684992683) (lf 12684992683)) (lf 35738221944865) (lf 121510733455517)) (node (node (lf 50031738724379) (lf 3178785) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661834773) (lf 131955623329876) (lf 33538661834773) (lf 33538661834773)) (lf 118210990497987) (lf 15101321377)) (node (node (lf 53328528777241) (lf 3342663) (lf 53328528777241) (lf 53328528777241)) (lf 136901614297257) (lf 14832738501) (lf 1071986469458493610)) (node (node (lf 100616656707747) (lf 3252619) (lf 100616656707747) (lf 100616656707747)) (lf 139100906021045) (lf 14564368581) (lf 62129856946257)))) (node (node (node (node (lf 145140367032329) (lf 25233924152) (lf 145140367032329) (lf 145140367032329)) (node (lf 101716168319113) (lf 3441023) (lf 101716168319113) (lf 101716168319113)) (lf 69823350956091) (lf 136903762043093)) (node (node (lf 47832447000599) (lf 3326211) (lf 47832447000599) (lf 47832447000599)) (node (lf 91277957943850287122169894) (lf 138550679928886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6644342851) (lf 53332690034719)) (node (node (lf 4093878299) (lf 3309867) (lf 4093878299) (lf 4093878299)) (node (lf 34638307581975) (lf 139652607492186) (lf 34638307581975) (lf 34638307581975)) (lf 128107668971721) (lf 1603336999258325028)) (node (node (lf 2617548835) (lf 3359063) (lf 2617548835) (lf 2617548835)) (lf 33539064422427) (lf 14966972619) (lf 110016382146554406048989228))) (node (node (node (lf 148439304618014) (lf 16980484317) (lf 148439304618014) (lf 148439304618014)) (node (lf 58827831861283) (lf 128653061865496) (lf 58827831861283) (lf 58827831861283)) (lf 106115691405471) (lf 136903761928345)) (node (node (lf 819742003801809042) (lf 3326221) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 62125695672361) (lf 116561118134336) (lf 62125695672361) (lf 62125695672361)) (lf 55531042021443) (lf 140202833862875)) (node (node (lf 1302559) (lf 3309881) (lf 1302559) (lf 1302559)) (node (lf 31339772813353) (lf 2031736) (lf 31339772813353) (lf 31339772813353)) (lf 12175328513094859710530) (lf 128108474212521)) (node (node (lf 55528894275619) (lf 3473761) (lf 55528894275619) (lf 55528894275619)) (lf 103366643761306) (lf 12396716465226540220488) (lf 139104127590573))) (node (node (node (lf 10403111059) (lf 17114833137) (lf 10403111059) (lf 10403111059)) (node (lf 3288703019) (lf 128654135607336) (lf 3288703019) (lf 3288703019)) (lf 9371810785588751548574) (lf 14832853147)) (node (node (lf 101715631349911) (lf 3277079) (lf 101715631349911) (lf 101715631349911)) (node (lf 3691421747) (lf 1638472) (lf 3691421747) (lf 3691421747)) (lf 954875284611965122) (lf 9371954918371161129118)) (node (node (lf 10671579287) (lf 3473729) (lf 10671579287) (lf 10671579287)) (lf 66524816023593) (lf 5167996997) (lf 58830516477995)) (node (node (lf 125906229502117) (lf 3309935) (lf 125906229502117) (lf 125906229502117)) (lf 68723839311901) (lf 1794263) (lf 140203907735787))) (node (node (node (lf 99516071190675) (lf 16712081601) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 131953475846196) (lf 15906250925) (lf 15906250925)) (lf 11806208975238779502624) (lf 139103322218709)) (node (node (lf 10404368998033204142098) (lf 3326241) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782356) (lf 119861129461846) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 117661570228418) (lf 15101272225)) (node (node (lf 10625756950164884652056) (lf 3162443) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 136902151184565) (lf 1695823) (lf 62129722712165)) (node (node (lf 100066833784994) (lf 3449251) (lf 100066833784994) (lf 100066833784994)) (lf 106115557138589) (lf 14295802005) (lf 1657386792662171696))))) (node (node (node (node (node (lf 548883) (lf 16175194345) (lf 548883) (lf 548883)) (node (lf 31339370061861) (lf 3219847) (lf 31339370061861) (lf 31339370061861)) (lf 139100905971869) (lf 188022797295686)) (node (node (lf 117108525703317) (lf 1144052860462039232) (lf 117108525703317) (lf 117108525703317)) (node (lf 1433647) (lf 105565330604086) (lf 1433647) (lf 1433647)) (lf 12953575601) (lf 139103053717661)) (node (node (lf 102815008776339) (lf 3162407) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447573) (lf 131955757547606) (lf 103916265447573) (lf 103916265447573)) (lf 1477224663142154248) (lf 6778806307)) (node (node (lf 123705863954585) (lf 3342667) (lf 123705863954585) (lf 123705863954585)) (lf 136902151184553) (lf 5302214727) (lf 59930565189709))) (node (node (node (lf 368669) (lf 16712016057) (lf 368669) (lf 368669)) (node (lf 8560118009301034123428) (lf 98966247473176) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 69823350956063) (lf 119311441666201)) (node (node (lf 10256777031044749778962) (lf 3514795) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12819226795) (lf 117660227125306) (lf 12819226795) (lf 12819226795)) (lf 13624713411) (lf 69825498701855)) (node (node (lf 10805813403) (lf 3375413) (lf 10805813403) (lf 10805813403)) (node (lf 105015777091751) (lf 136354475212896) (lf 105015777091751) (lf 105015777091751)) (lf 8560226109437932765320) (lf 130307497435301)) (node (node (lf 3422871587) (lf 3539287) (lf 3422871587) (lf 3422871587)) (lf 11584834534455804051482) (lf 8781650092566125297862) (lf 139104127639781))) (node (node (node (lf 1204243) (lf 69826438225983) (lf 1204243) (lf 1204243)) (node (lf 102815948431523) (lf 98967321215016) (lf 102815948431523) (lf 102815948431523)) (lf 140200686117039) (lf 1794139)) (node (node (lf 18143619768341) (lf 3293455) (lf 18143619768341) (lf 18143619768341)) (node (lf 11216124835161333661736) (lf 1572928) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 11953940561512800755778) (lf 140202833862863)) (node (node (lf 2080595991) (lf 3522875) (lf 2080595991) (lf 2080595991)) (node (lf 66524816023607) (lf 138554169589866) (lf 66524816023607) (lf 66524816023607)) (lf 129207314784459) (lf 1117024664621449416)) (node (node (lf 10773132750418941878306) (lf 3342691) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 35738222026781) (lf 123709085556937) (lf 9298240007367613317292))) (node (node (node (lf 46730922074131) (lf 17114800321) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094042157) (lf 100067638165556) (lf 4094042157) (lf 4094042157)) (lf 35738356260921) (lf 14698504347)) (node (node (lf 6789122479188201341064) (lf 3522841) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3691405347) (lf 139651399532616) (lf 3691405347) (lf 3691405347)) (lf 1630279) (lf 193520556818512)) (node (node (lf 14966841503) (lf 3195205) (lf 14966841503) (lf 14966841503)) (lf 101717107974313) (lf 14027432139) (lf 13355938164155175485482)) (node (node (lf 1368103) (lf 3457393) (lf 1368103) (lf 1368103)) (lf 95509714816837451367415836) (lf 981902380739608722) (lf 140203773485263)))) (node (node (node (node (lf 1597587) (lf 16175145169) (lf 1597587) (lf 1597587)) (node (lf 10920724719606218129416) (lf 3441021) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 9298023808194401632412) (lf 14967054551)) (node (node (lf 954862087250813074) (lf 3162371) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7449485359) (lf 119858981978166) (lf 7449485359) (lf 7449485359)) (lf 12953559201) (lf 9298167940976811278492)) (node (node (lf 837756402579759250) (lf 3375401) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103366442524820) (lf 123159932829786) (lf 103366442524820) (lf 103366442524820)) (lf 128107668906183) (lf 1876069)) (node (node (lf 123708011454617) (lf 3342673) (lf 123708011454617) (lf 123708011454617)) (lf 9150449853405433594024) (lf 7449731143) (lf 68727060930661))) (node (node (node (lf 1417373) (lf 2072701) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034107016) (lf 109961363914776) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 69823216705567) (lf 123709622493337)) (node (node (lf 118207768879251) (lf 3211529) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040583343) (lf 1523770) (lf 16040583343) (lf 16040583343)) (lf 1663171) (lf 69825364451407)) (node (node (lf 10805813397) (lf 3506485) (lf 10805813397) (lf 10805813397)) (node (lf 104465954168998) (lf 128658162139236) (lf 104465954168998) (lf 104465954168998)) (lf 1663051) (lf 129757741613220)) (node (node (lf 11208532131) (lf 3490139) (lf 11208532131) (lf 11208532131)) (lf 105016045559979) (lf 62127843434569) (lf 139104127639725))) (node (node (node (lf 1812127763) (lf 1720444884026638398) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 109962437656616) (lf 129204361715875) (lf 129204361715875)) (lf 140200551866551) (lf 1558297154224209946)) (node (node (lf 10330428900450345598996) (lf 3195157) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106114751766697) (lf 138551351017536) (lf 106114751766697) (lf 106114751766697)) (lf 125907571876035) (lf 140202699612367)) (node (node (lf 6375596055) (lf 3309885) (lf 6375596055) (lf 6375596055)) (node (lf 35737953542185) (lf 139654083887216) (lf 35737953542185) (lf 35737953542185)) (lf 129207314768067) (lf 1117024664621220008)) (node (node (lf 125905424130211) (lf 3457381) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860085) (lf 1080978823360118984) (lf 62129856929839))) (node (node (node (lf 46731190542357) (lf 16980582641) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315365933) (lf 116560312827956) (lf 7315365933) (lf 7315365933)) (lf 35738356228129) (lf 123709890977949)) (node (node (lf 7969822190145161576584) (lf 3277083) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 92484965266054652776169490) (lf 125358553464916) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1468216364308684866) (lf 193520556703776)) (node (node (lf 53328528793625) (lf 3162439) (lf 53328528793625) (lf 53328528793625)) (lf 106115288719513) (lf 14027432133) (lf 131407411765419)) (node (node (lf 1324083581899038754) (lf 3424627) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 139101174472891) (lf 186922681532436) (lf 1080995317913600174)))) (node (node (node (node (lf 40134926082057) (lf 24831082546) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160359) (lf 3359103) (lf 128105521160359) (lf 128105521160359)) (lf 35738356244535) (lf 122609976533143)) (node (node (lf 47830433718291) (lf 3227907) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228243495) (lf 128655075131446) (lf 4228243495) (lf 4228243495)) (lf 1597507) (lf 53332690034775)) (node (node (lf 1286173) (lf 3162411) (lf 1286173) (lf 1286173)) (node (lf 1499191) (lf 131956025983066) (lf 1499191) (lf 1499191)) (lf 128107668906181) (lf 59930162274341)) (node (node (lf 1008911880453079192) (lf 3473749) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 34638710399019) (lf 14966989007) (lf 68727060930605))) (node (node (node (lf 385055) (lf 208915598770236) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 123155503644696) (lf 58827831877675) (lf 58827831877675)) (lf 96114251522628260181950494) (lf 136904298930377)) (node (node (lf 100615985488019) (lf 3244301) (lf 100615985488019) (lf 100615985488019)) (node (lf 62125695688745) (lf 138550948364346) (lf 62125695688745) (lf 62125695688745)) (lf 55530236715075) (lf 105784551419033653416149022)) (node (node (lf 14832345237) (lf 3424567) (lf 14832345237) (lf 14832345237)) (node (lf 104465886920854) (lf 139653278580836) (lf 104465886920854) (lf 104465886920854)) (lf 58829979639883) (lf 132506789388457)) (node (node (lf 1351717) (lf 3375457) (lf 1351717) (lf 1351717)) (lf 104466222637226) (lf 62128917192781) (lf 139104396091597))) (node (node (node (lf 10134659219) (lf 17114587327) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 123156577386536) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 140200551833759) (lf 122610379350219)) (node (node (lf 88520954929301) (lf 3162391) (lf 88520954929301) (lf 88520954929301)) (node (lf 1080961229026328744) (lf 119860189937736) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 125907840344261) (lf 9371954918371161194702)) (node (node (lf 10805829783) (lf 3375425) (lf 10805829783) (lf 10805829783)) (lf 66524279119913) (lf 1053962173398212802) (lf 59930565173323)) (node (node (lf 99517413531813) (lf 3457387) (lf 99517413531813) (lf 99517413531813)) (lf 35738221977629) (lf 1794261) (lf 69826438324271))) (node (node (node (lf 10182981046451145187346) (lf 16980517057) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15906218155) (lf 125356405981236) (lf 15906218155) (lf 15906218155)) (lf 35737953509409) (lf 139103053766861)) (node (node (lf 50031738740763) (lf 3211553) (lf 50031738740763) (lf 50031738740763)) (node (lf 29140480991253) (lf 136353669906516) (lf 29140480991253) (lf 29140480991253)) (lf 118211393167559) (lf 123709890961569)) (node (node (lf 53330676293661) (lf 3375433) (lf 53330676293661) (lf 53330676293661)) (lf 136901614297241) (lf 15906480325) (lf 129758144315562)) (node (node (lf 100617059377319) (lf 3375481) (lf 100617059377319) (lf 100617059377319)) (lf 139100906021037) (lf 14564368533) (lf 62129856716849)))) (node (node (node (node (lf 110512261243017) (lf 25233924152) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160357) (lf 3473791) (lf 128105521160357) (lf 128105521160357)) (lf 35738356211759) (lf 123709622509769)) (node (node (lf 47830836371475) (lf 3350935) (lf 47830836371475) (lf 47830836371475)) (node (lf 11879702699) (lf 139650191573046) (lf 11879702699) (lf 11879702699)) (lf 5033746499) (lf 53332690001999)) (node (node (lf 2214830101) (lf 3457327) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579666835947558) (lf 125359358771296) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 119311039013001) (lf 1603340847750348836)) (node (node (lf 2885984291) (lf 3408215) (lf 2885984291) (lf 2885984291)) (lf 34638576115739) (lf 16040714443) (lf 132507057873125))) (node (node (node (lf 1433759) (lf 16980484285) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 131951596797976) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200686117051) (lf 9150593986187843240136)) (node (node (lf 963857191877664914) (lf 3162383) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 62126769446957) (lf 117660629778496) (lf 62126769446957) (lf 62126769446957)) (lf 46734412161093) (lf 123710025195679)) (node (node (lf 2214846491) (lf 3359035) (lf 2214846491) (lf 2214846491)) (node (lf 31339772813337) (lf 2064508) (lf 31339772813337) (lf 31339772813337)) (lf 120410416455883) (lf 136905372803273)) (node (node (lf 29140078370853) (lf 3490145) (lf 29140078370853) (lf 29140078370853)) (lf 104466155389082) (lf 114912858317001) (lf 9298240007368016167116))) (node (node (node (lf 1237139) (lf 17114833121) (lf 1237139) (lf 1237139)) (node (lf 3020251173) (lf 131952670539816) (lf 3020251173) (lf 3020251173)) (lf 9371810785588751483038) (lf 121510733373595)) (node (node (lf 119307280507017) (lf 3326231) (lf 119307280507017) (lf 119307280507017)) (node (lf 3959857203) (lf 128656283091016) (lf 3959857203) (lf 3959857203)) (lf 1026932878649893058) (lf 9371954918370892693662)) (node (node (lf 12819095707) (lf 3506497) (lf 12819095707) (lf 12819095707)) (lf 66524816023577) (lf 7315497035) (lf 13355938164705535475786)) (node (node (lf 810742502202319010) (lf 3342703) (lf 810742502202319010) (lf 810742502202319010)) (lf 68723570810925) (lf 1761475) (lf 132507192090831))) (node (node (node (lf 117108257235091) (lf 16711950529) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992677) (lf 136351522422836) (lf 12684992677) (lf 12684992677)) (lf 11806208975238511067168) (lf 123709890928797)) (node (node (lf 102815008792731) (lf 3178789) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363446580124630417428) (lf 123159664394326) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1646665) (lf 15101206689)) (node (node (lf 10625756967207516225564) (lf 3195211) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 101716973658265) (lf 5436465227) (lf 68727060930667)) (node (node (lf 100067236446375) (lf 3473785) (lf 100067236446375) (lf 100067236446375)) (lf 139101174472885) (lf 121510330671253) (lf 13577312605488510795824))))) (node (node (node (node (node (lf 548899) (lf 16175177961) (lf 548899) (lf 548899)) (node (lf 89462576903014139050622984) (lf 3375485) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 7084401006900703232156) (lf 188022797295638)) (node (node (lf 117110136316053) (lf 1144052859925168320) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719403) (lf 109963377180726) (lf 3288719403) (lf 3288719403)) (lf 12953575585) (lf 9298167940976811344076)) (node (node (lf 120407194820755) (lf 3211559) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973625493) (lf 136353804124246) (lf 101716973625493) (lf 101716973625493)) (lf 1477224663142137864) (lf 7181459523)) (node (node (lf 123708011454623) (lf 3178833) (lf 123708011454623) (lf 123708011454623)) (lf 136902151184537) (lf 6375989323) (lf 59930565189677))) (node (node (node (lf 630813) (lf 16711884985) (lf 630813) (lf 630813)) (node (lf 8560081976655523119240) (lf 100065759117336) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 34638576148511) (lf 136903762043033)) (node (node (lf 10256777044239291965458) (lf 3547567) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 16040452267) (lf 119859250413626) (lf 16040452267) (lf 16040452267)) (lf 1614019) (lf 52232909938767)) (node (node (lf 10537361557) (lf 3391797) (lf 10537361557) (lf 10537361557)) (node (lf 105015777091735) (lf 138553498501216) (lf 105015777091735) (lf 105015777091735)) (lf 8560262138234951729288) (lf 129757943210180)) (node (node (lf 6644097059) (lf 3359067) (lf 6644097059) (lf 6644097059)) (lf 11584834534455803985946) (lf 1712209) (lf 130307900350669))) (node (node (node (lf 1543675923) (lf 210015244632158) (lf 1543675923) (lf 1543675923)) (node (lf 129204227498147) (lf 100066832859176) (lf 129204227498147) (lf 129204227498147)) (lf 140200686117023) (lf 190221820584010)) (node (node (lf 13745439023113) (lf 3326223) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751783085) (lf 128655746220096) (lf 106114751783085) (lf 106114751783085)) (lf 11953940565911115702338) (lf 140202833862815)) (node (node (lf 4228112411) (lf 3178813) (lf 4228112411) (lf 4228112411)) (node (lf 31339772715033) (lf 139653681234026) (lf 31339772715033) (lf 31339772715033)) (lf 120410416439491) (lf 1117024664621449384)) (node (node (lf 10773348923201055662114) (lf 3375461) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 68723839311931) (lf 132505178579145) (lf 1957999))) (node (node (node (lf 46731190509587) (lf 17114734817) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315267629) (lf 102266661453876) (lf 7315267629) (lf 7315267629)) (lf 35738356260913) (lf 999920078253801626)) (node (node (lf 7969714099905612644488) (lf 3162395) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3691405331) (lf 117661971955796) (lf 3691405331) (lf 3691405331)) (lf 47833655337027) (lf 193520556818464)) (node (node (lf 8191210140627843104918) (lf 3227973) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 101717107974297) (lf 13758980293) (lf 131407546245323)) (node (node (lf 30239321546787) (lf 3482023) (lf 30239321546787) (lf 30239321546787)) (lf 106115557187765) (lf 1744981) (lf 140203773485231)))) (node (node (node (node (lf 1597603) (lf 16175145137) (lf 1597603) (lf 1597603)) (node (lf 101716168335525) (lf 3473789) (lf 101716168335525) (lf 101716168335525)) (lf 9298010295745849426076) (lf 14564384919)) (node (node (lf 954862087519248530) (lf 3187075) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3154468903) (lf 123157516910646) (lf 3154468903) (lf 3154468903)) (lf 12953526433) (lf 9298154428528259072156)) (node (node (lf 981871590655615122) (lf 3408169) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101167217803412) (lf 125358956118106) (lf 101167217803412) (lf 101167217803412)) (lf 128106595147913) (lf 59930162520133)) (node (node (lf 864779649745649816) (lf 3375445) (lf 864779649745649816) (lf 864779649745649816)) (lf 9150449853405433495704) (lf 7449862223) (lf 62129722662989))) (node (node (node (lf 1679517) (lf 25502392428) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 116558433779736) (lf 1400875) (lf 1400875)) (lf 69823216672815) (lf 136903762026697)) (node (node (lf 100615985504407) (lf 3227913) (lf 100615985504407) (lf 100615985504407)) (node (lf 8781505959783715651750) (lf 128655343566906) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1613893) (lf 69825364451359)) (node (node (lf 12684894365) (lf 3522869) (lf 12684894365) (lf 12684894365)) (node (lf 104465954168982) (lf 131956697071716) (lf 104465954168982) (lf 104465954168982)) (lf 50032947060803) (lf 1062977070777794724)) (node (node (lf 11476967587) (lf 3539291) (lf 11476967587) (lf 11476967587)) (lf 105016045559963) (lf 62128917192783) (lf 139104396091621))) (node (node (node (lf 3422740499) (lf 1720444884026638398) (lf 3422740499) (lf 3422740499)) (node (lf 129205167055019) (lf 116559507521576) (lf 129205167055019) (lf 129205167055019)) (lf 140200551866543) (lf 190221619118106)) (node (node (lf 10330428896601853558792) (lf 3227925) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132503030833321) (lf 139650862661696) (lf 132503030833321) (lf 132503030833321)) (lf 125907840311491) (lf 140202699612319)) (node (node (lf 6375858207) (lf 3162431) (lf 6375858207) (lf 6375858207)) (node (lf 35737953542169) (lf 138555109113976) (lf 35737953542169) (lf 35737953542169)) (lf 981897982156300482) (lf 1925227)) (node (node (lf 99517413499043) (lf 3506533) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860077) (lf 1080987069898670284) (lf 69826572574799))) (node (node (node (lf 46732801155093) (lf 16980582625) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686315) (lf 117659824472116) (lf 11879686315) (lf 11879686315)) (lf 35738356162593) (lf 121510733455565)) (node (node (lf 7969822190145161560200) (lf 3490077) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1482805) (lf 1736788) (lf 1482805) (lf 1482805)) (lf 1468220762757849154) (lf 15101321437)) (node (node (lf 53330676293663) (lf 3211591) (lf 53330676293663) (lf 53330676293663)) (lf 136902151184567) (lf 14832771277) (lf 130857723322570)) (node (node (lf 1324087980348203042) (lf 3473779) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 103916399665325) (lf 186922681532436) (lf 1144046262788145326)))) (node (node (node (node (lf 145138219417609) (lf 2039929) (lf 145138219417609) (lf 145138219417609)) (node (lf 128104447402121) (lf 3383707) (lf 128104447402121) (lf 128104447402121)) (lf 35738356244527) (lf 999917878962077846)) (node (node (lf 30238650343447) (lf 3260675) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449468967) (lf 131953610063926) (lf 7449468967) (lf 7449468967)) (lf 4765294659) (lf 53332690034767)) (node (node (lf 2214830107) (lf 3195179) (lf 2214830107) (lf 2214830107)) (node (lf 34638307680279) (lf 136354072559706) (lf 34638307680279) (lf 34638307680279)) (lf 119310502109321) (lf 1603340847750594628)) (node (node (lf 1008911880453062808) (lf 3490133) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 33539064487979) (lf 16040730831) (lf 68726792429645))) (node (node (node (lf 647199) (lf 208915598770236) (lf 647199) (lf 647199)) (node (lf 32438747488291) (lf 125354526933016) (lf 32438747488291) (lf 32438747488291)) (lf 106115691405495) (lf 123709622395033)) (node (node (lf 118209782145171) (lf 3260685) (lf 118209782145171) (lf 118209782145171)) (node (lf 62126769446959) (lf 139650460008506) (lf 62126769446959) (lf 62126769446959)) (lf 46734412128323) (lf 123710025195735)) (node (node (lf 14832607389) (lf 3506487) (lf 14832607389) (lf 14832607389)) (node (lf 1515577) (lf 1917034) (lf 1515577) (lf 1515577)) (lf 58829979607107) (lf 136904835899593)) (node (node (lf 29139809902627) (lf 3408225) (lf 29139809902627) (lf 29139809902627)) (lf 104466222637210) (lf 62128917192777) (lf 139104396091565))) (node (node (node (lf 10403094675) (lf 140203706269886) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064430763) (lf 125355600674856) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7084410014100092207262) (lf 122610379350171)) (node (node (lf 101715094462613) (lf 3211543) (lf 101715094462613) (lf 101715094462613)) (node (lf 1080969475564880044) (lf 123158724870216) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 125908377215173) (lf 8265145767599913156766)) (node (node (lf 12819112095) (lf 3408193) (lf 12819112095) (lf 12819112095)) (lf 66524279119897) (lf 1679437) (lf 61030076801099)) (node (node (lf 125905692598437) (lf 3342701) (lf 125905692598437) (lf 125905692598437)) (lf 68723839311925) (lf 1745091) (lf 13503521126143666798638))) (node (node (node (lf 10182981059645553156114) (lf 16980385985) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 11879686309) (lf 1474612) (lf 11879686309) (lf 11879686309)) (lf 11806208975238779568176) (lf 139103053766813)) (node (node (lf 50031738707987) (lf 3277089) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538930286629) (lf 138552693194836) (lf 33538930286629) (lf 33538930286629)) (lf 113263121064130) (lf 15101305041)) (node (node (lf 53330676293657) (lf 3424585) (lf 53330676293657) (lf 53330676293657)) (lf 106115288703145) (lf 15906611405) (lf 130857655943338)) (node (node (lf 100617059360931) (lf 3408249) (lf 100617059360931) (lf 100617059360931)) (lf 139100906021021) (lf 14832804037) (lf 62129722499121)))) (node (node (node (node (lf 11275534473) (lf 25233924152) (lf 11275534473) (lf 11275534473)) (node (lf 128104447385737) (lf 3506559) (lf 128104447385737) (lf 128104447385737)) (lf 35738356211743) (lf 136904298930391)) (node (node (lf 47832446984211) (lf 3416479) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702695) (lf 105565599039546) (lf 11879702695) (lf 11879702695)) (lf 6644359235) (lf 69825498701911)) (node (node (lf 4093911069) (lf 3178801) (lf 4093911069) (lf 4093911069)) (node (lf 11437260579666835947542) (lf 1835104) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 128107132035209) (lf 130307766132933)) (node (node (lf 3422855203) (lf 3424599) (lf 3422855203) (lf 3422855203)) (lf 32439015923739) (lf 14966972615) (lf 139104396091627))) (node (node (node (lf 1695903) (lf 16980353213) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 136349643374616) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691372719) (lf 8265118743802991411352)) (node (node (lf 963870386017198226) (lf 3211535) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 62126769446953) (lf 119859653066816) (lf 62126769446953) (lf 62126769446953)) (lf 55531042054213) (lf 123710025162959)) (node (node (lf 2214846487) (lf 3391803) (lf 2214846487) (lf 2214846487)) (node (lf 66524279136309) (lf 2080894) (lf 66524279136309) (lf 66524279136309)) (lf 129206509478091) (lf 136905372803241)) (node (node (lf 55528357437477) (lf 3514795) (lf 55528357437477) (lf 55528357437477)) (lf 1548349) (lf 123709085573325) (lf 9298240007368016167084))) (node (node (node (lf 1269907) (lf 17114833089) (lf 1269907) (lf 1269907)) (node (lf 4094009387) (lf 136350717116456) (lf 4094009387) (lf 4094009387)) (lf 9371810785588483047582) (lf 14967070923)) (node (node (lf 119309428007063) (lf 3424537) (lf 119309428007063) (lf 119309428007063)) (node (lf 3557187619) (lf 131954818023496) (lf 3557187619) (lf 3557187619)) (lf 1026937276696404162) (lf 9371950412022486253726)) (node (node (lf 14966579355) (lf 3522881) (lf 14966579355) (lf 14966579355)) (lf 66524279021593) (lf 5436448837) (lf 13355938164705535475754)) (node (node (lf 1026915284316102818) (lf 3375473) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 68723570810909) (lf 1761427) (lf 132507192090799))) (node (node (node (lf 99516339626131) (lf 16175079617) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218149) (lf 138550545711156) (lf 15906218149) (lf 15906218149)) (lf 11806208974138999439392) (lf 139103322218701)) (node (node (lf 120407194837147) (lf 3195173) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464594523139899412) (lf 125358687682646) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 44535120453701) (lf 8302034753247350751392)) (node (node (lf 106113677910173) (lf 3244363) (lf 106113677910173) (lf 106113677910173)) (lf 136901614280873) (lf 5436465223) (lf 62129722712141)) (node (node (lf 100067236438178) (lf 3506553) (lf 100067236438178) (lf 100067236438178)) (lf 139101174472877) (lf 990910679573102740) (lf 1657386792661942320))))) (node (node (node (node (node (lf 141841429446674) (lf 16175177905) (lf 141841429446674) (lf 141841429446674)) (node (lf 10920724719606218145828) (lf 3391869) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 9298023808194401697964) (lf 188022327394326)) (node (node (lf 117110136348821) (lf 1144050660901912768) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719399) (lf 116560447045686) (lf 3288719399) (lf 3288719399)) (lf 12953559225) (lf 8265136760400524181660)) (node (node (lf 120409073901723) (lf 3227943) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996881045) (lf 138552827412566) (lf 103915996881045) (lf 103915996881045)) (lf 119310502125765) (lf 7181459491)) (node (node (lf 106113677893785) (lf 3211601) (lf 106113677893785) (lf 106113677893785)) (lf 136901614182553) (lf 7449731147) (lf 68726792478797))) (node (node (node (lf 630829) (lf 136904835801273) (lf 630829) (lf 630829)) (node (lf 8560118005452542083208) (lf 102264782405656) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 69823216705591) (lf 123709622493385)) (node (node (lf 87421443301523) (lf 3383707) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226791) (lf 123157785346106) (lf 12819226791) (lf 12819226791)) (lf 13624729795) (lf 69825364451415)) (node (node (lf 12684861595) (lf 3424565) (lf 12684861595) (lf 12684861595)) (node (lf 101717107859607) (lf 139653010145376) (lf 101717107859607) (lf 101717107859607)) (lf 8560262142083443769480) (lf 129757943210148)) (node (node (lf 3422904355) (lf 3391835) (lf 3422904355) (lf 3422904355)) (lf 11584825526706189451290) (lf 53331750412365) (lf 130307900350637))) (node (node (node (lf 1812111379) (lf 210015244632126) (lf 1812111379) (lf 1812111379)) (node (lf 129205167038635) (lf 102265856147496) (lf 129205167038635) (lf 129205167038635)) (lf 105015911309487) (lf 1558297154224209946)) (node (node (lf 18143619768329) (lf 3391763) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751783081) (lf 131954281152576) (lf 106114751783081) (lf 106114751783081)) (lf 112713432342723) (lf 122610245099727)) (node (node (lf 6375596059) (lf 3195197) (lf 6375596059) (lf 6375596059)) (node (lf 66524279136297) (lf 136355548954736) (lf 66524279136297) (lf 66524279136297)) (lf 129206509461699) (lf 1080992018976014504)) (node (node (lf 95119098552483) (lf 3391845) (lf 95119098552483) (lf 95119098552483)) (lf 33539064504365) (lf 132506252353737) (lf 69826572574827))) (node (node (node (lf 46732801122323) (lf 17114734785) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009381) (lf 105565196386356) (lf 4094009381) (lf 4094009381)) (lf 35738356260897) (lf 123709890977997)) (node (node (lf 7969822190145161576596) (lf 3195163) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959840803) (lf 119860995244116) (lf 3959840803) (lf 3959840803)) (lf 47834058006599) (lf 1585320401457250336)) (node (node (lf 1318945) (lf 3293509) (lf 1318945) (lf 1318945)) (lf 136901614297269) (lf 14832738507) (lf 131407546245291)) (node (node (lf 30239724216359) (lf 3359091) (lf 30239724216359) (lf 30239724216359)) (lf 106115557187757) (lf 22817710148) (lf 1144046262788374734)))) (node (node (node (node (lf 13020446866) (lf 8892402629997261095088) (lf 13020446866) (lf 13020446866)) (node (lf 92919941079177) (lf 3506557) (lf 92919941079177) (lf 92919941079177)) (lf 9298023808193998979228) (lf 122610110881943)) (node (node (lf 1237015) (lf 3195139) (lf 1237015) (lf 1237015)) (node (lf 4228243499) (lf 125356540198966) (lf 4228243499) (lf 4228243499)) (lf 12953460897) (lf 9298167940976408625308)) (node (node (lf 981886983818403986) (lf 3424553) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103366241058964) (lf 1785946) (lf 103366241058964) (lf 103366241058964)) (lf 119311039013061) (lf 59930162520101)) (node (node (lf 1008894837821505688) (lf 3391829) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 9150449853405299277976) (lf 14027448523) (lf 62129722662957))) (node (node (node (lf 1679533) (lf 208915598770236) (lf 1679533) (lf 1679533)) (node (lf 58827026571307) (lf 117657945423896) (lf 58827026571307) (lf 58827026571307)) (lf 69823216672799) (lf 119311307448473)) (node (node (lf 118208171548823) (lf 3178765) (lf 118208171548823) (lf 118208171548823)) (node (lf 1450033) (lf 131953878499386) (lf 1450033) (lf 1450033)) (lf 42336097181763) (lf 69825364418639)) (node (node (lf 14832378013) (lf 3359031) (lf 14832378013) (lf 14832378013)) (node (lf 101167352037526) (lf 136354743648356) (lf 101167352037526) (lf 101167352037526)) (lf 58829040083011) (lf 136905372803301)) (node (node (lf 11476983971) (lf 3318163) (lf 11476983971) (lf 11476983971)) (lf 103916399583387) (lf 53331750395977) (lf 132507057823949))) (node (node (node (lf 3422773267) (lf 17114718431) (lf 3422773267) (lf 3422773267)) (node (lf 129205167022243) (lf 117659019165736) (lf 129205167022243) (lf 129205167022243)) (lf 140200551866527) (lf 1558297154224209946)) (node (node (lf 10330428900450345598984) (lf 3277077) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132504104607913) (lf 116561655005256) (lf 132504104607913) (lf 132504104607913)) (lf 125908377182403) (lf 140202699579599)) (node (node (lf 86441664369572614550798358) (lf 3277119) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524816023605) (lf 139654620758136) (lf 66524816023605) (lf 66524816023605)) (lf 1053955576194228418) (lf 61030211084387)) (node (node (lf 125905692565667) (lf 3359083) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860061) (lf 1080987069898653896) (lf 69826572574767))) (node (node (node (lf 46732801187861) (lf 16980582593) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611234469) (lf 119858847760436) (lf 11611234469) (lf 11611234469)) (lf 35738222010401) (lf 139103053766869)) (node (node (lf 1269787) (lf 3522847) (lf 1269787) (lf 1269787)) (node (lf 33538661834789) (lf 128657088397396) (lf 33538661834789) (lf 33538661834789)) (lf 113812943986883) (lf 15101321425)) (node (node (lf 35736342732825) (lf 3227975) (lf 35736342732825) (lf 35736342732825)) (lf 101717107875993) (lf 15906513101) (lf 130857723322538)) (node (node (lf 96218610196643) (lf 3506547) (lf 96218610196643) (lf 96218610196643)) (lf 103916399665309) (lf 186922681532436) (lf 1974385)))) (node (node (node (node (lf 145140366901257) (lf 3080313) (lf 145140366901257) (lf 145140366901257)) (node (lf 128104984289445) (lf 3408255) (lf 128104984289445) (lf 128104984289445)) (lf 35738356244511) (lf 123709622509781)) (node (node (lf 47830836387863) (lf 3293443) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449600047) (lf 136351656640566) (lf 7449600047) (lf 7449600047)) (lf 5033730115) (lf 69825498701915)) (node (node (lf 1946378261) (lf 3260715) (lf 1946378261) (lf 1946378261)) (node (lf 30239992635415) (lf 138553095848026) (lf 30239992635415) (lf 30239992635415)) (lf 128106595131529) (lf 1603340847750594596)) (node (node (lf 1335331) (lf 3539285) (lf 1335331) (lf 1335331)) (lf 33539064487963) (lf 13893198023) (lf 68726792429613))) (node (node (node (lf 647215) (lf 208915598770236) (lf 647215) (lf 647215)) (node (lf 58827831894059) (lf 1245208) (lf 58827831894059) (lf 58827831894059)) (lf 106115691405487) (lf 136904298930329)) (node (node (lf 118209782210711) (lf 3293453) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737416605737) (lf 109964048269376) (lf 35737416605737) (lf 35737416605737)) (lf 55530505150531) (lf 123710025195727)) (node (node (lf 8117414157133615939732) (lf 3211577) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953558581) (lf 1966192) (lf 35737953558581) (lf 35737953558581)) (lf 12175256455500821782594) (lf 136904835899561)) (node (node (lf 55528088969251) (lf 3440993) (lf 55528088969251) (lf 55528088969251)) (lf 855787295844155546) (lf 12396644407632502292552) (lf 139104127590605))) (node (node (node (lf 1220755) (lf 17114833145) (lf 1220755) (lf 1220755)) (node (lf 1417261) (lf 1376296) (lf 1417261) (lf 1417261)) (lf 9371810785588751548590) (lf 14832853195)) (node (node (lf 119307280507029) (lf 3227927) (lf 119307280507029) (lf 119307280507029)) (node (lf 1080969475564863656) (lf 125357748158536) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 125908377247941) (lf 9371954918371161194654)) (node (node (lf 14966595743) (lf 3440961) (lf 14966595743) (lf 14966595743)) (lf 35737953443865) (lf 5436448843) (lf 61030076801067)) (node (node (lf 125906229469349) (lf 3285391) (lf 125906229469349) (lf 125906229469349)) (lf 68723839311917) (lf 1745043) (lf 13503584176538449985582))) (node (node (node (lf 86321931657363) (lf 16712081633) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 128654940913716) (lf 12685025453) (lf 12685025453)) (lf 11806208975238779568160) (lf 123709890928845)) (node (node (lf 10404224882845128286226) (lf 3293473) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608782372) (lf 139652204838996) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 117661167575234) (lf 15101304993)) (node (node (lf 10625612834976808796184) (lf 3457353) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115288703129) (lf 8707854109071898132676) (lf 1941613)) (node (node (lf 95668787273890) (lf 3424633) (lf 95668787273890) (lf 95668787273890)) (lf 106115557138605) (lf 14832803989) (lf 1657386792662171728)))) (node (node (node (node (lf 13423018121) (lf 25233924152) (lf 13423018121) (lf 13423018121)) (node (lf 128105521225897) (lf 3539327) (lf 128105521225897) (lf 128105521225897)) (lf 69823350956087) (lf 123709622509721)) (node (node (lf 47832447049751) (lf 3449251) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819243183) (lf 109963645616186) (lf 12819243183) (lf 12819243183)) (lf 6644392003) (lf 53332690001951)) (node (node (lf 4093878293) (lf 3211569) (lf 4093878293) (lf 4093878293)) (node (lf 11437233557518980268054) (lf 128657893703776) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 8560262142083443769540) (lf 130307766132901)) (node (node (lf 6644080675) (lf 3473751) (lf 6644080675) (lf 6644080675)) (lf 94902964506261946789871642) (lf 16040714439) (lf 132507057873101))) (node (node (node (lf 1695919) (lf 139104060407996) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 138548666662936) (lf 102816082665643) (lf 102816082665643)) (lf 106115691372703) (lf 9150593986187843240088)) (node (node (lf 963870386419851410) (lf 3244303) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11215908654132681343016) (lf 123158187999296) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 55531042086981) (lf 140202833862871)) (node (node (lf 4228128799) (lf 3440955) (lf 4228128799) (lf 4228128799)) (node (lf 35737953558569) (lf 131957099724906) (lf 35737953558569) (lf 35737953558569)) (lf 120410282221763) (lf 132506789159081)) (node (node (lf 55528894308389) (lf 3539297) (lf 55528894308389) (lf 55528894308389)) (lf 35738222026805) (lf 123709085573321) (lf 8855504637150434525356))) (node (node (node (lf 1220629) (lf 17114800369) (lf 1220629) (lf 1220629)) (node (lf 7315234859) (lf 138549740404776) (lf 7315234859) (lf 7315234859)) (lf 9371806279240076607646) (lf 14967070875)) (node (node (lf 101715094446217) (lf 3473689) (lf 101715094446217) (lf 101715094446217)) (node (lf 3557187603) (lf 136352864600136) (lf 3557187603) (lf 3557187603)) (lf 1026937276964839618) (lf 1843297)) (node (node (lf 12819095703) (lf 3547567) (lf 12819095703) (lf 12819095703)) (lf 94298575369917379513745432) (lf 7315529805) (lf 13355938164705535279146)) (node (node (lf 1026919682631049378) (lf 3408241) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 95507501207548606221221916) (lf 1794243) (lf 140203907735759))) (node (node (node (lf 117110136283283) (lf 1144052860462170336) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906349229) (lf 139650057355316) (lf 15906349229) (lf 15906349229)) (lf 12953575613) (lf 139103322218653)) (node (node (lf 102814874558611) (lf 3227941) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608667668) (lf 1753174) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 40136939708425) (lf 7181475939)) (node (node (lf 123705863954589) (lf 3260747) (lf 123705863954589) (lf 123705863954589)) (lf 136901614280857) (lf 6376005711) (lf 62129722712109)) (node (node (lf 1384489) (lf 3539321) (lf 1384489) (lf 1384489)) (lf 139101174472861) (lf 1761367) (lf 1657386792527724592))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12f42f34d3b8f8a203a69cc5b51a6f1a4c3714d358f8e2112699c5e1021534c627185229a5f0dc41974cc199822f72696ccc10e2d34ae40f8bbf0e2d34a60ba8c7c9a4f1efc41f4d258dfe1c5a691c419183534865f282fe9a3f0d6c40e495d943e11dc452c8a512b9347650988a7138a1c5a68dc7c71a31227e505889f13921c5a68cc69d1089345e2f48c5f10692db65b68d0498eb12f463a4d1585c20c725b6cb6d1391344e1b383089a2316d43fb4d0f8b6a1ffa686c0991a17104c18e4d098eee20fa683c6ff0f0612fc38a4d058f0220ba681c3bd0611340637f8cff8ef21c5227fc4ff01992ea60038905111f280c4474891912212e45d44b95972a00e267ec26704c211f267dc2d9063933e60b6841d08f533de03482f899eb01b42f54cf3877e11da678c34f05b60efc17b48af915e00a2677c3d5069e309a676c3bd19d71f544184ce9984a206a673c81b0ef62dbe5b789f699cb01b42f44ce3897a1c52670c3551035223620883b2911722344454cdf8f0220b266ecb6f1321336640b806d19b227f266dca0f19b3301c2f44cd787aa20c266ac06d05f132d638a8b6f1391276641687d5996a281a11cc0390faa230c4d789d8846708cc11c86490c8a03c407a8cd38a6a14c45c5484b8832212a4bcca0112f11026251856509bd101e204802b080d0c9e0d583270619303e1ff8c0e99a315bc2b58724999f0da41954ccd8ae21362665c57109bd33261a8801301a12e7e33a8b9e93cf229c4f38812998f0e040c580ea998b0fec1854cc3869e206a660cbbf102d32fe44e89b50dc932f60f78226997707c41974cb98bd632de4c78cb5913a32ce4fa88169963312c40b497793ca25da657c6bd195b13cc30a4cab8eee1c92654c6930dc9329e26a85fc994b109c62c4ca397f627d2650c41f108d327e45389990c0532764168c9b97de281264cc6251051325e3bb87fa992b1a74649c41f109132465f48602991f27e44ce4c8d974e180a645ca151331322615e820a990f00e42188c859182275c4a74c8383ae1ccc39349479406251a469c8d3140223c22c0c57f0b013206163849098ff0f9418449b186ea0b3c24848c59362226e01c889b118931f62da86e898f71a4c3244c79931e28244da4c7785b20bea63ac5b50a0931ce1b3882898e304241dd4c6f8f5e00c2487c9f9121d31b65f789c498d7058c153845a98d331844184c67980a2f72632c777105d1ed626a87248f671ecc3da4c6388823062630cb6d124d317e5b6899098bb10d41964c5b88960ed262cc69d1091315e4238b819702284a62acbef1365314e153804098a3227c4db4c4f924a2552451c8a313fa206a2c0c581108924965048924989b303442249c79412271a3dac7b5006123864de88e0925f24bc50a89529897227c4fb48e594022392624c9f713f2255a623c957113e27dc40c4c458e822fe2621c8490b1a211a620c6cf008130fe01c80f9117a239e50188e6986b0fac1da4923986a248a61ec81b18772fc44244c398c06162c4224c378f9a211261ac8a714262122619c3f107692446488847511422562618c4d7006130be1b3832c985b0f144184c2b91422442614c7b90061309e40e8831184b27d4611ca09140d308644e8a071061307e30c8828983b10ec5bd4c1b8d2e212260cc36106592fae5f5892e982f2f9417b4c15914e284c423492d914a24b2609c98f113a30464fa881a981f0ff40184c0d97e2206a605c81d13ea282449282fa98130d8c1974c0791462652602c5eb1397272c4f28992980717ac600c2fb17ff26545fec9bd12552fee504898e92e72fbc4b94bf986fa20a2494cbb312512fde0eb822297eb207c5f9c84717e327cc5f7ca1514252fb64fb89f913c1241e4f889069277229c49d4beb914e27cc40e4be9933a27e450c4be7917e25be4f8896e97cb20745decbbd12492f8e1b3832e97c323ac48bc9d7122d2f7e16d83cb05ed2f7625e871897b704d434585670aea1dca5ecc3f907ee00c25ebc2d914262864453889f1246254c49982f908ee030c18e4bd5850a08ea5e9c979140225825e8c7290e4e15cc3d88030979f1ca4393857309b12f36127877497971bfc3bc875c97931bfc3c0875a978f28144e7ca15139d2f161558040978715a413980309783113c2268040977f271c5deca0913e92eee519806d14e12ee602f85e8976f113c3688854976b1c545d9c8a113952ec604c831c975f18142f48ba7974e26625d6c89d124a0be25d5c89100ce2ea64478006974f229c4c64ba58e561c9439b81da9713001c0e08b88974717845d0c5df001d2e7e3398030973b0fd45be4b9b8ede1dd413f856900612e660d981b0972f1f943f18040972b22f45c9c02917232244458488b9116001a5c7c54b0ee52e36033806f1717001c5c4c029111628044574b87942a24ba5c2c0390b6e2dfe5bf88ba970726645c0c8a713e6205a5bfca0113092df63d587a900612dee1f283b496f3109c4234b778f162dd61ea882e96e7001c01c888f140622f25b8c8bd00712dbe4168b6d913e282a5b5c8131032279c50a89f296d30dbc0754b678bb617740074b6583920c325b1c34310352d6e5ad8b5696c30d3c5414b5b96b22d6c0eb8b5f95062d761ac8a4496b72d641a3834303ae29225acc33506122d5e5aa8a83069e298a5aac33d0686299a5a9c1250061) (q (ReplayFast.packedGroup 6 0x270e00489c293af0f2c3c589d713df318441749eb8eda26943e149e5952e003c0d7832a930306b44c049d7837e2f7a4e1c07f13830c34185827b03b926f616d834b037e0bda4d7c413067e11d24d5c62d134f1cd441449a58eda09cc3ba49a182ea0d5c23e498184de076a4bfc2d91cf125ee21a8c3492a30a6c73b402992a200a2003c951000d23e64a888f891b7254446d48d192a2234201cc9af0071225e4d7889692bf26bc4c048f7935e23da45ac9d7116922664eb8898912b275c44a494d93ae25fa175c9f105d5224e4f8889291ff27c447f48d793e2235a466c9f1119922b64f888ac8e13280c3844943940625ea48aca03122923f650188fc9197280c465493d94022532489ca011225240e5008902918327e4460405194120142490ca09134d246e504893c91df28544d2414f92be053a476c95f1285238e4af88e2824326f409048c7937a26aa461c9bd13410a664f28298902727bc40948c193d6204a384c9c10e1122e64e1870885d72484175429992360a620a7c8ef029d0486476812080a3231c0284039918600e245ac8c1007100a645c8028916722cc0144899916a00a2003c899000d225e44b8006912b225400348939126001a5ebc33b17ad38be1c38e2e9d030dac6f34e7f8e6a358a73ec37918fd38761ba8e1c97ab09645ea4dcd8aca373273dc737105139e640882e303861c5a73bc26d05a939d60ba834d08ed39ce09a868f1ce300bc2074e6f803603aa736c5bb0a4139ae50988469cd315243b64e6786762ec24e9c9e513a5281e503881a9ccb006c076492793f2249a4e8c6a715cd22f650489d0916339343e88039117a280c458882d0f121e1c0144e6389a61cb2730c7a50eda15943924a07940e27d272fc15d076939763ee87db0081396e3cf87a1006139663bb87f89caf091c1d948bb917600e272ac27304a5394e2d286e89ca315943954e4f8a06141424a84c49c9b0f744184e4b852e0a5418d4e49885e391e351884880d301a41ee82f8916f00a44d788b69c8b1a9c3014e438eee1caa720c77b105d278e4f189e5137138fe611899a9c2338443fb4e3d9a6a326c6c84c85990a00e25c8c8ab111f223c0034967935e259a48fc2bf00522e4448f496593e2259271dc289050e0c6a71cc24d076538de4c389639406258a4cec9f9133a181271ac77915dd38ce00d80e29c6306bc1d94e2f803618e40754e2d813228b2715cbe91a8538a664d882e940f2824503882e9c4f18e44144e2584de0eca711c5c30df92dfe5bf80389c43093c1d94e1f89961c9270ec1d718fd386e0a88123031d386625685a50a41385e3a08d629c2b1d044144e138ff238464178e0f9846277a706c4d30e4931be1dd83b3024e2e6a3dec7a30edd1ec63d88c6e8f771eec01787bc9c170afc704c039117624724b5ca0112d5381e1708427074538165bc88471c0710645414459805a00ac3df445788b200ec22b4e01941626dc6db88309bff10bc6fec6b1109137ee15282529bf31a0c34080309bef19f433f80309beb1a6c3748df38afa180a6f8c48708fe0caa6f7c02d005e10126f6c373016237bc075850d1bd937be095819102aa0cb26f6c615065a0cbc4298c6a9bd7058c22d4de9861a0c2409880889bcf10fc056832c9bcb2ab41e28ac49bc70b846f0c413063527a650489e91025377e27e86e29bbb072c3934ddb897a2b624cac995102626f44f74c418da231026eccaa11a7a2a7a6ebcbfd0bcd375622880409ba70b6c16c8a8093db27b44094dd1888601026e7c6650956153a5dac6ff166922ee50088ba93db2ed44f64dcd8946153a6e5c039014223044eb88d89b930b6c17b49cb8bce272c38c4dc78f1e1c5a6e2c0c30bd1370e15e87fe860b0c143944dc180da336a6dfc78b097a36f64168dbb98be179a4c8c9f9132127264fc89c891bb27e446e4db9941625d64fc89749b6f04743724db5941624cc18e4bf5883e0d0c5fa4db38fe611ea6d8c78b105936be20888469b5b16d46d5c1750dd536a65f888449b4f36844ac4da58f162762674cce91859368e3e288469b4327944f14d9f902e328e65185e69b3b1cc43da4d698d2e35a25fec99517fa0be26cdc4ad0bcd366620c88469b2f1de46924c91992221126cac0990682350c20f8cbf0639178e004800d0bc522fe45f80389b27315437249f793ee207a4ddc9bd137536463bd882c978f2f1c3ae4d8f879620c244ec89d140e335a6c6cc8b1365362e40c878b16dd36261ea8d809b0f284449682f69b0b1fdc509ca13142a27726c1c08501d9360664d88309aff20b46becc9b108935ee5b788189af31b946bbc8311aeb308c4da4d7386e603aa6b2cd651abd22864f188a113721b8a6b8c2d905ed35be07786489adb119c3724d6b871602141c64d69970221126b3c7ed0ed92f9e5f380389acb27dc40b4d638c4220a26b0c06d05f5357e2da86e29abb107c6498d5b8636356650c893393f224ca494c1bf05ee24a45ee4d5781620dac0754d5580da304a6a9c3bf074532fe4d089bd1269263e65f898e9aa30d6c6a7c1751036314637289f798a227da6a6c3bd1061323664685e89a970af41044999813205d430288a79332229c4d986e49a9305d43724d4786ba20726a2cc8b13e5304e60985e89a87026430248a38c0a228c4d04d41931a026445389990c0934fe15e87f89a7b) (ReplayFast.packedGroup 6 0xe840d48757047a008c0dd80f900ce0bf2805cc432013285c803cc231b1d40161e588b511d6363c16d8a0b140a249c49d8fff0745400e3ab823ca00301bc17e4fff85b63e6c17c806701f13ff603785e89ff7019c2f44c398d5e30e27fcc58b0c053ef63508fbc9fef3ac43714ff58dfe29da7f9ca770f8e29e27f8c06b01a13fbe45d8b711826179c25f84b9115e01944474fed91762dc4609806b00c622bc25a888e9fd7250c5b84fe98e061c044474fe78d3a18127f2cb210f8e2c7a7f1c4ad0e513f8645d88bf112612d44574fdf835e0942775c42b1dd53f767ea8cf09f9f206c4fa89251ea63e6c4fe89bb13e62fbc0da8fd51f9e10ac21488431239313e1df8c4e9fb72b342098a9a97fb2ff42f44fd9970221227b4c8170dfe3da27dfc4bd0bd524767df81770dc90b0616d881b13ea249417d806d00ce3d4c7cd89fd137627cc5f789fb1856246c42388490d461a847ec8fcd11762dc445488f1123a22bc473817701f21bac1d485af0b66068400b82c104093f661458295040d3f3640d89f517f63f327eac81b13e62fbc42486a10d46211c4fa89251f36246c5fd81b505b63f2c7ea85e71faf12644f44fd5912a224c47588bf01f20a441d44fd381de0e8a7e8c8bb115e12fc2f74fcf903627d44928f9b13e62fbc5fd8845108e1a8c35084291f9b22ec45f88af096a224c7e5c067182512d625a85e69f93312c49f4fc7863a392c46b80a29f8b17645824fc38bce3f06256872a9f7f23c445d8fbd8b021b8a7ddcfa504793ee62ec8afe9f6f12f438d4be181f22f8411e4fb58bb22c0a7d9c8491f6310645614faf965a1f1c5954fad8dfe2c027d5c5d915753ea62d986e69f4f1884294491791d223ac48b823d11263e9638288c09f4736844c94c4f80da39d462782f89f4309143b74f9f877e3e760b684769f370b6c1e48f9980de0be27cbc2f9022e0e8a7cac01304113e4e3ae855b0ec53e464738915047a0e9c02380f89f1f24545b84f8d8f4e1caa7c5c0130a093e263c685b30fed3c6e37f87d31e353e1e0df871a9e63287c4528a171236286449382db08320efc7984f858bb22b9261fc291187d3cbe0238f2e9f071f4c4234f818f8e2de27bfc3531ea70b6c7a948df92ee237a7bec0b106d60cb27bdc9b71ef312f47bbc9910bcd3dd61a88c0180da30046724f73835a1caa7b8cd5f14753dbe05880e6987b10641ac8c3c9edb3b2440c4f6b90322fc47444f6993d227d27b3c73b16953d9659e8f638d2e2c3a7b0c70513d13d7e0bb86ea9ebb16bc3714f5b8e521c9413e81da8b9333442e44f5994ba3cd45a34f57857a11d27aac0b106593d4e1e38f5183760bda7a7c20b041206640f64f4d857a26827a5cb0f1e931a5c58e4f47857a1ff27a2cab706da2a127a1cb3f0b6a2b6a7a0c979115d3cfe3978f330b6a2cda782ca19143a26446478f051181327e64f89f29e7b26ec37148d9912a236279dcbe910893ce64528a1e9e6f1cbc3934f35857a0d2c23a4f338e6a2b62798c2f9074639d423b8115008e04ec797c0f900e63cb646688e89e57109c18e4f299a862a52793c87315853c963e38d689e470af46874f218c5e147a78bcc4b1e2d3c7e3bf8b929e3b27a465942b385661ff278dc71716e21e0c5c94f19885610a45ca4f1796723c561a988189e2726f45de8cc29e23030c3724f0f85c23ba2786c08f06593c2e07a8b8a9e1310a4422858b17ce13aa783cb1d0d262c3a782c9bb0c063c043714f038986001c4b44f01893a15f42f384fd0aba3bb277fc07112d6232277ec2db13d13bee47789cf04661d7277cc2dd1def224c4744ef5827a012c08a80f69de712e42754ef18e063b8a777c5831ddb130c4b0896b92d613aa775c4291b95235e46b88be9dd327a450b48d3827a03c407a817711a60282770c7030e02179c2f484bd00ce3b82773c1771dcb226447a4ee38b063b86275800712e13b7e25f85e69dbb224c4be4edb8d262a8a76cca6f0d2629b276bcae915ce1a4c5724ed58d262c72769c8f102ed3b4637186e50b0222d447a8177022a046c32485e9132226a2491c419124626f2767c8e716e13b365b888cb00e13b2e4a185389d933b241ac834f14853b26524835314cd3b1e50c8c4b1d8b2064761cec3068e0d4c5314ec394860cf452249bd877e26f2760cec11d862c2c3538afa9d871a5c34e8af89d832c9c584869316313afe170831a9d7b09043b84ebb8b2616742934eb988260f1423a4eb7849e31ba75acb23168e28f437286e302e23ace0b58eb18b6616b45ca4eaf810e0fe41854ead9d5a29141ae8a249d5b0d241a38a209d572a4c3c08a8e9d530d74009820a9d4f1ec40188ea589ae1caa751c2a5055206c2750c24f1cb61dba74fce5b0ed93a7601f85990eea26941284e9b944e3a245124e998b3a13e2746ce031d193a5e20c84271505380e4248e891c053a467488e95968a1e045994e939d122a5469a8a929d232d147458b329d1f2ed43c087149d1b2a746498a809d171bfc38a4a0394062cfc3c08b2c9d13109c4244e8795562a44170842707411b662d086d91d0b00ec3f64e838b421fb436bc03b0db51b4e36b803d0da539e640188050ed939de0b080ba986b13442904a1582c202fa504ca09148a0d045104a0986ae0cfc5124a038ef61e2c5954a019462026454549f9816a0cb24f8c08501cd))) (q (q (ReplayFast.packedGroup 6 0xb0443c8b369fff21e482190091ffe2122841cd5f1aea363a7ffc42908560b6c1a8902f1ffe249c7a98eb12103363c6ba86e2a0870b6c1a8902f162640fc6c7842b0852282c5028a0f124e23bc5f789bb1ea6410a011c02305b6046c08a82fd20ef0e9c0da823c9fff282c6c74eb593ae2ca2627c34d189d245e52b82c11d6a245c59d4923811e181248bc2db10de21ac48b8923158610641df834b057a11d44ab895512a6249c48d8bef05f237247a983a31092211c6218117036a051c34b87cf0f8e3e445b8492385b62c4c56390770d2e10641df8a171246246c4908b2d074208cc322822d167e14ac3d18772922f190c8408a19142e287c48d88a5122e41f45614d73816218946b94917924e0b6c5788ac708320efc1a58f9f08ea0be46e483a307423d4c1588047036a245c7ff50818c860b6c8408fb30d462b0c20c83bf06960af442384750f9e1f1c4ab8955124e246c7a982f91b920e8c1d08047022e06d45f05081958e106462c8fb4a0ff16d43fe4eb58ba63ad459d507b91de26ca82bc35119ee3d4c5c94eb58bca0b04437886b20ae3ad450c8a17143e249c452907b20e641f620c8f35877e3cd283dc91b05b62b1c20c83bf069611dc23a82f91b920e8c1d08f5302e60ac402381b500e62324489888b20f33d8411e4eb5a0f2106475a8848a0f341cc16050779626348c56350658832212282bc2c110de415c50f88a520ca2b0a83ac5910b99415e1a8886b10de41d416d8849108e310c34b86a3157a2c4c1df906520ae1f3c4ab88b5124e23ac67b82f900c203e283ac41920e721bc56150718f361c92160cb39058241be1a98a568583409c160506d8e5641ae4c08772a0d316cc37150678b6a3e2a772c6e50dc604f40bb85b31dc9419620c9063877e39d2798c34b1e610b061608b8116710b061608b1ca0c316c43be87f6a0bb08b41d04d09877a3422793c0f10c910b061608b389e2b248432742c19676295c16083531e4e3c54160905ca0bf05dc7fbc8b511e93c9e42484191fee3c9a82ec84908323c9e7938b36a027152c0074ff786a633844fa892519ee27f44dd90131fee212282dc1f506553fde214842b1fed3dfe6078fdc9e2b20644fa89fd124a26ec7bf8f14a0af0b6c1df8e750746415648d89549fab174c5874f75981e20fa78bcb7d107d0b061608ed18ba63ad62e88ec0987f174455d42c185822c725ffc2db05f20e8c1d08067028e30fa160c2db17fe0b044248845085610a420c8eb514be294452e8a4d149221cc52d8d350f9a41444a18cd91da13ad64248419085210ac75a8f169e2b2124214842b108a1f3445a88f508320b6c7ea8ed307920be2768ced1136e26d44c888c11242179c32284990ab214e2160c6970d461a845288b1715ce2c547ba90131e2a415416089fd085210644dd88b5157a23d4439817716263fb675886ea9fbb1e8c41f4fd582ee3ac43744fc5922a08f27bac6a10d463fb42148fd485830d4c78a89f5124a3f741604bff85b62ffc7e28849085610a420c8f7514be29745268a4906aa3384036887313ea27f452d892513763e6c17c86e3078e3ac27bac849083210a42158eb586a23ad457a8af315723384809887313ea27f45788925137633dc7fb4eb590921064214842b05b6415c5a68ac910e63ad40dd8f749d6b030475a89b71322339282cc1b505f5415e6708fed13fa26ec7de4fc59f8a295a808c7a30e553f167e28aec99ef0b6c1e48cf69f8b3f148084c4f85b6313a808c64316723f56036835105b633844fa89251faa0bea7e2c6a30d4210a47f6869d1f893fb6036835105b6338480989f517f6249417d81b51fd92ffe52b8bff1e2f2bb478b8b389f9f08b43b74f1790921064214842b20aa3c544fe89bb12392ffe34e8f851e2e1a745ff8c4b1e2a3f125ffc69d20ae255c49f86a10d46190c16d8fcf077e0d2c23a83a305622dc447380f91ffe2ffc7fd4fcf8d3a190c2ec8b0505830d4c7e782c09e2f3c5c808869d20af3f1482ac35310362ef47cd5011936e1a7482a80270bb22c141a99010a0270d4c8095055883210a434e86a10d4617645838abb10e622ec82a8b029ebf3ac47af50559d6223c47af425f879a20bc12f83a0a0a740e470342b38f9e0aca828c42b08522dc2795c2e11e55413e20c9048a09b2124214842b106220b43718fbd079a157c5ca504b971e003a824c3c5208f05d423b50458a5a1912769cfbd0dca22ec08d8ed2a0871a5c7de86e316e22e4c2ab8644a083409c58a503f8d2e40f66c7903b993621227a0cf410a7140e60a1804b01f140de2d484e70a0540d60a4813f019d40560a29014a0672f9417c5031887a01027cbc2db079639345058a05124e24ec7cb502f9c9a3184034502d8d421a8c16d83cb1b1e282c502892712762fbc17c83a30742211c0308c3ea0570d4c8135029941e26ec3724e8f8e9a3a3a813c81b204b401c4fa5023808a1812297c42908560b6c1e586a1108622fc5b8889317263e4429787870e0a1d6a810c5d315d9407e6c78a0b203b312c40d8b38a037174c5795011883210a42159010a03337247a981b51715405e0258604a023206c4fa89251ea62e4c5b886a12021405616d8f5305f2226402388eb01f1404650c89b711e640445b8501397ca3dfa808c58102ee1ba2807c13f0dc9403616d8a0b140a249c460893b0746) (ReplayFast.packedGroup 6 0x2eae78c9085200125ce8288b15132210a421582db0b4a1bf433586670062095c4a0855d0ea217b47d28707175525067fe8f188ea3239c16d80250aba17b40338f9101f206a41d3452d98c240ac20c8ac9084e2a5c1e582db17be0be40da805f1b1e281429686a7160a1744579852f128114b649d82db05f2017c7a984191592109c54b842908562c542e98af30a5e3e6c0338a3d03163dbc58286af20a2279c7c88705111d0bf61d08751108d01a648b82311e1201a47df903d205614b41a88a3d0c3e18ac5828af32012318421388451a6a1f3417e8d8f00ce282c775899c8a5b40ac1e582db18c22f7c17c81b50a5a189c30b862b15be2c1451e80130b621f342d584e7108a25cc28145b1885210ac82884af917e0f2c313862b15be28f4030905711261e442d884af105e36e47c54f09a146429485390271591250651e818b1edd01a648b8069207a1044213901f066a0d4c1a88b05152e3d5451e470989e2003a034c231122e3efc034835306a228f40c5903d18c201a41a98351147a0ce419a894115e6402416d88451a6a1f3417e805f00ce03b4775802109f6363c5058c8f1182182424e8f0885fb41441e582db05fa06d40df8d8f1416264446085ed09321c224a0c06906a60d4451e83350ba62c5480488451a6a1f344a0805f01ce023c30290071335250682883cb05b60bf40da81bf1b1e282c50288c111de1c2424f864480d33184034903d0a5b250480488450f9a2f7c0da8f5305b60f2c17c9051204a20645798f9b00ce3c644478d8f0a5a407650288ef0c8925068048940993f327c40c4941908a1f3469a842908562f7c0da8f5305b60f2c17c9051200e27d440c8af31f363e446c788ed91da2842034c5d300d2212480e8a1880d340242148bdf036a3d4c16d83cb05f217944eb88451a6a1f34034904120a2232c48a823d208a0e9c49f89411182231c384849f0c9d411607a80f100e501a642287cd1a6a10a42158bdf036a3d4c16d83cb05f201a403090bf1b1e281447788bf1e32411444950bf885210ac58a881920a227d448d8f909f7f40ac5a34f6f86d63dba48bc91714ad3d6615a8474922f3d6416d8231217e21ec4368b49159610641df834b122d33262e88afe91bf43045b8417b80da0d447cd905702f616c425d8cc911be3e2a462c06d1f7d1ace46286b2a1871c145b950c19fd2279a85fd0bf166e2b0c853c34b214d42fe7ac887b0461300e25e8c029b2f06fc6cb50bd8ef22cd285dcd3516693d667ac8a56a17326142db50b78d821af4020509f9a0231b469a4917922e427a85acda10fed42ce21490b18f9e211a614c7b7185142be25e8d00a15b0d4419c8a3d1aae2a5a854cfe913d1355e0c5861f1aad42863e38846a13b16dc83cc0291315400616d83c920013ec625f878d1f0d22e600388b89eb30b6c118909d214642a483c8fb1159210647ac4fb1903227fc4528fb1214142ae0a382c0a0f3428c16d8b47158e10641df881913ea27cc492891b17de3d4c67882f907460e846218847036a051c023829100722dc4447891920f142a685190a51586429e20c909f1e722122852cb47187a2b1a851c35306962b22850d09f15853d667ac83bf122f255c4aa8953124e246c5f78f531b920e8c48b83a0a13f0efc7ab4f5995920efc7ac509d90ea2cea84dc0611fd1413e1ab904ea1331e444165097879e20c284ac4c512ca22ca849c79321230ae43ff508f879a42363c9882e9b8b323c4c88dc50c09422e50c8a1d210f264464789bb0bd23c4430250778f1220ba823c35702ea11ea81fc4a30aca136a118c23114e940be20c9046a05b22944df50158b6615843fb4fc183663f02806c70511253fde0b986e489cb13943014fc5808a028a118c23116793ed67fb81789f5701bc25d8f189e6318e44d34f2f916e24641e582db1e5d30fe214842b20a23c648308f90846308c458e49179886211c0da814705220b065b887c71f8908c652b8917058230fc118903f079640f435186a11e623e166c78a0517de211c7afc2db140a24ec1d08291007222d448c88eb20193cc681e869d207e3e12769c7270e561cd426c4c6198c2363a118c3cb05b610ac214841904622ae46c78a0b140a283c4c8892717de26ec29785e91da61a5c34e8cd59f562af2297c35119a908c643c8f310d2e1a742978f850d2e1a747da82db0796363c5058a051276264435084290856414445f88e70bd2019c03780f9074e3d7c1188893118212642f34f5f9b1e10ac03786a1085222d447a8a0f137610647af4fb59f6a2c4a7c2cf8515cd3ffe63082f88a5f0b6c1a8902f0d2e0f2c6c78a0b141a281449389d312762f7c17c8f530a5d3cc67988d8f141e26ec5028bef141626445768ffd083210a4215891c9f2f417c3724f3187960b6c1a88d8f1416249c17c806d15d93cbe5ef901520ed30fe48b83cb05b617947ff8f310d2e1a8c34e9087205a30fc7cb8d8f14162814493893b05f23cbc1d14c3f869630fa816c2db06a240bc34b902ca10f106484350898e5e2f42798c5e51f6240fc4248f31210f174c55e4fff9da23ffa842c2030ff9410e15c87930ff114be03081b50a5d3ffe48b9009208621143e68849085210ac69a82c1122e174c7ff84610796363c5058a05141e249c49d89bb20a22454372802320bd3c26424842b1d123c247758608a087)) (q (ReplayFast.packedGroup 6 0x200c42a516786d602c462e5165854e07da8b1c2bd07aa384a8b0c475105e457e6118954a2bb32c44f04185830a1bf2143c293050d456e0d1819905ed0a1e1438474a2b30b944f451578dd615fc2dc515589622e2a8a9c3f1061d454625c85e6a29f2fbc64a514d857a41fa7a8c3d11ea1452e2748ba9975207aa8a4c3d105ee451e1308474a28b1f644445143849a0eea44ec89d12a94506150876ea27f241c0f5513d8556117289dc24d089a0eea89cc3d5083e0b6419b8a19143e44de4938933114a0bdc18d8201226940ee353903b19ad44d61ea8474a267094c1dc513185b20cdc20e809f06393e661e98f98a25f206c6248476a25b1abc273860299e70cdc2098cf2a257212462186b285830f541605129984a2d8a893c6931a8544961ea806d05f2249c891ca0b19ad350667286a71a8144863e888baa23f10bc18e814b109144763ca882ca237011c07b508d87b6423288cc42f012a0c7288bcd450c0d445634b884922271924208911181de0ed2887c3e1129322644a4510d892e14da807c69f201d442e04f860487bf22644a483dea2130fac1d9510787ca0eca7cfc4171f3d391e2158e46a20b0d5416051038f9a1abc426510188f6047423a50ffa1fa11dc08d85e8a1fb047c2f44d099a1211d287dc7cd0d42211287cc7c5109943de15a8e4b0ff105ee357817aa1eb0f2c50350f38faa20ba878c1c107a20bda877c42d1c96211a876c24d0edd43ae20f831aa1d3308c872882ca1cf1c442f550e597f627a438685e6a1c706fc69550e1811e059c07150df82ea11dc4ab8c4b1a3d437638087031115081e15e8206a1b7059c86cc8210df927be4f782f8a1af0af44d750d5837e0af47dd895708e9434e07680e921a3054c0c850cf82ea263c67250cd80de432e25f84b9171543264f38a04a18f350c5d38ce4a05b40b423b50c583823492860c7a70f4a00c285fc37f216b021418550ad8952164427c50ab8802100c01850a7941620ba6ebc06d1bad429625084f8a14727a44985085863a2eb65d68930a0af0ed413883baa0871fdc820cbed103140f61da83b905463952812c1d70e4d407e1ea834b037e3eea6dac41f05b236d45ba501b942e308c6d8500b8dfe1f1c38a90059a7e40064e389de9f7f0f640b7847c9f7727244938fab8e2e3e4640882f69097212c5098d3e9f0b112c1d94f6f8ab213027afc7a70f4a0c24186813100613d4e38182dd11812e260dc8b889e5f0f6c784c797105d3bae38182dd13d136e61b3832a99ab0f2c5fe4c9186ee31fa61fc159017130560a68b7098070c74149831e977b018416f82f897571c7c390857695bf106456184af10fa08c24d1c67b0cee00c24b9c1bf1805245e35588448ea31a9c57e452d8a622e52257c02314ad0b060368ce1177a0be20dac19b04b608f20bdc7cd09ce3242034d0b51419008e48b823100d212bc0bd80230369080e60a8a04836b06d41a5852e836b0f2c16d900b1b1e282c502892712762fbc5ef8f5307420e8c8598847036a42aa011c4af02f60b041e58d8f1416249c5028bef127628346d08a0f12e610a410187910f261dec29686ab20a23c6448a806f004603c4090452d92e6363c5058a0d1b42281449d8bef04061e4c3c88927108614b435787511755080e1e589271322210c3fb858120a225047099043040640045c949418aba179a3a8c42b085222fc16d83cb108641444c888c1128215743a885ed1f4a1c1c03388929283410c4a04751804e1d424b9c84308520f2c16d8d8f1416283450289271b4224ec5f78f9b17be0be47a981b500ce25cc3fb87910ef63c643558f2e92e72644214842b0b023f82296c87b08323352160c4af08320b042e989730d4e14b24b9c87b15790b0643d8ab882f712bc160817a85fb24fc50c82fc82f705ec1e582db1b1e282c502892712762fbc5ef82f91ea60e841d18847188606d40238147052222fc01c889312323eea30bc0cf0b63238c4d144af895e429c297c87b158514b62e8887b157512be160903c82f70d2c0bd42c1883205ee43d8ac680d3245c1e5823100d23efc81582c102f614b42578351147a187c3158b0515e61ac43578f848a5b40ac1e582db0d4e363c5828a0b0c3e185c4938a3d0a5e2bca257d02b02f60f2c16d8d8f14162814493893b17de25cc5ef82f9074642cc6218af3036a051c2578b7082f7210c0bd852d06a228f431a861f0c562b7c5828af30d5e363c5058a0d1322368482185e71f5617a20bdc419085210ac36f86ab0d4e414445d8b0511e2186c30f861715be28f45798c6102f514b642183cb05b6363c5058a0d140a249c6d0893b17be0be47a981b50a5a2bcc2978f9b147a18d430f8adf160a1abc61f452d8c2e16c43578b04858340ac348852d05820cd41a88339214628f454b8db90d4e2c148568f550162008421f843d0c2a13cc0204db9a0560f2c58a85d9160a1ac43578d8f140a2fbc4238f5f20350b062968fbf07960b6c6dc86ab0d5a363c5058a05124e24ec5f78bdf1ea60e848598847036a0b026dccfbf20562c546c78a05203625ce1e582db12762fbc1d190b31886051c802452da05610442138a970a5a0cd41a88a3d1b1e282c7aa8927160a1a9c7df902b06a228f46c78a05127628346d08a0b08322b240c588430d220f2c16d8b150bb22c14357901b13ce25cc3fb87910f26) (ReplayFast.packedGroup 6 0x2bb497aca7525e7339451b52f18b1e158c2e652ef83e60caa8bec06d069a45f2976c371077606bc0fb52eb845a1dd25d6cbad17614ba627c92e78a4a149c2b584dea5cb1ddc3b68a02a44b006c11550c58552010280fd01f14ad24f61ea893c95bf0bb456f402383fe008a805c779201512be42084ae9a9f0d646a747e98ba248923f3c78521891a263f3803f0fd11a16342802d0d1124f61ee893c95bf07fc56f50d586964352011c8410045335616d8cd4895f0bb425742c186b60b026dac3371b69438e1a990e2a3e31bfc8f85125869a44927a8c34b1ea13b8e24d8ee29de3127c7784e9d8b423a727b7c4971edd3f7e1508fdea35706b48d54c3f80b230fa971c5250b2214a2970cdbf1509463602c918ca5bf076c39552dd86e63cc296dc4ad0e594b664f98bef1a354b5e1b0844106554b562138ebea5a702d48c752d1801207446f452cf8d2e1b92966c3d51ae30cdc6b852cb894a174426c52c997024192963d20514394b1662a9198a5871a5c37152c180c20bea95fd15d0fed4af6009835704154aee255854ca573112c19552b781620d9419752b59bd2486c004918ea10f282c8438a0ea03349142589018a5670f2c4f752b180da0cec17c52af878a435a956c08525570dec18652a98d261912953ca0b18963382952c3d51b0d4a8e1e5882ea543075c1ba8308a53f107c8e4529d98462dd294dc3c5244e457c86b5299835a077294bc3f1107d25264a483e2a52b093c3b75293810a0c3a948c3d5203e429a947cbfb0bcd4a360f8832aa517205c6a2916e9a2b104c68a528986f618bc0428e64972300540338b90a50f1d042945285895213e2941c009035637a218fc2d9063d4a064908644a4ff12f465a527d87ae20ba4edc70303321c5a3ebc9db0fad49ee37f87791a593c261e68f08a4f306cc69652778bfa175426d4e6785b2399a93acd81108d49ce009835702ea0af42da86e9136e26e448789751b42082c7c587131a1d49c6132826b08f949be2af86eaa4db1a8c935c423109149a65c988ab002d499e02282f8a4cb07840d8526386e602ea930c7810dfe341438b83bd24bf06cc184525d8356077292dc359103149663c788aea4af267450c4e6b8f8e39ac69f5255993a494a0efc22b045206ac0ef52538d2e324a928c1fd0441493e3158d82a49b0024085524b909249260a48604a48f0f6441852458976179a921c373105146f615a91bca48314ac3bb876ca47f43a4261523d811e30ba90fc34100da0f5416c8bad243d48ee3e7842d108d48e61eb8793140d48de03682fea46b025c35886049ff316347fc4c3999162fbc61c523383a20c3a644c01306ae3222918c4950c0d48be50c8a17132248b661185e7245720b4655c4ad195548a60368cdb99b6335a913c3c5105d48962ee8089061d488e2bf858d0fed48863e38d98a1cf439c6b0521f883e2ec290ec2bd08f9486e18680531bd148660b586e4a42f099423a52158666084c1965213902e2efc38c521182120ee265bccb70bd1483e3c08716a0f341e42dc4cb58f1632d2906c77b1b79482e611882ca413457c23b520782ea364a800c5b5097a1fdc8008714a40b26ec6af520393d224c45d8505985ba4162900c42d0f9e21328ffcbef186d47f607680eb00a602fa8fdc71910220bea8fcc527214a14a28fbc43523ea04945bd51f586c20c2a8f9c3f1076547c63bc875aa31f463c1975055801602224d7c41305c226bc82a83a0a3df093c3b951e7861a0c2409891e6a3db0c248f5c3ed07de00c28f4c30d06121c9c39481310ae6479e13f803093b7226c4ed51e58d3a2114301858b09d5478e14490b0a3c320b44188791079e22ba8efc37d06fe00728eec01d0a45476e4638a1ca3b315d409a8030a3af248432286491092161c0a28047022e0a5c45a88bf16e223ac4498fe901ee0b9c4f4493d87960f6c218893d115d16a67ae86e30dca16a408e8b94a3ab211c621814105162dc28e9c02913aa1e62387c70f1f21474640c8bbf1a01473e03f8087021947360378ff718f217a24a6c539129a23aa8e5c05b1ced472616c83370635471e2d99198a38b0cac197815f017542b629490ad0a49470e02b808aa3832bfc18e8099146d46fe18680571bd146f615d8b94a377125430151b98ae6136a8dbc6a7108946d62b2854ca36709dc16a51b186b6437a8d7c127021546b634b8fd8a35709bc12851a9897a367a8d3c7c9117d46963538da8a34704a408651a1867a0b6460b4c158afe30528cfc30b061e0df40ee519d834207aa8cdc6b1084621328ccc69d0dc52e2625f84b91711162630385890c092e2e0de81b71715465e2f581bf232a12e417d82ff10220b7c87e8717112609ac459519583720b7417d519386d20cc28c8c0990195463e8b2832c92e701b44b94c61816e0cb25efcc6117bd46360ac80ba980b1a9c69a4973897a30144b9518b87a2070417f4e538d26180a642ce530a4110ce6428432a313025c8c4414f81e6105c0a751898d5218128c3c6ad1091461605b8332a28307dc154914092e706fc4b9881117b912ce25987010e31460e2d28522a3030abc23a517f8d4e18128bec175019545ee3e2876ea2f30ad475851778dca35d466b517588220cb28b9c423172945c63538848a2df1a4c302516d8fc61b2c42a4141827e0504424516b857a20646248474a2d3)))) (q (q (q (ReplayFast.packedGroup 6 0x484aa0ec98d13262fbc5d988491d214d1e6cf920d1681312601f800d08961b2c6a38c49268e1cd4390873703f6174c0d884d90762159433253478ba600343658d47087612b426f840909ba15ac8f794270a261764a0e8b3b14061f14a128b3715da2b0c58e8b35268e2ca2a12cae5160648345804d479a8e14ec9be4d478cca0eb441f4c498ba6509439086cb0876112c01f841110a222242ec942b0a26144439c84d30dfa07ec0b381b10756090c018812b03120c3c6248b3b16723b2440c89fd13fe238445293e515722aec5148a8300da4642624ca6314ce288c53d8a7914860d1c15e847b1892351aa15c00d09b215942b584f70b4550a649889f5102e2a5c51e8e6716095096365800d10a25094a13c5d309be13742b585090b4550962e98408a84714ec00685d309be1cd49be8880a8430fd4018541f8d76055437e541d85562f1437e815510a20104344854923dd506e0808131077150662af936ea82f09ac5ca54158aea1db2a09c0310a863a7aa08c76f0f3e396c993d1eb264d503e0af815907755036153845ca817056402c80be881b00b4017840c994703b473d802082d7328c40d414b82d61b940a580cea51f12f49474f678eee2ccc20484df0eda15ac5a285270ef23d9aa04c03117b235b2a03c03b007a1faaa02c73326ad500e17489e6a803072c5e753ff86b20af482053fd83a60c42820d0411a1d3c2e0788f0a9eaf0d647ab53fb8812148a362c4530d8a21529fcc77b22c540166cb877920094fde47683a2a7eb041c02053f391ca03da9f8c3cb1c814fbe0f98332a7db114c02053eb83e60cc29f4c2c704414f9e0368a9d19aa2b2a8c2c45323094f961ea8476a7c70dbc01080e4a7c305d459353df886a0ed25e2c5a102c62f1215bd147056e082a7f8c16f1fe14f761168b98a06310fc81853db91fe22ca9ecc54b2675245648a83b2a7af0af470953d5825a0632052c04501494f4e1e18eb0988f311c9ce4c21878a41246108954a7a308a4113827505a94f3e3f18854a79b0d8c97753cb805a04ac2e586fca7932b5c5708d0515b54f1e6f48089005607729e2c27505a54f0e0e8830ca783114419553bf804218ec07453bd83b2479c39546f9804203a407186f90c75240e2258854851b0664146825b120544863e99120a7770dac62e5117a22e205a6b6c0810615118e34e93bb1062118c40d89f313fa2fbc4dd8d6d18b1118e34e846308de364c62c53bb8d3a282c5028a0f18962fbc4dd881b18b211ac37253b98c6a4adc0588f551d0232bc629420187aa0a1c23a82f722920804481c1eb120607129dbc775134a3f7a9dac5e1001d4ece1b9837100394ec61f98e56a75f1d04316837110514eb61b191e6a7574eac514834314494eae1ad834915054ea651c835b15894e9e8e281f1001d4e961de83bf18b62aaa9d1c1b106124e861388254a73f072c394539d857a411a9cdc1c906114e666af8ad0a72f074439543959432285c45e88c1072a1d729cac9f513e6308c5f790b3272a4e5c3e68916a72f10ac9c9d08f27254e564f98bef216627d4611908f1092310c3569393917647829c8c01d0a414e3e125804097cb0d3c5f28cf0a71b0734200830ea71707c43a54ea5a71610042018ea4a7170c3c9c185f7185220fa9c4c6c500814e1e3e98b94a70b0ee40ad810ca707021c187538187d20f9c018537f8e56135c2fa937d907e4dee1fa83f300613a960188c291d493a1601e8e84a6f32f343b78b9d04fe15a43e14d6b861235ac18753778dfe34143c08bc6a6eb10d41955373908e310c11c521784d6485a8a3c267228d079619f82e303ca43aa9b8c10d0062056c1f9824307654dbe13583dea6db0ee41d991a382b6468a9b5c2b505221fea338c6710cda00c29b4c5d50bae4d9e18681c9001d4d9609690b4a41f1bfc907536387764d86093810ca6bf0dbc7aa4bbd869a2ef29aec27d061d4d6e4478b9305ba3d429accdf90f814d5e0eb90250e5215cc8f353559696107c5635353868633a205cc5dd01714d4613d813508154d3e8af9226a69b02041bb830aa697205c4fe89bb13e62fbc4fa8c230d3a346472686e519b23ef44248141052e417a9a4c6e31fee41e29a3c065105a05b434f9028a68b2df43b753438d22357a9a0c1d706194cfe3bd80691b214cf622683b3054a215272fc1631cbd4cee3b9876d054a094299cc8cb11a94cde1518250a66b09f401853338b2e129c2a65331801a151c129532f816a0cca996c00b01754bf60ac92fca65704ac0c653298ef629da993c10107714c96123876ea6470d24531532197de45c2481c90311f537562298dd4a63f0f5c98ec2bb08e925fe45788b3117623fc4bf90f6a23719343228147223537462228dd0a6370e1c7325319814e003a98bc23114c92f564168c9b19252f260f98cce922b08b43ae41219b32326c913406599be28344e98bcb179228144778da11416272450787810dfe32d468387170fee1fe425c819b04b616b41428eb116e224544a1888f17aa14dc07a80651e4e0f3c3708120a62b09ec1d953138d6e0102988d227261f326c832530d97de23bc42488450c8a0a5c2c38238a6170b849835309866e342a983d0c910594c1655481bf148d4c0e19b834b14894c06015868ea5ff2abc3c58aa8a5fb016408552fb8682104c82452f98f1629cc66b8ac0a5ef) (ReplayFast.packedGroup 6 0x58c020824918a62e6274ad3ab10312e668f78b991d294fc619a8308a74347bc3328107076201046298437089a06c40d98e950e821cec995d00b167910fe20693a10a22142428b8513095a4fc4390873909a61cd4398932b1b9a5074020941f02c65074020815b02aa057c208861528521fb43b78245006210fc22b944d21be28644c88c4b28c608c47628ab0a8c72f641848137066a017c40f85eb15e510fe21f8886a8535074020815502be10446ea844503f606c41228031111220fc855813114ea0394a148bfb28c62bcc67a8a3ca83b0aac151876ea7e310349d0800d095a137c2049347005a4cac0d980090082042c15586650eda1a449f885d90db6507439d887b08ae21b4a218411087a2cf44248a19142e2724611871915522cac5988ac1165a0f1472054658e3227145d98bef141a42ec5a88cdf168950760d98e94a7e3002408588530cc94e8600684dd09b21c842b2932ba6564d1e0b1815b0cc94cae0208c53054606c296cc1cd00613126092810a881b174c624803f007a003420884ad283a1c84206853b0a92163c2cc8ed309b2144c28b87390e624cac22d85d91eea4b6424286fca65710442ec93470dfa216c434816708aa4e84995946516762ce4764881713ea27fc61188a527e22a749f28a64a7e351bc56293f114cd51be1e2912ea8db295c5558ac31e6a29d2a32caaf16922b1c1e29464a6570c24187836526554e8622a93a1025a06c40c68329064603a4a35c05f28d32bb465c8b38a8cb2d1c52d8ac706b244ba9a3c00908224d1c41f90ab10ba11549d081b106520c8ca33946515e6518ea318f6ca8cf03a4075812b01195196a318f6d15622b245918a3d189e29eaa31c9ff28c32294a2dcb1d15562b0c53a9063146d4d1e22f81fb167611540d8825504e2120424291fd0612508c40b89f517f651649a38aeca8b32bc453c86c799ea28ea22fc44111111036a0e8721189200fc01e800d001212b4a2c845f08b61b1c769836d005a042c33286910d6e21bc39b840d0612514e1188aaa881b104420693c300be2cf44248a19132251462f58aec8d8f3124a0e803d007e516422f845b0e421044256945128a61b1c35b85a10eda516c2698f7525b1517e5ec945d86c20c22a2dc00d09b24e2ca2d54538e4200f40068009095a1764332810b005a0494093812309b20c3c28985110dfa20fca29545b836200bc12a5451807a3124a2c941d001a002420884ad0e621364016810b28a15166a0e8721189200fc01e800d0012104425686cb28ae042c016802b024a049c091883f1da6136418785130a2e142428887390e621bf42d187e304aa06c40fd8329064611040759459169a2d245928a5f159628fc7648c46a8b3508c7b6944f93ea2fec97b541d989200fc01e800d0012104425684df08121374016810b28ae116ca27873b0cca1a4436386b70b421db4a21886f18da280ca0e544f989200fc01e84090012003426f802d0216515c22d8411095a513c33286c70d6e16843b692d908fe20faa2bc6cb0cc9513e2048411095a513ca28c6650d225144a264c498ba63122a2ac377216951263c090e2a85727cca13cbef21bf3d9c4244e95a8862ca49098b38989331240068e950e761cbc26e4e95989200fc01e800d001210442568e950e621c8439984d9005a509ca1586910d8e1adca24929710e620fc046845d077a0eac0d8832906461be4a288b4f159a2c9c5208ec921bd512601f8009110610d40fd81b107565124a29d44b289b2d3c6cf8af6a857312474a87310bb2200ca1554278e621b2c3ef85d928553a56624800d095a137c20484dd005a00bc8f7873f289e509c35b865f1d2a07840d6929707720f944414e958d2200fc0048411289a20fca248e94a89b1a44a218411075606c40fd843511064a5ca269451987650c2a26d44d14fd509e0068c490812200ca13544ba8962ceaa27c6cb0fbe509aa26cb4f14c22ccc0df92129d2b510c59d8e95109228644e48c4b102e2d047478b2ea8972c7459c8aed14ea4d2e57f846326953a565a78a6116663a548718a7ea89300fc01e8309061e0224648836508b931262e98c48a88f0df49cd544186fa0c22a1dcf67167950cea198afc9ecf2c7434e8afe9a8f2d2c581869d164131266a38c491ece1cd4a1d86b72881511659e8ac3163a2bfc52b8b35146e346c79c939ca8831a442088b37167a212450e89bb163a357c79950d583f606c27b3cd471892003420884ad09be102426e856b23de144c28b85090e821a24a1e86c70d6e510ca208c6d10de4a5c41f83bd1ece402e59b8b291586295c8058b349ecf13745a58a6116663d9c53f90d5159931b65a48b51160e2d0c5988b250ef21c546368d1aa883510c3489440a8872ed4594544194061044a0ed41d2886212450c943f93921c545944d478ba6312420884ad1a8e1b1c2cc86b723de50d496c5423a8822d1a6a3cc49082212b46a385d92876144c2848511287a1524a1192d9a87e2d245a88b4d160e2d0c59292d9102d50fea12943f2882205c4fa89f317f62fbca218c591639510e2f38af6a8832d049068af2a87f2bc46cf8b46a87b47bc34485a2a8771764624800d09b250ac2b291ef0d11508e37e8485284550e6582869d164550de1658280a86b20fc1f58886a8671a7458d5431902e2ce2a17c309061e0dec044542d8dfe)) (q (ReplayFast.packedGroup 6 0x1784ad79547aa8e264450595a6ab5f00b4ad688630a1156b6187830906fe0222987d30f185956ae6168c9b1b3156a640b89f51846569ead18b3aa8a3205c4fa8bfb28a156966cf8ab8ab47553c41855a1906220b46f2877b155e30b4563559f99d62ceaacecac315563d9c832559b895e56666cc8a66ab2f17fc66454979eaa4ad256fcb3d15be525aacac32b01aa0ccaac9c5e715dd5646ab58848aae31dec3fc55199c0a54644234e939d2655c45565577963a21145bc9576ab1f2aac5bc8a90ab1b53f4626558b94761dec51c5589a9fa561e40b89f317de55ac42355858bc25572ac1caaf095e29e2ac0caad095e29da02cc059001d4ca69948a78aaff3d9ca945505aa0a3f6e7ed8ab4aafb205c4f98bef2a5155eea7e8a91102e27cc5f7957996f22aaaab9c1612ae555de34e8a88aaeb107c54e5439a8722d3aab9c1590cc955c669a8aae858b0d64606424184820b14140556f883255b6553869d1545518ea31956b958655a620c8aaaaacf0d8c184549ba9261364a4d876d0ee654bc0168009021600f43f655658ee64cec0d78cceaac72bfc6a18a36aac32c046a18a38aabf441451b555d8082552c007551d90aa547433242658ffa09943fb555b945a29347a68ab8874f2b0c90e8a56847b0e9c1d1828f047955665278b03243a2aea3b5c76b048a199407e8030aaaf179c55055559b1e2a8aaa9c5e714d555462e994b4aa9f52bc53a83d515395536a8b8ba2aa9707d41995423a966508aaa4c9f517f6551e2f38aecaa8b3a8c5d15543902e55066a28604aa7f01b465c553da89e2ce29edd3db038554ee5638413152954cea998a86a09f413c52a5509aa122a42a9bd53715622d3c5828a97159228f41708d94aa6f54dca9cc9f31d2954de5f78c8b2912380c58495359536350c5205489a9122a02a99c413157154c635d95208217042c9c785a10cc954be3b682a50ee554b619e8355144954ae59e95299556549e7448a909d7b1f9475e552583de06c2a91c78b166d548633286fd02a2042aa3dc04103e60cac199836f28f52d865b08aacaa3f074c184551d8b363732989c6bb2625546e48d839eaa332a7420f8a80aa2f4e3c3b7410582b2041419981af001d545634e8c4c98933124187551386660cac1b291caaa232c0458f950718b1543e195800f03ea0102a86c427150d2d862138a9296ab2d545b08a62aa172cec7478b34aa130b844f44eab951e2a4c7558e8a95bf295c5558adf14e9541e55684191589541674b8aaaaa0719bc6654fc9902e3f241d3550188262b02a7fcab3164a2b2c53e9063147d53eea7d94fd966e1f1c59a54fb908e286c6d094f98ffa2cdaa7bc379061553d635b85a2a9e711242238040a9e321442d154ef8ef62b1a899c447226552a6a5494ef15d62bc46808aeea9df52a4a558d9f168234045a354ed848e1dca7d6cfad15f94e1e3c39386a9d72c1c53e8a991cce28faa74d4750771539ea0e824729cb1dbc3b985490fd9538e8f7800ea9c3093c00754df95261dec54a54dd98465324a6dccd71585536612386570ee5535e121800ea89f513c40b548da91a2c22476d4af11d953563b98245001d534e5938af714fe2b348678a40a58f4b1c42454d18cd600c2a67cb35299b20b43bd8b36881b177c20654cb9b1e532653c8d9114ed531e187830906ca0222a62c2db2209530e40c89f51846353459d54b9826652e2a60c363061910362e9840ca96f29d459b8d8f1b222ab2a53caa30132289a206d4a70e4252dc20654bf97b20c22a5ec1b1001d52ee5508af7095e29aaa5cc135061d52de2b88ed3296b12b459c94b39b3e2bb2623c35b188d52c61b2830c91db363c47683a0a95f0f2c1e28a66a95b2aa46168ac0a94f174ca534cff887e20b467f8a0b12aa272438a8aa9151e2b0459692af14a9529ea53840ca9572bac6cf8b2ea95327345d98c0713f6205c2f38af2a94f177c66554a59fba0fcc1fa83ab006215943b954a38996003aa50d1eb061d527e54a8a5b158e44e453c549d8e761fb2a4dd49309b200bc99d5499899a4ed2100d15b0401525e59c881713ea312c6118b3d14ea2cd459d8aab05b60f2c17e92a2a92b521c59e4ff39fe629faa49c56509461362a48d45f06c215941868c490cc9374e6e98a74a91f2acc5a884af14f9523655184af14d9522e5a2877b169552265518d43144d354e16d8d52a90f29d42578aaaa90b08c455a5483807e1152a40c4a3001d4c169828a64a8ff014c007547d80fe003a05ac0b5001d2e665cc9064a8f7016405d5479a44e2aaaa3bc37b061551d6084800e96c32d8454b833715912d865aa8b60a8e72ae41a18a8698db2cc45a186ff18d951c65998b451a022d2a206c40d1745312602a8c4899ff271c67f5423a8462d3267fcc2319fe280c4164cff96622d0c67f8b48a8df280c41754639702437aa26ce9116a11386288856b09c150a63488fd88a1300b4017840a8943142425084dca83f2b041ea8a72a09f0af45604b999e72413a21fca03283e2cc2206c5d3081a003421f8b990e422f049d08041020e058c3328dcd0a86093c26c876f0e621fb29d0c2a724cb09240d84b99887e10340068411095a137c20484dd005e47bc9d081630082314c124844d17321d0439d9429252e4992a14c69128862cf459488491432272438a8a03283f2d0c3bc8b489733) (ReplayFast.packedGroup 6 0x577656483d514f54bf66cc8aaa881b10342ef92fc9fb7518c59e468f9d2e3f6a206c7210ba6042c2b895e5081a042c3478b9f2bab196482b542395d216d4567468fabba174c0858571081a12b4a1195e92baa1a3aaf4c66b2bb200c2af3ccd7299157962ef8ed2abc7308caf0cd911669577e8f595acabab0404aea55dd8ba6042c2b887310bbe1362aedca7719ae2b12aecd4ed0cb6415aaebc3670615575609a83b4aba74e041db5485949a2bbc5758ab9200a29aaa26d44d290957464118490a937526c372410b8bbe042aa1fd443287d573e3bd8b34a35f0d8c1854c49a35e3122ae6c347150d5406a808aa8ab971de437f87c72001572653581bf149936a66d48816ab8f30ec40c55c597de570ea6b8848ab832124acf8d3526a956f654b841f159156de5608c93151d2d7e5af8343068e2922acfcac519262a4aac9ca7916062bc454a90c7147555460df8a56a657205c4fa8c23265551665948781166936a6a7e8da89d5707c4195821b036131b6a7e884496db2d045a68b6d165d273640c89f317de2cf4a7e952089b72a4c20f8ac48943090c0d8410b8216174c2f0959f0812538cacf85d309be136caa884dd0e821cec28b8513005a10242f085d9081a2734250886f104621b4ae0808d032203b4ae144e19b2e2912250c4ad0bb2174caa8959f09ba1cec4e6945918da1784007843f09b6137c017874103c200b404685170a26128420484e10216103441188851d56041c1da8665077a1a4459e882f295753f46be4eab8bb2510c2f085d32b7a0ef4245882f01da282c05d89c9132223041968eab05b2554aa2cc9cd0bc2567c2e9955109ba1cec00784df005e136c3a081e1005a128420484e102161034a5a95b72b792736aa885d32b3e137439d85170a26137c017802d0216136c20684ad2956215c43094430ba61784046843f1046218c2078b2903220ecc1da871501da08b432f89c5139a21544e78c070f8a564c5e59458ab3f174caa885e102161cd4a4994e32aa2174c3908ed3005a176439a94930e6e1cbc2f084db081a567c43788571042208c436808d00425714ae0d57328ce5702ae2c1911946570e05d95c1865a56fe59e8b3729ae5112acfd59f2aa156f61da8e310cbe50f493255b790f6103aacfc5d3095a2cec59a872f2b052f1e3bd8bc71c81560e576920d166d55e61ea8ac29877535c61d5355a6aa2a52a98cbef2a43535c423551d917a1d72a85c3d51c81535e561841f1521526e561921d82ea28da747cb3f158a487452c4e25849e0eea5d9d1eb1c4a528226dc5d309b5272e1f2945489b7042c20684db0ae2332c66691eb076a04244e544db8216103426d85e1252e12b4a4d84df09ba00b4747873b001e47bca6b83bd288610fc594871517662834a378b3aa9af0ecc0d695aca957041c366951c9d1f526c085840d09b652aa5b6cb6d1d1d52ae2f0800f252e47bc25694d72955540e68c8b00a9af2ce440b89f5138e542aa5ac1070d761992a4ec1c91745526e085840d09b652d43979297095a520459d949795da2cdc9068b34a9232cf4a7e8b3515225244423841f1585524650b8c231676390459b5265a4ca0102a40c5e129c5504e3ec9412a0171db4a9787ec9d070ef4acf8b3893971c8426991eb29420ecc1da94d716a5136e2b2840923d61c841d983b5294204245a982432901042eaa889cb25fa3a0ca81883f10da21bc0858def09b61d04a29410b8ba63a0c97e95032aa220fc20190ab0aca1004437886b139612b426e8741167a042c80554659fce2bfaa26c2312b02560c5548a4714ca2a743e39004a84b55cc05d46d7807e1b5a995cb291a0a2cd2741c5d31d05042ea97876d26761dcc2f0949d007a042a741ce832aa24bf426e87410e7656f2741d55125fa13743a0873b0a2e144c26f8ccb13961034a1284ad005e10249958e8306f22cf4a268309036607740d685d90ee62aaca21843f16523d9c4f6946505c22a52a26c3bd289a10fc59d94fd105e282c50289c917de55e4755544d86f254bc3b985d90bc246acadb8de89d070de420484ad185e36e4ab9925d2922525c18486911d060ef43b68c6d166e51bc5058a0513922fbc85d944ca65700bc01685092b6607740d6877326555096aa892fd09ba1d0439d851309c2272c206887b1996102426f802f005a142416b95b303ba06b40d580090ee654c4a9086890d6e0ab402052fd8ba65094aa887350e6e1cbc39089cb081a12b47698ccd292600b4017886f293620fc41183bd080a0c3402f92fd167a2aaca7e8e05143e229459b8a571586435c54852fd985e4bf43328691167a53f45768845143226442f555bd93965252a12c5d3284956ee52b95b99a7e2b0aa12d5510e6a1cbc39089cb081a3b4c666949b284956d6ab58b3ca84b00b439a8ccd0e6e1cbc39095b5292a1cd4a49873700421cbc39083792b660c342ec85e10112509441095b786f2122c8fe957301d550962568c2f1d02023ca488691167a2cec59b942524ae42eaadac02d0e6e1cbc28494952b671784ad649cb9396215caa855b19652295c56189bd14e9272e2e989caab5f2aacad3cac32a8f104c54849cb881a554425695a709be1374204873b0e82218c4e5954699ff36ecad149cb805e1784ad781b303ba06b40d58773288636e467f8b3113962bd2ad3d55110c612b4aa887211da6))) (q (q (ReplayFast.packedGroup 6 0x2b0c40c89f317de27d449289c71fde1f44b18884908463c6c03783d305fd58c63e8881913fe22944fa8bfb138e210cb1890ff1e3558c635196309fdf2b0c40c89f317de27d44928bfb189a211c0a684211fdd58ce0a8812303193fbe7f786a12c6321c458e4fef972a3fbc16e8f98a8932cec12f8b352886295c53a94491651512e0df920e872b285c1ca944aac5f16d456c562da0620cb2b13d3ad0a12559aacdc8192af70d641ad8a20a54727cc5f792fc99631f549514bab970256f212fc25f16791986658959a84bf2ce4b0c825f17561e8c39581b30cc255ec0eb81cb03aa4cec5cf85431eea587653a8ac3069e20644fa892519e22aaaabdd61904be2eac3d1872b2c3a1984abd962f07f6566e0ec8b9f1fb955ee3d19627196226043b78f6d0f8a27cc5f7959b155532c613d87a303a242ac2a1933a97572ce4abd825f175632c41b083fb06121c7cb14c1d9173e20fa5d5d57b2c3a097cb168cb110ea1ce4a7e8bab0eee205c4fd8da115b22cdc6888b1c9be32cfc58f8f430fed2eaeb0c8bab107e37c4108872a97572eac5cf4cb199622864b144cc3989629d46618ac2ab33566453256298cc25874b14562dac3a198412f962d2c5f21d4a29562d9eda58ae4f98bef2c5355acade557baaf62ce2b13c83f2c4b19a44435623981a3a4ab10caaf16f22a52abdd61d0cc255eab0fc03d0d76373a330c25f0cc230a41fa81012c3a1e8c59c8b812b7a10441da561d9672097c3d6866110e221cc3998aab14ae2b0c61e961b8bb23d9a12fc25f16794f5e1e293d684bf097c59c56178152003aa72c7772bed2dbe59b95cf16dd097e12f961929ca205a7afc71f1ebd539659d89f5184657dca0dc77710592b7e8a08adf03ea539212fd41b04be521c55588172c3227d46118a7516764a8c3bb85df270f1cac5a7c1cb2769097eb0c8b4f04be1e6cafb4b4f969e2ce28bdc93f14320e84423822d22f52d3ea0d8aab102e27d46118b3b1b1e29d256fc1af22810bf61a9835d1445097e59e8b3b15be506c399825f1672205c55589ff114a27cc5f789f518462cd417e8831077a581c18442fd866a0d841b28ac32ad628dc6cc83c5244e11dc0b7921718864e1a12fcb39102e27d46258c2315562cd454882e1084e097c17e882e84bf27cc5f78a9105c2295c1a38b8713ea246c611842704be0f3cb0b8b4eac331c740855617966a2a443c382e1223e2de489088ae95bf506c3998adeac2b4e049ef56138cca1da41dc561198da2cf2a9ed53d142d583e40c8bf12b79576640f89f317de2cf4aded4fd108d54f66119481905e2ceaa1ec33306560daca12541b96722cec33093f58eee2762741ca1718462cec71fca7516ea2b0a5a7c9f51846202e4168b3a8df356f45a746719c7e335a1c5c10b0e56581c085872b0ce21cc4399866113023a0c0ed80091016219caf6810128360eec225844f0ba60e2c2ec80bf0df254f2405c10b0772202c08080310cc615da741c1cf174536be5e083b28ce31984085872b0ce207640e88e831b5d19c643388650e6626049fa86711ce619641dc53f590ca174c9804daf8cb257ea406c981076519860858661101a1cac5f98daf0bbe4fd45cf8fdd07ea00c42a19480a7eb09eca7395d91fb936be399880313021dba406cb3d1672042c395943d0cc2042c3958bf3101a53f4344874b1302583c0e781ab173e50d441f887507ea3b2416b80311032170c4f9857717de14ec6d793f4a85710e421b8040901b2cf459c8733021619843958bf3130221c44399611039e06ac5cf883f1016200c40683f5006215dc29d93f508221764a158f6ca7eb0eec15693f4ac231ccc330810b2c1f1cac5f9898103b609ec9088ba097e74a5c0ec8b9e8cc319845f985df0bc2538c2a486631746093c712876f283a1fb2affd1ef049e06c42a4876f05521fb2330c661167957ce64e88468cc357fc33054f98d2236a2330c6612bde50f60e58ba29d8f042c5d5c1d50e5519865f98ec702162eac39589812c1e1a44395898118da286c6d08ec729fa1a24af981db03560eec1d981010caa1984af693810aee16942c98041055a0abca7c4bab97e63b1c0858bab020e1cac4c083ba9d8f53f47638b38975757bc5f995f313020ecc1dd81272bda00c40ed81ab13021d2c3448bab008212241564bab821616ec29d943d0ce22eaaaf9c98129fa09ec59c8ec7076557be085872aa897308c720543d8b7614ec2bb943d29a213cca254ec7882257bc42384351d8d2fce5f98b3c89bf260426f81daa1db0ddca044bf39672042cafb95f321da582c399810b102e1cac4c0876f0f8a2fcc20880412c1f041c1dd50ed8fba43b2b06d41d1c71534633394d0a62b4c540ed560b8a921f6c3b6560590fa2b0ab01c3db20ed57e61ed8830abe7174cafc95f30bb2580cb02560985420cc2b03c1d117455816a258b3cac072ce440b89f518462fec176846107222cec59a8aed105a20c43c39601a1fa4dba2a2c54500814c060179300abff042cafbc5e12bed57f6a5c94c6abf70ed41dc82a304a557e643e95f38bc21ccc08595f32bef1cac2ef95f583a2003aaf9cb392bdf3db462595eeabe330e45ca55ef958629d48918b3aa70f05049c355ed84f6103aaf5c8192bd327d45fd95e58bd22bb226fc27b076d10368d08a908217042c2b885d3081a177c26f4b6d96da) (ReplayFast.packedGroup 6 0x410c6958c4d13ea15742bf81b9117a47c44f4910d092e0b7c76e4f758216146492f968b04be031c3a18a75146e0d5440c89f52a6e571c7ba854326253dd67ba8886ab8f24945fd96930ba62bb467a937d15560b6c77e87111ac154de51b866f19b22bb2989d6450b76402a908ca6506aa289a642c2472421146628c8b388d6b0a840d781fc8a33097c06387450e865a2c35a88750a321764491cf671b51146643a8b1d166e0e0423080c109f6248c28c862f0a26188c40b8aed1ece2bfc4fa89f313fa2fec5f78c8b13761814989808f190a2df40c38e3300be32e425c90fb21be21148f281492a6d3216b228f74924721d458e8381003617647b38aff102e27cc4fe8c8b137632140858b7d030e248a642c605011e180c07584e302ce3212989c66f173e2bb412b869d1fce17a4372811b1dc91ad659c80c70d6a53f492f95c7018e097c3a184fb24be1ad4a218b3729fa190c36f8ac314ea2cd41a787792625571e5618a75069e586c6265313a3a220648218c4d13ea15742bf88bd0b6e1d6c4c2897922193f4e0f882208d6b2ce406388870d6a0ef492f968b0c864c4c5ce8fd2a627097c06387430d6a0ef4989925f2d16190c085969326f63f4e2e98ac314ea2bb4ab58aab069e0b6c40c903313ea27cc037892512362fbc6cc884918862ffa35ac0c7110e4c4c92f968b04be031c3a187451e2e062441f86b5158629d4ab58aab069e0efc16d8819206627d402f891b1fa604da35ac189005a18d400d81012c261a4435a86b70d765a5419a836f2b8d5a568fe8041088e0a52b12ccc3143152765619449869e29d2989c0c72c4a5a2a8bdc419077e0b6c8bd525f96725a2c12f80c70e8a4c4c1fd837524be510ca4e969aa4bf5a2c98983fb10ea097c063874506ea1d0c27d9449293a20fc3bb85d924be205c4f98c8b17de34b43808b37163a3d9c57f8a3721f621148f292352a6f1f3c5f3549d86ea0feca8f8b9ea8930fec00d969107f619cc5cf883903a60b2cb3b824128be071c0fe5313818e221c2e9968b0cd2176412f80c70e861d14a24881713e62fbc98994fd293a0fc4a8c8363274d5276a7e9443102e27cc5f7883f0eee116469681b32ace5464a178009021240f2989c25f0bb2031c3a287432d16512433496952626527420195672a6e1a44b4bc5df005a58e42018309061e084c03e81252843003c332876903614c4e334802d2c72100c015810128424c9cb0982a3262551261bd96972d2a510cb4e90ab289242ac2e1801b0c6a19a4290969f107615dab4fc53b0a7e13e2b4ec6692d3720fc3bb9699a4f20c22b4ac66916fa042cb4a883ead2f18d41bd808103123992b4ac669215620ecb49c5c32c895a4641f947701022df2b47c2f30e31248e49180eaa7d307bc9f453a78bbe17849d3568d849e06c2b45c0c704be2ce4b44cb371652369459d5687825604b41855685915e500ea01888aad071e7cb29568183ba06b4b2340c7818e2cf2b3fc2a3076959f616d89e6acf7042c2bb4d339a661992b3cc009011159de1ba81d30441031e0638b38aceb2aacb39cefd14e9031e12f80c7165159c61798cb8acdf0efc6a9847902e603e2b36d28d13f2003ab35c3bf069e11d2b34cb3b2ccf2ca459a88172c6e27d2b32d3810529598e17985eaabfb1e84afe5661a44e2b0ab2fc1d3285d5966b059658acbb04cca5c821b06154f6600693d8acb70724a17565980821f74a8b41c7838e09141405657955659566168ac2aca7150c8f740c78ba6031c39f964d902e27d45fd8ad91a7a2bb2b23d3270a861dca993d327006157f61f682cd048e074c14040c7818e2ce24c3c9872bf959068f78e210a864e028b9c42122e557f65b885b91fdf05b437340c78ba6031a61ec017041503268f5829480f701ec00740c79fde097c3a480c714ae2ca4064879d0216591c438881713e62fbc42484112bfa08c4a108aaa819313ec3f78b3b187a15542e280c9163a205c4fa89f313fa312c7008c2317de26ec416884510923ef4b204c3d967613ec3f78c3d158621f440b8b1d13ea27cc4fe8c4b18462fbc4dd8e01105a21144248fbd0f2a59063cb82972c8130f692d8c3d13ea27cc5558c2317de21242088d4d0529591e3ce85430b8a19cc2bb563d8a8617142bb5421852a4ec4a105639a15620fa93ec06d02f13bce4c285b8852b0ed41d981012c9d031eb1c964704be1d2452b8b3b102e586c43e8ac306b2031a064c79f02165932063c6df09f617644fa8c2324fa2bb492389ff114a27cc5f789fb18562fec57f86af0d62594c5c9963d11e625b4158842108f6211c0bc8295041203240638cb91de6445ab29caed097e52ca93ec79724f9594635086a316e2491c5c9564f848e00c2b26c79f0a86592e3338576ac9327d46119246ac8f097c59456458a8615dab21c561105959060148b9313162dc42dc81410dd13e765c989491f3a2dc2b1fc26f253145ce92391729fdf3fbc59a563d8d622dc45c9963ba1fa20c27f7cfef04be295c594963b196658dc59d95fd10e621241628ac2ac772ca440b89f52c6e2cecb1cc8712c3557f6439841129ae55ac1f891f31866042408087b3252e2e7c337826f2bf958de6118cdeac6b16148865631938e308c93054498ae6042a7f7cb3504be5124a218a5714ea2ca487187850f06174c576887314ea295c1a98b29037e)) (q (ReplayFast.packedGroup 6 0x3542ef85d30bc2205c4fa891b21aa096c428876b1556003c0e4969716fa50bcb1c83bd0a8619943b980ef045a3f2417083a52a8e2a0a3b5c5d906c65ac49d3425b818e03544d287e30fca174c2ec90d50bc2177c555876b16aa010412d883f1ba22df212dcdd3102e27fc45289f5123624943a68643077a27a4ad783a114ea3e441d1825b17c11dae3f1876b16fa1d9433280fd10a251ea3b5c7e50fc620fc4288def0082003c3b58eaaa1ab17842ef8b9f0cae1eaca6a4be185ee40cc0cd8047022e0a145608ab917125692142c47508ee0a1409d8be09dbb2a1c5318ce51449269606a80c710ba031c06a85d30bbe178442a89a51dba41745be800f03925a5a82ed6390a861db276ec9a5102e27d448d841121aa374c5aa8aab20ba1ddc5be883b1dba2b0a82ec83f0ede0ef482e50d5934a1044228845321aa1ddc5be883b15562b0ca248edd8226205c4ff88a513ea2fec4e389f325d6204417382db14e629ac38b87151dbe451c76e52eb923629d41df84772066059c02f813701de198c975839ea1ab20fc3b78b6f271e09c412849a5973e195c4d24e6994ea354c56146c583a6559a06ac0d51675142e1b280ba842717842cd8ba30cca074462440d581aa0e2c10980c7155621a440b89f5166e308c59a877b2cc1115662495450cca166c3f54213818e1b143f280d52d520e2c109874b0a16174cb0c80410bbe178400784550e5607447344455a1821d9433584549cd3177c2f0800f0fca1f1439581b32356073c0d5877329a2150c331803102fe21a44288ec91eda101c0b289f513f604dc4928da100be470c06b95950dfa374c2d282fb14f2290c7a38a668d8b031c06a96a904261b147348b3a8d8b586401d96850e3e430433580fd0bbe19942f087690d8a43540074e69818e0354b54838b04261d2c285961910aa21a4208968b2d72314c3bb871f0cd6177c73485e118925082734cf6d13ea27fc61188a52a6e2abc5238a65153a0f547ab450b8fc61524b5d94d10a152dbe3f18e6884272cec06380d52d5258647c694d10bbe2dbc2f082130fca010400781cb0e5643046e8c76508ab03f433242138bc2031c06a96a92c323e34a6885df16de374442a84112d161ddc38f881713ea27cc6118b8708aa1b149a3800f0ed206c40f182131ebe54dc6e98b5506362a0222ad68b0f4a314c9c393ad08aa0a8ca5e5387902e27d4611968b0eee3dd25b7d619007a00fc3f185492d0a17843ba866510aa1ddc38f8869045a03bc2088c4916de2acc40b8a7d15960b6c4fa83bf2a352dbea098816888b2dbc59d40d587160354b54881713ea2cec6119619174620b43bb872b03a252da0bec63f2721035659d85d32d524e1c39c94cf018e1f943f196190716176440b89f518460104a1e941b0e5646ac9e28b8f0ee6150c2f086570cc6003c0e781d10062568c418844502fa0ef40b28491026e035405e543d88a622242ef85e11d0213e4007863f003a148497885cd0f4a15b439581ab28795556aaa8a6ca70f5aa459d961907161d2c2ef881713ea308ca0d93869f1b07547c654cfa99e2cea5b7cb6f102d533e3ea838b299e031c40b89f52d7a37441c58888ad7b15243b68777241537466e88854ad7715244d256b9a1825a2a22fc45f10a95ade3f196b2ad6b10fc4ec56b38a9227aab58c041015a4852b57cb9b04e2102ab56c15502be03aab55d4ad105a20c497f878b078a2b1ab54cb3b07165a9e40b96a593ea308cb51cb372d4336c459454158a865052b4ac2cb0921142e2df803d0b46515c699850b02461bf228ccaf519ca29f21c5cb39018e216406385192d2a5a84402838aad431f643cd969d8bbe1dbc12793b4ad2b031c42c9694ad371f643cd968aad2b2cec063886726274c4c40b569383b21caab45d41d2d0b1dbc8d5872a8a33146459c560b9cb6582a7e7c3c51846246c91383a10eee3f3ab2ec9f51846596659a8b3b2c6f337c59445198a32205c59a8b29018e27d442c9637167557f65608b1b15fa2a3cafe8a34ac7b56c45555261a4c22ca2afec17523213dd6a9b8f748a33201428c5481877a5202ae3c44d1d6e003aa09c9f51846504ca9bd4af105d504e4fa8c231eeb29945ba8a9c8a33031c4338f750a32031c42c95a89eeb3dd4063941302022e8cb2c844f1c493dd67ba80c68a33174c40280c710ce14627d0cfa1160d4c4e4fa8c232cad3e8655d8c2d15453dd63ec8fa11eea1db228cc519018e216492fc817209727d46119013acae2cea28cc0c70fb21464016802b264e1db41278f758bc2404a28cc0c7282657f47ba810b018e1f643a4963d006247ac7d085189eeb031c42c8f75018e497c3a4904b026a5972980c0ab001d497e39f8f7524be031a94ccabf185a2a9a92fd3010fb2412c09981350ede4a6418750e780f2003a825d30128253dd643280c7818e2cf276ec4b92d0914661238c852095097e0338b88818f097c5948b390a32497c063825f0c863b743bb8b3714ea28dc1aa881913ea27ec4f989c7117a36845f78f75288653f459a871520861fe48f88d35108e15742c091e3221a250c60a4f75a4be1464b458edd16fa044c53a8a370eee40841aa881913ea24945fd806d1eea20448734f75903227d45fd89c71a561c547fd8b889dbb146492f825f018e190c7ba944329fa2cdc53a8a37166a0d543bc881923a2) (ReplayFast.packedGroup 6 0x26444ba8c8f137617ac2829563210b3f9c374805f002243825c5c84b018a03540a3886d10d61d1c27d8aab15da2cf45948a9114ae0b8421385d9167a2c7457f8f6721be286450e8991121e323c46089bb1dbe3f9c6a187010e060274437888f158622ac15e833f1fee005c5c5820a909703540a3817d90d62cda062c0d5028e21b4435836710de2b0c5558b3715da2cf45948b1d083205f43a085d915b22bfc7b390df097a16d450c8a1d132225d464789bb0bd614147f386e900be004404780c502ce038c51b417d96522cf406a814710d62cdc555886f15860d9c4368a570bb205f47b38b3529fa1de4425501996023f9c58f4e6b8ef239aa0bec86f10d617842ef93f7001e1ea45be883b23ce0c2c0d580812389051e2e98aab01aa051c0be8a75210a1cdc7998a57246a2bb459d83cb05b6363c5fe8a0b00ce01bc4c889272032179a91ac34b12694216594817d14ea051c59d8aab210a2cdc06a8d8f1416249c91a88632b6105f60a380d510c203540be873714ae3ccc0a38b3b210a2cdc58e85b525362cd43bd8d91141a36846e18934a53703540be8f33210a2cdc58e85b51676051cb0c943d0f8a5394034417d81aa421459b8b2902fa48d63a08ad913db2bb46df8b3a82fb2bb40a38b3b210a2cdc594878b01aa2aac4168a0b139226442f4805f02fa2cd4a21920f036627b49858a9093db0d9ca5892b482fb2bb459d8b3716521e2c555882d141626442f4805f1422229452b817d15224abc49ac863158505f61b3886313820c2c2f085df27b21424b5b414795da051c53a9085167a2aac06a817d165211e639b84ae82fb2cec5559085166e0354a8684ae828f421459d8b3d15562cdc06a8147166a53f43bd817d126a1cdc23c493581aa421459b8b3b028e2bb45949443126a1d0493f8ad8926b03545559085166e2cf459d8147166a53f40be877b08f3295c9eb852e82fb2cec3bd8b1d105a28145f78d1b1f71051e8428b3b167a2bb45558b3701aa11e454882e1084e4b140a387350e6e3ccc2ec8a5715fe51b4089942102f628dc1a28bb1126224d44998bfb1846230c50c9245211e48d48598b94828f3ee45768b2901aa42145558b3b08f22a44962929b0e822b6425e8b370f160b8459e89ed02f61c043819537158604840be9311244e1f3c0a38a0b117e264444980470bd554de43d80d4aa3700240e48de8a5372cec59b8b290f16295c43d929b15854b165558b3d08f22a4421380d5163a546c79f85d915fe4b1486f551b95562cf423c8a91084e421459d96a3140a2fbc2ec90de88f3421459d8aed166e0354a0a8b290bb2535423c950d8e82436e6df8ad888f32cec8428b3701aa5054594878b167a2aac52b887b158655ac1e28121057a489c3e28a0d142209546d088a51b8611e42d290daa9ab2cecb518a0b140a323c5f794cf963a2cf457f90df1fce48f6208923ca97b0d2c56154b788a2416aa41c2a703f9146628c8a3ea8f715d43e1546dac324304afb544983ee36e2a1ec0d51046586442a8f5f2d1550861bf8637010206246515415ac320d9c7af95f6a82712f4571406980d220b29fbcadf17c636e40af93dda83a116a9ecc3671baa30bc6dc950f035602b495a53a38366017c186508581aa21dc84253878bce317cb2b50859676176406a885f167a2aac7b3930f1f9321e45614c67897a0c2c184805f0366319a787c1ab001d3aae6528a4e9cd32a4478795289a67543455049eb807a00b4333853b1a65277619c8a7a81ab035459c425f80de097a22ac9cf13b9096e04e80672109095632b941513d505f617083c5244e104c9fb40d58716035412d84552c3205f4a038ba3127e2e7c12a821303a255143f5425581aa031c1c5825b08aa58640be8ba3127e2e7c3e285df10ba205c4fd8da125d600b49d1866501de049c41f88510eee1c7caa2825527b23aac734493f8f72073c395417d8bb2174c06a80c70716096c42d84552c3224fc9ee93870e9657dc614871f0f6e20ec7e4830f0cca373c04092f10b2e05f29c3d3dd10aa17842ef885d270e075c4d2872b0f6e20ec7e48dcea7bb2e7c41c9692927f031c42a84110716035442e881713fe229449f946d166d3b1e69f8a66927f031c1c580d504b6205c4fa892510aa104422a885d2c321ce4763893f155629d456192eb01de33c4016802b1b9e06cc01f8ba3134a09549c581b0a7b3295cadc8b36a78b2abc5238d3f15394eb6209946ca747166c2a74fc9907e30a438f8fc8a5d730a441f872b04f610127e4c125061d3e4658f8175147139a65618aab1522104c49f4cc383ae530249fccc3155624fc7344ec7973e1ee4763445587161d1412d80d5018e17842e985df25d63f243e294071f222e8c0e484549f23205c4fa94431f22374c4f44f91902e27d445e89f328862aac59a967d1f2229cc0078bcb24f607c49ee4fc98bc2205c4fa85df28863f249c39391aa122aaa9c3c76b001e0d8c0e481f127454bae5cf86751f92074c200942ea36310043624fc9955629d440b89f3288659f27c8d67d14f13746563927b15812f86562834315252d568d88a3a934b00f4a41476b88a221521d2c45310a9096e06a838b04b61d14063885d0f46586439581b30cc23db45558ac313ea24946788a7484b7035412d96190f463e3439593d9169d096e06a80c710ba031c4d287e50fc6))))) (q (q (q (ReplayFast.packedGroup 6 0x51c436886f0d1e2cf486f8a19191e24cc5488a371a1a02647f38abe9cc720ec73190aaa89b565486f4f29960628ec6a38f28a1471764a2694cf028e21b4841944310de4dac85194fd2cde3814afbca19191e57dab37caa715462abc5138a81155a1a747158d1aabef3d9cadcd563152140be55d8afb151228bc1a0902ea1472c2455a8a41159a2a6c17090a31a1951362ec9083028e21b4437944326d65134afb94fd274e57dc6e995b91b2959860ec8726abef2bdc55a8a4114fe23b456655f5a9fa510c6e995b99dd23812ad8c1d50e4d56be1b89452a0031de48005595a8c2287a9b5c86b028d36565538aa3153a2ad45138a810d3a3652841c857028d035606a8a6c9c5b38b457241478bb2051a6d1c1d72ace12241154473a3d2075c1158227058e07f20a3c47310f6051a4f6c5690e49051e59d8aff018a051c23989ed1b462bb41bc908326d6569496e9595277b1f14a7e8e610bbe502426c93bcab4b0de46f45595963a54369178d18a95f3534870536ba10603140a38aed26d62c729d6c1d72acd47a60e891e8a10711cc4318b3c93db2cec53a8473028e27b443d886310f24eb496e8b3d15562c7459b8f6721062b629d6ca7515562bb474bca371b82363a4f6c47310f627b25d6c06d06762eb24f6c1470e163a5c4f6536b8d3a48bca94531b8c724c6a4f6cdd313d93a5e43184729b4721e423949ed95562bb458e8aff167a2a4434e8f05194911ce59d8473018a27b46d18367270e37a26d1caab158603140a3847313da218443b81211bae2cf474b8a91166e295c17092af12aa254c7e78bef1b45375e0eb837d23d127b64f68aaa995701b44c8892719ea3f8c17f49ed958652bc9b580c5028e11cc4f68dd714ea4e1c65584af274f0dc49d34cab85b62bdc6558a40a70f18dc92149ed9bae4dac2398147270e2aac56180c5295e374c5768a75167a2a4484284af066e28dc4f691230c6e0e1c04789271ae20be40d9805f0e4e039c0c490c0a70f2aac5618dd726d6048659e8b35166e53f43bd8120a6d721842394dd790ee11ca67fc9d70682288a49dc5e10bbe5004007447388e62cea476c3bf05b601b41a68bfc88e7051c062864315da2c7457f9657141e26ec9d68ad927ae2cdc6af85b50d361a7c6eb8b1d1586595c50789bb0dd6282c4c88a11114a281449d8a0d1b424e1c2568aab14ea0b6c7fd872519fe1ddc235847311da59bc9b58ecea7af217c7d953ad9586595c50888a5141624cc7d98aff1556051c42f8b37275a54345488d0d2a6e28da9d6cac315564f5c79892dd070e4eb45484dd78bc2177cafa8bce995701b41a68dd719564acaabfc1d1179d551ea499545aa5e46ac3b9553786fe3cc2a86c3671e6237a267fcbdf19fe3f8e0d98fe2a9f705540c9543d9452104c512530b870e3cc2824d533150e2ae4516834115d22b9455c8a87145a4124497c92f1a19051e59d85d9028d27b6170930a828f051c43d8b2915562bb44f6943d13da051c062863329f62cdc56192430f16489c50888a50c662a44957917b14ad53ee57689ed166e2b0c57f8a370f160f144178a0b12663434548908514ea533e1b38de89a1b0b841a08d0ca58b138c2d2851e93db21dc0a3497386a225ca4ebc337067628a20a3c14710c62cec96289d713da0d9c1bf8aab163a2b0cb518a371522284445292fa93db2ca458e80c510524b144f6863915da50f686d8b3693db275c06292c515562cdc56196a3146e05d45078a111376229437592fb0b6a2a4456c8d631bd1275e96289ed066a2aac59b8b2914ea4f5c4eb838714ad4f5e5558aed158629d48428a3693db4b140628aab166e2bb45948ac314ea0b6c89289ed146e389c56c52c590be051e96281470bb23eca962cb1d258a2cec5768b29166e1e2cb518a0b1322323c5028bef141e26ec062943d14ea2aac16d946d27ae4bcaa36cb3d15fe3d9c98386031f7a3b82a1ecb37287a20a431090daa87b2cf4a67957ea7af031464c530ba24624cc98452c58bb221e47d951c5a0ca3bf450b4de98bc2177c8e28f0f1bd14a6e02a8125011148d6312917b870e20a2870cbb90615421616d91249f672aac59d8b3d1ece3b1e9878ac2828f0de41c19452818b174c06240d595462b9457d8abb189e28ba062c0d5028e215c0624827904e14824bfca730ef229da494cec71485212e3f18dd4818b03540a3886d028e0354062870f8e6e514c437872f0e6e58640bd870f166e2cf4a6b8a57163a2b0c79f82bd29f51c3e3d195f682f758641b385e10bbe003c0e892d127861cac0408c28818b03540a3886d0bb2212c0628dd3028e035449481ff0e821cf459b8aab15da2cf45948a9114ea2c7457f8ad9084e3294437817b1432286c50f8ac31392264449389331182368445283bf066e3b7c87f914922621c3c4bf4929818a514a425c0d5028e21b42ec8b2901aa24a43a08371109603140a38aab15da2cf453a8b1d15fe3d9c56c84bd0b6a21bc561956b1f66313c50c8a1d146e2e2e4c88975191e26ec2f590850a0924a606280d5028e21b4a29484b81aa212c39e8b369097031406a814715562cdc5768b3d1652295c53a82db0e7621cc56c8ac32b620efc1a5892712522ed43ce917a818b051c06a886d018a212c5c5874106fa17645558aed167a2ca458e8a9115b22bfc7b38427097a16d462c8a19143a) (q (ReplayFast.packedGroup 6 0x45ee3a0917aa82b1f94126944d0a961dd29fbc5490fc64f5e5e68ba2912321ac44853bdabea26da976c32d25da0cca448ca7516762bfc576885f167a2ca43f78b1d1586335c5058a0513223d4c5f78c390bce3fec62c84bd08422242916c849108a10448e2c7c51d6d389e39d8e269dc30bcc38b498785b24c1a448c69d19ae282c507899113763b7c2f38891130d04862a594e080472aac01186b90d6e1a4453a8ee110da2b0c59e8b3b08324c444248777143e229443b8b370242177c80585431da6075c52b93f7255e2a42812c7372049414e31989a69dc32b0c7708fb390da2cea770cb2900461ae459e869126221e2c766c877166d0e561ca8b389d7b2fec9164e6983ae37ae8f4870e92771e8c33095ef12751c3e1158227053a07f2329c653173e20e475e46d782ea05cc03843959dc2008c34886d7072a20444378a75163a2bb457f8b3b10c62cf43878bfb184643a42f3882d165212b4a72470f9336285c7f39529247a21221cac0230d222c745768aff155629d44378b3b10c62cf46f5887929aa2cdc3879415166a31b4a7e83949bd739a4555470f8e1e0de4ad293bd2a191c3ea9b95a48daf008c3488ee10c86471458e8aed15fe2aac5618a7527ae2cdc76686d7167a3ecc6f590651432285c50e8a1f1266323c48d89bb114a3f9c30191c71fee023c24e8c2f152202748298b290e1e295c0f290d711260f0445950538e06437444988af11d20f048294ecd8d221b2c36680410506215c58e8ac31676595c5058a0f1322323c4dd85e90c0a3fdc0a386e30dca01142d681751d994f5e43593d6a69315f49a451c580461a447708b1d15fe2aac5618a75238a1b5c59e8deb20ca286450b8c8f1fce023c6179508a38b2bb458e8ac31556008c34891c4ad0b416c5d151c595fe4714b3b55f5991e3f9a387c37d00461b5c38781d723d207f411191b3061152be51a8a8f197f350c65f8d0ca7d72fec61194aea38b30b45058a0f1322323c46089bb0bce17a48dd82e905ce3fdc372888b02ea2324038502982ea40a277ec1d724353b860ab8b388a6f47c468385369d2f0dbc9f54157abea055c555887b10da1ae43488b3d15864c3c59d48138de247f20abd5f50d22190c4098811163a2bb457f8aab02ae21bc56183bf10ae2cf4ab59065239a286450b8c8f12363f9c30183a30742127480b903903523bda0abcaff15da2c74555869105da2cec770886328a63a5c8408d8f02ae282c56c8991191e179c27e86029dc32cec58e8aab1586335c50590811dfa264464786030afa3b8277ec2ed2b4642045058991191e3c043014813abea1a4458e8aed15560b6c8e29685167a3bf44608813136a285c5058c071ffa21bc8268b3aad2f2cd468d8b36ad0b218c8e2caab0d222b0cb4291c516795a4e50b9064ad0b2aac841967790ae2cea717cce51481055e31c801b0e823aec36d816102ae38bab37c34d144958d63cd941cabef15bc2e655f580462ce2ae3c2cb03aa3812458c7d311610e563bd8394ab832104a2951e1a11e4782ad7d3cd2d6152963d194a4a6e300249b84bad85b22eb26f4c5d91bd14b4e00492d2a69b0fe49a651f787de47da5ffc58d17fd3c6e3e88f1a842700f41095585908257026f6c6391bd9368e1b08da2a6e34dc408751ff8d5e47fa082c15b02094de61279378a79704cc9e54ca39e62328a5d9c02f1765533e2ef9584a7730d949dc53e3a7c6039a959c2db25654c2616c9308a89b1f94ae3536b859659da9acc57526b141661a990588d1f0e443474cff88c233fa998c5592c6947661b08cc4a39700fc998510d8ab244328dac611239544be25191b4a19309fc8ec508385b643246c74e05870248926cad01509850986130826919fa1b843ff4b91882e05b48974b8b8f461c9a146d28d03e211449e841478d3e03560b686e48047051c43685d92106051c06a886f26d60314702828d2a8e008c59b8aab15da2c7457f956b1ece2b645948b910b6a437c25e837f14322e2c50e4b91a6d6051c06a886f2106381414680c52a8e008ca67944c804736540608b3715fe2aac5768b1d14ea55ac7b38ad91652008c86f85b5097a28644c88975191e3d4c2f5850509ca2e42aa3c7a30e4a551c3934d958c7a3654ad78828851b031414695f506fe389aafac147051a3814841886f299e2aaca26c68f2bee437a800c3bf1ae10a3684180c520020a34a295001828e21bc5558aed158629d44768a369b2b374c6ca868f289938168418b3c92771e8c3308726851b0e1c71340d581aa051c436936b210603141468373105218e459e94fd12763814a218b2915da2c7459b8b3520022b62702d1e9205e075c8c780a9174124ee9b59083028e21bc43680d5051a0dcc06288290c722cf4a7e8a7515562b0c16d82311b32285c49d9182851b420c06a814710de4dac062828d06fe2cf4a7e8aab152238141708a1723064e9e8f48ba2a307510c4f4502f8bbe2f3a146caab26d6420c0a3886f167a53f4afa868f1c0a1c2c50c8a17124e24cc48d8ac314ea2a441df8023239235c41468e8681ab176406a94cf205e2aaa851c4e3230540be0a3886d210603549d3823081ab051c436936b21060354b378ab481ab420c851814710da21bc9b5868f167a437c50c8a1f191e2294794968515762bec51780d5205e4e741de8a4f2d17075ca205685a106) (ReplayFast.packedGroup 6 0xdb462e9665011e155459e869d1fce266c6478c23136e2864700882d10621b9468c8c5926de050414b893c852b058c40a8395052a581c73e43278bd226344c88bef141620b4b4b948a852b058c43c816310c60a540b1886f26f90a5640a83952a122bb40b18815072a11b49c083270e162c7453a8b3d15223d9c16c8f0521be104414a446d88da2e8a3eec1012181153e1c28f3088db1e94b294327886a0db42ef85e10656003c718964107d243020b1caff15da0c9c42f8163064e21ac2a791a708da0c9c43583670fb9469e5618b29167a2cd45488b3b1ece1e045ea47dd963a2cf459d93eb1336285c7f3923d18b10c9e57694110a9e058c3ee8857087e510c1938b371746065c58e8ac316522cd45488a571676560c66f84b9260e283450782e51b4226ec4498d3f028e1f2c8d34e8fa2be26825d7cac51f223a3a193d4110a9e058c40a839508da1f7442b87bb06ce112c95c8c2f175e002400681af03560c9c9ec83bb23da4ad4365853b0cb2035c48188290b2a59ea5d7c46d102a0e543ee844b185e023c1b392b92822058c4e081f700be0aa44818691175d50463ee846d102a0e541be8aed17465044a4bc44b2519504658e846d0a9e058ca2187dd10ae10fc5948b3715862cd45488b3b292e337c25e84b91416283c508930715b2323c4dd88a505ca0b8c62286392ac6051c4498a370d3622fc1a0817526b5347617288928fbb22145d18815072a11b41f88d1d0fba2cf268ec0090cea2e7c0e695ac8fbb058c5d1846d102a0e541f88b1d0a9e2ca40049443252e1ddc22c95ad036606b48f984111a3a1a74a7e884c8a9f20541ca846d0a9e2e8c12787dd28221f6c020810707725a0c8f5550d931a322cadc47dd8fba0934a08454f8a9e2054a8483948a9f058c40a839508da2e8c442824f00120fc48f99447077204045be95ad29ce5a020b1c54f10be058a6fac7af1c19058e40a839508da153ca8481630bc22e8c0e895b32c321cac3bb8aed2d3a0cd41bf94992b5a2c746fa8b3aa93300b4a864df5877a47aca4c88370aaa282c5078a11191e26ec4528ac3146e051c0ba806b1bea11f48de8b36ad3b07449e1830900be0ef4a4c55b38e4e1ca42b995df2a1b00ac3e054999a2e2cea806c1d12d19153e40a839508da4034a86872f2b6657fca4c800d03a22f4401694b907de040499383b50492117401e854f268d5266aff94992bc557fe01581d917a1578e8f58031020257eaa4cc7af29321c92ad9c72f06ce4e9aa86d00d102a0e54236816326fb2cec59b8b3d29fa2c7468c95e3142d4036236900d0e5e1e6c9a1d6070e4d40362368815072a05ec5d14fa586fe2fca6ebc7371bad2fce8f591ed06160764040803082f7074412795ff0f4e1e94993416387e2215c085817b02c620e433a8bf32b65058e1f8929718521edc3dc8101264e30cc81e824908ba058c01e8dce82f7042c1f8836702f647a41848bf31852040481e410b8f462fcc395810b0e4d11b657f846d102a0e545768b1d158629d49be885716760f54a848b351062282c5078991124e26ec97a8ffb028e217c59b900d0f8a1f2c3e48b7126862a4416c8d7111823e940cf888ea6874b74481934315b1403640a839508da2bb453a937d10ae2cec58e8ac307aa542459a8831141626442f384ad141a3684493900d0ef62a446b881b30e523cfc3fb500d8fde2b0c53a885716760f5458e844b2d7a2cd4a4b950b0ef6282c5068a0f1a2e26446d089bb00de4bd496e8ad9028e357c2da84bb0d3646f43fd41a98d361a7c45f889b130644343af875b035240329becb1d158620541ca8b3d26fa543459d8cd7140a2fbc61c8c59052e5afaa86c7c510d65a74a7e537d967a2c749be950d16754df659e886b166e5b1434487a30bbe1784a7186570a864df2b62c69d0e165a7459a8d1b143228744c88c8f1376471c2f38ffb1abe3c148dd96c385ba3c0ab60d2dd15b15a763d1969cad7f1a7466b90cf141628145078991191e2fbc4dd8ffb1fce324c0a38dcaa7af15249eb56bda2765ade8b696b1a9ca0102b54d05704a557d666b8b50a9c30f547a6535b88360ad423d51978b6a46f43fe4fef915222bc00b81bb04153ec608083ba9ef335245114bdd8ff2369c23e48919c1e2dd2236ca75165211b456145b182e21b92236caff15da538440a839511222c7459e869d239a11b452b82bd0b623de44db89e117ba471c68787cf0f9a3fba2d8ca57167a1a748e685b11432346c7d88b349fdf1e3c3f88fef17293ec659e922d17452f7650c89e1057a1a748cd884d0ffa34fc210878f1d6116c615e81bf069627244c8890f124e323c7d891970416180c033806d002e22a445590dd26b6125438c446d963a2cf434e91cd03fe16c42da8bdd136e278450c91c70dd205b423687cf0f9a2e5415d878f1a1d11b6426846d0ff92f7625e89c9132225d46478cf50bd614142728067002a22a486e888b03722f722d8cb1d167a1a7456c94d5146e16c404c808f152234bc2ef81f1276916c68be85b10c0922464488b36a9c3215ca7055a5856a1fe2a70d4e114e9543666b8c9b1a31538659d94e1165154269fb941597825394020913ba82a042489d54e5820e38945d154e191222bb45618b3707aa1e2c41b8a0b1322249c2f392f50bd212f412f8ad91ae218e4548837310521d0480f54d58c72))) (q (q (ReplayFast.packedGroup 6 0x498459a4e3f90da058a409d53d2b8519760b180d90d761a444098e3f0cba2cf491e8c6c839f073c6364e3f82c6036440986bb0d6e46d4a7994ce9027058c43680d90d761a4431b8e3f2de600847418b3d1676561459b8ac31ee60dfc4094f73942e308c53a8b752a16537c89c8a589d071aec35b83730082111cb424e3f82c6036435d8a030cbb177c2f0865f0cba003c5e6913d1c49280e0b180d90d6e17842ef865f14051f765f78dfe81b3058c43d80d882ff0b64958417b8bbe1784a7187dd0cc903660bf816310da0364576817b1c7e10fc59e94d72b7a286456c8b29097a50fa71fcb3b0bbe1784007824f1c7e44f422e877526f2198cb3f4e3f8bc2177c7128eb71c42198c3e283bd29c61ddc59e882f2a6228120bdc16310da036459d817f02f61a2421f8b3d29fa177c2f0800f1ee61044741884706ce285c6f48c23270e38fca374f738bc240bc33186591ee540be1dd8249035e4bb4931832a9ee7177c27b85e129fa19940808e5129ea16942de803104860ecc1de946f141a36843fb8b3684ff34fc52b417b82c621b406c8b3b0bbe1784007824f02f61044a79854929c61dd43bb87c5167a211c13f8a1706ce308c6f4882f270e38fe1de94470e8d09fe42381cf942e308c71f417b8bc2003c0b18e251c42040433194e31ffe36e41b381f11bd21d1c9c340d982c60364a6886670bbe19645d18243039e0ee48648ed281b3058c436817b02fe03642088ba304fe11749d081d103962cf4a7e8b3b1d06211cae7949e84ff058c43685e108222e8c2ef84f70d1253cc13f81010cc60eb4a7a85bd0062073ca638ed30eee2cf4741d4fd1d06211a13fc5e110da1994a49858f0a7609fc0158243039e0ee476995df1ffd09fe01887c10e4a1cac86c81ad025a0ee206cc5df09ee17840bd868902fe058c43680d9001e09fc08086631ee60ecc1218249006201042de94f49ee70ef4a48427f8cca415c1dd9493049206b4020872b0a761f0206cc5df09ee17840b180d90202198c5d08e5129ea16f401884d90486073c1d9827f0e553946a87955d06e6463206cc5e102c619941dd8ba3049206b40d7804125da40bc195858f0176036486c417b82c605ec33594d1218253620bdc5e10bbe05ec08086632182538a0bdc16308da177c26c85e102fe21b433285490b96280c728940d227a1174126941d174659fc0d890c1039604b437e863702f5394671280c920ae0eec3b48ba4940753cc99242558e5209f4392417f82c621b4a12817f15222cec12a8a03167a20b45028bef19432b0c5a7d4fd194109560bf803d00761fb40b1886d29ca0954379c5df020e17849a393b502424de41dc418385b20cdc193417f82c621b4a128107030605fc5a786f30822055459e8ac329fa211c50b8c23167639449a3961f2796158c86c46f3820e178405e81650de652d4b0f94930a7e15a40078f7307752d3e0b1886d284a060c01e803b0fda041c2ef8b4f03f64ed40bdcac31412093c0bd876f077206c43bb83bd03661c7c59d882f1416249c53a8d7119572a1c6558a24a64b38940074b4f8bbe1cdc5a78bce82ff058c4368183020e4c9459e94fd02fe10440aa8ac3108e285c6118b3b1ca25bd49a34e518cd6534466b88310bc2022453a83bd03b20c3a0bfc86d284a041c2f080bd02ca05fc2ef83bb20ae003ca688031035a52d42b48e50a797041ca5a961f292627b2992c03d00761fb423696f102fe43049928030830700f40b1863703065bc4b7980212df25ab40af837f01ca4f2c2f0808cadf3058c31b96f78306041c0b2905729a255ccb7ac6fd0ac6587ab79c3871cf55bc601e803b0fda11b42e586fd0cd653448609324a84b041c01d844925da0eec82b85e1076a02b4a6885df284a003c09081af2c3e36e4016840eaddf2d2c3c58b32addb00b401587c2add70aa43ba54aba95620b2b74c5750f815b9e19d8d60adcb07f411442c985925b8e0f98228adc3356474656df8e7a48d2b6eca0b25ef264497b567facfe0ee290ed21d0dc95b6e05b8040adb3298c9148a24adaf576c66f8ac1105a335caed878114e55b56014896909855b4e29385250ad61732b68c37f193155d618e8f2b2ae95b3e3a09234ad9b308cb51d6a316755b2e55c8a2d06822a1ab64c73706fa39a2b63cb1b16422b548578b1ead8b2ae467d8a6aad7b1d1c414569d83ea003ab4bc3711c29058e2ec8162ad072d0c53e8acb1692401452f5681943659ee6d08ac32c822cd2a42d48515e124563bb883b1229599622392eeac832cdc52b96198ef234faae2c337067e290aad8c83f0aee4dea4bfc97f14f133ee19b8cfaab072a3c5498779152954266af8ad8a8db19d45cf8c292b61504613d81e0a7b3093c56f91ef0ede0cac2a482ab0fd94df613e81e0a34f3604ae14fff84fe103a6add5c5140932ee0588cba82c7058c57f49959ab6211a193cfff10610a564ca8ce482c70a5443c8162852b0c9c0b18379102a0e541f2830b00be0a544378aed16522cdc59d878b1dc333742f4432782c6218c14a91a728864df421f8b1d15da2cec9838327105a282c50289c917de5a5c53f8ee116654df64378162a47b286464795b8a34f20541ca9509052a058c4378b1d15da2cec40a8395234e29d45948b3715220b643c590e9105a266c4da8a1714162644a3651a7963a11841c88313086a) (ReplayFast.packedGroup 6 0x56f2328cb5116622d245658a5f1cd62d0a1d6c1630d6e0d9c2ef85490bc237a45d194e3049e0eb418483b9061606ac32c8be301a61bf22a2c16301b218cc1b38829134e21b4195832d24c247ac1f686670b86497490d830d0152034c86c86b70082543c72884c70a7e1eecb25451982f6058c06c86331889103e29f857682f703640b1840f08221b1c0bd85190ca21bcc43685448de7058c06c840f0d8e1464328817b10da2a445768b3b0de61bec53a8ac316ea0f5450589271ae2554459446fb8eee5072379c45d007a1fb437994d1048e1bec4168a751586282c16c95c507aa264449389ef05ee179c12f8b288df71ddc3b745198d8e103c208816310da14644c388130df505ee363840f0822058c06c886d12522cec59e8adf082205eca0e877721820404b3f83bd105e282c5088927114a2e8c82993a114ea2b0c19a81b3140505ee236841108ba07ec01e86bb020e177c3f6880d0eee1e9ca68817b2c264ed43b483bd20a606c441783350366282c5088927114a29d45618a039ae244d454a82bd148924a60b1886d01b21b1c20784110ca214644948adf130f2bdc5848acd153629fc52083d5175924c641694c919ae53ba494d40d08da058c20784110d8e21b406c86510a321cd422e803d0d76041c2ef87ed101a1ddc3d394d1296a4ed4b09876903960ef482981b1066a078c4178a0b126629d456191c919552036a7394d1140514665838a9914fa28fc733893117f61462328c63300360e1cb56845d007e1942363c40f0822058c06c86332d2e21b436385450892111c02084110bbe152440685e117460c8ca71824f26fa06c2363c16301b224a443686332d2e007420784470892104439a90530646261c59d8b3d003a56f450b8c23105a28644c89329008216fc29484ad169e1dec3638af0969f2bbc67a8a38930f177c2f090ad0082003c2a4824f03621c8c8f7492981b2058c3199697081e111c224841125ba0dcc4368041101a151659e843f29fa151459d480d8a922e8c5e693d90f8a1ddc59d8b3d0a8b211c50b8a1b184636844178ac307aa24a453c440f881e20340b1886d15222cf42a29443130e535c56fd5bd29ba285a4c3cacb14fa2d3c37bc2d91dd1151659e86f70a8a093420786fb077a0eca37dcaff15222bb451b94d7175a29d237bc545007600fc207880d01b2058c71f8a910ca22cec59e94d724c609341d985e10bbe003c7d88ea31d6d1946319874100360e1c8fc86fb23f91516207880d01b2058c56f886d15da2a442a2874103f62cec59e8a3729ae2bfc81795bd087e53f450d949f1586368490f89288a8b058c06c8adf10da103c40686331ee61a2437b80410d6e16fc2f08545001e19441da83b32c66090ca6886fc8ca310fca218a91077a19445a8898714fd194654894fd0ca2535c93a46519596107c32845458b7e13bc2a294f48def18cc01e86bb020e178405e81650dee1bec332961f1b9a4c927b9c16310da539402085490bc2177c0078e211c4a3dcc8f74adf881e203406c816310da2a4456f81fb16762cf4a6b902f24c7510c21f94fd2b7a286450d949f1182368416c8928a05f17845d08e21049e3ec40d84adf82c618cc8bd440f901a058c06c840f10da394459e94fd1ca210fc0b186332d2e2b7c5944e51807600fc12685df077604247284adfad062b0c59b8a7522c6295a207c6332d2e2b7c436942500821adc2df85e101764bb419981012c6607dc718840f2baa1bf256fc6332d2e0dcc436832b065a50940fb8e31015240bc1de81011ffe2b7c21f8b29167a53f4b41882f2cf62832406c16301b21cd44369379268e4de4931816310da036439a92b1287e07ec2f0880ca87f178443694250c6602ec97694cf2c66196432f85bf0df94ac69588162a6f34de4a06c5e1007600fc2ef800f03de072c93253cb95762a0c6a18a28a6f303640b1886d0e6a4ac45d193cb039652649bc87291c62134c2508030a79737745d15379a9323ffa992d69f0a3d4ac6a7280410d6e4c92931c16310da036439a926325624d1e9a3810902ad4d1e9a3824907660eec7d881011ffe1c9a9a3d4a31eb54ac696e81fb0e6a18cc43692b100821adc2f0880d264b15240bd866b09ba5342406d34726f2203426584d30e464c94007480d901a1ca29bcc80d0e4d4d1e9a387290e4a5264af653478996134c0078fb10e4e4c9625087c09f6326047d895eca5631aeca7296f6a4c74b7439a81630c66006c1c392630076178405f9466a4c74f440fe81cb1c6246cc11540d982c621dc06c43ada3d60eb486485690cc949861da83b302020424b1f95aca0af38a44244f7382023ffa741c27d2bbd280e08385e1296a587c090876e90272b0c1ea8a748cbb0b4413682770765055e0ab83ba8ca32c1c57a8a7d175a28fa0e7c12d0769055e2f08249174103660b1881501b2008e0ab887b004503660b1887b039e194406c44dd848e43043b941cf81b21a4432e8a0309ba2cf471f843f15222cec57f9585039e286450b8c8f1a862cd451b837f2c622ca226ec0d90d221974501816310da2cec59e8e8315fe2a44ae18a19191e350c51b837f0c6e1aec2ef84dd0dde1bc441491fd0e8e0874a2091ed077a59143bb88129d07570c50b8c2314ea2b0c5948b77166d280e32e80d90d22280c59e8e3f087e2cec63681cf1432285c1b389c91846)) (q (ReplayFast.packedGroup 6 0x180c57f449d88a21b24a8985e10bbe5a720abc5d300462ce40ab8867093a11122e4cb35102e27d46118d911675127642e81578ba6008c36485d302ae0e54b0f925e839f2b0c68f834306b228dc54882c914ad030e09e80c320bd055e59c86c915fe055c42c81cf07161274b3486cd0d9637d4aff94ef2bc5127624e8f6d10360cd489a8b56893b174c34881570fde2bb40e784fb050627d44f989fd17f6322c4dd86030c0a2c742f386e30dca53242be85b9027a2dfa207c7d51f41073e2e986c902ae21640e7925f0729073e59c815710b21b241418691039e2bec55d8ad1160e205c4fa89fd184626ec41886e507ae05b42d441cfa042127422683910ba6055c42c82ed0d920e2c3f786cd0d961a44b34934910360cd48f481cf18e20ecc1dd800f23d619542e487af099a103a0e7c44d05420a6c95c8e9517ee073a9a4c9f513e627f46258bfb1846322c4dd8b35163a180c59d85e71c0220c441686e32992377c3c4934926dd587e42c8156a0932a848248af4ac27377c3014f1395e62ae45508aeb14d63c4c52641cf804218ec8fe81910246073a0abc5d30046055aa1fca21197e29129f7ceb11b85055e59c86c902ae2bfa6f5c1d715220d0c40d89f3191656e41bd801b1bd5055e59a8b37093a1a440ab9225902e27cc6458605011e11441968365163a2b0c6a88a3682af1b248108691102e27cc64589fd137627ec6d08157093a0a0c9f78a9109f6205c4fe89bb13e6322c4fd8da105da2c7456195b91fee50342d687c91e8e1ff452b82af03ae1ce41bd9224a81b205c4f98c8b0c0a027404f8d430c062dc445f88cb12de01c427591bb19714fbe301860515862c74548809f27233fdc56c8f5d09ce4df43bf8b9482af1b2457f8b35166e2ca42e986c9102e27cc6458691093a1814047860309c627d4a0689c72886340425681572722114419693ef06ca1d1431f801d0a494df62da84e71a1e4fe43744b91a6fa2a9a24ecb390d922bfc0ab85d315da2c74348881713ea27cc5fd891b1916180c53a8ffd166a1a4464586050c862b0ca4e8aab077e2e4416d967d11da40cc24e870700ce223c44988d511d2028481c8413287d57b616c83331521577e1418b370cbf29d459a8aed16522bfc12fd27b0372205c4fa89c70ef2341c3f38d01072227cc64588bd17f6180c302825f1ffa2e24457809b122625e47e8823b0f92197aaeac7c91e8d56ce58f8b1b14e2365c5294bad95ba377c5d6555d95ba338c59654e7a8462bc232fc75f29ce3a2a0abc44d0cbe055aaadd6c715d155462f48ae8aa7b1144aa54b6d96da2d32164c36f00360b22a98c78b14f1413e5968b1b146a295482789a115814d76864935ca73f1ce49cf50f5967629d487a8aaaa7df11449f75323aa5a4c8c511550fa80e056c42a4e6f870239ba8c8c175068246421e5c3cb155553d67b78bd3221953be8f58daea9cf160c88654e5ac7242ac9ae54e3861e5376a2181b329b334b459454c98aba1b8aa5acb430dfe2cc28eec74523b9528e243848b23f94d4e55593531521527e847915f263d52661b2832c859b0b340e9822a9a77169469d549186b628da96dc1d925b551beb1b8b34a8c30084071543f958629d46a98aaaa84b30a4018883f04f61c9aa06cad9163a359459b53f982da46f26d7c041049236ba9ecc37b26ad4d4e561935316750f2e53a83cb16754f1e59b95cf140d4df65468de3157d4afe3bc92bea6f329c453c8d0f14d14d1e5a08b2f0f022d32993c1bf14f54c96a1e8a26a5df05cc23b52b182ea28d2497c413125e4e727d7cb491f5e2b1a852d0a52da5498e8c68332a4c30d2c51051c595b216d486c51358d961b3442992ef0081032659480c916e9060e1ea8182a1b32cdc817cdc314ad407e31896f29fcb2a449578a569f6318b46224faf94762a545908b03155e3dce49792fa9dd351845084e83818628da739d3f9166939c65e78f5b03b600bc26c4e51a78e270271fc107089e00ec5d04de9ad0e06426e7cae92ab62bc26e6c93319f532ae6c08844990b2b2c20f8a98975b180c5814ba1ad520eea5a7c6372de525ce5968a3b14b625cc56e46c78d8e2bc256fce2f15ed1e8612387a10edd280e56e87c715b527be7d78b3293db39cc6e78987805a39c2494cabf151a4724538489f84860ee2406cad115aa2b7468d8ada8df7339453646f394e60b6454746c78f8e2bba328cfe5164d146628c810118521c9441f854589a64dea28cc6651b9e15944f64023804621840b1446d887e510c41b889f16510eb667f966e85470484020417ba31a0cb2090c3712cc9008e2ec80228193407c505402382c62054011816310f6032206cc29b076503260b1887702f614641d680c90822048406c8b3d165253f4b4095bc81b303640bd83ad01921514090c16310da11b409082a323d61f0c0158c851d050a8e3338543296a44f422e82a30ee911b623681210f4e5344993824d0ed252d422e4121a83a539cb23845d29a2178409094b481930eb428c817b019249841de83f123d62a4459d865128de28145f78ca11679194659d85e10ca21ddc59e94d7105e28142ef8bef001e471442346518bc2594c5d040c982f6036406485458e6a17840b1886d17460744ad940c988da03221d6c51902f6058c06c863310da0d9ca1289a70a8a1044a7985bf075a10fc3288b3d193a) (ReplayFast.packedGroup 6 0x17c609403395862d5c0ab881b13f627cc0199021163a322c4fa8bfb0e1636840d493910af2097c5bf8a75103627d45fd89ff114a27ec6d0857913e6322c4928a9121fe1b2c16c8e970a3245243be91bd00521ff423d89690dc2179c8dd8d9496ff2a4432f8ffd14e9197e365841b16e214643be8f1e8a331fe43fb89412379097e0ab81a916ae206c4fa8bfb13f636844f98b8720422c749c8857913fe22944fe89bb124a1f143e58a7515220b648988ffd117e241c12f851910aa10448e4914903d63ac48ad86eb08e21ffa28ccf5127dd097e3a78b6a8067174c5768ac30ba62d5c3218b1d105606a40ab93910af200cc12f8b2916ae206c4fd8da10ef21fe415a8b7f0cbd097e14b851880672ca440d89ff114a27d45fd90ff138e0e4493d8d072296451c019869f04be3e729c8c7ef26fb1fac0209349889e215222ac7790f9608dc69f8455179548964fe89bb13e6322c34f8605027a1ba28cbc0ad2931354e16d83bf1f3e354cb35967d2066011c15a87050e0e2dca8bcc77f05721fe22c4c8bb111602742c4514b903627fc452927b228e27d44e38d0713e6322c4fd8da117f643fc89a8b930f963fe45b851358ef24afc8bc87f8a2532ab42098a92a2175404547505d82ea28aa7dcc1b31edb017c8a94bf7897a32e20d4c5d3004606a23f0caa7151a104c55f41a99f722ce42e9815703522fdc57687e1018a3db27d0cebd19653db659d8ebd13ea50c23f0c15717ee06a43f081a92d1130f6b6689f48fc31f84433876b26a52fde0ab844d17ee1f8442a4653acb2194c5614bf7835244ec2224b5d97a2075401846cb8d3e442a2c5c34316b906a642c81a910ba2b0a28cc81713ea2fec4e38b35165229d4365825e835306a42c58519166d162e01d803f0fca1e8caa645198ba617fc8108519072a06a458e8157018a2aac59a85ff050600ec01f881713ea27ec4f989ff124a368445286c90d9a2a443b58451218a162a366c9f3170e27ec6d089f50686104c1708de1063a27a404e809f0e0a1c1c447890516e207ac2d695d48d931184a4e8a7505b60efc7cf967d19e240cc38287070366019c447872716e21ddc2d687c90fed162e2f0850a83532cdc32182830ba617fc810851902ae03141ca81a90fca1dac58e86c904c3205c4f98c8b13fe22945c389fb1b4227d45fd8aab16522a4476f834308260b846868de1063a28dc0f1809f013a0984301849d0b5a139c2c58f470ffa2b6452b82af00360dec114449d893a2dc2364c81713ea27fc45289f319162e1c492825b88c22d5c6e98b1d15562a4453a84131bc244c41df8f9b04b609845fb860283532cdc2e985ff0a320e5423081570c8606a2285c32b0a160cca0d4d443102e27cc4fa88bd138e0a0c59a8b1d15562ca4680967d0ef2460c53a82e105d22a443b592250f8a06a228ccb390d9211340ab86cd054a47cc3e290212276205c4fa89fb17f6368461e8283007e2cd458e8b3714ea1a7c34d8ffd1d2e2b6428c8a571a7e3d1c3bf8eb09d2f41848cb4c3d902e27cc64586c9089a055c36682a523e600fc01d90c50f8a44ec3028603011e3a5c40b89f3170e2c7459b8a75152257b48988c3c9d2f00ec01f94ce987b205c4fe89bb1fee2cd44fa89fb1b422494141803f2722146452b8f511d623d1a366c44d10a91b26810844d2276174c1418643102e27d44e38bfb0d9a0a948f986cb0d912dfe40b89f5138e2fec365cb351652341c36546cd889a055c42a46cb966a2c745948a750d3e1a6c3f38ffd17291b262ff95de8cab4bc49fd45198e7251b428c449da1fe110a130c69b0d3e0d0c40d89f513e627fc5fd891b170e229487f88b516e222ec47580f904c20b8475f839f1a1a1274457439f878211d412c839e893b22d4467881b13ea24945fd802718263f84038819919e1110e8de8b93078211d2130c81b13fe22944fd8da113ea2fec5578aa91dbe3fa45c982610f1e34b2212c3c11725103e15e8c3c82af1b3436580410ba6008c0ab41cf9b7e2ada0abc15722761b242e981cf088621741ca8425081e2c1c40b89f5184655541b09684884b055c89d86c90ba60e540e7885d0fca0a0c348840f15f62a8c5838a89084a219c581442585c2205c4fa89fd1896308c48d89bb1c0220b484786e30dca1ddc758876f084a04ec11683a8881f40840ab913b0d92174c1ca81cf10ba1a4458e846105062cec40b80c393ea27cc4fe8c4b17f6322c4dd8e010bd2180c30286e30dca15f406141cf9586174c364849d02ae44ec1ca840f0ba61a44364815722760e5424e888907164d4c8108451163a404c59d8a0b1aa233bc4c88c8f189628dc53a85e90c0a206c0e78365279a017c04793be8ca744a4548449d90b240845bf8ac302ae194c24e85d30d2244ec36483950caa2bfc2288b1d102e27cc6458605011e0c4c4ff88a513f636841418b37293a29d41df82db11da3e7c8198a3720463a5c6e58a570b5a162c7a34c718f4657bc5c54b7f82ae44ec555465395862dfc59b86c915fe174c364815722760e545558b1d102e27f44dd86911fee27cc645860513ea2fec4ff88a5170e27ec6d089250fca44ec1418a910686104c1708ebf013a027c5fb8a751276194c594905d1dbe1ddc9be940d0b5a162c8214bf7877e452479a915b22963f325bfc5d30d221b240ab913b072a195640b89f31916)))) (q (q (q (ReplayFast.packedGroup 6 0x491c3bb878b172622cc59488f311fe4d0c53a961d293a0b040cf81c502f207fc1d346538fca1daa222d13b08890a160198865074a2cdc019886910b65054321874d16762a44561828505c22aaa142c343103227fc45289f3170e27d448d8aab078a104ca4f8de11a1659241d083a30342012c14243a5874a2ce22efca2702fe29922e4c8190b170d0c54843a5966a00cc43483a515851626524835d14510e961d2803310ca2cda1d2c3a5072a1dec3ea9478874b2cd40198869158600cc4328b37072a0e9419a83431522112c95c87d51c820ef47188ba2874b339c1ca439f857a079c7da847a872b00cc42d8b3a84c31bfc56040338ba6008c019425ba97256b20d4cda72739055e796807080671764019410595862b648a68a5681fb5b1454340f9914a2aac01bd5a728b500ce2e98037072a00dc01981a901f203f48b6810508822224ad485490fc600f43ba960b23561784a5c81e8820b055c019803701f203f412d87e3035245b42418481018a152408296bb16de1dd43bb91ab1fbe4cdc11191e91d8643d212dc9a522d903f62e98157006e03e407e8aed018a3e8459d40fd81f203f40ab81a90066041407c93ed228a2152082c03701f24d4c07ec8672d1103e601980f901fa1e8c5b740fd82ae06a4019803701f2096c3f1885d10aa26942e980c501fa21745558ac3102e27d45fd89ff114a055c0d4825b0fc62154208885d0af2216458e8b371652527453a8edf0209096e2a487e3007a5aec3ba85e1173e46ac0f4cc4928ad03f655c8aa1102e27fc45289f5124a10445358f1301fa07a41a782db077e59ac0d9836f05f211dc15782230456017c0b38329003618ec9f141e995d22ae45359063145903e657f803302ae00dc07c85d310ba24ec0628b8b036603f43d18725095a367a07ecaa115722f9453540f981f206a49f680fc820b3e7c7fe91bd2cd503f601980f9102e27d48108925006e07a40ab81a90082177c42e80fd0a861d949da81050cae58e2082caab158658f453a928d11da0dbc51b40fd81fa435433240fd81fa04145be877283d3055c0d483a481f300cc0ab80370ba6031407c885d0f4624ec3928b57095a552440d40f990ba055c42c8037204203143218a911586205c4fa8b1d15560b844f98c8b0d9627fc4528b87124a0d0c6f0825b03d203e212dcb3704c2096a07ccac315562a44ad38b2906862fec87f891b1dbe4544170831d013a225428588eb01f20e7a222c44b2d6d00de01981a9006e1f8c5e096b0806f055c0d4934927ae0102019cb39006e219c01984448a6f27d4611946e8a1722cc45788930b1202746014037967200dc40b449d9586010468f8453232e28da01bc0370066412a084d6070e5100de01b85d3006606a40ab89030896222440187df008238fc0838109001a0eec1de89ed07de13e40d681af232e2f4495c863f15da0cd41b1881b003a27d49738bfb18464f241c5c5e7097a2ca2109c1d70e590426083844f076900de0198037166e0e2c810865302122a645418cef14c63af44fa881b1d2a4f642c54109806600dc59b838b20422b0c3298b3b0686206c75e89f4806f1724019c85d167200dc57f8109042600ca1f1c05f28ed084e0ab87ef03522c7456183e30af2174c5768b3515560314321881713ea27ec4f989ff17f6368464588a50a1629d429b86c90cbe127415b88cb0426215420890ff172622644b688cf128e14648de8d08928f205c4f98c8b0d3e489430286030b6a026c04b84eb00e2125465c48cb973e20e496d8d9e893b1f143e588550822127232fc335274d12764ff88a513ea2fec32f849c8d9315542d9877d215617a46e1805f235e295a32fc9ff114a05b46d992248a6f22f44e38b351652460c68090af05d20b9c25c888f000e224c4b6898309d614dc30187cb0d3e22fa285c91b124a2cd4176834f05b6354c8c184150d910f8e3f583a5874a0102084caff0ba606a4019844b0fde055c481940702121fbc0d4815712061fac2bc87c50626174c5768b1d166a2b0ca4e8a7507c6197a084c3f123e630cc08081090a16531c0d786cd84de094a32fc81b13ea2fec7fe89f3191627ec6d082b70a323a5c89a877d172622cc46a89651f9633946cf80a1246236521f1c81b13fe22944f98c8b08961a7c0b68605011e05245d1833308ee0ef4718403380662ce2172c1d706f60c22019c033006f216459b4033966a174c0ab8033018a2bfc5768b1d102e27d45fd89ff114a27cc6458b8713f6368448d8aab15862a4436695a705c20d0c3658ebf006e1f2c15a935b03ce43fc6a991830ffa1b8452b8e9714ea37ac56c403380662bfa15bc2bb0efe1fe2019c03316b22b0c1f88b5b0ba6207c4fa89fb13e6322c5768b1d13fe22946d08bfb05da0e443f7882b0352055c548937d0d9615e415b82e521fe14643be877f129246f423a42e587e2104432f8c33022605cc87e8109074e075ca1742b7903e27cc64586cb13fe22945c389fb185627d45fd83f105da0e4441581570f8a1f2c5b888bf1196251c456890710aa104487f82e51e3e3d5c62383e304d60adc9ff80169e3f295c0f581d705c60c245d8837b146d0b9640f89f517f627fc45290ff13e62e1c18d832105ca02640388c1296b300cc56185d30fde2bb4a2183f11e3e0d0c5ac958324f22a3a78fcb2924f606cc5bfd15304bf) (ReplayFast.packedGroup 6 0x6040fe8473091e131c253821709de058c06382cc89df13bc166d1f90a4a5b4c2b582cd0061085e053801b070203a403c8e6f0302123c263821689df1d0429044a78e121852247c473014e32b400d8381014e03a4042805f01a6331c2478163018e129c16580310b7627b429444a7814e006c663838101d202140b180c7045238140d58ba2891f00fc0538e6f03020e0400d84a70e825a5ca51848f288e5b92253c1fd014e39bc0b3801b070203a403c808500be331c29084ef27b2129a277c38100360b3c2e082291c0a149c0d584ef001d148639c873f094f229c44e84a7102e27d44f98c5117f6322c2f48ae515ce180472944a795e62c5458285e90d26263a239c0a700360e04074808500be11cc75d859d0b261d044f6852088e7006c1c080a71cde06042638cc708e6129a263c1c927d20102253c01b0702029c87380e888e7176c163c6d500661b6a0fec1fd014e006c1c080e900f202140698473042f12a400741fd80360e0405380e900f202140698473001e0fec66381fd2cbe00c20fec4c70a4a148439f85bb2bee15b441f40d78bb6003a069c381010202ae0c38e64814f029c05780ab01ae0e0400d80d30bb6003c0e493e9008213cc29085bb297d034e05380af016202ac1c0801b042e034c0c381fd0082251c263800f03924fa20fec03f26ce003426381fd26d600c210bc0a70ba20b1c256874101ae0e04a358e64814f0b1c3a080d70702006c05380ad015225244d8805f0102034c10b84a7127624144f6c4ad28d124ee2df85c3008210f45f249058036035c1638741011e2414290421787f611cca63947f03a6085c0188491098e40c42778e6c894f26c4069808100be029c4a480a9058e1d04063873f0e72035c04783810036129c49d84410b4a4a3400795af17ca131c27785209363029c4a482c70e82031c39f873901ae023c1c0801b1cca47640b3818b114d25261c08948814f0e040538949810a4da2053c2c70e82031c39f873901ae023c1c0801b014e47f40b3818b01a63314453c89d114e2b94579928b15cd229e44e8949162a2c1434988a722dd252640b89f513e6308c6458b5716de25246d88b069293205c4fe89bb13ea2fec88b84e30bce386437544a796722bfc7609542818f00cc06340a7858e1d0406b808f0702006c05381811cca0204253890589c62ce488b8afe894f057c5f2805f0e821cfc39c808f094e51fc26385210b4a170c2b6856f0ac655cc49d83fb107d129e0af8be502c21d0439c873f011e003423984a7120a14842d292f10ada55cc49dc89d1276205c4fa89f317f6322c2f48ae522de2b9a49dcb15160a45bc6c68d36920b11cc006808f0812332cab9965b077a2d6244ecb2316422c946d28b1a894f170c2908ccb0df911ce0e483fb285d0b1e06b838100360b1c01e80af015a06042399289094e003497444a781ae0e0416381811cca020402f9289015e02b400d8473007a47e40ac815f28fe27b4387852503a60c1c27184a7006226c42e1856d0ade55cc1da9545107e22744318ec115da323457f489d913a5ad459c42c781ae0e0400d8c491cca2524163804109e613bc49d8009015207f42478228858f035c4a4838100360b1c7028229039207cc48280ab0e11312606b83810036021403c808101a63124a3f89ed0a4a13bc2788041017e0b1cb714c49801a07248f48cbd008224ec27992e693db51fc2638bd900620b2c4f64be597b25a540184b5996b22f9440b8b4c97cb20c45058c8f16ae2dbc6d28b15160a45bc5914b6f96262c848b78b0296af2c3458d916f15f9035e1c080d716ae0c2a44ecb4d15ea2c1c5928b17102e1a4c44e4b5796ae00cc31186350c72023c1de83fb28622d664fa89f31846322c4188b07164a45bc58b4b578c4618d431c808f15fe2c7459c881713e6322c7f38b3c93db27ac1148491065207f24f5c03f00760b1c1148c53092125261c0801b1cca149c29281870ad6251e5ec93fd006124160fe803f0076241249dc00f017e24b60e481f1044d241627c88f3801602fa158c2b1082a411a465c35505be4b02177c9c7241e308c37f8d0505de27a244ec9f513e627f45fd8c8b1376179c72986e3095a428a3eac1d10ed717542eb800e826b021c1b38c73061a0c2c39081350bf91d961bc8eae8d93407c01086b9810e0dfc318936501d9197e53f82d9159a290457b86df02ea44946728b5129a630044cb8bfb10d61a6449688a5136a2d2c7cc935b19fa3fb232bc30b23da021c99a45e18dbe17fc760899889d307ac4828909111e00e434d84e90c0512762f28022888b0f5415e889d08e90e961ea841f19ae448c89b8a10872b24cc89142c1909e21440b2413f827e04f418e4285967253e40198b3c83d32bdca098b328067174c011803282130d0451e4033967200cc4348ac3074a0a149fb80330d72219442d8395018a1f8c4f58aab03d20b6c0848a7483d30e9414293f7155600cc35c80c510d21f8c8b6841113d6216c43281e9293a042608496b283d3206c7e789f482134fdc01987e30a9200f45b796bb0212178439194d103d10a160198865166e00cc4348ac300660e94142844510d22aac1ca80330d72194c06286df0ba62bb4020849d13ea0b0461182db244e29d43bb878b26862ca224ec81b093a5272160c139078a27d44ff8c2313d22294913908f2132)) (q (ReplayFast.packedGroup 6 0x1e604485dd10de2b0c1f8808900f2015c185407980f221b442b836719790a8e2e9802284b728e44cc8a92811321ac42b886d00f20fc412d929712a2008c4e1907317ca0c241858089253611641dc83b50ece093c3b4963f0822003c6b384490546176c25486d30b46169459e8b0f15fe2c748b88a1d137634da5f2c9c320e62544011825b252e21ac42b886f10da01e41f8837d06ce2f9418795ad253611641dc824f001e359e2ed8cbd967a28dc57f8a91192a2c725f2c3f104fa58fc0ee91f3077232f4851800d02b600b422c845d0eea00fc2a649c39386096c94b87b90f460fc44a8802310d6215c437886d00f2017c94d83b52bf6104496881d110461ca42568bad967a2c74a7e8be4938701e41f8968b04b64a5c3d1886b10ae21bc436830b22a60d9c0e8800f0bb656fa4a8c25b252e0fc44a88c290f6e021c32b9153104a1c8c2fe4951975a096c94b886b07e2359c4a890bf138600c43df8087049e467a4e1c0790ae615bc2e9906d003a270c4118528a17f4a5c435885710de21b403c90bf0ba2174c83689c3104631ccadf50bf96fa1ea4043927692a321ac437895100f20fc441288210c5a0c2432b801f035a58fc3d48253054208a26b3c25b252e21ac42b886f10da0fc48f983b902b6359c18585d3239d34a651b8b37163a34a456c4d678772056c1b391df1046209422e803f2bee17542e885d323f2473c8dc85fc975b096c94b802b04e6174c851425b80f20fc441c8d6726da096c6fc826f0bee0c3a12dc25b035a09bc00790bf02662eb4185882321ab129439250bf811200c4185919f0ae2208c3924d678cde008a5d6c02b0266467a03cc3f106fe0c2c04090b5004601e48518309035a09bc4378857175a42fc01d825316fa003c018803d10d615046b350bf821a59fc22e83b4a1470fc48514bad90ae2cf41f8837f0616020418490b5004601e487a826f006206b4007886d10ae43547608bad217e58fc090825316fa5a442a0876d0f8a43e41da8411109943e68d19197021943d61f891f30772112408650bf87e20dfc1858079010242d4011830917e65a2c0e881d918524a5c2b3918f015a04341da9133082243e43b64bad86fe0fc485a802310da0c24185807921aa215c760886b00be286450e8991191e26ec85f95372d16074458e8aed231e17bc0478bad0c0a4e6285fc86d06fe0fc485a830b00be42fc50c89912aa142fe50c899106fe0fc485a802310da0c2c03c90d510ae3b0402f90bf0bd22b9a86ac37f0b3a4ada85fca1d1376285c4908a1913220fc41bf830b0102017c184886b10da192407783b92cfe58fc0d6826f04a65a4401885710ada1b8c86a8639217d43562f494e6a1a35ab422e50bf80364a1a4e1c3f106120c2c4e1963f010e428e9c291f2a0db0fc41be94472a3e0c2c32b807f010e1ea481e810d0076056c12991f2a0c73aecb69504b97de23bc88a5029936a26cc4908bef22293dee7bd8d5e9f834af47e08f8a842b5b443128e33256e02c410a850d0c29408656b877915b538d671a8aea9fdb1e1c4164fcf85f60bdc08f826b221d3f0ea6485e69f771e8c8364fb597f63f0a13cc27905a93e86326855b10593e7635386450c06126c29c48b19162211c422842d0d4222ea79dd17f0d4e3cea64ac69d19293cf63498998986b170c61a4f2d8056091c9a24f1f90521cf44424e238cee388a789cab714d228ac736885724522b8275ccc5f19ad39b65718a69156e1794515802315a61a5c8674e518efe424271fd1d7108938ce1bf8d731eaa05546f44e2ba69e3ae270cc1d70e46381600e85288bf715c418794b90bf61a1a4eac05f010a1e662f48af689df0dc473d44c798462fec418882d0bce09ac08f8561115e226401488cf12d227543cc8e0500e20bc426384ef13d138160018049247d1e665fd85e70ac2248425e84b10f32131c0388049008e27a43a9864c898f2fec2f385611ff6131c4454deb8006011c32686491bc3161429c4dcd8d3a1a4c54d8033151536ce79e8a1c8d1700ac3454d95835e117471883bb07de04326c6d127146910961e184249aa72d4434b8b169a3f3e445624d0b958228d481494ac9a134e8c0684d05957e2a345198d0d154d014e4e080531ca132567158c948c2f28fc52f8b2515962a6458b8ae1160e05d489380130132185a67ecbef24a5332e4ba8f8a998f24cc7e3426189b6107c1304cbd87720ecc0ad913c995b10441d9950486433afca538320991b280457c4c519516107c55e4c49945e2bec6a48aba97cb211c50c8a1d132226ec2f78ab915ce28b45acc175259d2d5e39e8bf893db20b4418855b136304649b749499926107c6e68a18928f2a3434b8a8a81f354a407c8a1e9277547c0184905954e2a7c6af8aae914f3ce4831489d8c6203b407485fd025e4342384c78d24b11b6e0589466890b35cc2428f548dab07640184601837e1e2c7dd459d8bb63c3c184452194e6433c58d450d8a1a0082277d0dd0e0a1e62263ceeb05ba1e64253c70713d1123e85f8085107a42ac26885fc89173f7cb754473913625c430286031b96000c27542cd806230a470640d38a821db2053c38101a6017c053830a842f2c1c6548b16814f034c02f80a70702122c71940d381a618bc31c8aed196e2ce20fec73927b1034e0538381003603a466380d31cde017c042807902ce) (ReplayFast.packedGroup 6 0x1ab49984df58e6237d2a56cc23124220c432483bd01de0eda9e9c2a103ed40b624880d904da0eca06cc0d905a53ce600481f6811302245164c7194b6291c9108a58882f105420b83c127a517ee3d1901118e217ea485c4191a463ce482348ab82ea0d0481642058066221a00bc33f08260af44d9890b12a634dc0a385ad0b66110c4558b71002e079c10254a38ca62d9ca894eb38dca3acc3714db39b66419276cca6d1db21a740198a7e9e77026479d549f9052187444254998c4a0dfc39b80b1256e468c7af918f035e5ab48be8c528173418cb698615007a02e2a3cc00d2afd417682e8ab6a8db01f49b450d58e4a133401840a981524354007546b9432437aa34c4031851516e040945786ca0c2a2fdc5fb107d5126019885b0d0d50be34b8d34a82b01f4187538980fa003a3dcc7b92cc11b0e3619388a8274a6c185495b945a2ae457481751b9e22144ad8033137632a4573540d8daa0c22488c357057a0f1420c891119114ffe9ff807d01fe0c2c1da813706f253ea9ffc37f1ad93cde3cd8f36a05b40b46d653fd8e6a0b32665cccb136d4fee6ba8d38a7ef21dc43d8b4b19122b329f7d12f0b361dba9f6c24f0e4a45f489791eea7d338849ecc1271c49462e414873b110901d606780d1008a01d2635d18b05f6465417f82df07a6432a10ac3731eaa4adc635821495bf2b7c53f53858c6622126daca3b152a2c0c04c915a92a300f44a84a8b94de299c53f8a6314da1a9c5ea4a0194022af46da8a8a896f223c25b8b92a53b1a1409b5237a53a285a8bec76f0b361dca61fcc3f007e09341d982ab22eb176c2ec8e7d8ede1dd42b4854c987f30fc8ba8308987f39f41b38c3f049e2d9a61fc3b307724e9c0ad8c3f00821b3c3f188250c2a165c3ba4e7d9cfa0f941bc9175ac7e0c2c1dc85d125351bde37b8c92a2870f5491b502986d231727e0c44722853de6318837f010a03a27b2c03d007e116a7b1c2bd1b861ddc7e04c5589f25b4a4d8c6a7161d263e4d8864881af008c3428079270a21ac42b883d01ae29e45388a6f14ce29fc34b902911b3357c53494d51ef1148670b801e81af2c745768c5500461a1442b886b270a01e406b865f1ec623642908ac7219e28ea46ccabd146205d437289b7136623745f7917d131e2124047837122e91486011868500f24e14435883918aa2bb406b88570cbe3d8c7898ce51452236429085e70e6e12b439248d999ca17fc3108e172d2e0cd476e898f05b2252450c8a171aba230449081a50c8a192424f8143009623640514f13931a2fec5f789b51abe3c4c31096972b85263e649898e8cbf2b3458c8b4b14820d34672865f17f62a6c4da83711b5a385c78940d795da3154011868510ae21ac9c283872d9e189473d8f65167a4f644248c6d2b86104491680d6a7c72cdc56c8f7b16514f6650c8991277e4f5e56e8d3d16594efe50e93b59376542262ac0230d0a20f442b938500f23b0462a94d3277e4f5c55c8ae915ce4ed451653d79d822c7456193c9a19e28da9dfca2314e229bc53393b582ea40a43724c5580461a1403c8c5514e94e9e1dc83b302b6117262ad3b500461a1442b886b29aa31549df8b3698ab1d347608afb16122b446368c55274d4efe58e8b0f15b22cf469c8c5518094ed6011868510ae20f49c294d515da4efc9da8ac2a77f008c0be8684a76b3b041c88b1d161e2bfc56c8b3d1a724ed44da892122294ed68e68a19142e28744c88c8f124226ec2f38ffb2376192432291c72767051c37180f7129b15ec4a650c79576299c54190c71451481e9039252931f298c8678a248a4314844c78e6c8a4328d42908ac0931f263c7bd8a78931f12f49d9898f1ef62b1a9d9cf7b1475263e0368175131e17ba9d3cd5f16054e665378abd1616433c518539194f2288c5388a671b5a29a29c2c02310de1a126bfc6971afd4df69c083b493f30b64b7340d793f2035a9b6c9912bc94dae57b8ae915ce539c961536986ce47a40eb9367231e31cc30680baa6cf0d9c8c7803b02be51220c7d687031d4d960fd968ca2ab17a42f3924500d6018c8aa5353849e0ee280ed01d10594d3e5468e89154d4d262eb85d5001e13549cf5345a31a02ec0a98136830b1b040c24c318e4e1c940ec8c30a68729043e38a38a66b09f40ee52e9ac422d2a3e1c27d0f854b9e4168b50a5b71a5c57452cf95aa1a5c57152c196662c6c34b8b0ca57b10e41d9528bad5a314a944c7c7168d4a1e5868b1124f62c4a93cc3751d5e2f6449d527793ea27cc4e38bef1d2651c292ccb0716122a8c581939515f119062fe85d10c8139be2b1876c974f062c31a8e6e95bf2c2456f8ba72a6948fe5558ac31522343451b5231960e28bc5368a4f22bf335c8af94e0a44b2c4c5818a7914762c845a4869322ef05d48bb51d790524ecc75d51cf84da0b4a8d7caa305c22a228d1c3651ea916a688b85a8a2db1eb4641515ba2e22fa48bf514b8102102a8a2cacd00662af289dc88f092a17aa89bc8ef140944d63a98644a26700cc899876f0eda4cdc0179332a26700cc3d287a726664cdc3ba5117908a0a5c424510f8e721ed287cc5b500d11bd654d91b715110c1639a89ab09aa477c29486f5060a17f287aca5906e22a4a85fd17115fd41b657e8ac1295e2aa26b3cdf90bee4e325f2c1111387064c09b4951807e1172044c4bd1455))) (q (q (ReplayFast.packedGroup 6 0x2c4a7bcc6b90061360e0108f7906fe18c46c181530bae174405f55ad810a52c21cac3952391560e19f82d92b05462e1b986390162468c22594f3195e462aad4c08f22fd5656201830aab0706fc952557f8d3a26345fd899117de30e44da8e011bfe445c7cb55738b322f32aaac3d505b231a2aa6caf116262d24263cbfb098e17a2634cc6905ed4a969528cd6aa930214869551f8c5a462aa88c1730dd12d5e30c8b56aa03535cabc90569b9b299c20f8a7e9b0f2a346e68a88875b2dd41ea83ad1b0d531e5688afd15f62c04ae58b02a8034284a884b6586fa2d92202c13104f60c1c20253e7943a4e3e4dd8d28a34f2b642ec8b0f198e215c36d886f234e1a5c59e51a795222b0c6af89b317de494c59e5155854e07ea603d15516791c7e0d8871f22f91b6e6038b6706e61b6c65d8020998f301c06085d10bb2176c5b385ff271e5b7c6e08387165229d458e8b0f15da2cdc4308cbb10f63ecc59e8a9115860f548d38b77083e060c16c833724ea1aac3568a0b00ce331a9c7cb1d10da2c747678a7514ae301c01086db15224e3c56192cb16754e3e4308b3c8db718942e885dd06e61b6a965c2d922ef0d2c1d2508986962ddc1ea860114153b3e43d8b1c980f4b2c58e8cff167a17445768c071aa717645874c0796ce176c2ec85d119fe301c84492cb22ee1a5c0cb938f1d9e28ec5108d5f0b6a26dc4da89b9132224846d08ffd0bce3fec32284b10976001c44589831aa622ba767c69700da33944c6899717f62fbc47788e3136a191432486e30dca357c2bd813b14b60d4400980cd0462445c7678ef4a71f1a5c5158ce5131a2fec5f789b515ba08c469a8905245a2b6a8bbc5d10bb62d9c6e091558d2e4f8a844c19714f2288c5378a6b14d229fc2da86971abe3dec4db89b5137229cc4c889211b42179c2f48645096212ec0358063000e222c4c188af1aa6290c6e0c7372801354e72882650f9a14e2603d2cb19fe17448e18b67032e17642ed886b10f245546038abf14662ba49148b24980f065c4359155180e2ae45168af725b645dc57a4c07832e21ac8aa8dc1180e2b2c51f8d53219d37065208acd1b8257d2603c19710d645546038697157a48a45184c0790d6301c0cb91552732422480093611ff6179c7fe8cd70e5e50045e784b1140a283c93081b3112623bc4dd8bdf11d21924372816d01ed42264358685131a2fec4c888ef136a282c32286490dca568c41688310a5603bc0b38777077a47bc09b83b92dae06b4844515594ce288c5378a7114d629a453f8a7d0d2e531c4db89b51322308c8aa83d71061300616c8c00a26f44dc324536199ca02262f3808914694b2e43d92caa65f0eec9b083b2a2eb2d9cade8847049e1f148ba895118dd4bae4aa907ca59721b451b8b3b0ba22bb4561922914e949869658a2924c2288a965d2cb06a20d3452452cb94ce0d5c521506b895e289a800cab919ca28a2570cb49159628fc5928dad15c133fe43185d119fd3c4e55c8a2927ce299a6b8c3d519ae282c4c889271ae23b72736cb67271e45d267fc85f10c20a7a666cb1b163e1de4590495f94f2257c5394c79aa3e2bba603ce6d159d197e01b886b0f461744011865f10ae21bc5b385db0bba301ca499011130245f43b7854d0fda00b42b3803b0556043471292ea980f176c5b387a31f7647bc9658ccd1bde3f7232fc5d10cbe208c4ebd2d116cd197e01b85d10f461c945c59547292601e483540378bb600da14fcac3146e2cdc5768b1d15b224ac97a40378ba2008c4378737246a552401b8521146e2c3c5768a750cbe4bd210cc05f198500de01b81f116cd00de437873710da086401b8b1c843348d443583711c2e007c11493d1053e416c997800e806f3c4c435886f0e6e48d429094fb043200dc54a8a83144a298c5428ce5125731e46d6414f93224bd201bc737246a21bc290814f1e2653ec2e8886b004621b410c9547006e06cc5e7414f99fe275c53340379ba600dc5148c0114cd00de6e980371476300453c4037aa9a255c0a7892b180e00dca80414f9ba640046b0814eaa9b264449395012002104c627814f829e29a210cc5210ba221ac011886f0e6e48d44368e170c4255343d18b8b0e4a0864aa284d3266602e2aa6c86b10ae5414a9a95952b79148639b92352d920df42904f138ba221bc39b92352a923c4c576554990da2c72789c07914ea4bd451b80790ba2008c587865f90d6197c34b90cf1e262b1a32fc5d110d6215c32f553590ae2cf297bd2f71431547e51c8ce514ed22ae6728a74829f374c6b08a6514c6104c2da817514de22ac3758699012a053c4df5001944a288c8008a26915716d46e981751ac229945318a6f14ee1bac45589b7136a26fc1e083c31322248445285e708f64d6c25d852d237a1a5432255019542289c6728a648a5b14cc29654fb8ba22bb279cc991071539de196832b1e7239da6f3cde7008153e63538afea5b74b6c5734d339a662bda6edcddb0bcd53be0f38a56914f54145518afb145e29b455d8a89114e324aa70d17114d9177e54085df15413fd67fa8a72a9a70b6454840b38166003aa68d253161d533e1be830aa8c3518431e49b193622bfa3a8c7511619531e5388d4914cd4de615e87ef26f152fe1f891530772015409290a2a95f401453a495f94d242bc53545858b0a08ec48c895f0072) (ReplayFast.packedGroup 6 0x29265908a7114a6458c55f49058eea15342cc88551206104448289b5137e308c4528f7529fd2416570939117be2a9455386931209224696e87350c5a135430bc01d2159164e430807d110243043d2879b10c6185c39a89ab0c5a13541c48f5b0e5217442ea8083035a17f4864812926a6164c28f933309f2167c3ba46178ba2218c430807d0f461e6c3bb8b370c2e2c1c57d8a6d149e2b4455d87658b6a22446e146178f361e8c860888100fa2184431876500421ddc5248617011e3a647158a0b1eea2cea74cd40b0bae175400780bf02be3892715cc8f197f2c748b78b0e94931e6c3d190c1110201f443088630eca18c459b80830eee059c097812d024617f438e84cf0bae20a4007833526a62cecaa7882f1413284445283a68ecb1ddc3b2899e934b016c05e499f96062bec9188aba8ecb2cec7838b372b72266c4cf8c231b422b0c5ba86c9a6f2290a30bc0830c620392160c7e50fc60b0402045238952148c59d82bd1c562aaa291c523148d17362098c208a47297c529841318422882254ca09145229241a28a82826b2a9c5468abf146632fc57d407d80fa220486087a50f461e6c3bb8dd7026a1b2400e85cd23d6218430b88630eca1cd44cc8b670ed61a149ff800f094a12a48568523104a1694185805f1ebe3e8c74c89a49f472c1c7708ae49ebf2c9466e95509d33351c3498a5115ce2af46e18fa30bd1269658e86e3136e26944c885e915e126964db89b91322323c6d085e92796370c526499983a2403475b93a103f51d962e6807d0f4a47ac30b886310c21b2409a87651c4221545b38691152228dc5618b1d13322bfa3b2c7a50f3601f42e688610b9e47ac30b81351bae220486087a322aa113c2268853201a01043b5868527fe003c25484ab0b45185e3f287e30ece010422783b28b9b17344118f5e8b9b1b2409a8dd7110243043d187770b9a0cd41bc8765134a185c0e89479270617441de8b3b2862429a30bcb670c2e20b4a188a0a96a707440d849a590c201f23b2c07d10c217341bc83351bae1b2400e813500fa220486087a50f461e6c3bb85930eca10444d28e990c4218b42f1904916a61c8c94285229d3300748fc85290ba212b450a85e71c332bd45508a2d157230845744a159322282c80947658f361e9403e81350b9a0de42c98dd70d9200743b288251d7628525a9c729095a132c2f3800f132250545059480942b209442791f90da239b23b2cdd70d92007409a807d279e215441287e50ece47e470c81fb03622d9a2e6cdd70d92007409a807d0f4a1e6c8f3882910c647a43918b6710c21dac31e85930a4612a427c8e990ec9164e2e685930ecb26949e746c9826a01f46eb87a721821e943d1879b0eee21840408b3721da0dfca9b8f5f2d0e20a464c86c928c2016c59d80bf142a20b40af8a0d10aa36843e2848b820a2c7209ac07d1bae1e9c3d283671ebe479c8f49367231e016c9b4800f1f4a12ac09a84510916528a09ac25100821f8c3ba407da1821e9403e91eb1f4a04d41b38d131ebe51b41854135826a01f43d291eb11021e8c3bb876516ce2d4a7f2c6a71512107c55d4b53967a244659d8a91158626c45ea4765849e074471093a1274d04d603e87a51f4a47ac3d187a721821ddc3b2837906162d4c43d83b508224b445b38b3d291e2cea03ed0c100fa1d9403e888121821e8c3cd8911026a18a4442491192222212485cb3715562c3c52b8a3715862c7415e890a9223541459e80870eee19ec31485fd0ba22cec3919383077a26c482b479994661a5c518407d8f4622043d390c10f4a1e6c3bb8dd72b7e3d7c8f3891117b243b443d830b00be01f49b48b3b105a282c4c88799105a28145f78a0b132254a42f492da92232cec6eb95bf110a414c4148637293e06cc8f48fe526d2463c03e808f06160ef44178a0b121e323c4888a572b9629049fb8ae2ab9745fc57f49119626294458c8a31154a2af44888ad2ab7f0de41b38b3b1fcb20b45088ac3114a2cdc7f28aaaab5f3b04a479529245e34caa47cc9d21bd4c469888ac29b6b36d45895431926648fe91f8afea5671e8c59d506ba91e4acc835823115014ace55a8af71482298453f835100da4aca835c231297641ac532882d00da282c7f1c991124e17bc7f189f89963338451b48818546031c3d1879b11021e9c3d287772b7e50c45a48b47155e56bc6588a78ab5f0cd4ad7935714b556be1ac835d158e43b451d54318bb20a8c01987a3110243040898aab16762cf457f943113ea27cc6118bef187256baadfc5d915fe1e6c3d190c1022600cc44082a3166e2ce459e881b13ea27cc5f78c2318722aac59d95afa16642648478b951e3237f2a33d1e927120c2a969c1cb2a4941ae8358a22a29738945e28bcc910343040808ba326a600cc3d1879b0ba6008c3d293811101428e0c586350df932be30d8cae84df1a5c636407f826637e4337807f04de428a6a3c5ff0dbe1a4cad78d469b2b10b4725884c91e3180c2f386e50dc646ec0bb857d12d623c2061c9f301862fbc88b471f9c422d9a27ac0b106e600849698e3328cd02be2ed8b670e3e13d430a80af008239b475181c903a21d1a38fcb6706fe365438f8245035a093c186914b06111c7e38f81b103921d1a6cac03f007a17745b385db00463c3c0d78d950b3a14241de927523ce45f4a7e55af8066)) (q (ReplayFast.packedGroup 6 0x22e03487370bae175400781cb0e5217c473d838309de407c2e8807d11021e8c3bb8b3b167a022c5368a891576107c482408b81161a9c5008a6e811748f4ae1406980d2123404585d11121022e3d18b3b0f361e948608881011601a4246895b0b9603641d2807d0eee1744a4686dd0d4e29bc2578aa48dbb553c71495908b9718a433d85d50ba2175c00781230dba1bf42e5858f0b2a2f3236ec24f142a049c07d83b30dba2f14ab94a159c4a452c2cc94f2824704b4091935292b703643cd87a30116221206cc79b0f4a4304045806900fa1e9c43d80d928a512363d1848d167503661b684352c2a4e0409180d90921123603e8a7500d21ddc24692dd15da185e30b8a36891b2bb43cd8021074a01a43d18881011643043bb848d12b62c3c4168a0b191e28dc1b98637031235cc07595a915fd256e3bb861780da3b82246c82d14162644672882d141e26ec2468523945628cc3cc8f70891b282c4c8811306e612344428187177203b2246ca0f137628145f7862521be3b0458e8845052e2bfc4cf8fbd2d7e403c82f43a581162cf2034c3a510f61e8c59d808b00d222043bb8b3d105a28145f78f4b109101a61d2808b00fa1e942088069091a185c4ad945327023884291499f941e26ec3728b1c92b721ec1d2461788220e94045807d0f4e43043d2879b0c2e4e0406c95d102460ed230bc87b28a5123639a806908220e94045807d110243043d287a30f361ddc2a7848d10f639fc5b384871c4241aa246c54f23861cd42f18f5b0996003c02e848d0c663b0456f937d2b5e2cea246c9a7091a121c43d929c80d30e9403487350c5a13542a785d10c2d01a63cd83a510f6022c3d1877716762cf459b8b1d15b216d44168069141e210c90243a58f46022c3cd807d074924161ea90570ed317444d843a5966e1da459d83a514fe298454d8acd067211121d2cb3b15860e945318a45260611121d2cac32b8a29d416c83a514ad22766428b508ed3535c59e47239b9a298a283c41127b232b2045c08b0a0e218c3cd807d166e1e8c59d954f0eee3dd438eca11114a1b265488a571586435c55545078f46218403e879b0eee141c4318b3b163a29d45618f3f16ea383c86c4593905a317c80045078a0e022c2c9886100fa430408987a30f361ddc414833510c62cdc36487230e5212b426587690e3a241455c471d8e3a2cec58e882d14162644aa98a0d1b42282c4998991113a179c5268a870376370c16c913121ee3ac244eca0b1322179c572471d913a1c72482cdbd159522766de8b3a906f2b2c55d869320391da62ee8b67289a4d92391c8810f4e43043cd872303b6178c3b287e309e62f34978851e8ecb0024006944d00822f0474c46c98f3601f40458863166e1e8c44088610b261ddc291800d0bc62f3c66381b315862cec4168a0b141a249c6d08765259a1b223b2ca451e462a1238ecaf514d62a1caaa8ab88a4739c42528f5a8a1f36ec5ba450790c2164c03e879b0a0e1c743128863053d141e43185930c4218e439a808b0f462204430807d21821e6c3bb899f17be148c2f18f5b095a143c28384cb001e03fc3b283b5077a256c2f38bfb13222c744da8a0b105a241410b47658eee104442888531782168c3b483b9077a256c2f3898d13222e1c505883729d5148e9308a151e26148c76e408b9102164c03e808b0eca1cd431085e31eb6132c007805b104a463a3b2c07d0db6022c38ec59300fa22043d187770bc62cec4168a0b13222bb42f384ad10423d6a045c7a3110221842c9807d0f361ddc431808b0e3a0dcc96e8b3b166e1d9457d8a4f15a22aec41682bd14911d9659b8ac30eca29c45298ae9105a0f5466d82bd0696284402f88a51946059c23e4765804222745288a6f0eca2b4a524ce0f1a1d22764168a0b191e4db48b7805f011e03a238ec8610b261e6c431807d003a0a7c44085930116178c38e873510c201f43d3879b1eb6429401f87e31d3a094442a877522664bc4293471d8e6a022c2c9886100fa22043cd844b0bc63d6c85291d7279d022e431859310c201f444090c10f4a1e8c3cd86db16ce4b7439a808b08964fa2045c5dd011600743428777080e2f9401e91852bee4aec9db85290f8a12b444e871d120b2c945658175147d2276930871d169229f452f8acb15660af41df8bdc8e3b553c7ba8a0b1422264445285e71b9d164e2e8859310c201f444090c10f461e6c3bb88910e3a18c42eb85d50be2003c44e8821001e218403e88810f4a1e8c3cd877710c61ca4930899f036606b4482489d90c62f7c5248b3a8e3b1e6c43087a30b26218c448807d110243043bb85d70baa003c44e871d0bea17e4414837317be2cec5248ae11c23112c75b4ae1880e4d14570845317c92b8642a8333276e1664897489d8b26218c448802110c24304570808306e62272570c5d50bae164c431879b10c2224403e888121821e8c3bb8ae10baa175c0078b3b17be292470880bb1c26112c208954f1dd220ba709c8230659384601d845310aa208c73b4a4982261f143f287e31baa010409c8e991492553c7088e130b6a16cc2d691bd156d3a6607d8e249c57344469f8ab697bf48945634ae1801e1e6c430807d11021e943d1877710c61ca4930899f036606ac0d68b3b120a1f143f287e310a20104199940f2a9e29d44178a0b141a249c6d08dc92789) (ReplayFast.packedGroup 6 0x370609280589b7b1e2c5944dbb8dbe331a6dbc78b244d32262578a66942734fc50991b6818b031458740c9952218c41b988791052389c39e8021191229d456194590191366e1b290b49aeb48244184d7380f603a26b8ccbb16cd0e5e34989f513e627f46118c8b137620c413589210c0a36dc37289e90c9204f402688af072e4fca67eccfd140935668d2881e8ce319c43014cd59ab23292653c8eb2235129e17184a6991b1ac49254c89810a18c435c887721a53216a2c8b3a98bf0f948fb8361086a31741958059076e0a840d786cd18fd016602c81590b39016602c8159001530de4f98c8b13ea24847ce4c25915e1c240e0871a97ff205c6128e4c97cb0cf416c911e97bf1ab49354bdd8bd2179c7fd90cc82bf057c05d4bcf8d5e30da27ac62509e9086610c85e897231cd43da4b6982ce35ca57cd5f70f692b866ba8dac95bf0dc478f4ad38d26421c6d84ab19e1a45ba545c631105128562618e370b7100d632486451bd603dc01a8538940307546fb49e58faa3a924cfc06b1825256e40d89f51846590c0b54929a48e3fb445791731223448442349058f1e0f440e08faa91f3108c6fe48ed8f9e2366210884691571a8c0a086e4914f1a8c90c4891835e1dba440c2df00ce0bea41bcfe90e2e1c540dc84b69017430461848058ebe1d843e587c921851d96383875c8df71dec3e390f889fb13f42f346dd96522b6459d927f15d91b4679f8b1c873f0cfc1cf469f9f362ffa236c82b08d919ee42088a68c2f17fcadc4445869611122f8c15d2a1d177615180c684c300346e0410f869a450a086c31304c103fe0198b0e801f03fc00741038206003a03bc077001d017602e800e80af015c007405580aa003a02dc05b001d010e021800e8017002c08640bd801602f2004c009021d1676004810c8223002408840bb801202ea05fc009017d0f2e52b8a3715b22cdc6448ac2811b17442ee8b670bb60f2c197832d2a7a07c4787844108963754620808d237e16748f48407004217c44308e328be3185c9c588590a11101e27986230c2902365b383cb065e0cb46ea840708a61774019844b022211040f885d10cf6023434f81910be2038c073862300411a7e2ee85db1e1e2d9c2e88865195e1a7a34dd0c122f9101e1e5832d08a61774019844b02220cbc5b3953d1882375422085db1e1e17440168407061219ec30b84f30c2a188c2f84617979e13649c588050e55101e1e5832f16ce54f4620832d1baa112c22084110bba176c78781f10ba20ef4098830d080e216430b867b15e629ec558869b0d3f4e2c5e7469b959232bc2798b230c2a313c3118a3c8cf739fc36d4617966e3b2452b916b158517e6959917c87972d9c2ee8033016e0f2c22592b9035e4d8c71843cb8c2e18345b385d101624b442fc83cb2422289c5328d5515410f2e05b85dd0066044405885d114ea28dc16d8aed0be2441442e83ca8c2f18345b385d101624b442fc80b70bb6177451e8af314f6185c558806d11da2b2442e8441169a4a3466a835114b9185e01983130896279499745f9934e1b6a2facf6508b60aac73645f194ea2ce45768a3715864e94a628aaa8baf072c11082230e72007a2e5c6150da21b3c73645938b7e13cc28f45238976367a287d15d1a21141e01f803b058e194a1d2c0830cf6329a112c01b16d101f644090c102261e8c3cd87770e9a01f4034808b044a0e941d68b3b0e6e141c43d93871516148c0d98729095a244457b850f1599148e4888a9b159a0b6419b92a48a0f2bb430b8a74875b1ddc3cd87a32182044c440807d00d2022c3a6822510c20e9657683a5166e0eb4246882d141628344c88da10a0e4c2c5618593163a1a7c349869b0a462b4a2c9caf915f62b4434c86950a4749148de8d0e8a0f17a45dd8ed919ca28bc76c8ce50d2628c2246cb17164a1a4c58343ad90162cec1d28b37075a2c741898a0f13761b8c6af85ad2d82282c4c885e7141e26eca6486e50bd228144778c8f2732312480e864922de408c8dd8dc50a72050c05088db13050eb658e8b37141e26ec5058c8f1abe2b6498593cb075a23621d2c70b08c2218c59d882d15fe2bb47608b1d141e26ec5058c8f1322179c3018605074a267c8dd94c91bbe04f4261817711f225a21d2cb3b105a2bb47608a0b133e26446e286fa844b01a403e87a31676089427786210db50c7e2918a40844b1e8c440808b044a01a439b923500fa1e6c3bb831f10c60e9453a83ad8e6e164c4168a0b132235c40d98d9b0e510e960458aec863f1cdc91a882d1416283c4c889bb110a0e0c73f936b063e38bc53f431f9156148a112c0690e6e48d40ff807d21821e8c3cd87770e16218443d861d293e13bc19a8b3d16ce065c59d8a75044a093c2838ac3246e45d2112ca751ba65414aa78ac3105e0eb45058a051422249c5f788a5229211dc23a81c511fa475206cd3b5141d022e03493490e6e01f444087a721821e8c3cd87770ba2175c2ea901f001e072c39485f10bf217d42778e7b066a0e0c0458861167603645378a6314e229b45338f3d144503665ef801f01b2101caa78be5105e00ec5058a1105aa24cc64788a5044a078c5c88a91063e529c1908c8d287a4bec8938aba81b31d9412787e318de06c45e6841103c614ac06c8b751416283c49989bb239224a45428dad1449036655e8837157d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28c2728cb8b0f465514392912f09a6132c01f91ab199538de25690109c5f4e24a7b4e13906236be2d485e8819f05d41ab80ce976f17543b5824f199645f45db4d1782b6167267cc76b049e2e6c9a94ccb8ede1dcc2cd854c976f261c5b9d4f30765080e20f82032a152b863bd8d7e94932cf459d92dd166e153c5ea48a794fa4ca46bf433985462c3c4378b1d03fe17943858b3d0d2e0ce496e84f5101a2b4450c8a171e0a323c49082df05ba180c296cee30c890ce64378b1d167a036434b95851432285c50f8927124222943228a9129ae2b0c16c8339132a0af40f38cf922923e6429645918b22153c442483386fa39ea2c8c9ab110a0e0c00e8590812f025c0498b728dcf2b445838ae51b7e2bf2368c77b0da112561b98a8a870b0e1454541479b5a28d206cd4fd167a59dca7e8b3d10c62b0c59b94fd167a218458e8033166a2c3c3bd80d9146e12540ba8aff0d263cf43728a91136a308c49092271066192455583bd01de316a06ccac301b2335c3738a0f070e26ec0a394d515b1051ea7e8b37167a051c0198b0f10c22c7469c8c9915fd036659b8b350ef653f459e8033161e218458e814714ea0dfcb68882915fe20b431c869301b11b9e52b8b37166a1dec3e58ac329fa2cf44308b1d0f8a0f5466b9089088a0d2c5058a0d140a28445948411124e368447788a5074e05cc0b686e725ba4712373ca5700662c3c54882d91ea2215429686910c89125656194fd166e2cf44308b1d146e1b9c52b801d22be29d424a83672bc22a4459b94fd167a218458e8a3706ae0af40ba81470f8a283c50889bb114a36b4957847d08f62b6455583bd0822188405c8bb7076a13c42798daf00b91b9e59b8a370ef61b9c59b94fd06fa385c4538ad88dcf051c91a8a3729fa2cf443086e71639125659b8a5729fa2cf40198b0f0f921f2c4308b1d028e20a4310849515b11fce68f86e48dcf29d459b87f31b22283c50889bb114a2b0c1a686e68fe729dc5628cd7069a283c50889bb114a1b9e3e283d502ea4f9423e84110fe6215434886e68dbb22d429688eb01ee193235cc42302d24f92281c69d23321b943f88dc5141620b20a3d4fd2a6a051a276d1271509125600985b51b22282c50789751376140c7c58d391abe125435c84ec8da329246c846b98d322f9a2eec37f0c621ae4aa44147a9fa2cf401985dd0e6e051c59b8ad9167653f459e8b3514ae2c3c43087c90f962c7436886dd15c2364236ecb0f0ef62bb44168a0b141a283c90689911b4226ec25d85e91ca2357c375869902362e522eec147166e1774a7e8b3b15b210fca218b3d161e218458e86dd105a2b8650789bb1a723322453cb3d1586218458e8ae11059051e59b8b350e6a10fc59d944329fa1d043e487cb167a2ca452b8861163a36c465a8a0b141a28444e48da1114a512c9078a75036606f40a38a9110c6295c561833f057a370c67c8eb102e60f641d341478e6a2ca46d88a11114a283c4dd88610e82295c1b38d13061a0ef40a38aff10c62b0c15e89a1146e462c6f6414786ce0c3402f8d13077a00cc58784fb0d26345c80e8f6f12c2218c45d8147158521365619583152118760588f55231e093ca798407178a16643ba431f951a2c9c3288b78800f2aac41895a1077a53dca654003961e38bc30c861d0c4a1884001800714821e6451d8a2d1abe26dc4da8991184617a4418805f077a575c36d4007966e186431086250c3a38bc001831f095a001c0f4884d141620b43bb88210e49213630c8af70c4a26446728a7f06ce275a003c5b50d2e4b0c4db89b5132225d46118921106220b46c88db104d61e441de86490c8a046424b90950b6a33942f4805f2bae290c01480131306140c2c18538800720ac3428add259e2b8c5678a2b0006001c4db89b51322308c67285e9106229a42d4c05f1c25001e18986e5000e05d47a24003959e2b749068002800f1b940ba8ab70dc616b42d985a5095a16a44c88ce50bd229a402f80632bae0c341de8bd9036620c45028bef11de191429585770eee34d424b85a9139238dc29c871713061c0c00345a99352282c6c88db11c6d000e18f8add259e2b8c5678a2b0bce26345fd899117de23bc4da8a0b1c02192432286e3114e20c441690990af61fc413588af109a23944bc8f190a72000c07b431f863e28b4a738a4d19964daa18fc5e7131a264c5fd899117de25dc4da8a0b063e20c4416826b0b5229848338b4a8b53229c34b85a89c6f1a5c32292c31abe532424b857b09862f4e5e985389c5f187458e4e13877a575a707c7c723e127c61bb89f0922f2f7c45d9121122d0ede72a83b695f31a4c34e91448d531a9435488be8b23135439a862d0a5214942c88af89bfb1f343558c4c9b9b133c3954d718d263c448b745a78d2a169c3714999805e1edc96f469ba112295a057c5d11b761874436837f10f62cdc43080af2de65084010869b13322cec6b8807d0bb62d9c0e883090a123b4a4ccc37f016230bc95b8f6525151a6e011861d2de65b44436837f166e218434d80b1185e112495b9499231e10442ce81af07720ef459d8b3d29fa49d234dc69b1ae22cea34dcb6703a2093c4cc8ea30d361fb26b8cb3d17ab535ca7e95cf2be502be6dd96d10c3a21b41bf887b10c21d1c6b88a91167a2b0c7d98b29083e5b4459b878b2be62f54a7e8691015d) (q (ReplayFast.packedGroup 6 0x3cac877842725aa2de40478c4301ce22d401c808111d624644f38031034a095c801820987420ea408c9038818f2a447d188150d221adc35d804110fa031c142887516a23dac55983e5086e38e2063c3770d6e1aec020887d0c6a062c8fe80110d222a447d180a7102a2cf440c89f513e6308c5f78e89108a21243e28209077a2f641f2882f25fe3a4c0638e608413104440c89fb1856421c2488aa3148e0abc45183190411421e21b83b305361242835c81b13ea2fec4ad9600a0cf32346435053a1262e4a824cc292c51403e2e186670df93f961bb830913e307445b346dd8f1640744168a0517de23bc69a86dc91e7323423940bf831617444f8816111e602fc02d4fab898e32ca7d1cfa3068e2a427d1c0a714ad3dd63d285412a8932ee1b78cba97a30dd4782873303ae0fe45e84f718a420df40464f5f877a3c127a8c82d10621914324826b0ab604648e94d1d85c6347246fcc8b0c0a02745f78c391092445c18a88de9d970d9c029918e92db20c45594647889e0ecc12383b501f600c42aa8e210206124c79f80ef00661d345be876d0fb2216c7a88b67102e27d44f989fd1242322c4dd8b1d166e2c3c57f8d390b5a1a4c72984eb0c8e3b2c4b644ed89da2b427adced914e13d4642b8b389e8b24843244f3f849e091c08180fb0a8200c2791c03b007a2dcc9d3489d883e22740e7c1cf15811ae66d886b89e1f3c3c54c4f11a5f220b2787d2e1151d3c365b381ab0e4d3c1e3bc90429e0b075c1844ebb801e00c25acc32b16b20cca73bc18b06d218d439c8ba700363994ae380ad1cee00c4098813313d601042df8ebb21453bbe90d8ee983922d9a771c1d71d393a969568ea383921daa74ec3fb28b91ee6010886f0bb9198642b800682172e2c08587b90f461c94aa28e510aca524c6fc96388217042c33042bfa3c60afa74cd1570dc939a639381cb0ed5393e4e28a050e2e20bc0d983bd288138be39b93569b6b368c7344d4b95e21e2c5754cb58fb21dba64dc5b51c9d317e1c18e7a8d1b00bc015868c98a3126432286030ab23bc47774beda13249a46a54bbda56e45947aa4b5986de4632588ca9b068e2982570c2f10bd116b62d686950dc527c631789f09493205c5f687fe81ab1a6406a49af8e06252e17389e6928f16b43e492be916f226445988eb1126125c88d440f837e0d4c2078dc704c643747f7440f916e22cc4a588ad081e0f82453c11d023e03422abc00d1995005e00b855711091feeb558c9b1d191e664228c51108d1ae63a88a35151e350c57e4557800e2cf40118557166e1ae44228a1718465a8459d46b995da1f1c59d8b0f16521e2c3cc4557966e001c5768b3d002e2b0c01186df09f62cec52b8b0f16521ab4355878b1b62282c5068a05132236844778d3f1b861f3c45d8b71130a16dc25f85570d7219322fad2830bea36e200bc87b000e2cf4011886f15da3d2c00b874d16762cdc59480230f162c3c3ccc82d203a281447786dd8c921e2c4168a0517de282c4c888451092445c3e6814516e2250c35c8559097214e235cccb50bda011c7f44017967a001c011886f1e9610fca558b3a800f2cf439a8017021e1ae452486dd06f239fc8f4802310f63b046368a19142e323c611879926ce317c8c7932d011e51fc3028007160d1e667608b3b18da286450b8c8f18463ca46c8956115251b7601180171676005c087887b0d72292459e94fd0ff639fc19a836d0f321b7453788a714e11e665788aef15ce2b8457446dda9fa1b7442288470f32251c0a6842d05b226bc58e806d064e0f741ed869716223ac499f49af96261a5c59047fb9d8231b436eca19142e264461194cd18f11ae6011810f06721cd41bc91e900d21c9c39281d909a6132c5ec8e2f0061043e4d78b59002e26bc5d68b3d29fa008c53a8b3b24c22cdc59a8b0f15da2b0c6c88a11114a28144778bef141a368450589270ef60f5452b8a37057a111483e810f177a1ae47df87fb084206ec2c086dc86731cd403e8338935f2cf44d78735002e36d459d8bd5166d31467f28c50935f1cd400b8db5135d39de2e18e7189a614a24e8c9d115c936d69c28c72935f01a439a87270e4a07640e88db509a600c42658951135e47ac00783b4935f005c03487350e4e07640e88b3d155626bc59d8ac30ede1f14ad54db5804644bc80549af955608b47ef93371b722cec5618b37078a295c15e89af15212eb600b873514922eb403480230e4e1c9426984cb1f4a332caa291ab007e44ba5d6c01714922d6639a806900460ce639387251302134c2658cca802f1cd459e8017004621b4437890b16b229d452b8b3709f62bb419c8b3496b32bb44368b1d029e26dc51b8b0f16b22b0a485cb8b0f46260439293ef0ee51ca62f384ad0dc64b143014135943a26ec50c8c8f1322179c8e391bb1ff65b0c78240178546005a05cc90b1679005e39a87b927fa100c00b8d1300f21ca418483792a0a0c3c02f84ad1ca254dc4368bac802f1cd43dc93fd022654dc0d981d1026a21bc00b8c7306ce4d9c8c786212659005e436873500f23944a9b801d09f602e459e8017155502e631084f1017104d603c87350f7239440e893fd0806044ca9b84fb271253dcaeb81d103662cf403c8aab10da2d9c00bd5051b6a3b04a008135143228745f78c8f13764f2c76086e5189205d4a1f8a25002e) (ReplayFast.packedGroup 6 0x3e8c053851f0b86061437e88190d221af44fa89f300822fbc21b84f109222c645a886772959147e063887506ee21f424c8fa317e6237a278c6910d821af463688490082093444644999f462a4405f80c710d2147a063cfa3018e530c3658499018e02fc5488fa306ee2d9c18481d109e2219c46fcc3d103113c60d6802d09e216741dc851e89e317fc06092bd09e11f7659d843f1af51b2e05f837716ce0c240e690ec8b1b35b4018456da1ce4c04073451f8bfe0304278c81913ea27cc5f78b87167a2aac1708b791d12109c12e911f0b1a00060008fc684bb246c1708b791d12109c79590ef223e16347e38039009624644f48e070752097480144998bb202fa142cc0d2a51031e05f85d910e6031c1bb8839050a1ddc42e83fb1f4633141848081185206cca21881913ea27cc4e38bef0e2e2cf49608c6c818f029c05f85d110ba0fec1bb8815107e331418480810d0e15b42b8856709322c740d980bf1f46029c40a900b103227cc5f780c709e2439c0e88b3d18da1a5c94340c78c46031a24cc62309e6031e28f89f10e8902fe05f885d1f462a4405f80c7014e0ddc06084fb10d2219c24c4635a1ce0c2a24cc81b13fa26ec4fa892100661184aa684990c6a2aac1f28c1d087603bc1d986770922059c3728649161519de14d91ce8c6b206c4fa8c2300660bb4230848d0c6a2b946098831105a047c84c936e8c6b206c4fa8c2317f600cc17684610cee20c441690992c0112664fa8c2307220b8431a8499091a20b484783cf0f221f74365867795ce1a4c5744499872218d417089fd137627cc64589f518461264416908f079e1e4433b87dd95ca1b2e01489690d9519de302879100523b944b486cb15d118d64fa8c2312da20c4246849993fa26ec4f98c8b13ea24845fd8b17160e2bd431a8b24842f0f9418540c7810a0ddc3178cc528aa2f64268876b278617f4864830d1396159caa283bd103227d461180c705c219da063cc2313d220c4a5a40bf818e174c05f8a911f460ddc06084fb167a085c40d89fd137627cc4fa8c231896118424c4677877a0f944b644998fba0ef41f28677106212641708ab28fbb206c4fe89bb13e6312c2308677103627d45fd90e08933206c4f98b8717de27d46118bfb223e43bc24c8afb164a30e44ad8831105a58eca0b4499903627cc5f78b8721de447c4fe89bb13ea3ef445d896109322c1c6bd86cb97f6179c8748fd70ac2130a24cc81b13e62fbc5c390ef223e27f44dd8fbd117625844fa8bfb16d646642f3869d0932250446f84c28cef2fbc5728ae915ea1f7434e8574842f3e8c54880bf018e2cf41fd881913ea27cc5fd8bef042e0a1441c8b9f0cee1b2c5728ae9194a2a82365c3fb06ee438233bcc91048e07345c794e8850b0fec9a68f16842f3e8c06380bf103227cc6458bef07f62a4459e8377042e2c0480c8b1f194a027c34e8aad19223314040904911be2caa10bcfa3017e2cf4439881913e62fbc4fa8bfb06ee085c02f8cc4842f304caa88af11a362b92063c0bf15223e8c76080c7050a2cf43f780c108c221cc760881b13ea27cc4fe8c4b12422fbc4dd8849222e10bc33b8b17160e2bd459286491872304c10b811720bd19de2ba8ae9098e2c2a2bad1171c022472142ca911f460ddc3178085139651541868cc5077a2f6426885fd0aea159c6fa9545181a0a146138b50850b3a24559816ba8b2281a063c0bf15223e8c27d80c707ee51540b540c7817e3b045488fa309f605ac7d1862f010a272c06390ed167a13442fe85750ace54bcb11416b86ee0304230881913ea27cc5fd892117de05ac1fd8285198a017c4ea9551182644545734285903227f44dd89f3191627d44908bfb1d820a145938b1915ee2c2455a86359e4e1b2c478428593fa26ec4f98bef1ed621244229117269e2abc5528aa3085e1f343e3889b238e260c61b416b902a21fa063cfa306ee18bc04289cb28aa0c3466290ed23562cf426885fd17b6588a05fca911f4613ec0c58635018e21d414285550b8621f433b90a30d2202fc1bb82ed08c220640b58391131620644f98bef162e2c1c5a88b491bfe445c6fe8c051fd630da4c5c81913ea24846118bfb131519de43e8875050a1554063863503162a447d1837705da13ec33b881913a205aa4c5c98f131527461c8881913ea24846118bfb08c2262c59d898f984e20b452889d1131e2b9a528d06b184d262e5a88af725ce580461342858c6a2f64a2a80c703161b7c5488fa3014e13ec43e8377103227d4611816b17e60c641428b03160e36c457e431996a22d2c6c58b32850b20644f98bef13f636844fa8c2317f637fc5768c39050a294458b8b13161a256cb1d923b0f1622ec4c288af0b6e4242142cc8b22fe023c5dc80e682d727cc5f789f517f649640b58285011e039c02f85e91a6645c4573416b98462d4457b8b4b156a20c484c816b211e362c17083cf1fae5b52142cc8b170e3cac8bf8aa4818f18d40c580c7201e21d443e85d30dbe2a447d180a709f620644f98bef170e0c641428b3d1bfe46bc88f43198316031c31a80a71f46174c8078bd906ee2fcc18c86bb80be57aa18cc31101ce58fca0583b8850b20644f98bef13f636844fa8c2317f60a145598ab51546291c5508aaf247630e44ad889b16e2262c2db963b20a50a165c38bef1236190c1bb82e1167a))) (q (q (ReplayFast.packedGroup 6 0x2a2409a8ebd0a06346219dc70b067601b40378a2f026a3af468c8e49222e26d43e68f9686770cec517957f0bd10cee16c833b1fc60c9c4db8a191c020f6c88b8eb2867300cc19c4d93a28236e2627c023161d30861e78f1884c31a5c6c98e8882fb104c23085e5003e0d046108b3b10d605f46d68f3d189e098401b81a714d905f61a08413184205f26d6cdad15b13ce604883c107863f826d6cdad1e7226da851c8571979425603580631e7a05d41a0882d185a49c42b088b7115e065c00288e512f22d9c1588b031b2200d2495ca7114f2288c5348a6b14e624ac69e412b825606520bec17d167511e623c8b3ca127286c59a8ac31b4259045944e3f9336323c5fd8a190bce17a425c8e3e8de728643798a1ca10f040c1da4ef3942e248450c89910bd2045c3244e1597be445c5b8499583e25a320f3c7cf03ce265266ac58111763bca62fccd51e5524763168e148433264410c468b90f621e462f891c858f218401980df058e1a2c9ac87b481bf18b406f47c38c72490a0d8c03316ce00341278eb7179a39f43b791550a7a5bb496c81b08ad300cc2b48d13061a421c098844b257230bc0fb80591c4915a6b1f90911b7221443ba876f0ad21f0a848c1ab03ed421e0198d13061a04c428496af0816479c3f1827125761dca83ad35b117541ae5af88188947128c39250538ffa1b8423e50498a2e17f25edcbdb164140e60938058a0330b7c4f34dc19b82575a807c3bd078a575c5558dc18896316c6e08c2ea007222c47d4feba65a51fa7f2c69d0d26235e07f8b3c85633f94a1d40a580260ac446b80a49fcb2c740198b0f0d262bfa715ce2b1a22292a7dfcac706862a5203fc85d10ea21bc43985d31f7e50d46fc8247276252fc240807f19893efe3d18b7d0f523abc04392790902454cb1f91f29f472b6434b8d649ef30d5451b4f739ad22c727a0c85d10e62cdc59e85d110de21d458e8b3915b23d9c6b240ab810602aa79dcb33168a47445a545f7927e017c2fb872b107e06cc1de8d2098171a046fc866f26f64dc444f435386a6302a6b9d1d1164102ae1c080aa977f20645df871a981706fc60544c980160152112c0ad044909d600d836f1e7600c497184c904ea07c4b0b8d7284eb089c13a82289e7713442dd85289ccb0dbc7324ec387ae49c45034e9797f62ee2747c3571a92381c7df904707ae2e4c14b8c149c0f3a3c4174db5848e467a668c78b057a45825e9c30b061258fc1dc8f23253604942ce800b21cd1f063e68b708b5316a441846f39322323c379470f870e2a2a281c9b50a0514961bc8e7f0e6e48d400f8db484ab095439285290a4a33443e045258e4a14a429287a520e9038613081d71066069c00f80e125550b1e3b5808b27d90a7696e862509de174427a429993024c52034c069176d069e0eb873706fa089c115829d2366344c387410f806e21ac2e8810e834700fc01d82c6826704ccaca40d18346069c14c40cf981e50da052c17506ae033c05280d0946328c43498a3291432cdc58e8b0f166a1a4c3bd88a097332a145158ad115aa3dcc55b455996762c7451b8a5717322b0a262c4970ab22f4c262484b9096116a6d1c0b5231d3636a3e9367265935b626a90ac9acf093c3b54d4786fe305a68dc37f1516134428b8f7888b73a1422d49e393c63442687c7791581123e316848e81bf13544d58735215a17f49a480de9a0b05cc0b68e969903359c3b5468b805e1a2a61ec1c9298130de225926318b5305e04293c30ed52f6e6a38b02914316d44508d10961b2c346c68a8e8d7b299c53186bd14d924fe2fe8df9127e1daa5cfc08506f64d02552c4d715492e3e80f83831356007c6d196c8962728ec5818b131e7a2a525a8ca37161e3cf454840df81be00725a4cb312d91039698080e496631ccc1b193569633104460d46d58daa517a58bd3970ed52c56aa2872a93c327844db8c7d27f2343a585c083026d27de4fb8d5e8137026c4454af98c5e17f2573c35b06b228d47528a54898b156426249f181b227c255ec03f06d240c46404aa58f5e1cb2537c1bb07b64682528d5c3167927c69448b4093db54b460b49dd8f121e1c45749d596462c14a1c869300662c524e8cec314ba277454b498f83a23242102d16d04091bce4dd87288bc302643798b0b0bc22af2426c0990bc221348b7498b80be4db22bac9b70ae925b64908c231b2220b441886490c8a1e4c3c881190936160c7a0491d8b22001a478cd0515f5237e1e992ee909b323c426488d9b7e2ca236ecb370dba2ca2426c9a91416286432486451d1227b23eec41f0132487c8ad8a6e81d72cdc0108aff161e26c456194d714ae0cfc15e915b2b86023c50f80eb114a059c23d449989322ca2379d4d722b51b2ea6b8ac314ae2c3c89c91708d832bfc5878f3b146d1af664a8a228d1b0d1452b4677957e2be455d45d99abe2cda2c9ca6d149e2aec58392cb1511147e5398a8f0de62b0452a91771661126653a8a57109a2cea18cc3e525790b4e597920f168106168f785670aad057e197815f0655031e3ba85991cf902fe05f85d906ee02fc063887d10ea062c2e886231f46029c40a849907ca21a40c2868d1fca1d1418c947b103227cc5f787dd2c1a0b4c24884110872211c02087c50b2610243b644f1a8b235ea0c2c0c710ea02fc1bb887d09320f94434818b0c46) (ReplayFast.packedGroup 6 0x1a5c98781448283179462780030fde2c7459e869702820e4410b8bef11de21244228e470c8a19241cd89e70eaa4c3210bc163131a28144188daf2b45050658e8b3d0d2e058c1898135131a281441883bd0282053e533836721c1050658e8b3d140a20b42f2883104d626cc4c6869700061fbc0b18ce5200239341b98e27156e491426386e5142e0504773413597de23bc42481351089051634b8cd707aa28146558bef11de445c5ef86450c92161c5b888e70a06336a09ad1170c8a19240a28587190d000e0b18b1d0bca000c158814f00462c3c24281350a4a285c10b8c23124220c432483bd2221149658e816300060ac40a78485026a2cf4636807d14ea14944188d8f19ae0ef45558ac3076638841b68c5d048e016c2528ba48a4b282c507899113762cdc6af8ad925ba4bd209acb3d062629d457f93e3068a13ec09a91170a4a282c5028991191e30e467288f28a4b20c46c78cd7077a2aac56183b31c420db462e9375049a0ed40fb94d5231904d659e8a1718462cdc6d88134890b2cf4001814f05622c7420890df142e287461189bb166e36c46af8a75026a2bfa14aca1d1376357c568813514d1085e0a78aab04621cdc917414f82c6000c1588b1d167a20ac2f2814f002e0a5410b8b36852b17940b18a19142e4db461185a8842f437c2088c2f15b22bfc04793bd1abd053e0b183671c5e000c1588b1d15fe4f8ca6a8a3721162c7457f85e500462c3c1588163167a437c2088c2f011e3f9c71f8b288007058c58e8b3d0bca053c1b38023161e1a5c0018e1727c61494070400380460d9c4158017000600846398747110a12144eb414f842e282c4c8814f02c64bd44158294842f053c0b1882b042e0a56442916728a5085e58e8b3d0bca20c41de816300462c3c34b8a75146e570466b8ce5158626349ef88ef1add053e0b18b1d06e2385c10b829515b22c7459e85e500462c3c34b8b371abe053c4db4295966e18946d896f31651085e59e85e5141e26ec59b802315b23d2c6af41638bca313c58e8b3d042e285c611882d0d2e2484322855b106209ac3248119143a26ec0b1870b052a156424b802912d217642614559842e3ddc50c4295842e28644c88a1702c6179c3978c232455085e58e8b3d0d2e058c14a85e90bce017c256821710f2570a10bcb3d108a1f14ae18c6d2a5201f4392872b0ede1cdc4c08379042d140e023811701ed0a5659e8697131a26444778a0b105a20c41358649023219142ad8849108a445c0a285871729058e0b1849d161e2c7459e86970a06286450b8a1d1322308c49089bb105a51bc41886450c92156c3a6811904d6376c14a4503963a2cf434b88450f8a140c4c6899111de282c322882d248251ba281c38b15b10d1606c8d7d28dd0cee5429253156d0a5656b8d5f23a5058e58e8b3d0bca008c58786970bc23b1c2f08b1d167a17940118b0f0d2e2aac6ad85e1068a058c58e829506761cec59e85e500462c3c34b882b10620ef4281863914a21bcc2c9837f17a5140e2f28023161e2c7459e8831077a0d14a3785e102c60a5419d87ef0d2e140c2ac86bd109248b42088cad076a091c94d919e8bc32c7414a887906750d1658e8295067621e40b18b1d052a0cec3f78b3d0bca008c5878697068a570c2acca19142e287464789bb279612663728175098d0d1619d873b167a17940118b0f0d2e20ac31c95370b261bccae14163963a0a5419d873b167a17940118b0f0d2e20ac31083450d16058cb6895c3142e308c409883082c720ac31083450d160a5458e833b0fde058c59e85e500462c3c34b84990a3f156455544998d2e0e44ae18a17184620b44188a37143a26ec50c89911de6179c6a4856126dd0d1658e8295067617940118b0f167a20ac24c8345151e178443c851e8bc31a5c43c8ac10bc2342a1a2cb1d052a126419d8b3d0bca008c58786971056295c5488a37068a29d443c8559158617845554345868a06fc60045e1a4a6495450b94591846353461f449986761cec41588792da2126219dcb3d0bca008c5878697000e1b7214ac5e1163a2cf42f28023161e1a5c19d82950e821ae42308a9115fe0b646a0957f146e2ca431c8e3f21d226d439446b98bc20ceca6a85028bc30cec2f08a1913223394a6a8a368bc32c7459e85e500462c3c34b87412b860e0c6b1433b8bca008ca6a82950e822c7459e85e5161e1a5c19d88790706358c2f0884908221d3c35c9593144629b45698a728e9f2cf434b8aab1d363a2454a8a8f15a62a2235ccb7b07ca4a6ca7b45e19432285c6478c230d723ca219dcb0f29aa2c7459e833b0d2e288c531920714cd0cee58e8b3d161e1a5ca6a874117f2188465e8a291506213455d4295963a2cf42f2930b06761fbc43c8163052a008c58786970bc22894531817506fa3d7c6bc45e1a6161a5c9298a17143a308c4dd88311a920ef4b458a22852b21e459e85e514522a0c53380230a42178455d41638e162c7459e85e502c62c3c34b8cfd14524004541806d131a264416c8ee117de23bc5058295108a1d3c7a84cfd85da335c67e96d88a070bb459e8b1d0562140a19dc82b06762212281d0c719ae48a4b6c8a05229e28ba19dd30b0e8213ec58e8b3d10561184345862105620cec91785031c3a54a219dcb3d06762cda281ca2314da298c75e899b1a850cee385833b144a)) (q (ReplayFast.packedGroup 6 0xac405a8b1d131a2fec4c88c8b136a282c9e58b370dca36447c84183955650c45059654827b4d3474f413b94ea04f409d80b5000600cc5878841163a2a440bd82d91586335c1ea8337030644945068a0f142231a40378a371b4226ec45281b30c4a217cb798b3714ae0e9c22282bd037605b420d8eb108da1cd419c872701b2325a236cac314ae0af456c81050da216b43eb417b90c6000a09ecb1d000600cc58780b5027617fc53a814110c62ca45488b3715860b646d88dbf0f1655e48448337030644940bd8a0b141e2b646348a5700be01bc0338a370e061c044e489331376070498d8837171a059c09e8fa882f7548c983413d91aa1a5434c8b710146300a09dc00300662c3c58e82b1027605ec57f8a752d42282c5028a0f1322323c47789bb0bd2179c7fd916f0c8a19246af86e5237611b409e88c121063be4281446d8c063fec77884f482f705ec7e48b36851b219c561417b95fe29d458e82b1000600cc5878cd707aa336c3388a0b140a283c6bc8991191e23bc4dd816d0bce19143248d371bbe53242c1846d0b72420c4c288e50a0504ee57f870b02f60ac40018033161e2c7453a828d02762b0c2a78ad91abe26dc4da8c8f12da180a146c145000504ee3388cd707aa25b4505813b133626d44c884f482f729d451b80b505625434672414f961a2bf2068ca2b1b7e28d205ac003163a02d4158814f10c6143414680d1104a000c42f80b5029e218c01996ab106205ec1de8dc0851b0344412814f016a179414692d10a4a20c41de830b2d16463c9b38fea8a4b000c05a814f10c60ac458e850d9416283c4dd86e51892371451b428d81a2209400180b5029e218c146817b9062568c1de844b02f6316a146c5e52db9053e068863915b202d41588003163a053c0a282359aee357a0a7c0b50562000c0198b0f163a17941de885f10c62cdc6af89b7136a4db4490805f0c92575c0778c5b2a9d051642f8b36827720c46bc8a0b140a283c4c888ef137617a42f386450c9216b4a648d5f008e125c09d84c31e06258447289791176140c29c87cb046a2f1a068c0d1000602d44318141056200cc58783bd028a053caa7941f18b603bc32488ef166e28146d8414f8066403c5614145877a000c43182b100662c3c58e814f136a2cdc0a28d5f131a23bc32480ef18b62aacaa783c506ce269c55b414f877a00cc5878c23124220b432286490eee14ac0778c5b2a9e56846398d130e422c520a2c3bd05622c7459b8d5f028a33941ea8a2925ba2ada0a2c1451a92053a0a2c5e900be575c53492dd144503460a08003016a218c1588033161e2c742f28831141628145078991191e23bc4dd8649166e357c068814513ce013c286828d06ce269c9b68ab71af2017c6a48167194628aa286c70b05622c7467282dd0a1a179c8dd94c91e050516068870b0282000c05a8033161e20c450789bb163a0ac459b8d5f1416323c4c88145051a339427a850d945e4b7456844f58c063c0469b428d94da29a439a8728828b2c7405a82b1028220c450789bb166e357c7998c7281a302d415881410006218c4158831166e282c6478991028a034453a944315fe0d9c63985070c0a17a42b4808f00be53041088d2e81a3000c0198b0f016a0ac458e8863106228144f38145106228144778649009e191450789bb141626445068d790bd2179c2d694c9022a04ec24b8ac3090a46f446488e512f222ec44585030a721f2c20a80d0828b000c0198b0f016a0ac458e814110c620c450288ef0c92191450789bb1416323c4c882ed166e357c23690831556112c0a2828c88db2bfc3018d37202e3bc4780428d865a023c4188a0b191e085e8b78afe828b0dcc1b884f4816b000c42f8003051a218c10b81450066179441580b52d2e13d41b392b503662b0c807846d0ad252dc5b344f59586498458e84f5141628345078a11132236844dd88a5166e14341ea8ce5209e1804510450d9446290c5398175057a1e2c76f86eb1d1e1fe227ac82d1062335ca98941e816b000c1468863042e05142f281cf09ea02d44958eb926c102d61b88829000600cc8078831141626442f4805f298230f41088be30bb602d227ac003051a218c10b81450e8e31cc27a428d842e051400180330bca20ac310885f10c6209414684f5256a06cc0e7900f08da15a43058652839f073c56344f58bca13d44958a6689eb17949b084f512e6265c3c588a5283e413a146c003104a217c43182170c42007c410828d16cd13d62f28cdd26c1085e00188630bca085c27a846799762d9a10bc00310be2cdc1b98c990c4a218c058814529aa085c30e8ded01d214342e5884f0c29085e001885f01b251bca2c8a0d1b4256ea0a2c003028a218c14e41458282000c0a282171cfe218c1b38371158e28a4533833919ca2b144c88a0b1b21085e0018cff06ce02320a2c14508c2050400180330bca3dc41b392b5201e39fc0d988311416243c1e541458282000c4158145003a085c39a86210672095425685e71322282caf3421788c205042f2829e828b0dc4046414190be000e001887900061fbc0b18b3d163a050424e8b0f028a0d9c1768697042e212488b8bdf27d626d43728fbd08ce22fc41888cd090b282c5028a0f132223bc4dd85e90c9235247fb804700e1085e50b8a1d137612620a2ca75163a2cf40a0849d161e) (ReplayFast.packedGroup 6 0x4ee09d8a2f1452289420f903a827748a455d8d411505040e0df89f8816b000c43d882b0bca000c430863310ee005c05a8b371e22282c4c88a7522f64bca05ac00310c220ac2f288770c66005c05a8a74802f311400b40bd83f207ec8aa82a91d6d02d65618b370d362ca2032c9f9146d000e0a08b3700ca04ec00180bd016a3dc4068c88d21b62b5a05ac0650006040c43180bd163a050409d80b50bca20ac0dd81cf0e8e5b4425480d11e1e05d42e68aab187e0ef40c141bb90c60eb40958b67001a0744769802d0a121fa41bf830882572d9c127900d0ede0aa40fd4103966a050406c80bd163a1dec87c8ad8817b000c4318ac30276000c032862110c6311458e80b5020620c450888a5017a54dc2548a3702ea0e9a05ecb1d0006040c09d80650c42218c05e8c45016a2ca44188a0d1b4204ac370818303632a4419f8a5683072824418412b8f1640ba081c13b017a2c740018033161e1a6434a83bd07b20f5c0818db11416283450889911b4222943c585e91dbe017c45791bd061622ec3ff87f9066a1b8414b847a820704ec0328621077a05044158103025617a42f3805f095a0c2c1bf91df146a1cd412a412b82060f5c1ec813b000601943108863188a13ec58e8033161e02f434c8695016a264c4cb8991185622945059099115e22ec095846f165254dc5128a2129de2fb2095c18306fe04aa0c1ca2509524d6a081c3c515560f5c1ec83bd0276000c032862110c602f46228b1d00662c3c34c8141016a03040ba84a90206265c5fd8991114a26d450586eb105a3ac43fa935b08f6537c208871e82070194310813b188a000c43180b5018212a400e8b1d02ea0f5c1ec83c509f600cc58780bd0d321a542f485e700c612b408189ad124222944da86eb0b4a3ac47d3935b0e6a2a3a081c183141a283c4e989bb0dd616cc44c8103194d060e84c8d91113222bc45b88eb12f20016002817b8a72446a05ec00310c62b0c58e80bd0006050405a8033161e35244db89b5137e26446118921114a17a42f39095152102f605e8a36829f4fb45b340bd827602f458e8065028202d4001882b0c4a053c0bd81831b621e2c5068da127c645ec13f87c5036203620c1cb2902f704ec03296d106fe189405e800310c62c7405a85212a6e3e942ed8021005a434c87381d106120ef411a8f32829f24d4001412b9e622ca205ec00310c62aac58e814102760bb40018033161e02f46af86e30b5a16ccb2b8a0b141a28144c889d311de179c32286491e4e125c07a80f302061e2c0a780d90e9a14e40958982829f2814477864901ea191450589910bce125c793814f219622bc38189791df614e20a7ca0511de191450589910bce125c1e6812b130614e41199376825723442428ac28207125c2618f0312c225a44bc88bb005214e43e5822f0f261d9205ec9b7136a264461189210bce20b4ad096ab0c8a12b43bb852b1629019605e817b016a01940c140bd817a05ec58e800300662c3c09d8141056201941bf86391e625aac57f8a0b141e264464789bb020502f60bd8b1d02820ac40328b3715562b6456183c5046901960a08b370006218c56180650276000c15880b500662c742f28aff15b22d446af823506fe26dc1de898b061501960a0813b0006218c1c882b105da02d40198b0f163a02f403295370e6a06ec2f485e700be12b4095814f1336323c61189b71c0220c44168b37189253249b7877b04b5053e9e58b13083626d44b68e5315fd04ae00e91df268101960a080d9016a0ac409d800300662c3c58e946f1416283c4c88c8f13762cdc032863906fe2bfc081d16f0bd21b94047805f02ce039a032d46f141e26ec5058c8f2796053c62480d500ca096a05ec0bd028204ec0018863016a0ac40198b0f163a17943a685e3020611b4095850d0bd2179c02f84ad0616467c18791df005e091c13e877125e24ccc41386548a1b050405a800300662c744c689911916282c19cc14f1b622cda081c5e5000600cc09d85e30e9a02f44158863016a0ac43428b0f163a54dc39a83ad1cc204acb30876d0062128c95d8057001e00f44e140bd8276000c43180b5056200cc5878b1d0bca0ce43a685e30fca1f8c020844f017a54dc39a83ad02561c941da84a5020502f600183390fca1f8c020844f0bca00cc09d85e30e9a218c05a82b1161e2c74236812b1cbe0ecc05e8db482570e441de91eb106215545058a05141e264464788ef137617a42f393cb0c8a19246248ff72046125c9d940bd82564a6c0b280bd28fd11b62f28003006604ec2f1874d028218e459b837f22f6270402f90e7092604ec001839105620bb40198b0f163a17a44c68bfb1322322c47789b514163804322864915fe20b44189099202e4ecc9b74339828220ac09d800310c602d41588033161e17943429407067218e4a9b837f0f7651bca2c88291bd2282c80e91fd132214ac28b851d0aee47ac87043398f8a050409d800310c60ac405a8033163a06ec2f4805f06720df4a67830d077a075c6bc8ac302ea05b47c88b1300ca28d219cc00300662c3c2f28b1d0276218c0dd85e900be179c25687c5056200744288bb30672178c6fd94ad133626d420dc6e3189216946988602867306ec0a080b5056204ec0018033161e2c7439a882328b24fac4cd89b513be4f2c59b80d50b5a3fdc28c41bb8282)))) (q (q (q (ReplayFast.packedGroup 6 0x4fc23b431d94d6468c572421986ba3e52102c2c716722c7410c8205103627cc5f78c1b05932c3cb0d9064858f2c74a9b8d4700462b645768b0f00061a5c59d807910d62aac59b85b51b650866102846129ae55ac10c8b3b058e2ce46a38006858f2c74102846129ae55ac20891a304322cec2318afe84330d9403c83f11672366c35d830a840b2c7423082c7040a0864587841129ae11ac1648697234603bc57f864920f632a2163c2c715da2cec0018b3906860d645488a5703ae33b4ab342c9882230ccab54219963a0b1c5768205161e1a5c10c8b3910d654dc59b92c715b108661a1835918362a4452b821914310816163846100462ce41ac820514ad0b1e5cf8d4714ae0d6459c428b9faa2bb200bc0171f65096e12d827f95da09f6001967684b72b0c13e8a3710ae096a13ecac3166e218458e8033161e21046a3901f14ea295c15e8857167609f466b844515b2283450786d10b6a36844dd86e3229a16b434c82970fad09f65618b3b1a8e29d466b8a11114a0f5480f8b370e6a174496e82c70d91096e59d8861163a05d40018aed04b61b942e882b084b72cdc0018aed136e26d44dc890f12ea308c6d08cd714ea57844308b1d075a2e448128ad914ae16d47b14235846a2aaa12acc111242308c5878b3b15da304c324883500be03bc1de8136846b409c53a423385b2300a117c0270b4e3e243c685b314921b8c375828b0d3205d4705420399ce2cda0fdc8691679020e6148083127d07e639884d50c4e171c9a48e04839f2cec953882c837709d4164804083074dec7ee8a01171504ae298864481d727f44dd89f317de22aa070c807092102be2308017163a41941518b0f167a21141ea80e1015e05cc6bc40e18fa22cd2057ccd7140a23bc424842307aa385447386490a060c9c16f80f68113005c5614069849e38844c38556802f001c4308b3d002e2ca40348877166e1e2c2e987692a0101a64308b3d000e174c5878069155655ac8038a1722e23322034c007002e01a42e98b0f16520f544308b3d0baa022443b8371166e17443c58b7713622bfc5058a0520ae323c7a98bef11de10449168845065a010c3e6808f0c8a3854304849b111d0226003801700d2174c59482ed1056295c9488777176d01a600b800710ee0a8c5878861167a51645ba8a0517de53f48db8cc8802f0f544308b3d000e18a443b801703fe407c2778e7b011253f40348b3704062a42044c737011639a2034d0f509b628e45eb95bc802f005c003887710c22cf4176882b166e295c0578aab0ba601a404440afa00e4baa044d4fd1ce5005e0038861167a174c54886cb1991001e5768003800621ec07080171416264459480071bb5005e00b80070306000c04480af01c220c4a3796ab077a30fca238b66811303840c18017000e02241b380eb16062bf4568878b097a20b450589c913223edc9d185ec81d7005c04483670bca03ac208832d011e313c0018861167a45fc0dd899a81d702240018861167a127458791710376285a044c0e10bca03ac044802302562bfa0a0c045063904ae58780030c6e005c1bf882910c2060c003882b167a1a9c3fd812b142e05048b88dbf113a2a12095c5e5184624844188649077a03bc5e983092cfe0ed410e90d0811303ac001886101c2001c41585e5167a127458786e71e1e1a9c44e884922b6286404c8991011103ae0c18b3681c3073c00b80070bca060c070800310c22cf4011812b0c6e0dfc05780eb1521073e00380170bca060c070800310c22cf40118b0f1586073c353930f155606ec50b917118da48b4208807d1b25073e0018007039e060c0578afe839f06ec00b85e506ce001c0c180e1256a06cc48683ca8377005c5fd8c231c2504ae561800310c22cf40c185e500462c3c0dd8b37000621842f28017000e060c0708b3d17aa04ac5558c2d078a1c72095c07d025506ee57f86a70c2e2fa4ae1418390ee000a0a7d15b15fd05063a895b682772bfc068d4d722e1005e00b8007000621dc0688b36819b000c43b8017000e17940018861167a2cdc06680af00463c445028bef1362570a066c5e50046001c0018861167a1b7c5878cc7027502d64af8a76802f001c0a08017093a2c3c06680b515fd03360018861167a21ec5a7813a816b005c24e8a750006218459e8a9110f61b2a00bca750006218405a814f0e6e1cbc24e8b0f167a11e45558017146e18dc1b9887b15860f5466b8a0b140a28444c88bef114a2f7c2f48ffb00be01bc651813502ce293c1a59558802f0c4c58780070006218459e80c100da295c1a8801706da317404785e9131a265c64588e322fe03340098ad0829f001c0a0cdbb000502d600380030dbe331c001887b270e0c4c24e8b0f000e218459e8a75016a2b0a09ac6a717de23bc61c8e150c92239c07b4017961e001c0018861167a005c05a8a2915761a9c6728135131902d666b8a0b140a26446478bef17be33945178a2b207644b48bf8ffb0842372a00bcb0f0006218459e85e510560e448038f13142e10648429171145d001e2f28c4f1056000c3198861016a1a2c43b85e5002e001cb4b8b37167a535439a864302760504ad1882d1b221ddc0a795da8283000c4308633016a21dc2f2800729aa20ac3459697002e29d4505892715862a4451b83d502fd04ee321813b14ce29b451187dd14c5) (ReplayFast.packedGroup 6 0x5c59e80a9015e164458e8b37166a1bec56c40af802e2c7459e8b0f0d2e1cbc00b80a903be2cc41b88c1f14ea2b0c66b83d5140a35e45f7942708d602ba0efc0a90e5e077c1b391e90ed509e650c8a1d191e26ec8b78c4883bf2cf4587869701521cbc24a926114ea2b0c6c480ae802f21ec044801714ea02a431484ef10ee21ec5878b3d06ce035c06c876b03a20c2430e877703be295c59b8a131585077e66480a881af02a40458d670ed612745a94017802e2ca2059c2790fd9005e76680b3167a14bc38580a910f61e2c06b8017136229d40ef944321762fbc72741df8ed6053e0e4899481af1e2c59e87ef016614bc0548b0f102a2bfc52b89b1142627c43b5901b245902ce2e880a9906a2bb4054886f00f2008c5878857052a2cf2054c023016620ac7d9886f00f2035c0a785e301521f0c42b8ec1163a2bb456193c914e902a64158fb310de01e443580a900462c3c245841108962cf476081df22b6023c194918e891721ac4158fb310de01e424583290655122e054802303ee00fc12685d9065a0ca61b9829e85ab286c6d0848b166d09e6223857483bf2c0c57d8afd15ca3dec568414f8152008c05985e3029e208c8c7414f804602cc2f1814f104602a40118583065609340fb414f90ae2cf4059882b1f66023c20890df1432323c06d4121a2fa2e741dc40dba8ca2c7206bc0b300f202a401185e312161e8c4119141065e016c25584a51f7502ce42b886f10563ecc059829d00f221ac087829e816721bc03c886b0152008c58780b301b2215c59e8295290902ce426862110563ecc03c886b0152008c059886b0dba2d9c94a94f30aea215c3f640b38f562e740f08b670bb6093cb468e2129e63e1419484f30c2a1b6406340a980460dc40908835105621ac03c886f1f66035c42b8827111a208405480371c2e48d400f80b31e2e20fc015827903bd02ce1f991b303bd02a641a882b0046215c413888d104202a431e80b30bc64acc70f805a816720d405494d50c7a4634047882b1f66035c0118857104e2234410886f00f221ac0908371161e053c208928d27620ed416a81df26f62e7428a851b01b656c402085410165053e0a78b3c8c7b20d405494d510563ecc42b8b3d00f20dc4196841125ee437a06dc83f07e64dec8d981df0b7614f428a95b0815320d44158fb301ae215c0118ec1104e22344108aed10de01e4435812106e218f4054832d109e4acca528724815320ac06d93d103e20ca49d882d503be4acc054488d906a20ac7d9885715da008c43583711cf65a5c4268ec1109f4f8c58e484d80f21b6a41ac0071675209e5768b3d161e21bc03c829580062cec43580d91f662c745618b3714ea2cd434b90cf146e209438592dd053a0a54422482580063ecc58e90cf146e2cec4358b3716524f8c80294d514ad13264358b370c8621ac4158fb3099220942e88826904b20fc9bd886b01b22cf44158fb3142e286c45e8da10ba237c43fb8ec10b4a510c594875b213e14ac2568576899321ac06c882b1f6621bc32180790ba2209c50b8a1b117a36846f8882510563ecc2e88ec1107621ac22c80d9167a18c4a218b290eba245484f822d089212b41dc85fd1a2e1322413c6431d825842412ca1b1b4203643fc82af1432272400f882506e2510c594871703663f4c3b548259436368450c89c91c5656ca2cdd60d0ee61dbc9d3859b16e5204e1a790f0900f1f2cad243d387a60be23fdc1bf21c60d4c17b811f0e111fd61979283231d1f7675b8c6f0f3618743b685b907691dc6272888f0fce06e47fb8f1a8ed31b94b288765a4de20b20a0c04902811d56855945b12751d461b290ab28b65032000cc4305c2000412e474f8e2232e239ec3650896516c62d805906591ca604294768e4305d46238f4d082e1baa260d4c909811c7641f83b3048e37e2389c2df112508268ce82088e1f0b644f446f387ca0c3c185837503b91b9e3c38d7a8dc30d8419546dd96ce093c8be46d185c23da2341c68318151b2e5be883b27051aee7108e2502ba1ae6093859c8d370d3c0378c128d17091c6fb409582d2025406546719b3e01bc3898c6a8c6f24a41eb90768c675a3c65c461da3d6182e26b8b168c0f0d9460b460186ca30cc2f0d29b22a517665b98395a0720eea100c3d5072a0b6410045cbac9e332a2e3c411214116e612682471e7e010429e91cb1d7516ce2b78e6e831f10d40c745a9a5364f7a0c7cc1923ee01645bd415386c240c4248818f02a600ec84883308b4f3a8c1844275a1664e4a112c05f0e5612b465c41bb8c5e02ac0c081bb003609d42ea85d118a906ee317873f037506060c0822485eb1c5c17a882e8b271b0c4444589a27e22fa18dc9db05c60c6a1efc11f07bd160e1d983bb07ea01622bac2a505523f041d990390665156e81c83b284d31ff43fc82690abe2e4a2acc4b90e2234744f3452593e6322c4fd8da11ff2488c6f990428a43206c4f98c3912b62e5203bc38100ee038a28ec2d913d914362e98cc9103627cc64586030c0e0264518449d8ee61dbc742859b218912164fe89bb01d63ef4643447b989603ac2ba44798f962dc2237c9f51242308c4169135072d11b600e87350c5a17446b644638e7a1c3a222c9b71416286470086e3105a20c48269418883755ec2c443519352282c7d0432793fe22944f98b87083a)) (q (ReplayFast.packedGroup 6 0xc59d886b01b201e47d9804b0e1600dc59a82b1104a29d20c2c18515d908ee7c7823a830b012c0348b35052a036459b877905aa295cb20900513be29d4905818485ab0ca459e82d5052a0ce41948b3d00660b5458e803715fe005c316917b16a10ce6019803700d2036457f8ad9114259da194c2d5163a00dc158804b00d22cd414a8b370ef2036457f80171522107c6368c951cd6286c51b8a571b4253546888ad885ab012c0348b35052a2cdc3bc8bb508c2005c54888611f66022459e8ca114ea107c5f78e6b1c9e295a14ac87700d22cd4025886b16761e0400b8a91163a217c59e92551fa9012e230804b167a2ca442f825a840318b439a8d6c8097005c548820116763ecc03e8037054621047608b0f0722012a100c0171522107c23082951432287c49388a505aa29d419b820085ab0ca4003806928b20ce406c82d48673001c2e980170652001c034945910ee2c746a3803716a22bfa194c461002e2a4420f8c9d05290b562e98017152200dc6a386c0852b005c01b80692b7a570c43b82b082c721ac41a40378ba2033441a8b1d04fe008c587803700f2058c0349443002e2a4459e8a750d2e1bdc561418580f22cea01bc03702c753ec0a8c00310de2cea0a1cd9115e100de2e88037019b001c7d94037806e03342e88017028621ac42f8b3b02c62bb20a1c83500f20a7a01bc5d1028600dc41a41439cfe03342e88017071201e441a40cd8286153c066414382a22cec4358079234e2cda066c5d10c4a5bcc00b953702862cec0668aec828721ac0a141558ba220d20a8c00329f5050e42b8bac82472aec8938a288243350c57d40fd8dc61b942da905c81671de44f14069816601a47d940b381662cec034c00300d22bb2039cab914d60cdc07e88df028239d40399339014503de09f841d1ae902ce034885710de02cc0118079167a005c548839114ea2b0c0258b0e816754d403480231e95012e16c83371926252437b8d5d1432285c0d2892712421924322804b0286127c44988e90a060f4c07b407d80f229d2034c01700fa02cc3e285d10ba62c3c3b58e211c4a049c077812300d221bc42b8b7d167a3b448f787990a563c5450b4069824601f43b58e250ba6388407783bd161e17440598b3b056205440348863167a055409091ee82ab1ddc714922c82432cf415887c50a560484327415180fa1dac71081230ba22cec15885d3161e389407783bd02a21ddc89b882e82a301f43b5824f220e048c2e88b3b0562174c5878e2501de005c8f7852b0c9e26a44908c8f136a054431886171891054603e876b1c4a03bc2e98b0f0246174415891ef0a56193c4638a0f1352323c71081270b3a00f489781550c3a02cc00b85fd06060214414880306722c72091c07d0ed638942e98e21024e16740a881550d7618a443686fd10f601a48f5856f0ac647ba034ce251c42049c0344121a3b62112063c5a10b2a1bf2059c07d1d6e1daa03ec76b024217541d885d31a2e00b466580b310de031c400807d2dd9031e2e880b30876174c59e81211a2e50ac0948123161e17541d880ef179a031c295858f052a3b043278921142e48b2059c1210762174c2ea8d17005a332c0ad8017016639f44a8885f10ae0ca2090c5d302421dac1279353030a155c94a941d22fa50ac5e0898710d61fb20c2c76b26a611fc3b59353173a1ddc1de85d1024210447ff818505aa217c194c3ad2dd90b5659d82b120ae2cf20c2c76b0ba6093c006801710c2254473e80b310023a120aac24f21920612090c5d502420f94a7b935300ad04862e98b0f00f2104400b876b0ba2359c9a983bd23d60fbc67c87c5178a02cc0aa844f167a211c50b8c23124204840c291ef0a56158c14a82b10c890a5631486fc8243319459d40b3972e44f2054c08914e9005e05485d3002e112c4318857024202cc7088e211c4a093c5cb8127281e30bc034cfff00d10486054876b002e217c2258121066654f471892ed024e17c42ce4121802e217c22580a901ae4ae41b980df0ba202ea06fd40702c2240a06bc1af072a38c2059c76b0151005e05480170ed5022e6948ac2802f005c59d886f10d63ecc05486830116035c76885d101be0a54090824f0bf202cc3de4121967621ac7d980d902410a561b8901f02bd04864358b3d05aa31b206bc08b0152005c59d868310d63ecc5878b3d01ae17449d783711d820cac06494f3166e285c4908295049e35bc0904295967602a426481e1a17a2ca206bc08b0152005c59d868310de01e40f08ac31652035c52b41e1ad1a50440f0802b1e2d035e59d886b166e0364a578b34819348b4636408b802e2cec437886b1f662c3c59e80a9035e07c4768808b015e48b424e8a17173a24846b79352815f2cec4358b3d01b2424c636408b802e3ecc0548b3b0ba21b4c0d781ab0d060034435808b01be4dfc34484f710761edc5b985cf0aa2168a00bc01706da31749ba843501521dac0d78e310776503c1f4859c811702a4045876b049e127200bc017105622140578017167a2c3c054831301ae032458e869728b2482c4da8b290fe6337c50789bb2935035e41580a901ae2edc05480170eee20b45028bef0ba202a459e82b103bf48b43b540d781520d9c06b879f23d6195a06bc0a91ace45f4a7985d9185d02be41580a9015e022c5db876b01ae074479b40af9056) (ReplayFast.packedGroup 6 0x50c01b801715560d9c0548fb11c2e008c1588b0f030a352443589b301b22cdc3bc8efa81530d9c5948ac30096050c01b80171556295c0548b3b000651641e28e0715da0af40a2951e8153295c0258b351586050c43580d9166e59046d380a88097012c576804b00462c3c0be80e703e608541004261a5622b0210ac143002e2aac5488857167a541434b8261109228644c889330bd23a0c795417d8096008c0be80e703e6080410a8a91161e00dc00b83352d9612a470b8857167a3b048368e3f2ac505f6561803701ce012c0118b0f03e628dc13c820121462a4400b8aab028605f403e427980962bb2100cb3b053a000cb6541f38096058c0f980170096039c0a18037040203f442b8b3b00065aac55c8a2d15e2508c50789bb1b5508060f983670096039c9688dd70fea4d9c41a865f265a016a07ec14300462c3c59e8697006e005c55582012b22286450e8991137603f49eb420195722bc4a118db283e70d9c00b804b00462c3c0738143006e06144358201042a0c1442b8b3d1d82564413c808f181230bc0f98f6508b646fc0e98fdf093a1ea495d8774860b008c2f18eca842b005c39a8e508403039c0258367030a005c70b8e7f10ae1fd405b85f500a5061601b801715562cec0018ab9078a30b450888a5030a385c6b1873b1b9d061601b8003002e2aac55c8c2d141e26ec0a18a2d02ea0ac4372404b81ce005c10a8fb10c5a00742e8820100960d9c63981850e76057c0d581af03ea0c3468980871736212c61780bb1d0a215c2b4404b842a039c7d8801d0ba2080402580e7042a3ec425485d1006e005c42b83051679012e00b8b3b0096217c1948a0b2d550ca600b9430809700dc02540b990ae02e210ac017042a215c59e886b01ce00dc768832880970ac402540cd8562050c5618a5715b22cdc0668a3686532b0c9f39590842b00dc10a888500d22b0c00b8aab16760f1410a8b3d006e0ac46c080172b21012e59e80172a0a12a40254305aa0a0ac4025d6e10095085659d80e7028600dc00b8aab00662c3c42f821506ce17445cc8faf15fe34e4a1889b6842b217c10a83290c320c12194c8290faa3a8c3a3430590be039c3ea8b3b006e0ac40a180172d56283c4dd80fd166d08561868309010e00cc00b8509081617548f382710aae51f2073c03701ce08542ee808510ae0b1c1828020858f0214318837f151600dc2ee80170a2e42d418693510bf9085613f80e6820b05cc9fc40e78286005c5558b3d01ce351c0118b0f0d2e085400b8143167a039ca9b8d47004621ac59b8b0f0d2e4efcac840e7967a050c07382a329aa2c3c34b82c710d60414042830596ca1daa0aac155161d0b1e1bf803716763c7c001863115d908561828b3a82ab050c59e8697020b4f8c57640e7967a0dfc01b8017042a039c1518ec1020a055416385e316fa45049b393dd1b71041600b8aab16760414182c003261e2ae2073c215002e2aac59e803706fe039c59d800305623a3450b8c23052a389c6c182d5985a2ae2073c0172a0a085459e803706fe050c4358155166e437c0118a19143a2c3c760899113762bb457f8d5f22b617a43728ad9011e017c0b3863901cd085600b8aab167a00dc1bf8143042a01a44428a912a0a05541708023161e1a5c7468a17123624841638b7d0c8a14ac3b9822d2c7e340c1d042c78102565214ecb3b000600dc00b8aab2a66386214ac037110906164e08d8d231d055624787b8828700dc58e4105892a18c401b80170bba0214ad680212bae4d4482440cd8fde49cc12d8b2881530af400b8aab273a268420c83c52cee2cf203ec069004200dc5618b1d166e2b642da807d019a041453a8e33015228dc4db8daa820b00dc52b8b1d1586005c55583bf06963d341d38b69146d033603e803700d22cdc58e80171556255c4aa8959124e368408280d9015229d4b1e9007053a197c59d40a9921e237403e8ad914ae00dc58e8ac300d200847198367146e0f2c1ab81750026342203ec03700d22cdc52b8b1d1586005c55595a700fa2cf412d8747165202a44aa8c231b6e59da054c2bd002e2aac79a904714ea5b4451b407d94ae2b0c54880171556569c0348b37057a00dc58e807d20fa411c53a8a37058e1d1cb68407d92a617445f7802329a101a64358154806f033443b80368097005c5558a9105c2470201bccc90ba6005c5558fb310c22cf43148037009620cc5618b0f083245c450b8c23166e36dc594403790c22cf400b8aab095e29d46648ac3006e295c59b8d4710c22cf400b8aab1f660f1420c82bd0ba62c3c8b88a1f114a11d41ab8a36806f2b0c59b8037002e2aac7d9886100d22cf201bc0370c520cd4b5e40378c523ecc4158017009600dc5618a57067e0d5c5488a372b5a366c042935104f6346c2fe40379f66218459e80371586005c5558b3700d30f1420c8a5719a22ca2025c0a91f6500de3148fb3060a02a200bc07d10f2005c59b8b1d002e012c59d8069006e01f44318b3d056231b450b8c23028628744dd83451abe38f42c88ada81130544576404b809641ca00bc0171f6621ec044401780962b0c43d801710f201f60258ac2802f012c561807d14ea2cec03480370562218c59e8c6d142e308c00b8143800601a40a18aee802f218c59e89cb00d2036401b801715220a8c3604079835a1b32025c069030a))) (q (q (ReplayFast.packedGroup 6 0x2d0458289d5164618144cd8c8f1242482c32486450f121d4c4f48e01009e334a044c0030066112c06b92b9066a023c3488161188202ec1b5836501122c145648a7b19ae26745054089903627cc6458605157633bc536407387661ae41dd40698422086c95c404b801a113c2ed9197094a1cac0eb914125720c0461b40378ede16e43b640238006164c42a4017a2de2c1a003c5e70bd201ac8654003806e3f5400180691675000e00b8b2900e62bfc0448b37000621ec58e800727f636c200bc07315fe000c025803710f62c740038089166e16d400b85e50e16351c0458069146e295c59d80131a7226dc4da89751242482c7c590370c8a1dec2624017806e000c0258379002e1a4401180a9183e218c59e8697018902a6001887b0561022e39b8b8e811321e4001407d8d2e13ec6af89b7132234f49b08a7280970a8c0258aed000621bc00185d1167621e45878023000e005c5558a7515fe2cdc80389b51a7101ce02594fa80d321bc001404b82a2000a003c007006f022400140079992001c011cecf0005001e001800706da2b6443c862d134e21bc4318b3d0ba62c3c59b8b3b1fca005c55580230f9a2ca43c58db12416281450b88ef18b2192482880f507363fa498340239b7a35fa003cfe50006005c5558a91000e218c59e84271092285c6118ad900060e144378b3b10c61b7c00b874128a63534a2a40079522001c0018a9110c6005c5558b3d146e02643468c5e800f005c5558fe500060e0c48e8a2b0132001c5878033167a109c92b8848800f005c555916f191e28640038ca51679001e43180039586000c57f80a9152202bc00b8aab004624cc2098e67146e02bc0038b3d00d2000c59b804b070e09fc48e808a8047001c59e8017015e2aac1df8a0b106259da003c0a91522005c5558413000600dca358003006e0ac4001806900e62c0c0548a91015e0cdc00380171ba624cc8758aab1e56023c01183bf124e37240dc81c108260be40a0805f12ea050c02580371d1219ec50f8bd7070e22947cf88df19e60a1c7e28eb102ce535446a80e315a212dc008850480e702bc01180a915220cdc00b8aab077e249c6e481b91266001c6e990eb0286012c0ff80728047008c0548a91028602bc19b801715560efc209804b03fe000c0038dd3006e2bf4a198ca518be357450c8a17143e027c04e8c8f123622941d08287034213a2011c0a91522005c555807d1d12008c50c407d80060332011c0a9152202bc19b8007002e374c49990eb03c6249c03e8aab077e104c0258003006e3a2433d8a1f004622948c0407d81522a440a180af066e005c55583bf0826012c0ff80071ba63f946528a171aba246c1d081a100e7329450f88a5066e0efc1438a19191e317c04e809f09d1008e39b801715560e1c11181b31b91000e2e8800300d2001c0a1803700462bb403e829f161e1894b79827f180d000e00b8aab016621042ff80070152374c54881432a6a2cec001954f1062282c5088927126622942e8953314d62ae419b82f901ee01ca059c5d1002e00dc0038aab04625b3c00b8037000e02a459e814300462c3c34b80f88153001c01b8017155602a405c86212d2e08c413e80b315d902e656c80a909f6001c36d40b38ba202a6054814300d202cc59b8007006e005c5558ac3056209fc59e82311b665354b1740b3958602a40578017155602e45178ae5069a02ca05cc0a902863f9457680af2792050a059c2db145e2aec03683bf17f902be0038a74815301a40038b3714ea012c9d7808b828600dc00b8aab15860ac456c85b5011636cc59e408b802e2aac42b90811675012e0348007002e2aac59b8ac30096215c59d8a7514ae096c1a58eb48097001c01b804a80d321ac59d816310be2cf40348463011617440038143006e005c55582b10d7a4024701408b806e2cf40038b3b15be18641588a75002e2aac56190072d2501a601b885f000e012e00b9452800f01a41bf804b10d6389c59d808b000d012e03480a90096123c163404b80d202a4a6a837f1e62012c0a18023161e2bb40018b3b10ae2cf434b80ae8153022c0118069006e005c5558aed00062cec42b8b3d02aa0814561408b80d200dc2ee8ea5004101a604585d1006e012c054806901ce050c56180d901722b3ca738aef145a2bac57880b31b5502e603480e70152022c13e80b881fb408456e40b98ba203f2034c08b00d200dc00b8aab10d6217c5ab8b3b167a008c0018ab925b64c3a045c0690152007c0258017155602e459e80cd011621ac59d8b4928b24c42045c0b9002e2cf40669591143a26ec05480370115039e034837d0152007c39b91e9034d033601b82b0817301a41be804b028600dc42f8ac310ae2cec1588e2f087e482c4da921c80d3033442f80b9019a01a459e8037002e0ac428f40cd819a2cf4054804b006e005c03e8b372ad65112066c0a9006e01f406640b9854621ac01b8017017102a6054810f01ce0d9c4d5818510d61982087c0a90e6a0df47d88f0503ae398c0c240e7952202a40a1801715562b0c51b8a5701ce2cdc497825b15fe043c14a40e790d62cec001846d15d902a60258143002e2aaca218ac3165228dc0548a912b4e0d040738a57028a21ac2e68b3a828b2cd406c8b3703525862073c01715560b841be8e1724062bfa054c04b166a28dc5948ac32886) (ReplayFast.packedGroup 6 0x35aa0c9c0032869063e001863a830b000c1c6417d80060e3a0b5c0031645058e0018ac882c3000c443415d800618fa0aac003168105460018a96828b000c5a34143800621fa092c003110504660018b4c821f000c444410980062c1207cc00315e503de0018a7a81cf000c51e40df80061d2a06ec0030e8503660018b2e81af000c3a240c580061d22059c1c92a4902269369117117501663f7886510b20a34044805900062ce40198b0f1676205c4fa89fd13762c7457f8aed0d26126202cc08910b22194146805900662c3c0018b1d16722cec5948aff0d2633bc6a88a75146e02cc52b835924b635ec67589f513e61e5c3ca83d91242322c45783970c92405c86e40b380062ce46768728811302cc3ec80890189033658d82610dd5031642c828d0116118492f40b381161ddc42c89d9167502be62088531c7102b638087030a1501ce489888b036a12ca02ec00327562a5c0848ac880b321940398867015a030442c80590fb21e6c94a808b00ba1db42958033161e1fbc057844b07562d6c3b5881b13ea2484322848d098e3b5a057c00300e6219c05680590fb21e6c94a876d0b72017405790710e561cc4399802109be0ed418083ef060e434c3ee863a815f1f643cd876d006644bc2cc93ce802f005c59240ad8fb21e6c03992950ed61f643cd876d00e6216402c92950b7209340198685015a215422783ab0082064c2a3853d00ae04dc2e540ad8066022c3ec879b0eda14ac5878691015901ce43387d90f361db402e808b0a5621640398033161e02b640b928113e901ce0198b0f091a205c4fa8c230cee4a646168eda80bb1f64039805d007e00ec736405d98821f6442a879b00b21db4044805d0ba2524cb4d40738f361f640398089a52a2d9a039c7d900e62154b1a879b0eda01648d587270e561cc42e8949280e71e6c3ec885910ce022c3b6805900662c3c3a6869118821b3c126912f00e61cc483840738a561fbc40b89f513fa308c49089bb00e628fc5138c2d145101ce59d870b19d620b4325929900e609ac08c86e3156e16bc8e940739aa24a6202ec7310066219c02e85630b1e128c2a6405d8c46203c14d826d05a2006c293852909e644ba02cc79b1969013e225803300b200ec02783332a7a0a841d983bb00ba049c005404f80b200fc22580330bb209245b380590006013c019803f089617641528903034621943dd843f0de21bbc376869105424ae419a823f0492016c3b584a5095615dc018825516710166001844b00b20ed41de80730066022405780b3045a035c02780ad169a2cbc9a38a5d019a20bc3e28a0b1206272462082d32a264c9a056c033089601cc04480d7257201641da8487077a0cd405780b3045a023c0278b0f015a0d948da89030f8a036402080b70bc633240b58a5f1596496c4f980c5191610fc8b78865164903663e287df01b102b60018033089601cc04480d7257201641da8487066a02bc059822d035a023c1c780ad016249942f18cc91032037c4f9890319161a4430240598066112c039808901ae4ae419a80af016608b40d6808f009e056402c812924ca00b409294a101be240c3488c41236a178c1b580dd0bfa12b407388192a823322073c00316d9037e001804f0f8a1f7c21f8b39288620644fa88bd0eba296459590e314ed02ce01980df18b602cc02c40df88964a341b791b512061f1419a8033015e08b402783bd019a05ac59d40d9887e0312066c003169a2d049bb8b2e818b206450389f5168652d4a8e40b38006112c946836f236a240c01980d7199e02bc0d6815916b258cc09492650c1a1f7c063888881132e84059855a80e7000c225832d066a013c59c965d1031013e225804f066601cc7188f85054207dc027844b066601cc7188f850542094c017802b018a0cb419a8b3b06c640a404440c588960ccc0fb921516b901ce225804f066601cc0d782a1075e2e82039c07308960ef4027832d066a2cec00193c7167101ce22583bb024e013c1998b3b0f62031403980cd188245a478640cd809e54f45b3407390ca112c199807303ee0aa40d1890280e7112c1dd8333006606ac039815d22d21c9a062c1270f62219407783bd08960cb4199921503e2083439684ad16ce1dac0198b0f1062282c502899111de179c76b8648809f112c019804f072a0eca027c0330896013c05982a1018a0ed41de92b91676000c19a8c2716710316019844b009e02cc1528903018a18440d140c5809e00cc077844b01660a8495c8335054a240c3488b3b161e219435f8869231a0d9406288191e8a27d2062c00300662c3c5a08b472bba44dc72040b9894a1caa059cba104a600ac02c404f889600cc0578249009d02bea078072809f013c43280df0066112c06b92b9015e0d9402786c310d2240c43281ad0486010405d85d10c1a02cc9ea91eb018e15c4b74872a8167316c94d9232815f013c43288690066112c06b92b9066a2cec044c0031672206c4fa8089158a33bc53b4089984624c2027c0030066112c06b92b9066a2cec0448903009e02dc05880410fbe22240c7808b0ba2206c4fa8bfb040631e2045c0031671013e59d8089120600cc22580d725720cd40cb808f009e206c4fa89f31846322c057808b160102be04780a9806632fa045c08f006620c46c883bd16de316c3ef81590081013e0018033161e)) (q (ReplayFast.packedGroup 6 0x2dea1b9c1010a7e3a841b9453f85a61db229dd17d06cf091ca76942b06ce574a297c24d0fca1dba293d23b108a3054423451f8316145ca15851f07ce5a5228fc51505a24e0428dc4c50061145e1828515a3de0b1a285c7cf0f8113d691d8e490f822112277d23b1c9221143e6905e89bf1db4168803089bb211469d86e2899f1c5438d870304ce4f6a264c5ab0f9a36145e742f5938e308c17a44c5820212de9a982c681c31ec40c383e901c10cf6548808b067a29d2259c81713e62fbc4fd8da10b6a11846b282bf8d461a8442187fd04ca478c70482be895727cc5f7869708f50ffe1ff82cc89531a746af44a3a36e445c64691e51ff22f9a24fd4fd236e3f5216bcf7914e90ab60848355145d07d61dd810706e601049cf81f505ae0ab2247c7391bba2d9a124cb670492552c0fa905b0162123a24cc36517e512564a59402891f2d4c969817c891b002c02a448b86721bf2243c329252d11e61df8aaa88df134c85544639bea57fca0444518c8a41ec372444586160c3c0eb8184887f0d948f4829a80ef132c166818700ed0a3e116910684770a3c11d4417899e1c92152c36d0549101e1f8830b06124a6c12241cb8ed64dfc00681ab039605f41ea43d38efe1df4457408997de30e404443c59b9a51f21c5c69708890b06b3c92328553171473841e1908e1f4c0f042a5867e00c2122c3b92cfe01e20f0d26d18862dc20dac03b00f20a520a5c3f123e630cc94d830b061e0d8cb1f414782c635240b540cd92423c9a05bc36513ea27cc5fd8c8b0bd2181402f808f29620cbc071820f212102960f08b3680d711bc53a806b08a20a9c9e680a510b600fc05b87c505520a9437093c123e60cd459b8ccd032a118c0668a351552295440f8c4713f627fc6d088a51e8e105c7a640cd819a1de4122881914b22ab44fd89ff057a3684452847d082e1ff205bc0a5007e118c42d82a708a24f3400e80d710aa1a4442e81952af602dc199860f0c26418c40f938f13f902de0fa8b66807f00ec01f87e51cd9029622893cd007600fc3bb843f0fca194ca8b86bf021e450496b406b88de1ddc53a806b087e2cec052846723464adc14d885111210296035843f1882029443480b712064bfc0a5878b028a28ec0a38ac6829703645608a35028f0f141e940b780d610fc3bb80ff0fc62e5c4289185016e0cb419a836303ee424400681af0ee60df401687e9077a548c61380d8814b043c0da8c63016e2e5a035c77710ba002405287eb0af20b0442d85d108b6118c0ca881713ea27f44ff89c717f626ec452814709f62ca4066814b24e242f459f8a3b16421e0c3758c1300d641e20a3c45b01fa556c69e814727ad0b0642891a2814b1ddc0048463188221546ea80a501621744203845b01fa205c4fa8bfb0715029662087770012029416084030ba22d9cb3c8c3c85833ba4ab3414b840a0d6c3bc8a3a819b347c3bc8a3b02ea2c82052c8551baa15e4481885d10b610442318195288617fc3bb831301ae0074052957b0ba213cc22d88170caa27f44ff85a31e3a26ec45285a50b76485cb1c9449019a367c6098113005652e402481dd032e432a052c0fd014a091459440a5ab3627fc45289fd13762384abd8aaf14b628ec590801302960292122c779163e28e46238a58832b2b1c6878ac48013174442d885d01fe09143f18b9710a246148cb80b7065a0d8c84881f70c0200340d7877306fa00b40ca8009058109166208855120637548be8b670eda46ac122853d006252e4b1c446f80b22164642446d96062c043bd8b0688c705540a2877901b1117e580877915f9116e71a8af0887b28cc8b78a2e87ab057c02d832e87a70d6c613409b91f623fc45d86a90c0a46ec04d40a18afa13ac4b888db0142405c32443b18b6a54444f087c91a210eae3bf877d02e634145c98478873b16d41d5904084b722f449088110ec20e7432641f983f2096c3d88d9c875f2d9c36e8bc11c410eb6392872b0e7226021d5c1050dd50e9e04e888e874b27d4237878724150e6e1aa8aab200e28fa1cbc81713ea2fec4a043378ff2157c3fe42a7a56e0a9c8d1418983120cdc37e42c38d2613d215fc2bf058501f62f2807c872b003414d438f80ba57f21c6c205175d030e34e80c2856310d41584389805e539201bd295006d0e1e01584dc870b190c34340098c8600221c1c6430b39044632181108017190c005437f8c86178a1bec6430a990de6321855286e751d458743718cda2c3a1b6c675161d0d9e32d8b0e820304045874107820e2c3a1abc663161d0d3632c8b0e868b19bc58743418a7e2c3a19fc673161d0ce635b8b0e866f19ac58743298cd22c3a183c667161d0c162a48b0e860314ec58742d38a962c3a168c543161d0b1e5d18b0e815b204405641e7885a079a158c36b20590aae1e68c2085470aac42542a1869e241214fc36b1bcd00ce019873c853b157450a409586820252067c02f019d0a6e1b28bbc852b4af479142879962022a08cc817023109fe21e8bc884fb0d943aa40ab8c5e02aa13cc3612c5909b61b1892c84b718bc1d242558c4e388a11fc7392b8d088e3138c3484373efc0a242158f4e5982108d49d011508365f08154840b4ea40aa42038cca2c3a100c349146d000e00189d083e7000c32041e3800647720dac00308bd06a600186f8834f000ca5441a38006) (ReplayFast.packedGroup 6 0x95407f885906f2174409181a10fc24c9474a89f319160e3c6c38d5082472a0c55f881b1a8a048a0d0c1a10b1e3a544f989ff170e322c452847508ee0aec0ba816d02e609845128a2f087a02b419083171e39163e5f588f083432d545904073834201ca1c7c413071d1546a9d8aae86f3216c12ac09b1faa0fc404582050ba2541440f89f317de2e1c85f8acd14822a6c55a8d0d161106368558681080613442e1876b1faa003441d857706f2166401e818d04a90c6e0778c7a8137320404d41f38b8a2cf204dc1f30136021418781b313ca18bc0458205107e17f43bb84ad0635026e640809a871f289c8938aa28713191c5cb8f2c8137026c0458205107e3c5c7ee879d010e0e2442d838f061e0c2c1b1963f103e3e144fe89ff1376229422acac3166e2c745558a570e4228da1c7c55101350e2604d8f17010e20fc3ce87771fba07cc045820502c2189c2fe86cb095a06cc18dcbbf1651026e0f9845510b2279404d8c81010a00fc41f83890f7d026e22a89e510b2026c18781b3014a16e4045409b9902174422a883f0eee279442c81f30116081404d9443103e27d44e38291003a035c5948715095a17cc856429186c6160a04dc45510b61ddc02f89e50116081404d8185103e27f4470838f28865a6204dc45510b607cc04589e5152213ec10285e503fe017ca9c8b870eee510c40f89f513fa27fc47088a5071e34b491f80ff00be510c3bb89c7163a322c09185950e2a2e1c4e782ed0b1e10445e0831b0af2451c0e1890112ce3dbc57f87610eb60a4404d458f876a03bc2c78b1c8b2b28e48c88b008b1f23bc2aecc7b15fd1156640845503e64a4c0d980850aba2794394963f0c5e366c04582052b2e17f47ea84ad0b1e32b460685c488ab320422a458f968a50b45994575a36e211434b8afa88ab11544f2808b107e1ddca71455d8cf2189c4f2876b0bfa4e3426888711a4d122e34b958c88ab174422a42958486227c14a838288ab022c1028455091615741a28df90d8a16542ba8549903627cc5f785488aeb022c22a855d068a122c6fc86c50b2a081440f89f513e627f44908bef1376163c2ba4595964e2b345208a610796353a2c7c5c50d4e444a2bacafb079631222aec08708aa15740b0456f967a1526ac885c52ade19da245c08b1d2a115464089f3170e2fbc043848b11e254142a4455d8f6620fa2a4c54d1679122e2ca929688ab07cc27d808b040a1b7c3b5848b1faa27942a488710b56207c4fa89fb13e6271c6d08bef191616ec5668b45166651c45208b091696298455a87792312149422a8dc31176157485c4549840a022c2e6848b83e619e4313876b010e4a5c43889e50aea152400e848b0f7e15cc2b780d70a51122e121889f052a2dccb1983830b7e122a2bac08b10e23f546648e9513e62fbc2e78b3c83e732040f94553889e002a1e5c6930d2e2c220f9c1f3107e1e7404582050796216cacb80ff163a2b6459b8aff0d2627da1e5c1f31fba20fc3ce8f17010e022c10281610b26207c4fd8c2b0aa60c3c18581b306c60f2a2a9c1f31fba20fc3ce81610b2615462ba876a83e7163c42d81f31b36022c1028859103e27f44dd80ff19922b0c58e86931a5113fe2a88a9083e7163c41f877710b2279442d80ff011608140f994dd252507ce40f89f3191607cc02f8cc909fe1436349861689ff332440f89fd11c22b545468a330aa6143404c84fe8bbb207c2ecc9f317de3d24ac845bb8bba17d22c7c5d1107e27942dd8d9b0bb207cc2c781608bb3176459e45f5958a2aec6028ac68bb33f540458205103e27cc5f785d88bc753f48db45dd8bba2c04581922115451776353917120ca541c6028aae8bb321c4a7e85d3a36e2bfa2e6c81b13e62e1c91f45bb8b761744561808b040a21c42e68b3c8b27021431585930bf9173640f89f317de17347ea85cf8d4e56122e6cb0115122c0c2e5c41f2141171660d917115f516ee4f2883f02c21ecc3bb808b29ba4e0a2dcd44329b116be58d8b1f154e1b44546403f810a1672004c03f001116ae0e495668a93216c1b191b12ace072418585492bf606d40058fd483e707cc2c9c4a5237115d678b8087061e0c2c0e48184840b0cd42ba808b040a164a2d0ca2b06b62ada2cac7b302c1164633b9543157508162ba83350b06164404582050aea56b44f2802f066a49742ca88590b411696566835914c116866648ed1065e023caa1459d89a22be22cac5750b22279419a95ad005e4974b1f808b036600b47ea8cc9065e0cac047841122b62cf46ea859516fa45f22cad443014a34b42d042058b2200bc0458575066a19e410283f10b2a56b404286070c563a940d9925d199217f47ea832b095a15942b995450822216ca21859d0b432b9c560459d8e322cf499089c48b2b022c2ba83350b27160c20d420590e219e42c8802d011615d419a8d9b06123c5c0d982050836075c6e8835b147649ec51a4591811615d419a90ab1b360c2c18480870062074c20d458f810e1eca2c1c5d10ed63a940f8815e8aeb017475281b183622d7c0b14569829a49222b1c3bd26f611d423b855502df05bc8de455f90ea022c4398b1f29fa3f542adc6971899155e34c8b708aa72c7c6b98b1a8aa3510c1708f1c8a9f205c0b5454d98363f522a5cbdb21422c02109c733042515269cd947c8a870b443b9453f806e))))) (q (q (q (ReplayFast.packedGroup 6 0x814a4e80d7018a29d407f85e502fa1d3402c881913ea27ec4f989fd124a246c6d08c8b13762c740cb82db077e59cc4de881305f21c0c59b8159008a08be8b78cc8832f035c555417da8862064b3a89f482b31c0486e88971192246411e8f0b045e411206bc08b06de0c9c3b585d1018a08140cb824f001a2164039844b1c223e147128b970fc64dec5ce815909f213448f78333065a4bc40f8817d01ae3c820cbc0c5040a3324039949d103627cc64580ff032e394c58e419780e61dac10280c5064e3324a4e80ff1522206c0cb89f513e62c74645916f0d26248427d809d0a590dbe04585d1040a01cca4e881b13e6322c66480c501fe21643b5836f22de023c53a81af16520dcc54841af81fe112c19981af1c620eec1fa85f107050dce16c8f6916690dbea4e881b13fe22944f98c8b13f636844fa89c7072229d407f8841157e2c6c5908b1f199a56cc1b78f690a4a201c51982d923122a3421981f10ac630da193c08b040a031442c807301fe52746648b1d0d260c9a1b7ca75163e56cc7b482d9151a0dbca4b433b9f5a27a2193cb3713ee2b6218ac1731951031659e8073040a031427d8ed101163f54a4e8cc9103627d44f9892117de322c61c9117191a3914181c8bf02de25bc275423b9092104438e420f852e210c6458bef124239142b48c39117e25bc8f2816f89361912086c07314e903361028b1c818b01cc10280c5167a022c7ea85d1041d031659e808b1faa0e4410285d11da21dac039949d1992206c4f98bef191630e42e2922d222e323445a894f018a299c21882d9021a2daa062c2050ba21dac7688fd500e6527440d89f317de48b42e284111992322c8bf808f163a27f44dd80cd02de552c1998e3103e220ec062865d09b90336a4e881b13e630e45f78c8b191a445c5b885c50aea27f44dd89f5138e033426d823b2b6e1dc437f90188523095c5ca4265957e324c546425986e6041c72e423b86762b52107d49d0a91081642d8204831b063440d420590e2064604580731faa33240c88b3d0d4e5894ac84191967a3324039876b1faa1a9c0c8962524590646353819083e729cc53b897f1d1506364f98bef031a564442190be83572cf4b1295b52b7906860808c28832353f4a4e8c4c831b46dc4238abb08322a8a0b6c16d14d905be7ea876b19922cf435380c882db29fc53b8c0514f1041619e8fd50ed633243538c0d245903c607a8ba881c70cf4b0740cd8e465382063ccc90ed61a9c91640ada2fa0df2054ce210ed5026e11d8bca80e70814045809b0802100c4f2816f010a031c42d80732b5a0d94056808f1992207c4f98c8b015102b6196832f08a649740c8820f01c501ce0458205013642ac340816f007e031c42c959710b6207c4fe89bb13e6322c5c389fb1b4227d449080ff018215541f88073153a2aec55b8ac7157e19dc5418e530b6a3c9c63e82e1027e139c82f8ee71c960992039c08b040a026c855868102de00fc06388592b2e216c1f880730fc215440568a8908262a8a056c0ff0d2603c420989f7150901ce102808b01360ef41f890ab0d0227940b780c710b200fc42d80cd0e9a565c40f89ff114a27cc5c389f51236271c07f855508ea11dc0568ad115fa2bec5448b03154646bc0b98ebf1c760aec1d183a1115e03d403940ad840a026c1de808b21561a044f2816f007e031c42c885b103e27fc452847708ea0fc44f98c8b01fe1554056817302da394c0788b371eae0ad415d8105172a139c56b410581fe207c4f98c8b22de2e1c4d78a911d7e027427440f181fe1a4c55789f7153d02b640f89ff114a11d44f98c8b170e27d448d8b1b154e2c8454682bb05c20c9c78e83a301e202b2066c81f13e6322c07f80cd0fc2442c8948cc915223da418a916e819b565c40f89ff114a155423a8477019a2c0457e8afb1606251c08240cd807e207c4ff88a508ee27f44dd89fb1b42312c07f85550b5e1a4c27f816d155e2ab45548a9f128e0eac1d840c79586026c045816f2b2e0fc410280c7019a0d9440d89f317de322c7ea81f3082206341e5832d011e45bc5849065154506365938419154d033604d90ab0116565c06389e50aaa0fc41de82052a0a3f5440d89f513e627fc48d8bef170e322c45285c508ea2ccc54d8ab516122c9c170832707420f2c0668f1d04b202b2063c09b21561a04045816f2b2e00fc04289e507e20ef4102862b1d4a3f542c9876b0bfa33244388021095a40fc06395ad06ca06acaa280ed06563cec0b3841112ba16ea063d505031a1db43e2900b167a031ca8c816712b9063679d86a724ee20620b7c09b034205bc42d885907e2022c102881f13fa27fc4dd88a5052211520b7c18d02de026c1f8808b040a206c4f98bef0ba215ba0c6c16f013617441f883bd01160814561881b13e606345f788d7083255b4ac8418d93e627fc5f788a508ee56749f08a4082df068404d90ab0d0205bc2e884d10c4e06343b585fd0baa21c43d4830307aa06bc24e416f90e217441c7816e8b1f2d2c20c8aae871f026c1f895b486f355a459e416f813642ac2aa83bd0116081440f89f313fe2fbc4528fd504aa0c5c130816f159a45c455d416f88ea05bc23b4317945e45c4520416f82d205ba130c81f13e6322c6fe8ae31612139c352860284ab2d2c8b88b028343026c85589e50aaa0fc41de808b040a) (q (ReplayFast.packedGroup 6 0x27cc5fd8da117de1fe43fb919b056a2504a4e838e81fb03f457742738d8e3fcc0e9c81713ea271c49282a113e62fbc5fd88f90a1617a40378067106d069e0458273252e121c6fb8b3d00e653f456183a107e20cb4580845f15fa2fd454481a7066a0d6418481d3149d0e86581832da34a205a139cb3d010601cc56184fb166e2bfca7e84590eee1b7c1968411084610848f982730062155440b89fb1b421fdc3fc8469071f14945c2432da9fa1b7c576881713ea27ec4f98bfb1b422fbc3fb87f92336440c4a082b517090c9e4c2832684d30fc494b868b0b3509265b3883f1bee19fc0e687e883d32fbc5c38c4311da2f7c2c4929e8107020c04541b98686378a041cb3d15860cb420c8aab071e020c12487a3065a104459b80b5076206e420f842108461b7c0398a87150a205c4fa89f317f62fbc42286ab116a2dc445d88f504d207a494b4269902e27fc45289fb1b42148c19e87230d3622bc8de826907a20e821d8c7c51d6e2d9a1c7c08304920cb420c8b37102e27d44fd89f313fe24846d08bef1916229455580730f46108421184110dbe02d41c791b7108a2b4457286ab0a464ec445a8b711bee23d47ee9297077a29b4a4e869b237a09a41d0c47d24fa34821c7c0b50e9a1f143e6850b1e5a250c6fb8fdd26f615547ce8afe86f30404018437387e2052ca2d8f1686df1c2428c433780e62bb2196c08300e6092462b87a30f8a1db43b79493202206b45b387a30f8a1dbc3b69493202206b440b89f317de42fc163411b903227fc45289f517f63b7c212844308ee046c60943278e120a562db91bd0ffd092659480732c99027e358809f114508165be84de82ab0554168937b0a35072e0eb80de83731b745b382490fda4a520bcc24f210d05565e682c6816b1e8c0a2851505a24dea041c083016a05545a29507175505b67f48f1c816b02d459e4145865220fa05ac08b010602d4561881713e62fbc1bc90a0816b2b1c2c78b4b17560512041c08b016a1b7c0398b3701062d145628adb15de205c4fa89fb13e627fc5fd8da117de22940b68b2b1aa6148c5ef88ed037229dca4e869b1bfa22d445f91bd172a23d41e8847d02f254fc88284b102b106e66a98bdf03d24a5c3bb8c2929fa42ec08987f90d5646f20b6c0730396020e0418b3c829b20fc6fb867f0529020e59b8083016a01cc5768ad91aa62b0c40b89f317de34d435587c713f63684830814d14e903f671a8aeb14d61bfca4e88191a5627d44fd89f3038206e445e8da117de026a041cb37016a05b40418b3d07e21b7c3e380fd156e2fd454293ad14960d64086c819057a37f462689fb13e61ab46d08bef066e3d1c4768b8481fb03f43e388170a4627d44fd89f317f636845f781e91a6a4a5c35686ab0eee30a43fc8113237a2b0a07ec7c707e201cc55c8bf5150e4eb4526835910320af44fd89f31b422fbc3fc90a10eee104494b91a3076a37dc94d8bb281070fc4039808316662bdc571810d0dfe0cd46334083966e02d403987c7040a020c55b8ad701fa2fd454281a706b216842338a4a810701cc40b89f513e6271c5f790af2142020c2088261a346052a102c7c700e638d45758ab917ea2a1c0d3835906b629342338a2c834f1bfc1f888191a5627cc0d98bef0612171c300416d9aa602d60458b3d00e6081405a816d065229d45618aff102e2bb44f98bef13f62cdc6d095bd08220adc41f937b0aaa2cd45e7814c82db205c4f98bef13f636840b680c5293a069c13085e315762b4458085230299069e5f785e31605053669a90a1029a1f1c0d342b7985220ec08083b4840b022c59e80b529fa205c4f98bef07e256f420883b50ba606860d0848683d337dc2f4819783b23db205ac39100e6022c40b89f5138e2fec05a944315da2ca40cb81b3035f2ee48a941978e2e330407e40b58116527408681af102e27d44e380b5032e1bfc0e5cadb23522bba0d7c08b102e27d44e380b5293a04344f98bef13f636845608b2b15ae2bf45968aeb13de418447c8c39034f23b434d82b71729065e40b89f317de27ec6d089f5117a271c0cb80fd08b612f40d341978e2e07040dc819701362b6c6718aee813734d485087c72446053404d4197aaba2bc2086c1e91e7503165778af1180a2b92041cac116562ccc59685cb151d01ce0458ac3018a01cc102949d021a29d4041819710b24d2426a881b13ea27f44ff89251376229455582db077e0be402f893f0c5e1152066c059166d020e039810d14ea5274062819709aa020c3d1852f064e404488783ad172e21440d99091019a17dc323862f15220ef428e40cda81e0cca041c0c5032e13540398a75293a020c2e8876b26fe1a0c0d985f7107e18bc1de81cb0819020e06680c5021a21640cb807301fe52742e8881b13e6322c3b58cc90d2645bc04781af2b7213543178082864f1e8c11ed2950ed5065e066810d00e6527442c8ad9199203fc34989f7166d0436561810d1faa2cf40398205293a17720c8c1b31715043606281910f5a3674086417d981a15d2086c0cd1faa01cc10280c5293a064408685d10f5a05f440d89f317de0f2c0ef8b3c82fb206c4fe89bb13e6322c5f789f5124a0f2c59e8b3515b22bfc93685750fa23d7418a84e5222e2e5445f83d102b20bdc0d9937e82b30b7438940c5818a022a06bc4151eb103165948ac300e6) (ReplayFast.packedGroup 6 0x479580911fc1038e05a9505021a03f40718b3c821b541459e81b12c1d03f60418019016a54140fe805d2bb102d607b8019010603f43d1826902aa3a1405a941d0dba1fb205ac145016a1c7c9bd83f509a626641c18e2481fb006407e8189021a0594764410d831203dc0418d5309f61b7c59e94fd166e2b0c0868a568313006407b80fd00e6078c233949d15da29d46aa8a36822f20fc500872681fb2cf456194fd17ea2a4207bc08b0106006407e80f7022e0624a4e87a3066a060c20d8751005a19f42e184d3272e15dc8a085412c2e0cc415196b88313022ca4e81830b4a2b0c1ac8b8118e1060e39c81d71cc64eb207bc1170032020c0c187a3028a09a452b8ec9297a03da0c1c08b022e03f400c821102cb0cd41f881e306160c2420d8081048a07440da86350016068208bc08b022e2cf20a2c7a30e7238340c141279282427208bc165031a059400c81170f46020c1948145024e0ef48558337103227d44f9892512362fbcac881892b3206b454e8c891b921ce40c841ada54620620c4c84314ea1a7c55541658032045c3d1808309f61b7c05a826902aa1f140b2881913e62fbc8db8847157610440d693b10e720b34016818282cb35645814117822e58ac40d411781fa00640418117158a2b1c55d881b13e62fbc602868902c9045e0418b37031213ec08b41e387e24eb20d6c10d149d0626041801901fa1a2440c89f317de059619495bd08220adc94b814507e64dec2e184d30aee0d0418083ad03e903f600c808301fa0cf402e81fd036103f607e808a824f170c269836e81fb2cf460680fd08ae541400c89cd0106546474687c50d2242fc3d1876f0eda0514168830504e242ac01882c7075a04b40939517035a05945c589a50a22144c0c440fd81fa2cf20aac7a31e5a1dbc6fb83ad0a8a3f7207ecac3139a006405a808309f603f408bcaff10361a9c4fa89f3193e24845f78c3911f223b418140fda6aa303412a401981162b0c00c815506b20d6c07e8117146d03f62c5801995862cf400c8155166e2ca440c89f317de4bf4039881913e62fbc3e68aab15da55ac6a98bdf01f9045e2338a5681fb046c2854019967a03f40aa8d53010601cc59b874d09f61b7c00c8b29103227cc5f788ed1bfa2f7c45f8b71022e211c208826115da0c4c483881913ea24940f44117903227d46fe89f317de23b45ef88bf16e2250c1c889fb1b4224845fd84fb0dbe1f1457681e3040e00943248645022e14e425c85ec83c70c4c40c89f5120e249434881e303d329d41c781ed1fd2295c44084670e2254fc51b41e384c211242238041195e16fc27980b1064a168c777840903c500665948073103227cc5f795c32a4220644fa8dfd13e62fbc4768bdf117e2dc44ff88a5170e249457688431522006453a82d91dd60e3c7cc8cfb253e07a47f48091073d0066421881913e62fbc4768dfd17be22ec4ff88a507e2006452b82bd22021c2413940199bfa20644f98bef11da2f7c45f88ad03fe00641768b7111fa20644fe88e113f636844fa89c7052a3fc460983e3146d074e2be857f193d055659e808b02aa561c5948ac302aa03f40418aff102e27cc5f7807315da205c4fd8da113ea271c27d86df11f2564435386af06522cdc3e7850b11fa074c1a7821106b20d6c1a1829514ae28dc54881131b3e09f45be84ad06e5074e28588fd0d5e1f3c45d8843102e27fc45289fb1b4227d45fd89c721fe1c240e98295917626143848295097e0e5c18b871a840b2df4102802f2c710c5e38a8703029905560aa808a840f1f3c3e6850b1176239c19384bf0c92140c2f641ed869606fc4fa89fb1dd630ac0f6820682ab2b0c0aa8b2885ff15842f3415582aa0cdc17f8b37102e27d44fd89f31b420c5c57f438f97f6271c4f481590972598c38c4317810613ec36f831686e7170c1b7c2d10aed0c5e5f7919b17f630e447688bb117e26141b780251b3e16dc25c87f70e1a27a40ac8a7482ab0bfc07e8073170205544238411083e4ec437a8df706e50bfe59b82ff066e2ca440b89f317de1f3c3e68aff14ea084440b88f903a627d445d8709124a19c217fcb29166e0cdc07e8155010613ec36f82ff252e37dc9d88aff08221a9c7ec42ff80e61ddc5be8b8102260fc43e787cd17be22ec139833506b60d0c1858081144a0c5c208814a84e720644fa89fb17f6368419384bf177e3ee42f6415587e20ca424381551e2e1d9c08083b882ab121c3d58154834f1a7c6cc40fd81fa2cf20a6ca491b860aec0e140fd81fa562404540fd967a02940398083029a0e4427d8b37011603f459a8b2915861b7cb1294fd108e23b4211949d208647442c084bf17090656775809a829b06541f881a70eee121c0a68b66834f065459b808b28862cd459483f1034e428450c89c918961c5c40c81b327e1069e039841104c2535a0cac0830dbe01cc0d3827305fe06545a28b4b0ef22cca17fc45f160506560d380730dbe020c139808b12fe527422d819509f60e3c85e808b103627cc5f789fb1b4227d44928bfb165627bc3bf877d233630e44768b9516e222ec87e8f9900de23f44c282ff05ba16dc7a381c4871f022c40d89f517f62cfc59687851dd62f72139c39109f6022c59e8aff166e2ca41398ac2865b27d44fd89f3138e22f47758da117de1f9c04d427384e603f440b89f513f6))) (q (q (ReplayFast.packedGroup 6 0x1d340718aab1a4636cc50c8a17143a3bcc4c88921137617a42f38edf0c9219140a384b9008e15ec29c807111a2260a071c15b00e604e407c801902d62cf434b80e307e2412c4c689b30bd2051c02f945701cd04e659e815b02c201343a687ef003204e455f815582a2205a09cc13901c6056c026874d02c21fbc00c807302ae055434b92c90d2e062450c8a17143a264449089bb1f8617a42f386450c9203543718497129a140a0c4c69717be306c88b884508d608e42c3845082a31a5c0a8415782ae205a09cc15b02c201343a687ef103627cc5f78bdf027205520abc9f317de27d449082ed15d21a5c60d8d2308222a8461980ef1aa231ec18e8a2c82a3055c4f941398d2e4c32071c15b02c2013400c81510272022c3478b3d01c6162c8d68abe81c71d343f7881b03121a5c55f8a8d05c2038a0a8c08b167a0cf43a687ef02a2062640d89f317de09940abc0eb2619054619e874d0fde1a5c55f8a8d14e20b645b180e3883e038c4f9413982b6006403982ed0312058c0b58b3d01f206a40a88aab0d2e494c1f88a19142e28744c88921137619240a380ef186659fc22e81390bd2055c02f83350615055e50c89331322285c77985e9032205040ab418983122e04528418983122cf20adc08b15862cf40b0804d033255a419b8161009a06640ad949d103627d44f9892512362fbc53a8aab077e069c832415b82c201340ca819900322aac0f2835906b6295c51b827d28520b4419f879d03c2080c72e815b232d079640d89f317de0b220f1cd531ecd0786b1c802d040906663ce8259033206f6168851483334dec25b4195832a2cf20b9c173078611da0cac04d0e9a05843f78019032a54145618199163906560268161032a527440d89f317de535c3ce88470f8a4a541634195958600640b087ef009a0654a828b1d0e9a06620d5d1511a3906665488aab102e0d0c1708f6b13e61a8c05acbef170e02d20cac79d04b20fc494b83b906da0cfcb27404d81162cf440b8019032a17640264195832a2cf20cbc9210c8a064429a815911d106561c8804d066e05540ca8b3483232fec0c8419597021a5c422911715861f445ef819516e2206c60988e713ea140c7a24089a35a2c72026cb351aa6013400c8fda809b354c59e804d0112006458e8ac315fe0c4c382870710220cdc7b381ab293a29d440d88a3239a27d44f9892517de30e447c9117012e3f346e583d124cd022659e81970332013419b8089037a527440d89f513e6246c5f795190eae2b0c53a84791d0d06f6a8285ff0e0e20440b087ad0032320c0d8881b13ea27cc5fd891b17de2e1ca8c8c430fa61d5c58e8a9115863a1c555926d04ba3ce4aba4197967a006404481610f5a0cdc0268197293a206c4ff88a513e62e1c5f789f5124a1c1c4088b1d2b862a445618a7529ae49b435090ef11be45247e64199967a00640de419787e24a5c5ad836d067e065c609404d809a2cf20cbc197006101366a9804c81b70cfc41f404d83320c4c19b801903c25274561881b13ea2fec4f98c8b17de3d9c58e9117108a49b457f80db14ea1f445b58c9f009a372c5b882dd00da44ea0f0c19903560064a3141ab866e058404487ad03c64a5c1b6833f093200c420d81d916fd066659e8ac300322c740d5949d103627cc5f795c30d461a8419b81bd0bfe2a4440d89ff114a27cc5c38bef13ea24945fd841f22b2211c53a87d305b2472446f91491f8e3f840cc89f883572b0c40b89f317de570c40b8019163a022419b81610f5a1fbc548841f108e07843e989f522b20d0c4ff88a513fa26ec5fd86a30d42129c4f4888f05c22aac94b836d067e304c2f384b5006212c40d58290837b2b0c7b395c31432312c2e440898112022a0d6d0e7061906ae0b9811f1d3211f423b8985051222ea0d0c9c70fce2fec37f8eeb13d20b7c86585eb05e650b2044c0891679063637f878503190656422884917be41943e8846b1c2a1b9447389b7136a26440c8c9210bd2140c32440e58dc603ac66a40899586205c594801913e62fbc0c4807302c21fbca218aed0322564458e8b3513fa26ec7fb89f317de27d44e383131092211493684112242022413080e514e902265f788450fa249b488b8ff719162fec4e38aff0112036a0c8cc3b102d06360de8716811327a476f804d0112372c671817519aa1ba20c4c0191e92354c0c440e59a0e03920c4c0191ecd060e67284ef0dc905967fb9069115d058600c816082ab006458e412d917a271c0968d00828b3d9c626412da21a383a08bca77285e29c2086cffd1f9903f64f98bef13f636844fa88bd032a2c7a044c69d0f0a022445740f79fe63d6c626401990e20062072c7e7115d038e5f78b8717be02d6877937281071a9c7b54019811603dc00c8083105602d407180e501fa4acca4a810d16ce0924237939681fb039405a80fd167904363a8829b0f6e134c9cb40fd958655ac52b82c52b79039607180b501ee0064041818303561e8c24740e3816a03f4a4a80fd016a374c041801901ee038c3d1861b00e61ce46ee811717161c941de8def107a10142659425025a0394576955f14e9039600d80e481fb020c00c80f7016a038ca8285ff00e6042c6a98739036220644fa89f313fe2fec5f78b87114a2cf459b95191bfa564436487cf15862bb43568a911556295c1e183c103ca) (ReplayFast.packedGroup 6 0x271c02b8eeb1e3a0b7c8658632815f16b42f386931ca634e48dd8fc31dd9028672587d680af204440d89f5124a2fec76f88131dd61c045c6874f05f501261f8935303921782022c6950aad0026004808a8067330c0eb80b900ad002640b8009006627d45fd8049066d00ce40b801901fe00cc1898337009a010e4fe89bb13e6322c4fa892117f62b0c57f80d50bce17a43498e5322de34dc6b891bb09fa0282019c009066e00cc65b80451b3d00ce00c80ff066e002401987a310b6010c40b89f512422c746cf84ad162a14ac9548afe8087006407f8337001200cc3d1885b05da0e441f8852f0712191c5ad85fb172e010440d81d118261db42a3853d13ea010c02f852b006224842228113018201c446488e5223500ce40b8033066e00244fa8bfb0093179c2f48045895a017c5b3923328d24e5a019cac3008a013400c80ff066e002442d870b05da205c4fa89f313fa2fec64589bb0bce12b401987ef0f5a084c0d88aff0d26394c69b8ddf2376074c14e4033952227f44dd89f513fe22944f98c8b170e0d0c0194045809a0cdc004801901fe0fc45ad8c131036017c4fa915312420914077855c80672fec2f485e71242011420982e11bc605cc0a089e900923f5c0d28033117101265ed8b032c26038a022caa3155e1a4c2d68d39237603c2019c2e11ec222f4490891b094e27a406b83c1006603d40798f0b0732334c3be8804806719343ac83a880132ca4022803301ce006402480ff066e205c4fa8bfb0bd2017c0578009107620e43d58b7d06160c3ca2d836324ba4cd48c28111138502be0268337003203fc024804501ce205c4fa8bfb0bd227f44dd89f31916248401983130a0e02dc05786771576164437286491ae2234a057cbfb0bce12e42f48c8b124246a406a80ae816f27d45fd85e913fa26ec4f98c8b15461a4c6548d7102ce02dc51340af95fe1a4c729916f1a6e35c4050404580921d3403980af008a2b045758a8f22162aa440b834305c227d44f98c1313d22fec5c381410bce3afc7eb81a51171011605780e7009201cc5768ac31522006407f805901b2205c4fa8bfb0bce17a44ff88a513e6246c59b834309722e1c55581b91a2a104c0b989af01ae01141e090ca81e3449c729916f062a027477f40e3955e2f6c58182e1204631445b540d996422a3455387e106860b8440b8d9f18263c744fa89f313fe12fc25c870312362e1c45281b90282035c86e83c3078222ba057cb2915860cdc0738019009203fc1f88647172e0364057933d10aa0104208881713ea27ec4f989fd138e2fec6d08b87137617a402f915303662c7406a8a9100be0c2c19a81410af2016459b80e30eee0eba071c71710223fa40ab40d9866e0064024805901fe0fc43a68841009a205c4fa89fb13e627f44e38bfb1b4226ec2f4805f22a60c2c0d983351522179c25c8c8b170e03648d48b3715fe16b43c786931ca625ac0b240d981aa1c5c4088aff166e43dc18a85ad0fae1462026c0e716390126073801900e603c4019885901fe02940248ac116362cb45958aa9102e27d44fd89fd1b4226ec8c185ad05d2096c1738535028d01260528aed102e27d44ff89c7114a012465b805f009a06cc071404da962530418783bd071901265768817158603fc4fa86ff13d22fec4fe89bb13f6368445e89c713e60bb40528313009226bc174804d01aa096c29a8533111e2dc411b875d0f962cda026c9af05da029437f8ce31dbe2c8468080d909721f240264049955e2a9c6928947196e04e40ce804905d500ce00c807307e2112c019814a81e3006442c80e7003203fc03980f115822c6c5968aeb16562a3c40b834313ea27ec4f989fd13fe304c5fd891b124222f42538da1170e26ec45285e701aa16b407c910b155205cc75f814105c23d8406b888f11160f045b883d319a61f2c11b875e81f303fc2d680d50686304c02f8b2b07e2454c12280ef0c9a192429885350d224cf403c91f30822050478185b5073a0eac37540f180e6039c00c80ff05da03c440b89fd137627cc5c389fb1b4227d419b80f9072226bc2d785ad029a2b14549820d22520354170811b21ca055e87b8b70829b367c25c85ad0ef23da417082e91506051e449813881f301cc00c80ff01ce0bb4078881713ea2fec19b8edf13fa26ec4f98b8713f6368449080f9158a2c7c549820d155a32dc06a83f100be367c2d6915309720914077864d0a72260c4be889b0356439487b40f980e6006407f80e705da03c440b89f5066e27f44dd89fb1b42271c4f9927b0ef2340407c85af1502251c2ac8a9d0273201c06a88be81f3039c03982ed01e20cdc40b89f524f606cc5fd81ae81e32c845638af1167e2a5410d8b630dfe304c4fa89fd23522fec253915913d226ec76f85e7035612e44c488951d32233c36b40e790b6006206cc7f905da34fc15d80d914b2038c0d98bb92981038ea21871681b349ec7b48d0103860ba425c900281af0b8406b90d701e20e8a026c9af0dfe49ec24a88fb130a16dc0a640198032022a023cbfb1ff6011a00cc0191679011e5fd85e709723bac77b81908033013400c816102b6011ca4e8b1d10361fbc3a68150808f0134023815b02722cf400c816b0d2e058c0b080e31556042c6918e79142e14ac9404047827203640ad8073027203e459e801902d61a5c0b182ed009a)) (q (ReplayFast.packedGroup 6 0x504a032c0430112012440b89fd137627d449289c701e201947568a8f150e298c5128a4500da06fc2d88353232a232c8fd88111b8e432a032c0430092022440b89f5124a03c47568121102e27d44928a7514ae2ca40df80648243205c4f98bef24022e1c4fa892515d629ac5268a2d2b920b64465911f21f6048427a40f196362a345748a3314e2040c529407d8092010c044881713e62fbc3a68391245a2124208812b01e201f4578412b80122dec9d8929b0de501f67568dfd102e27cc5f79117109227d449280f100fa2bac5438a6b149a28b4ae484f5085e0b64465812191763fa43fd4089811203f61a280f681cf2a340908a328113002403f804901ce3b12024cb3700860124044881713e62fbc7a48b8713ea246c0ff80fd020b080454840fd963a1a843518aab216622fc45a890711d62a44057d2d51e560b842138208811355f4024c00900920dd402180af080e331494d8b7b0822022407a4049867a206c4f98bef020a0124072d4fd2b1d0126082833d103627d40248b2d152a2cfc53c86ff0e1d0126021833d015e206c082839115da03f44fa8bfb124a27cc5f78b8713fa26ec09586a1009213ec07281391fe629cc53b8a631e0e04b44a1852682730cf440d810507222cd40268b2882570cf408d8b2d152a2cfc53c8a3b05b236540369105223235842d8884504ce1f447e8411b867a34d45498a3914ee0b646ca91051ac216c41338eb281fb27d44e38b1b16422c7c6668a710fce03f2072c33d103627f44dd89f317de27d449080f100fa1a5c69a911702560392082c0af00860cf440d89f319162e1c5f789f5009213ec0ff81051ba604e408881411e5204fc85995771c8e43ec45f890712de046c7ad94331b0e210c1908eeb03d5046e19e881b13e6322c5f789f517f6046c5438a63144a2a2467a91bb23c9050602180af020a354c09cc33d103627cc5f7807d0d2e54a203ec33d103627d4492807d15d104163a680af00860e4457680f501e30cf440d89f317de27d4492807d0d2e03ac0a88191108a239c285407d867a2c6c5468a3314e22eec16c8d610e9e2daa024c043015e002440b89f513e6271c5f780492ab601f41ba84071d261a5c34e8d53298e2b9203ec043015e01f40248aed1aa6205c4fa89c72ab627f44dd89f319162fbc794880d0952531a024c043102e27cc6458bef009203c407cc139027d03c66a980490086205c4f98bef01e1012600480f906ea02bc00f8049198a4a6c5bd848301ba520c11440f9808602bc40b89fd137627cc6458bef13f636844fa8bfb138e07fc19e807d01ea374c0828f2901f204fcabb90b3022243ec07587f1117646643758afd145e05c4384413faada522209cd5772a4e210c86f40f99ba60cf45c38bef01f2046ca19956d244642cc96a911f117e276c89f411b99162fbc744948881f303e4543411196362c845468047154d041602180af00fa354a07cca8f14c628944628a8481eb03d407bc00907d6131478b40f580120db419f8b7d0062091c29d407d95da205c4fa8bfb01ea339451d8a3300fa28aa07aca7114f201f453440af9faa02bc5c085d1008615d42e288432a5103ce7498697014503c67a49528815f00241f580af016e04147ea8043067a206c4f98bef13ea13ec2e885750b8a03dc328820f06760b6454440e793e6031e5f780c681c73fa438a40d5952a2f6c7b58aae816f3d0400440af86ea169a051c31f154d027617e8a5680e700241fd92a080d30a4c10c4067897a2fdc612806721b9015e00484611056019c44082f904ce0f82026c7790659011e40d89f317de42cc5c3911f084e2de4795912b0a1602740b64045a9fa205c4f98bef0ba5010e43a8008803315941be40098116015c56180690032002453a949d009a206c4fa8925008e2fec07f83370bce12b4039901103660bdc1de8cf10f4601141898043075e2aaa039c009003229d4a4e804d103627f44dd80ff066e27d40348b370b5a304c0338bfb1ffa27ec6d08b351ec227a4383889311160f4c09c40458012006453a949d009a206c4fa8bfb01fe0cdc2f384ad13fa26ec06a89251ffa01a4023870b108201143a6901103660bdc1e88b37103627f44dd85ad13ea2fec2f38c1300ce33944f98c8b170e27ec6d08a91015e028405190151725011640d89f51826019c4fe89bb13e6322c5c38b35008a2a42034c009003229d4a4e804d103627fc45289fd137627d45fd804701fe210416c82db05ba0cdc7fe8c1319ca035417885e7095a038c54880690b5a02dc14182b508ea104459a8a3700864044058935f212257b2034c019008e002407f8073155e2cfc51d844b0f464044297872500d2424414c833301620dfa071c019001229d402680ff293a206c4fa89fb1b4227f44dd833718260bc406a8bfb1ffa0b7416d82d913fe229442081970d2a2cdc05b82b50f96414a06cc699027e1b92051c8d516e2028c11940b79f9a10cc98e404585b203545fd8ce51ec2129c4f4888f11260b0c46a88e901464c2460180450321011e0458ac316520cdc0738009293a006453a80ff008e015e42c8018808f206c4fa8bfb1ffa27f44dd8925138e02dc60980d51f96179c5c48cf101ae011c4098056808f2fec2f384b91dbe3ff44908159008e23a44be869502f5035e5fd8ffd034102de59082a100af206c4fa8bfb1ffa) (ReplayFast.packedGroup 6 0x7245558009086a01fc095404996520184024800f0086019c11884671245019e0308009001e01241b5804329fa019c5c08845108e55b42088f5480cf0184a7e80910092003c004843522ce4424116881713ea27cc45e8bef1796540a030c049001e010c048806104620304189881713e627f45f78c8b137642cc72390fb08ce3d9c57f84a908e501860488049001e2aac02bc313001211841c8916700a235a434b88170f9e1f347ec89f3190e322c0a4821680a300241f584351c420b1a024d44f16520b5c02494870122010c40c89f317de153420880490bca003c0048f4109f6015c5558a37103227cc5f790b321f6391c45d905113ea27f44dd8c8b028a258c492884314ea2bfc16d8cf70e1201447eb84c080a3271c0718061202e0142032cbef216643ec72388bb0d2e28dc0328afe80af00241b485d52cd901363518c868093003c021800912f6386c0248057013a45740264057801e012440c89f5117a003c0048435221208b4a7e8bcb0abd0136004843507d60da4b4a849129fa37e41578e5903250126004843507d602a2007cb3716520024024804d017e02dc40b89f517f6003c5438d3d1509003e048804d0012012405f80b7102e27cc5f790fb13f625dc00780c1068e392491d88bb115200545768c7515b1003e04880090092013405f800f103227d405b8057150e4a3c5424057903227cc5f78009017e2e1c4fa8bfb018239246ec8427194a00045bc404d80860124060800f067a374c40c89f513e62fbc5c38925009a022402b8a8114c62a1c7cd90b31c8e43ec7758fcd078e07046e440578112010c02480c1001e0cf46e9881913ea271c49289fb18562fec415805704624c14a5d8a4714ca46844408edf1ffa3c74033840e80af010c007833d103201240608dd313ea27cc5f78b87009a022403e81ff103227d44f98b8717de246c87d923b223e22ec5b888bf128a239c48380af14ca015c550407d93e62fbc34b8c1b1d1201f4699404d951a2a9c026911f084e2de42ff800081130cf4021881913e62fbc0078dd30ba2013402185d1067a20644f98bef0a9a02242138d872a51022602185d1067a20644f98bef2ada54a2026d34f15f61a9c088400f966e003c59440278b6a0afa007c00f009203040218009009a009c05f83770135009e1c8833d1d8a27d44e395b3004e2bb406b810d0111035e4f98bef13ea045c03e80d71525009e19e8ec513ea271c4f98bef072217940788fd5067a045c6fe8d97004e2a4a026c00f009200241c0804d017e026e64889cb198a06cc576805f24f62fdc56d404d801e0e4419e881901362a4c0268a628137010c1c8881913ea271c45e89fb1b4227cc5f7809b02063f54576810d903227d44f98bef21f648ec72488bb11362dc44a2898300ae04b453b4103903227d44e388bd13f636844f98bef04de026e58f8651199a29c43f38bcb1a4a066c04d400f801e2ca204bc07d15d9003e024800f012e040c19e4097801e012408180971521040e004934d19222df4b1f910722fa50aa04bc0430092003c04b83910182040c07e881913ea27cc5f790fb2476392408688bb16e229d44a28057924a2fec16c8ffd1e3a015c7f44103903227cc5f78391018237f403e8103021b29340138a6a82071a5c0ef4097903227cc5f789f5124a0e44060800908c220ac5468a53012e29c416c81bf004e1f342c090430f1a3f3a04bcbfb001202fc03f8ad51a7a2ba2013c81913e62fbc91d8b8713f630ac6d089f5138e0024230882b05b22f940df83531176468408f894507c2098c384802704161ffc7c385011fdd003e00483eb0092010c07a800f067a02fc03f881715da27cc82591a915a9003e548881913e603d41c88049012201f40078aec80fb27cc5f789f50d2e01f2007cc8b17de00240ff83eb01fa15342e88697096608ec9168b7d107202ac0c38b0b001e2b4424984a28123010c58e4049966e2ca40248a9080a3024c0284065991616c48b78709135e024c04b91bb01c501260248ead008620644f98c8b170e2fbc4fa8065163a040c09f95771e560b842138ca51c8e000428580912151040e756881913e62c745c38bef13ea17fc08186a30d422aac8598f2b05c2109c5bc800116e202440b641039d5a0a1203ece4909ea239c0c84065966e2ca403e806500120124756881913ea27cc45e8bef166a42843e38411051e2f2a078c81913e62fbc4fa88bd14a6296469a87c71c1e47443bc90fb0d2e143ca7a407d966e012476289f5138e019403e8a8f01132a4c2708a6280fb01240218ec513ea271c03295b313fa26ec4f98b8717de27ec6d0892517f60e44756807d15da046c35186a1011227bc5958a3514e62954423806d22f210b482c810c811327cc5f789f5117a271c0448ff312fe29dc0f98a431fea48ec3ad8d2b0eba06340db8584811327d4492804d14b2040c51c407d8092010c76289f5138e0194ad989f317de2494756854d0ba201f459594331a6901f67ea842f085a1a5c08b8dfd0ab634d427a82d911764d0c52c835321361fea032c04300ca022403e8f4901e101f6044881713ea2fec76e8b29146e01f440b89f5124a04840818a748243012452b407d81122bb2032c0490112205c4fa892500fa03c40328b2d152a296c5788a79020628ea078c00907d603dc1b6833f0062091c9d883b90902)))) (q (q (q (ReplayFast.packedGroup 6 0x109c2ff881b1ed627d44f986a317de2e1c00096208023003c0288057067a014c02480430022521a030c05701be551a02bc7a3001203dc152833f01c500460048381002208fc39c80ae802303d400487a32a8e206c4fd897715b22c742da8011015a3f7415281d50596071c12092508023004410e8e370a09014e7ea8051966e0184024800f00860024029823100ae01b403b8051017200241f582b100ce061c4c08c2903261cac269838480a301446b4906f1fe501de3288a71154e41bc8b3817c80af014c03680910092015ca43406d80c2010c0298231067a024404b881a80a7010c03e8049001e1e8c029806d102e27f44dd80910d2e5422036c009047e1ce400d8ddd0e4a01dc265961680a7003c3d1800900920e0419e809100a608fc39c801b1bba1c941ff82cd00ee132c0c3931913d6010440d917d13e6412c128405381221a5c19e800f0f46018440d89f317de21143e2876d292640447c681b300a629d2030cb370086026c0368061091641bc7928a7680c31944538806120de3032036c00f0136010c3d1806d13021dbc3e280ba80a31a5c028409b801e010c04d94fd0177018450c8c4b1ad2153a030c5d10ae901462ad89f71405012659b8049001e00240288e9d03a20b1c024800900c201448ec929b12f6003c74e81d903a2017c1b08ee3008602ec06b8d69196e1b1a06bca3315d2294c1ae8c12817700241fd87a31fba4cec0998567070901460218049001e014411880bb1556031e004897b020230a41a68192817356047928aa680a3014402180610092003ca7e80c701722c7453a8aab05b62bb451b835519c24414b0789f513e60f1c1e48393085610a449288bd17de358487d8fcd1e32067c7c98b34818f01440ff80430012118440b8b1d13f627cc6d08bef2b7a01fc85d40bb80a2010c03e40b98e7200241b483eb086a25ec0338e1b157a5a5412982cd001a07c407d966d0176464a03ed4fd1ee501460308049001e01f4028948700a200241b480b90e722e2c0ea80af854a02ba05cc7a3003e02b47ee82a5067e3e340ea80b781721362056c009181e0ff4244854305a23f7caa2822080fb010c030804906260024230807d013a08c440d80b7011327cc34b8bef222e1214424407d801e1e8c024800900fa1ce45c5872503aa134c26583ff059a3f74094812f12f62af4aa291ab015901f602180611f4628cc5388cd915d101867ea80910d2e36a400780090f46026c4f2806d130201842a183451efd018600787a30136279403689810ede1f1404e855b00c101b6004901109aa3d02030c00f13ca026c04e806c80932cdc007804300923ab403e881b13e62fbc03080c70112039400483fb080e12041da929b02022ecc61482a50325031e004806107f6010c0078fdd018e0a940ec85fa818f003c00480610f460124756881b13e62fbc04886971836211420887c50a7e54a2030c04300fa0124756881b13fa26ec4f98b8717de27d4492800f0462035c063809100c203c434e8d870a963b645518a2f15ca10444fc82b703663ed2078c0c71aa5035e024807d008608c4004800f0f46031c756881b13ea249406b82a5067e521c071c367060a0e1a06bcfdd01ee0ef42ef40c780fa012402182311d5a206c05b8097812e2a4205bc04301ad01f600789e500923ab440d8bf10ba201f402180491d5a206c4f98c8b1faa15d432887c726862a4c8938b00811309bc58e407d8092003c02180090f46174476289f317de3d0426a83ad0ede1f142ba8fd480db010c53884af10322a9c4f980c701f90126007807303fe003c3858043067a012405b807d103627d44f98bfb124a22f45f780e301121a5c34e86a30d42361c76c8b01145e2b942a5842d0f8e01b40bf89f91176226c13388fb130607142f7870703364cc43b140e3867a035e40d89f517f628cc5388ce515d101f605b804300920cf40ff800f001211849a4881b13f627cc6d08bef101a509c03e8b1d004e34d205bc04300920cf4048881b13e62fbc64580b701ea03e205bc6972b7102be1ff8fdc81371e8c004910f1e8101260248091067a206c4f98bef04de354a044c33d103627f44dd89f3170e2fbc4fa892500c101feb1782be80fb157c004406182362bb2024c091001e174419e8a75009206cc0ea8053867a534c40d89fd137627cc5f789f5124a2fec007800908c20bdc17d83bd023e3f7415286971522060c5764049801e17443d1901117161ce4a49876d0f8a156c6a9400f966e2ca4007800900923a7402981b324f62cd2029c04900c2014c5944061801e002474e91d907f6010ca2d8d9b16fa3c5c030963f00fa07343b9856721d901f6b1f90e703ba00bc3b9838505a501961539091256d018600483fb001e516c78b8b7d1d3a476402186c504fa072440b833f0ace439c4f980d317de4cec3e291670ae9014e007800900920d8474e91d90086018403e809100fe205c4fa89f313fa271c5f789bb2166391c87d90df16e21044032808900a64a0c0af4053ac7e4cd4029849d0661022600483fb010e0d1478b407f80120d842e888170fea27cc0298bef2506354c58c86e080fb0184004800f00923a740e4809100fa205c4fa89f313fa271c5f789bb2166391c87d8b7100ca0b1a03ec0091dd23a72030c00f0012012474e80612c7e2aac033c009086a4422030c0091d3a) (ReplayFast.packedGroup 6 0x1fbc57f8ad901023f5204cc73f037501b6045803700da022c01b949d022a049404e8733059e354c0958a7f01da0264538412b806e04947bc412983e2175a092c037293a0cf48b3812508ce4c5a04cc099102d049601b833d08ce41ba000c001196504562e88060806f00dc04540bb963a045457f403780ae00dc05d410d903627d4611810c806f219c01b41158d260e92084c10914da28bc6aa8ae48223112463040bb94ea33bc56140b98ac20f5c8e94037811629d401b80b900ad00de43e808b01762cf458e8057006e0494576881b022235eca298a7513ea308c418826b08c2030c5fd89f317de1c2c726812915fe04548b392f2824b022c0928b3c82531fbc3a682ff23a5049605d8b1d006e2bb4092881b08c2015c093c0c315fd049658e81110e66206c02b82cf0132354a067caa1019e030c5514037811600dc090cac300ae33bc53a4037806e2cf208dc3db140d00de02b81210462174408d8b1d0222206c55589f317de00dc53a881b13ea308c72689fd137627cc5f78f6715b22bfc59a91171eba580c0624037806e3f5208dcb1d14ea044426a873120e20484118881b155627cc5f789f51846045439884610626022408d41159c9a2cd454896031fda045445740378d2e1e6c60d8845245a10443e287a1006e076c75383e90769048653a8057103627d461194db00ae04441678733167a3f5440d80991639046e3da8df50f620404b0a40e1886a0da439980e11cd104664fa90071555045e21a83b2822b39244584113a05209fcb6d4111815e022a000c0010735043e000846c821b0004809404f8002013a011c0010045005e0008016821700040e7410380025a8a07ec0012c4d03ee000811881f3000428440f78002050a07ac001024903ce0008a9881e3000456540ed800229f2075c001021d03960008a3e81c7000457a40db80022c9206bc001160d0356000840a81a7000452f40cf80022aca057c0af1651031e8b78ca91dea31ea04cc697013102be00080af1676362c59b805909e102be02b8b3d00c202bc53a85d1163a3d9c57f881b13ea27cc6258c2317de380488e8f2f222e03166458bef191a57c2057c057015e21f405dc05714ea02e656188191896448a057cd8b166d02b61ec8c2681471e446bd409b8d4e139435391b722e23bac2b4911722fe142c1d38c86813327f44dd89f317de27d4611882d0eee137204bcc8b17de1a9c8db8c39191a445c11c409197be448446c89168103322c5f79171236e32348968297047101fe40d89fb1b4227d45fd89f31872049c159805080fb3b9c37540779aae119c010406181160184576407387ba309a030c061165101be0808e5b04b1019e53a806d00ce015a036c87d2939019e40c8c4b22465812030ca7500ae205c4fa8eeb00c220448744061902e27d46118f2f17fe3c7416f90cb2ce2484a02bc0011675014e81a8fd880a3206c4f98c8b17de3234290404d813245fa024d06f14e9002635087d11899000600488730002022a021c50d15fd0006000885d0011009e2768a2a80230ddc0c3808101d9003e82a8da280032cf40218009001e012400083fb13ca004477191d91d3a1d4402f81d103b21edc8738395102e27cc5f7802701b6205c4f98bef196e0312013c7b71fba034c15287c50ae9004600780490002010c00480bf0022009c40b89fb13e636845f78b37009a00241fd805101be53f456c8d110eee20fc39381d905490146026800906ee2c7c0518067067e2fca026c00906ee0fec079898f19222fcc1228cc5036a00b42464027801200041fd92a1001d00460248009000202fc1bb83fb0182003c02184610e9a2794039801100ae037c0854011902e27f44dd89f317de27d449080110d2e03ac88b86e50c9204540a885ad20bd00464fa8bfb21c22ba2000cb3717020004028800f0086031ca438043001e000402880270092002411f82a5002253f40f18844804f0244000831300a601440078043001211840138231018e2a7c52388170b6a27ec6d082b300c22ab469a90a121f60132013c09100020144007800908c207fc01394fd108a211c40b89fb1b4201fa013c0090f460044152883d0596071c163401180121e8c02b8fdd181e0ff423f82d12ac9000659b833d181a010c0138231155602440298043004e08c40008051009200242308011054a095c19e8b3515da29d440d80eb21f642844fa8bfb0182295c0368a9124763ff4758401180120fac029804300020cf40288049001e064c6148011030e0404577825f026d01b64fe89bb13e62fbc4fd8da113ea249415986eb090a417c16c806f023a0be2013c001067a01440488027181a3a4c34e8d5315122c047c08aa2804f01440248009001e009c11f82a500361ce41c08001067a010c1f581931852206c0c3810113ea27cc4f58137124a2fbc02f8011152629dc63b81b30456089c2418e31076d009e04881ff00020cf40048461103627ec4f98da117de01b47498ad9004e56f2036c00900a2003c03682a5107207540678243058d01b6004805315da0fac19e8043103627cc5f789f517f602440ff800100a20124007846103261ddc61480110226061c0808a9314ee2b6c7a1813705b2143c524805f20661f3c131891f097617ba033c1930023428420882b680030cf402880490182003c021805700222abc59080d5152a)) (q (ReplayFast.packedGroup 6 0x2d204ec09900e63f54041caab1522020c57f408181022a2204dc9f317de3d9ca954099965211840398aab167a2bfc04c8aed1036030c4fa89f3163a308c5f78c39000609d443e8b3681333f540008aff06c220644fa89f3272a58c404b4081884e0b845f78b871d1243bc6218080811301a441883df0bd1020688f86b280e7015c039807b955633a4561407380e62aac59e881910fa2cdc9ca8d5280e7015c59e881913ea308c0818b290fde20644fa8c23163a337c0aa8d5280db01a4599838b1635019600080652b5901a617680018002022a030d23b11da2a0a000c1210002022a029c3e71cad01363d281bc808310ac8c34035903e27f447089fb185627d46118035002601044538830808327cc5f78bcf0026028c0208b9313e62fbc4fd8c2b0a162dc442391e300d1010640d89fd11c21ac40294037960628ec0268a94806b1e4c15c882f04ce3aa200dcde10069005654480c3150d000602b800103f60004020833d14ea41bc1aa8a3708ce2bfc189811508c200dc00a8e7715b2205c4fa89fb13e6308c8038da117de322c8ff8aab086a006c3539171222e419a00dc06d01122cd485d95bd2ae2418472086b123c624f200ac00100820cf453a906f06aa28dc2338aff022a11840308b290f1601cc1c88fd5002a2b6440b84c913ea27cc5f78c8b0135005621a862b08ce2bfc0c58a75006e2e9c00d8e650156060400a8c2305de20bc59a83bd1c424f7c005807a80e7026453a404194ea00040fd804101022bfc3538c4d01022bfc08a87cf103227d44f98c230146423472680c48083020457f811511ae010454882d900e6027440c8a5713e629bc0f38bef179e37fc0648b94813b000408a80af00822a4403988d701022bfc11a8037013a313435886af014203245ca8793023503264ad828a8143303491d409d85b2235c57f94fd00da28dc67089f3170e2ec420880888083235c11a80ff01022bfc1c8811508c200dc1898435011220644fd89f31b422fbc6268bcf108e1ac4643828905061fe4ab88777166a145c805804105a2041cb0a40898f8a53f475b82c68103045400080811aa621a45488b3d1032028c6fe807313ea27cc6118bef170e423491d8be51729020611a9167146e3554a7d406d8702147c86083e909890056353808f1336285c30480c909c651fc111800b2c29000e358842b1091000602b8b1d14ea005400180012646045407680ff1522295c51b8287021640ac4f9877b184e2aac6458b35077a10ec8938e2100932d9c57f4015963a045400a80ff14ea21040018001264602bc40d8a91146e042c4fa89fb13e627f416c87770f261dec3c88bfb184636845c389bb19ca39342d680d915da02845ca910f1c7641fc56c401594ea2c7459e800300024c8c40d89f513e6308c5f78e4d022a423487d8a912476392484c8b948003000c00a8a7500022c7404e80ff006e012440d89f513e627f46118921200e322c4dd95f91c9a20b441883bd00da1e4445788e5018e3324084406d81fe0384581831b18b5012651b828713ea2fec67294fa8003005453a80ff000600dc230804906aa28ec5198001055a205c34989f513e627f46258e012416322c4dd87931dca10f2000ca75000600041b49665009e11040898c41279d012600a8a750006012440d89f5184620c41de80992052463462d4049815e0da4046801594ea000c7bc8b3d002a2c7401b881b13e62fbc2309027062602040578aff1ece2aaca8a80c318da1f140368aec802b2cf458e83130006118414390270112354a001c057163a11840608015009203b453a80ff000604545488a5705b22064815807313e627f46bd8c27014629bc5558b8713761ddc3bd83bd166a0ebc57f80d91dce32a2076cb3d163a29d400181151522295c16c881903ce01cc4f98a6f17de392487d80a31729012600a804914ea04640768aa72056294a08cc44106d6013c8b392b90a0e3a040fb8b971d6d03b600a804914ea41bc22080ff06d603b440d89f513e6401c6458ab1154503b62208f7c81c32abc8158a5a809300540248b1d167a03848b3881b08c203b40938aec81db00dc8b3881b13e62fbc0608461095602bc57f8f672a2a31b43e2806c81c3514c00ac057163a03b41c8811914ea03fc070833d015e07fc0608115103627d44fd89fd184625dc4dd8e4d105a57e44188d910b5a1e440148899116625a44c188eb115a0054095812515d904ae40d89f512422fec6098ae10bce446c7eb8538824b1c2c2f2934919362b62076c0ed14e9046602b8a75163a038401b8b3d08c2030419e8b37103627d46118e4d13fa26ec4f98bef211a43ec548923b1c92417c3b28b94822b00dc59b40e18702038407f8a7508824a34076804f2cca4eec7409617172e010442a85470d221db43bb876b00c21e94b0a80ef256644dc41640e194ea2c7402b809922ce0e4459e831308c2205c4f980e117de437c14b848481c327cc5f78f67108902060448b1c80db10d4637824700da1e941b884d705a216cc2bb406d86f25852033caed024e2c7201bc0370422219c0458067011629d401b8355146e020401b906f00da527419e80e1167a2bb458e934b00ad038607080ed80ae026608c8816810300dc837835500da527419e80610102026451b4081967a205c4fa805701022ca4a2c944305e902063a6881713e6) (ReplayFast.packedGroup 6 0x27ec4f98c231b422fbca9495bd25d242645b0877b1c822aac91182aa814f000430f81d70316029c3d2872b0ad615c426686fd035a42dc12580b2814f00045ec92a080930004024801f03fe00740138aab020a2bb40538ad900ae205c4fa8c23212e01a440b89f51846271c59b8b29213212f43c584cf21e5012600f8043804e04147528000803f015c00080c90092007c9d68bd901e600b62aa801d102e27d44fd89f30086308c6d0802d167a036455540c9809200746a988170086015a024c001003e4eb45ec83f9077a00749a484d701921ddc8798056803f03cc00e8027066a2aac07b809b0006000413f81090092037400f826d16cd03de03b800395fe205c4fa89f318462cf402b8bef000502ae62584ab069202aa079c01d01ed005605a8b1101a627cc00a8bef068e3aaa069c0d3068e03ca072c0d306ba039208ac58b158503c6078834301e5043652b8359158503861ac8a4c819f03c41ac80d2803b015c00e93128137000401383350b050266a488ac2803b007402b406d94aa0d7451a401d90fa0072032ca6106ba2902024c0011dde32ba00ec01d00ca2cf404d8816803b2cf458e801d08c2205c6258098803b2cf40008027066a033c7ea80e10002019402480cf1faa007440b818f00421c2c23087ef0182004436a855515562c744fa89f317de308c84b8e47021a1a84036410d93e62fbc23d40cf8092009c067810b946e0d7452b40cf902e009c19a8537019e0b4c182800120620a7c13c905b2c2d033e0008e811cba04f2024cb1d167a00045e88065004e0cd4067810b0091033e03481ff06261184013833501820d7c49b8939102e23dc4fa89f313fa308c5f789bb0216033c723909702ee1d945c98f091651042e2c18000816b294c1a38a8c80db20b405a883080cb01943f78027020a03046a98fab2b2e2cf4699810c80cb11843f7802700da354c000881713ea042c06080652346131c2088af7021b46b4574410b902e312c0418a3701320d74530408394a60d74519406d800211845e88083102e27d46258bfb1846354c0368b1d0132042c5718d3d15ed042e000927904fe04245e8946f27ea1f6c29e876c8107000413f810917a20b3c39f966727ea020a084c0012db609e2041c5c10fb6203a021c9f518462fec0218831077a020a01bc0371695041e3c88787167d01ee160800080872bdc0218aa080cf312c59e8099154e4e5459040498002546c1634043a72a2bc201fc001134600fc0184015953600545464027804e015a020c00108ce037c21f402780f601044348057021a2c7400080670086206402080ff004e27f44dd8107166e042406f8ad928f234e40244027963a042c0218067103227f44dd89f3191627d46118107008203fc41688310eee0ef408a811b0ba2009c69c8afe822b00049d6945d23ea037c0e8841728f9010e08380670082010c40d89f513e6308c645882d163a308c5fd84fb0e161184418826b022a425c0398b370f2222cc4b28bfb15222bb417085e71fae130a039c00101fe0d84631808d011e01ca021cb1d0082048402080ff0216174440d89f31916010a092cbdb16062a546a18a3a8243000407f8c63011e206c4f98c8b045d046e0338b3680d70004631808f163a01a407f882d22de01ac57f410b80ae042c086410f80021354042862f0bfa1dac58b90c92465042e0608067008203fc230810f103227d44fe8bfb184626ec085882d0232028c3c98115163a425c56c85b51aca1bac34c8ee682333eac5784115955e2a84089d0990111042e0008067021e20644fa8c230216037c1bb8107000247a441688310eee0ef420b8634821f00041bb8107008203fc05f8c630102023c40d89f513e62fec6118c8b021e2c74039c001106245bc1de807315c9043e60b800082170004033881913ea2fec61181092d56075c5cf882d0eee1cac25695570bce0b52084c107000220644fa8c2310620ef4950410780ce03b6b52881880cf019c08640af9f562bb2050c60700010276a028000810300041b2808c80cf219c020c057008201ea023ccaf18a5010602b8b3d0082019c55580a1103100f600084d70f4a2c5a016c307005a00f2020caab0082019c04e86df008e20644fa89f318462fbc0408003800630e413a8b36808f000402383611faa02bc1fc945b01c34b4416340af8002011c555804100ce027436a8555060e20644fa89fb13e6308c6d080d9007b02bc168803d2182402a01ec03d0672493410140d997de2cdc63695bd211e425c78c8c39021e488a064c0011862072c395409d81ee019e04e8066818b017caf240c380020d8475787b10c161b52055c0991519019e43e80411faa20642308066803b1cc4061815d003a0aa400080c3003a1cc41b08bd90daa517ca3384cb0a524b8c0558724818700041b0873108c502d61e688af23a60aac4884041955620644fa89f318462fbc5c38d53008202d406195290d560314170842716f243bcade88bb0e9a478411c40c5a72a2a52061c001008e174405a80f706c2275c03bc001277201da05acd53013b206443e809c815f00bc86082d1267502ae404815281434e5459b409d9896118458e809980d20e2a041c00100e72ee48fa404780ae01ec02b8b29167a02640398083013a0264230807315562a4457f8aed013e0b84213881b01862dac02389f30dfe))) (q (q (ReplayFast.packedGroup 6 0x2d8c1a1806d99d627d4490803280431744016861f0056000c0398467008e03247aa80b101ee04440108c5301d242dc02f86150b3e165c57692e51dc1012657680338182304c08f80291166260c4668deb00e100b600e80eb0057015c015886500920074001802b00b2013c0168b5f00da206c07f80bb166900060198000821f169c000410ba72e0002084cc830001041658b8000820714fc00040fda75a000207dc445000103e624c800081ef0a9c000404b8096000207ac2e5000103ce30e800081e31bcc00040e5973e0002071d107000103868fa800081bf517400040dd8632000206dcc1d00010366405800080eb51f4000406980d201d206bd00d00010356955800081a7528400040d183460002067d2d10001032695b8000817f01a49b740b7a3d6000205ad1f7000102ce8f68000815f387400040ab98fe0002053c3610001021e0438000813f2dec000409d86160002038c06900e1026e1f28000811f0764000408d83a20002042c1d70001020e1ba800081030d8c000407386ca0002036c02b01fe1744036404980ae019c015403f96be35ea015c057167a0124015802d003a1fbc01f8b5f103227cc5f7807300d501f600080bd201a1daa01fc001009200ac00187ef018212643d7803f015d0126001802b005a00746a9881713ea27cc611807716be2b0c00f8a9115fe027c02440778002007440b89f513e6322c5f78c2300061264026806f95862bfc646804997de2bfc59a8c390c6d00fe30e8d9a805b00041bd809c8057015c01f8049005a1fbc035802a807f000400e8049007e00b45af881913e62fbc4fa8c23138e01bc00180850c5601f42fe80770ed612b481f84a5237247bc748407d8002268ca3783ed26ba091c2cd407780023f543158085003a000c2fe8cc90ed612b481f84a523721a9c8f795b72b3e5164745402d807e01bc02487ef005a01ac0008003010a18acad68d9b2c7e09ec1de91eb134617f481f85730ee64caa01fc02d00da012400e803f005a2cf45af881913e62fbc039c0d1199100fe016806f0fde000c01f806a808f00041b292b71eaa02c40888046807f0004ad68d9b04f60fbc01f402b803a2d7c015881a80df007407a404980ae01240008ea500db1fbc035c0c1015d01260168056803f0b1c000806f003d010e0a78000805b205c015c9f5184651bc013c001000601bc163801f849e4d4c8f5879f0a850076000837700060f94185805f139657a440b401597f6308c04440119b7a2cda001c001004e0cd400880030836017400a81d719864eb407e813101aa09dc0948032802f0f1400040038002009c00b80110006007c00e8335002a033c0248ceb13b200ac1de877b03b207442c686351eea3792001c0030fde009c0088017003a03fc067804901823eaa00ec0270022005c5af80a10029005e00080150022009c0eb8b9f002e03c40718cc301fa089200bc001002a2e7c0eb801d002e00ae0008027066a33ac40b83bd13ea3a5c188401d8002004400a81d703fa2e7c00e4017802251cc01340158022005440b89f518465aac02b401580d6015a008c00310d2009c19a8003002200547568017011a2e0c00080270022005404180031d5a318c04780ff22de10f41ae8a4e802f009c008801500da000c07280671b4a032200ac0010022000c07f8027002e00540698c6310d2020404780db01ae45bc46189fd01f5005600188690002009c008804300e600ac05f802d000603fc55580c108c202d403b8015102e35942da89d919d6148c4fe86990f260f3c4dd807c80ef03fc3f78faa80e7000c43480170086205c4fa89f317f6308c64580731639010e0008017004e0cd460b40178002004400180ff004e010c0698c6310d2023c058801680d7000c033c0592ccd010e0018461051a5a9a008c0570002004402181d7102e27d461194b3095a506c395404380ae5a9c000800300b22f44b3380568023010c0008003004e0cd4631801101363bf40338056802f2e0c00b4067800621a440b89f513e6308c645806a802300040348003004e318c047831303fe118407f80c101620d7c49b886710d2004440b89f513e6308c6458aab002e0464416908f10621e441e78b928023000463180b110d2023c07f8b9f102e27d44f98c23191601ac00b4003804e0044001810c8093038455c401f958e0d6452d4003804e004404c80270022000c08a401da75a03f407c80b70e55000e00e8aab08ce000a008c00100220124013801f00ee0cd403392d1003a03240728065102e4e541634077804e289c1ae8a46805b292c1a38a84805757345264015952a0d1c52d40118002007c00e802b017e008401380d31622019c19a80b301be00540538001031608548f4861f002215b486090d4802b007c015802701a62c44555804908c202d440b80150156354a015c05700ce00ac079804900ee00b2015c0010daa00ac87640c994760d7452d4067902e27d4611801d0205012600f80270216007c01383350092008403380010316493a033c057003a118440b80671fa901260008085017e043ca2a95ad17b20fdc92e859d065e0cac1b88b3d011e10448ad8cc8803f009c00f8057020a007c0248b3d014f007440b89f513e62fbc6118aab166e2bfc54891e1216637fc5e788ba8093009c079801f00920cd40538b3d01670074a7e881713ea) (ReplayFast.packedGroup 6 0x1c40c89f31916004401b80a313ea308c5fd839108c200b45768831105a09ac0444015858e035c12780bd03de005405780b7274d00663a6800f000e20644ff88a513e62fbc4fa80050e16354c00c95c30d5a1aac2e8801f18462fec5638af1248e20c441680b90bcd007e0518ac3015a23b4a6b931f172900666a9881913ea308c5fd8003072211842e88aed106220b41358113007d00563d28542801f001c0078015167a20644fa85e513e6308c0238bef15fe2b0c59b92471872256c47c88ed24722e5200acb3d000e003c00a8aff15da20644f98bef093d005659e8aed000a003c00a874d103227cc4fa892100222b0c51b8aff004a3f5200ac003015e00a2007c00729f62cf400285e5001e002400a8818801f0044001809b015e029c05a80e1019e003a00ac9f317de56f4a7e8ac313f636844fa8c23166a2cdc72084652ae1002600880030ba200643d28b67016e033c06b83231c41001e004800700662cf440c89f513e6322c5f78c2300dd00263a6800710321fbc4f98021004d001e00480071679004e0088169083a02540098476800f1fbc0038d5280270ef402f80fa800f20644f98bef13ea308c5fd80050e1620c4416826b007e491c2f38561000e474a004caed29f600cc0048aff167a20644f98bef2b861a9c7ea4009967a0c4c0018005008653ec00f8033103227cc5f78011001207e45618a3714ae2cd457f8ad9002a23e400980390fa21abc6264039903227f447089fb185600e445a88bb1212233c7a7964900d227742388a06801320644ff88a513e62fbc6258ac3003a2cd458e8f6700120054373926d02ea38047618b94805f00bc04780b2808702143998109154a1ec404380d2803f2bb4a7d874d0fde206400f89f28033354c5b386dd001a042c00c91ee806720642308033008621f458e81271679011e001809b002216a407040438fde11840198d53007f20644fa8c2317f6000c1c888311f5635ec2f3899f0ac202fa019c81915da53ec7ea8033167a27cc645801129f256e2019c00501862bb2016c003015e01f4014c003007e026c00880df014e10d49ef9091231a0cc200ec011146d00562108f82800b001402b4007812222ba002c007000a0044001801d0052001c07f800500221d340168033083635ec00a8d4a8067000c008809b01b610ec94d80531c4203c2016c005002200b420d80331af501060688035889602a2019cb290052548a016c003000e00ae04d843b015100a60338006803b013c0144007800e00740028011083613c2003c003003a0014008800700533ab4278401d8e9a00ac014802b002228dc3a68005003a106c561881913ea27cc49085d115fe2cf4012cc8b23122fbc001839122fe1a9c7228c39012638540b78645128614e40128134803b007400280110006001c75680ec8057004400e80051aa62bfc40b89f513e627f44ff8c2317de26ec4528fd515da00b420d8ac300561b7c59e8011146e001440b89f517f6308cb1d8b3714ae48e401a807e805b2cf440b8003013627cc5f782c71c424d4c2088357108e1f145e6402b9586004451b8b1d167a05d4761876911da2cda00ec74d003a009c014c01515d900763f7874d0022001400e841b103227cc2e8801f80423f5200ec011000a000c0038ead0baa006c72e8d7b0eee08f200dc09b01ba10e40bc40078136045cb1f80de800b0044001801d000a001c00d94590059006e00280ff0e9a007c00ac0030722205c00a8ceb1b3e27d41ec83d717f6308c49085e9105a15840148899130623ac88d84970035007e00e8aec800f000c008809b0106036c94d809c800b599c020801d002200140038aff01322bb440b89f518462fecb1d89f317de000c1c8882d19d65bbc17f80bf04d630e48b9805121622cda003c0050e9a000c3f7801f0056205a002c74d0082007400880030722001c51b809915da20644fa89f317f6308c4908bef0066354c2f48015106220b42f3899f00c60f5cb77856100522264a6b88b7130623ac6218004806700cc00140078e9a010400e80110fde009c0218e9513ea2fec6118aed106220b413584c7002a17a42f3924700c615848e9800721d20b8c5484043803a020440b89f517f6308c57685e91062017c1de809c808300745768461002b205c4fa8c23002a20b201fc437049a038a00ac0030722205c6758d9f13ea09ac2b080148067010c5b3402d809e01746bd402b804227ca00ec9d91b7a516406680110056007404c402b9faa51643a6881913e61744010caff012e2cf200ec0030136020c087401180ae276400e802d008200445af906b13ea2484010806b0ef61e443c98c2700660104576402180820074016801120d62d7c01f879311ae00844fa8bfb13e62fbc611801d2b862bb457f963b0d6201842904011808200b4008800301f21554015806b0ef61e4c00e810d15da01b440c402b8006004407c8021005603fc02680772915010601680110006028401f877b00fa2cd201fc02b166d00b6008877701ca021406a872b00be12b4a28401180560042010c003005600b4010804100920074023803e80930304001801d005600b401080411aa6174408c87910ef6011c5af881913ea2484613826b0091011e0108ced01e901060238040804327642e88d53004200ac6a580a50e9a007406081190f161e443c98ac1151e)) (q (ReplayFast.packedGroup 5 0x15c00780110006001c000804f00ba002c002881d13ea2fec676800c8003002c00780050022000474a89f517f60024006c0c501f50026007801100023a544fa8c231a990006005800f000e03fc0028011000600241bf80010f4a02dc07e8c3727a63e12000c44b00b214bc000914100460ccc5cb804b00b5002e0098003000e0054027800f00223a544fa8c230ba203fc002801f01f6006c043808526920064227844d17821b0c005800d070613dc44f83b90062135c2de810b178653c2005c087002e01d4005903c8033005400780190006001c02785d1000a004474a89f51846007c00d801d01fe01744fd8ac3015a021407d808713e6322c6d08c4b07660ed435a80ef15fe185c8c48b3706a21a9491c8b9316e20a0c01084a10062135c0858777100e2cd2010ce55002d007e1de882f0eee03ca009c003000e0054027800f0022006474a89fd137627cc64589f51242174402e801301fd006600180050086006400dc003000a001c0278011030a00bc07f80fb01a2021c046801b048a154c02a401b81fe0ecc1da825300aa00ec0054019800a000c05b84d70f5e041200ac00f000e00140088003002a00d407d8087007a03648608031011e091c0178281043e010200ac03d016d004e09281232472028c056889911d600540098ed5002235440734013800e03fc40b89f5124227cc64589fd1376004402e80a3024602b491c88e1113223ac00a88af13fe22940028a8915f6004c0ba85ad20e900560088003072228bc0638a32801f003c0028003003e006400a846100220e444ec8aed2b16041c613899f017d003e002801f003220644fe88e113ea308c5fd800701fe118400a800f0146000c023843b00220e444ec87770f26309c05f81030112047408f8b97145a2a1c065801b0bb638b200fc00710d217440088005000602bc003802b009e3ab406d80ef01fe20644fa892115fe31ec58e401590ce001e02b8015000e001400880990033004400180af008e3ab200ac007066a00140088003003e001c00c80150bca00140088003015e019475694fb0052011200cc00500320cd400280110006007e20d805d010a03f405983bd09ae390c879401980060cd4008809b015e02ac75684351aa64f7c08b8029231a582403c4015800e0014008800300863ab4061841a801f00fc5784007903227cc5f780050022000c003800f002a2cf4ade8c6d00321044a6b8aff01361a9c04f81011faa01ec1634019802a003c003881913e62fbc4fa8c2300060e44ade94d708c200742e88aed106220b44cf8107017d005659e800f103227cc5f780050006006400a813b000600140078019002a) (ReplayFast.packedGroup 0 0x116)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449881 : (runProg 6 (evenMask 217) (s2449881,get4 s2449881 0) p2449881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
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
  intro h44 h46 h51 h52 h58 h59 h61 h64 h105 h115 h122 h125 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z2887 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z952,Z3866,Z952,Z952⟩,Z1525,Z2188⟩,⟨⟨Z459,(R u128 Z3312 128),Z459,Z459⟩,⟨Z1105,Z4063,Z1105,Z1105⟩,(R u128 Z1620 128),Z2372⟩,⟨⟨Z616,Z3495,Z616,Z616⟩,⟨Z1306,Z4127,Z1306,Z1306⟩,Z1812,(R u57 Z2496 57)⟩,⟨⟨Z771,Z3668,Z771,Z771⟩,Z1418,(R u7 Z1968 7),Z2758⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u128 Z3095 128),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z998,Z4015,Z998,Z998⟩,Z1543,Z2257⟩,⟨⟨(R Z495 u3 3),Z3335,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u71 Z1148 71),Z4079,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u65 Z1670 65),Z2390⟩,⟨⟨(R Z656 u46 46),Z3557,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨(R Z1347 u59 59),Z4143,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1847,Z2583⟩,⟨⟨(R u1 Z804 1),Z3722,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1450 u61 61),(R u71 Z2004 71),Z2783⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3211,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1034,Z4031,Z1034,Z1034⟩,Z1567,Z2274⟩,⟨⟨Z527,Z3386,Z527,Z527⟩,⟨(R Z1187 u8 8),Z4095,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R Z1715 u2 2),Z2415⟩,⟨⟨(R u7 Z695 7),Z3595,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1381,Z4159,Z1381,Z1381⟩,Z1884,Z2693⟩,⟨⟨Z863,Z3767,Z863,Z863⟩,Z1483,Z2043,Z2803⟩⟩,⟨⟨⟨Z424,(R u128 Z3296 128),Z424,Z424⟩,⟨(R u6 Z1069 6),Z4047,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1587,Z2317⟩,⟨⟨Z568,Z3437,Z568,Z568⟩,⟨(R u57 Z1229 57),Z4111,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1745 u66 66),Z2444⟩,⟨⟨(R u71 Z730 71),Z3632,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1402,(R u6 Z1924 6),(R Z2725 u61 61)⟩,⟨⟨(R Z897 u66 66),Z3828,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1505,(R u121 (R u105 Z2109 105) 121),Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2901,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z976 u52 52),Z3875,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1530,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨(R Z469 u66 66),(R u128 Z3316 128),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1118 7),Z4067,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u128 Z1628 128),Z2378⟩,⟨⟨Z625,Z3505,Z625,Z625⟩,⟨(R (R Z1317 u89 89) u122 122),Z4131,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1828,(R Z2511 u51 51)⟩,⟨⟨Z778,Z3691,Z778,Z778⟩,Z1422,(R u7 Z1976 7),Z2762⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z3102 u122 122) u123 123),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1002,Z4019,Z1002,Z1002⟩,Z1549,Z2261⟩,⟨⟨Z503,Z3351,Z503,Z503⟩,⟨(R u71 Z1155 71),Z4083,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u105 (R u65 Z1681 65) 105),Z2395⟩,⟨⟨(R u70 Z668 70),Z3568,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1365,(R (R Z4147 u51 51) u115 115),Z1365,Z1365⟩,Z1851,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u1 Z811 1),Z3737,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1454 u61 61),Z2016,Z2787⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1041,Z4035,Z1041,Z1041⟩,Z1572,(R (R (R Z2299 u41 41) u46 46) u61 61)⟩,⟨⟨Z538,Z3412,Z538,Z538⟩,⟨Z1196,Z4099,Z1196,Z1196⟩,Z1721,Z2420⟩,⟨⟨(R u7 Z703 7),Z3602,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1385,Z4163,Z1385,Z1385⟩,Z1892,(R Z2697 u115 115)⟩,⟨⟨Z873,Z3778,Z873,Z873⟩,Z1487,(R Z2059 u72 72),Z2809⟩⟩,⟨⟨⟨Z433,(R u128 Z3300 128),Z433,Z433⟩,⟨(R u6 Z1076 6),Z4051,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1592,Z2358⟩,⟨⟨Z577,Z3445,Z577,Z577⟩,⟨(R u57 Z1235 57),Z4115,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1757,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z745,Z3641,Z745,Z745⟩,Z1406,(R u70 Z1941 70),Z2736⟩,⟨⟨Z909,Z3835,Z909,Z909⟩,Z1510,(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),(R Z2854 u115 115)⟩⟩⟩,⟨⟨⟨⟨Z141,(R u57 Z2927 57),Z141,Z141⟩,⟨Z981,Z3879,Z981,Z981⟩,Z1534,(R u105 Z2209 105)⟩,⟨⟨Z477,Z3320,Z477,Z477⟩,⟨(R u7 Z1126 7),(R (R Z4071 u51 51) u115 115),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1634,Z2382⟩,⟨⟨(R Z632 u69 69),Z3512,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1321 u122 122),Z4135,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1837,Z2551⟩,⟨⟨(R Z789 u72 72),Z3710,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1428,(R u71 Z1991 71),Z2767⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1009,Z4023,Z1009,Z1009⟩,Z1555,Z2265⟩,⟨⟨Z510,Z3373,Z510,Z510⟩,⟨Z1168,Z4087,Z1168,Z1168⟩,Z1695,Z2401⟩,⟨⟨(R u70 Z676 70),Z3574,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1373 u123 123),Z4151,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1860,Z2685⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3757,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1468,Z2023,Z2792⟩⟩,⟨⟨⟨(R Z391 u41 41),(R u128 Z3246 128),(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R Z1051 u69 69),Z4039,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1578,(R u105 Z2303 105)⟩,⟨⟨(R Z553 u44 44),Z3420,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1210 u72 72),Z4103,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1730,Z2427⟩,⟨⟨(R u71 Z714 71),Z3613,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1389,Z4167,Z1389,Z1389⟩,(R Z1903 u69 69),Z2704⟩,⟨⟨Z880,Z3803,Z880,Z880⟩,Z1492,(R u121 (R u105 Z2093 105) 121),Z2820⟩⟩,⟨⟨⟨(R Z442 u2 2),(R u128 Z3304 128),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1091 70),Z4055,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1601,Z2362⟩,⟨⟨Z590,Z3469,Z590,Z590⟩,⟨Z1275,Z4119,Z1275,Z1275⟩,Z1774,(R u128 Z2471 128)⟩,⟨⟨Z752,Z3651,Z752,Z752⟩,Z1410,(R u70 Z1949 70),(R Z2750 u125 125)⟩,⟨⟨Z926,Z3854,Z926,Z926⟩,Z1514,(R u105 Z2145 105),Z2862⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z991,Z3883,Z991,Z991⟩,Z1538,Z2252⟩,⟨⟨Z484,Z3327,Z484,Z484⟩,⟨Z1132,Z4075,Z1132,Z1132⟩,(R u1 Z1650 1),Z2386⟩,⟨⟨(R u6 Z641 6),Z3524,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1339,Z4139,Z1339,Z1339⟩,Z1842,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u1 Z795 1),Z3716,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1436,(R u71 Z1999 71),Z2776⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u128 Z3198 128),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1022,Z4027,Z1022,Z1022⟩,Z1563,Z2269⟩,⟨⟨(R Z521 u67 67),Z3380,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨Z1176,Z4091,Z1176,Z1176⟩,Z1701,Z2411⟩,⟨⟨Z686,Z3586,Z686,Z686⟩,⟨Z1377,(R (R Z4155 u51 51) u115 115),Z1377,Z1377⟩,(R Z1875 u5 5),Z2689⟩,⟨⟨Z854,Z3761,Z854,Z854⟩,(R (R Z1479 u89 89) u125 125),(R Z2034 u8 8),Z2797⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u128 Z3292 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1060 6),Z4043,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1583,(R u105 Z2309 105)⟩,⟨⟨Z559,Z3427,Z559,Z559⟩,⟨(R u57 Z1220 57),(R (R Z4107 u51 51) u115 115),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1741 u66 66),Z2432⟩,⟨⟨(R u71 Z723 71),Z3617,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1393,(R u6 Z1912 6),Z2719⟩,⟨⟨Z889,Z3824,Z889,Z889⟩,Z1497,(R u121 (R u105 Z2102 105) 121),Z2834⟩⟩,⟨⟨⟨Z450,(R u128 Z3308 128),Z450,Z450⟩,⟨(R u70 Z1099 70),Z4059,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1611 u64 64),Z2367⟩,⟨⟨(R Z602 u5 5),Z3475,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1292 u58 58),Z4123,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R (R Z1798 u67 67) u115 115),(R u128 Z2480 128)⟩,⟨⟨(R Z761 u8 8),Z3661,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1414,Z1958,Z2754⟩,⟨⟨(R (R Z948 u67 67) u115 115),Z3861,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1519,(R u105 Z2152 105),(R (R Z2881 u52 52) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z2890 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z962,Z3868,Z962,Z962⟩,Z1526,(R (R (R Z2191 u41 41) u44 44) u59 59)⟩,⟨⟨Z460,(R u128 Z3313 128),Z460,Z460⟩,⟨Z1110,Z4064,Z1110,Z1110⟩,(R u128 Z1622 128),Z2374⟩,⟨⟨Z618,Z3498,Z618,Z618⟩,⟨Z1307,Z4128,Z1307,Z1307⟩,(R (R Z1824 u44 44) u52 52),(R u57 Z2497 57)⟩,⟨⟨Z772,Z3670,Z772,Z772⟩,Z1419,(R u7 Z1971 7),Z2759⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u128 Z3096 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z999,Z4016,Z999,Z999⟩,Z1544,Z2258⟩,⟨⟨(R Z496 u3 3),Z3337,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u71 Z1150 71),Z4080,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u65 Z1673 65),Z2392⟩,⟨⟨(R u70 Z661 70),Z3563,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1353,Z4144,Z1353,Z1353⟩,Z1848,Z2586⟩,⟨⟨(R u1 Z806 1),Z3724,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1451 u61 61),Z2005,Z2784⟩⟩,⟨⟨⟨Z368,Z3231,Z368,Z368⟩,⟨Z1035,Z4032,Z1035,Z1035⟩,Z1569,Z2276⟩,⟨⟨Z528,Z3388,Z528,Z528⟩,⟨(R Z1189 u8 8),(R (R Z4096 u51 51) u115 115),(R Z1189 u8 8),(R Z1189 u8 8)⟩,(R Z1716 u2 2),Z2416⟩,⟨⟨(R u7 Z697 7),Z3596,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1382,Z4160,Z1382,Z1382⟩,Z1886,(R Z2694 u115 115)⟩,⟨⟨(R Z866 u2 2),Z3774,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1484,Z2048,Z2805⟩⟩,⟨⟨⟨Z425,(R u128 Z3297 128),Z425,Z425⟩,⟨(R u6 Z1071 6),Z4048,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1588,(R u105 Z2320 105)⟩,⟨⟨Z574,Z3439,Z574,Z574⟩,⟨(R u57 Z1231 57),Z4112,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1746,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R u71 Z732 71),Z3633,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1403,(R u70 Z1935 70),(R Z2726 u61 61)⟩,⟨⟨Z898,Z3829,Z898,Z898⟩,Z1506,(R u105 Z2112 105),Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 Z2902 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z977 u52 52),Z3876,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1531,(R u105 Z2197 105)⟩,⟨⟨(R Z471 u66 66),Z3317,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u7 Z1120 7),Z4068,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u128 Z1629 128),Z2379⟩,⟨⟨(R Z627 u69 69),Z3508,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4132,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1833,Z2541⟩,⟨⟨Z784,Z3696,Z784,Z784⟩,Z1423,(R u7 Z1977 7),Z2764⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3158,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1003,Z4020,Z1003,Z1003⟩,Z1550,Z2262⟩,⟨⟨Z504,Z3352,Z504,Z504⟩,⟨(R u71 Z1156 71),(R (R Z4084 u51 51) u115 115),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u105 (R u65 Z1684 65) 105),Z2396⟩,⟨⟨(R u70 Z670 70),Z3569,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4148,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1852,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u65 Z821 65),Z3739,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1456,Z2017,Z2788⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z3235 u61 61) u64 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,Z4036,Z1043,Z1043⟩,Z1573,(R (R Z2300 u46 46) u61 61)⟩,⟨⟨(R Z550 u44 44),Z3413,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1200,Z4100,Z1200,Z1200⟩,Z1722,Z2422⟩,⟨⟨(R u7 Z704 7),Z3603,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1386,Z4164,Z1386,Z1386⟩,Z1895,(R Z2698 u115 115)⟩,⟨⟨Z875,Z3780,Z875,Z875⟩,Z1488,(R Z2060 u72 72),Z2810⟩⟩,⟨⟨⟨Z434,(R u128 Z3301 128),Z434,Z434⟩,⟨(R u6 Z1077 6),Z4052,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1593,Z2359⟩,⟨⟨Z578,Z3446,Z578,Z578⟩,⟨Z1237,Z4116,Z1237,Z1237⟩,(R (R Z1769 u3 3) u51 51),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z746,Z3642,Z746,Z746⟩,Z1407,(R u70 Z1944 70),Z2742⟩,⟨⟨(R (R Z921 u3 3) u51 51),Z3837,(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,Z1511,(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z2855 u115 115)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z161,Z161⟩,⟨Z986,Z3880,Z986,Z986⟩,Z1535,Z2214⟩,⟨⟨Z478,Z3321,Z478,Z478⟩,⟨(R u7 Z1127 7),Z4072,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1640,Z2383⟩,⟨⟨Z633,Z3517,Z633,Z633⟩,⟨Z1322,Z4136,Z1322,Z1322⟩,Z1839,Z2560⟩,⟨⟨(R Z790 u72 72),Z3712,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1430,(R u71 Z1993 71),Z2768⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R Z3182 u46 46) u61 61) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1013,Z4024,Z1013,Z1013⟩,Z1560,Z2266⟩,⟨⟨Z512,Z3375,Z512,Z512⟩,⟨Z1170,Z4088,Z1170,Z1170⟩,Z1696,Z2404⟩,⟨⟨(R u70 Z677 70),Z3575,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4152,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1866,Z2686⟩,⟨⟨Z845,Z3758,Z845,Z845⟩,(R (R Z1476 u89 89) u125 125),Z2025,Z2793⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u128 Z3247 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),Z4040,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1579,Z2304⟩,⟨⟨Z554,Z3422,Z554,Z554⟩,⟨(R Z1212 u72 72),Z4104,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1731,Z2429⟩,⟨⟨(R u71 Z717 71),Z3614,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1390,(R Z1904 u69 69),Z2706⟩,⟨⟨Z882,Z3806,Z882,Z882⟩,Z1493,(R u121 (R u105 Z2096 105) 121),Z2821⟩⟩,⟨⟨⟨(R Z443 u2 2),(R u128 Z3305 128),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1093 70),Z4056,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1604,Z2363⟩,⟨⟨Z596,Z3470,Z596,Z596⟩,⟨Z1277,Z4120,Z1277,Z1277⟩,Z1777,Z2474⟩,⟨⟨Z755,Z3652,Z755,Z755⟩,Z1411,(R u70 Z1950 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z929,Z3858,Z929,Z929⟩,Z1516,(R u105 Z2147 105),Z2869⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z187,Z187⟩,⟨Z992,Z3884,Z992,Z992⟩,Z1539,Z2254⟩,⟨⟨Z487,Z3328,Z487,Z487⟩,⟨(R u71 Z1139 71),Z4076,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u1 Z1653 1),Z2387⟩,⟨⟨(R u6 Z644 6),Z3540,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1344 u59 59),Z4140,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1843,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u1 Z798 1),Z3718,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1440,(R u71 Z2000 71),Z2780⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u128 Z3199 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1025 u5 5),Z4028,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1564,Z2270⟩,⟨⟨(R Z522 u67 67),Z3382,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨Z1178,Z4092,Z1178,Z1178⟩,Z1704,Z2412⟩,⟨⟨(R u7 Z688 7),Z3589,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1378,(R (R Z4156 u51 51) u115 115),Z1378,Z1378⟩,Z1880,Z2690⟩,⟨⟨Z856,Z3762,Z856,Z856⟩,(R (R Z1480 u89 89) u125 125),Z2038,Z2800⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),(R u128 Z3293 128),(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u6 Z1063 6),Z4044,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1584,Z2311⟩,⟨⟨Z562,Z3430,Z562,Z562⟩,⟨(R u57 Z1223 57),Z4108,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1742 u66 66),Z2433⟩,⟨⟨(R u71 Z726 71),Z3618,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1394,(R u6 Z1915 6),(R Z2721 u61 61)⟩,⟨⟨(R Z892 u66 66),Z3825,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1499,(R u121 (R u105 Z2104 105) 121),Z2835⟩⟩,⟨⟨⟨Z451,(R u128 Z3309 128),Z451,Z451⟩,⟨(R u70 Z1100 70),Z4060,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1612 u64 64),Z2368⟩,⟨⟨Z609,Z3488,Z609,Z609⟩,⟨(R Z1293 u58 58),Z4124,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1799,(R u128 Z2481 128)⟩,⟨⟨(R Z763 u8 8),Z3663,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1415,(R u7 Z1962 7),Z2755⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z3862,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1520,Z2161,(R Z2883 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z2896 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z972,Z3873,Z972,Z972⟩,Z1528,(R (R (R Z2193 u41 41) u44 44) u59 59)⟩,⟨⟨Z463,(R u128 Z3314 128),Z463,Z463⟩,⟨(R u7 Z1113 7),Z4065,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u128 Z1623 128),Z2376⟩,⟨⟨Z619,Z3500,Z619,Z619⟩,⟨Z1309,Z4129,Z1309,Z1309⟩,(R (R Z1825 u44 44) u52 52),(R u57 Z2505 57)⟩,⟨⟨Z775,Z3689,Z775,Z775⟩,Z1420,(R u7 Z1973 7),Z2760⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u128 Z3097 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1000,Z4017,Z1000,Z1000⟩,Z1546,Z2259⟩,⟨⟨(R Z500 u3 3),Z3339,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u71 Z1152 71),Z4081,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u105 (R u65 Z1675 65) 105),Z2393⟩,⟨⟨(R u70 Z664 70),Z3564,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1354,Z4145,Z1354,Z1354⟩,Z1849,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u1 Z808 1),Z3733,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1452 u61 61),Z2011,Z2785⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1037,Z4033,Z1037,Z1037⟩,Z1570,(R (R (R Z2297 u41 41) u46 46) u61 61)⟩,⟨⟨Z529,Z3390,Z529,Z529⟩,⟨Z1191,Z4097,Z1191,Z1191⟩,(R Z1718 u2 2),Z2418⟩,⟨⟨(R u7 Z700 7),Z3598,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1383,Z4161,Z1383,Z1383⟩,Z1889,(R Z2695 u115 115)⟩,⟨⟨(R Z868 u2 2),Z3775,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1485,Z2049,Z2806⟩⟩,⟨⟨⟨Z428,(R u128 Z3298 128),Z428,Z428⟩,⟨(R u6 Z1073 6),Z4049,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1589,(R Z2326 u125 125)⟩,⟨⟨Z575,Z3441,Z575,Z575⟩,⟨(R u57 Z1232 57),Z4113,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1748,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z735,Z3635,Z735,Z735⟩,Z1404,(R u70 Z1938 70),Z2729⟩,⟨⟨Z900,Z3830,Z900,Z900⟩,Z1508,Z2117,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u128 Z2903 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z979,Z3877,Z979,Z979⟩,Z1532,(R u105 Z2200 105)⟩,⟨⟨(R Z472 u66 66),Z3318,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1122 7),Z4069,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u128 Z1632 128),Z2380⟩,⟨⟨(R Z628 u69 69),Z3509,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4133,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1835,Z2547⟩,⟨⟨(R Z786 u72 72),Z3707,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1426,(R u7 Z1978 7),Z2765⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z4021,Z1004,Z1004⟩,Z1552,Z2263⟩,⟨⟨Z506,Z3353,Z506,Z506⟩,⟨Z1158,Z4085,Z1158,Z1158⟩,Z1693,Z2398⟩,⟨⟨(R u70 Z673 70),Z3570,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4149,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1857,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z824 65),Z3741,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1457,Z2019,Z2790⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R Z3236 u59 59) u64 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1045,Z4037,Z1045,Z1045⟩,Z1575,(R (R (R Z2301 u41 41) u46 46) u61 61)⟩,⟨⟨(R Z551 u44 44),Z3415,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1202,Z4101,Z1202,Z1202⟩,Z1725,Z2424⟩,⟨⟨(R u7 Z706 7),Z3606,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1387,Z4165,Z1387,Z1387⟩,(R Z1900 u69 69),Z2700⟩,⟨⟨Z876,Z3782,Z876,Z876⟩,Z1490,(R Z2061 u72 72),Z2814⟩⟩,⟨⟨⟨Z437,(R u128 Z3302 128),Z437,Z437⟩,⟨(R u70 Z1086 70),Z4053,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1595,Z2360⟩,⟨⟨Z579,Z3456,Z579,Z579⟩,⟨Z1269,(R (R Z4117 u51 51) u115 115),Z1269,Z1269⟩,(R (R Z1772 u3 3) u51 51),(R u128 Z2464 128)⟩,⟨⟨Z749,Z3644,Z749,Z749⟩,Z1408,(R u70 Z1946 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R (R Z924 u3 3) u51 51),Z3839,(R (R Z924 u3 3) u51 51),(R (R Z924 u3 3) u51 51)⟩,Z1512,(R (R (R Z2142 u41 41) u46 46) u58 58),(R Z2857 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3052,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z987,Z3881,Z987,Z987⟩,Z1536,(R Z2221 u123 123)⟩,⟨⟨Z480,Z3323,Z480,Z480⟩,⟨(R u7 Z1129 7),Z4073,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u1 Z1644 1),Z2384⟩,⟨⟨(R u6 Z635 6),Z3519,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1334,Z4137,Z1334,Z1334⟩,Z1840,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z791 u72 72),Z3713,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1433,(R u71 Z1994 71),Z2770⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1015,Z4025,Z1015,Z1015⟩,Z1561,Z2267⟩,⟨⟨Z516,Z3376,Z516,Z516⟩,⟨Z1172,Z4089,Z1172,Z1172⟩,Z1698,Z2409⟩,⟨⟨(R u70 Z679 70),Z3578,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1375,(R (R Z4153 u51 51) u115 115),Z1375,Z1375⟩,Z1869,Z2687⟩,⟨⟨Z847,Z3759,Z847,Z847⟩,(R (R Z1477 u89 89) u125 125),Z2028,Z2794⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z3263 u123 123) u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1054 u69 69),Z4041,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1581,Z2306⟩,⟨⟨Z556,Z3424,Z556,Z556⟩,⟨(R Z1213 u72 72),Z4105,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1733,Z2430⟩,⟨⟨(R u71 Z720 71),Z3615,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1391,Z1905,Z2712⟩,⟨⟨Z884,Z3817,Z884,Z884⟩,Z1494,(R u121 (R u105 Z2098 105) 121),(R Z2829 u51 51)⟩⟩,⟨⟨⟨(R Z446 u2 2),(R u128 Z3306 128),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u70 Z1095 70),(R (R Z4057 u51 51) u115 115),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1609 u64 64),Z2365⟩,⟨⟨Z599,Z3472,Z599,Z599⟩,⟨Z1280,Z4121,Z1280,Z1280⟩,(R (R Z1795 u67 67) u115 115),(R u128 Z2475 128)⟩,⟨⟨Z758,Z3654,Z758,Z758⟩,Z1412,(R u70 Z1951 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z935,Z3859,Z935,Z935⟩,Z1517,(R u105 Z2148 105),Z2875⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z993,Z3885,Z993,Z993⟩,Z1540,Z2255⟩,⟨⟨Z490,Z3331,Z490,Z490⟩,⟨(R u71 Z1142 71),Z4077,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u1 Z1656 1),Z2388⟩,⟨⟨(R u6 Z647 6),Z3545,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1345 u59 59),(R (R Z4141 u51 51) u115 115),(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1844,Z2579⟩,⟨⟨(R u1 Z800 1),Z3719,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1445,(R u71 Z2002 71),Z2781⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u128 Z3200 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1027 u5 5),Z4029,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1565,Z2271⟩,⟨⟨(R Z524 u67 67),Z3384,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨Z1181,Z4093,Z1181,Z1181⟩,Z1707,Z2413⟩,⟨⟨(R u7 Z691 7),Z3591,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1379,(R (R Z4157 u51 51) u115 115),Z1379,Z1379⟩,Z1881,Z2691⟩,⟨⟨Z858,Z3763,Z858,Z858⟩,Z1481,Z2039,Z2801⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),(R u128 Z3294 128),(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u6 Z1065 6),Z4045,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1585,(R u105 Z2313 105)⟩,⟨⟨Z563,Z3434,Z563,Z563⟩,⟨(R u57 Z1225 57),Z4109,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1743 u66 66),Z2434⟩,⟨⟨(R u71 Z727 71),Z3619,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1395,(R u6 Z1918 6),(R Z2722 u61 61)⟩,⟨⟨(R Z894 u66 66),Z3826,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1500,(R u121 (R u105 Z2106 105) 121),Z2836⟩⟩,⟨⟨⟨Z453,(R u128 Z3310 128),Z453,Z453⟩,⟨(R u70 Z1102 70),Z4061,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1613 u64 64),Z2369⟩,⟨⟨Z610,Z3489,Z610,Z610⟩,⟨(R Z1294 u58 58),Z4125,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1800,Z2483⟩,⟨⟨Z768,Z3665,Z768,Z768⟩,Z1416,(R u7 Z1965 7),Z2756⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z3863,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1522,(R Z2169 u122 122),(R (R Z2884 u52 52) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u128 Z2900 128),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z973 u52 52),Z3874,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1529,(R (R (R Z2194 u41 41) u44 44) u59 59)⟩,⟨⟨Z466,(R u128 Z3315 128),Z466,Z466⟩,⟨(R u7 Z1116 7),Z4066,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u128 Z1626 128),Z2377⟩,⟨⟨Z622,Z3501,Z622,Z622⟩,⟨Z1312,Z4130,Z1312,Z1312⟩,Z1827,(R u57 Z2506 57)⟩,⟨⟨Z777,Z3690,Z777,Z777⟩,Z1421,(R u7 Z1974 7),Z2761⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3098,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1001,Z4018,Z1001,Z1001⟩,Z1547,Z2260⟩,⟨⟨Z501,Z3341,Z501,Z501⟩,⟨(R u71 Z1153 71),Z4082,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u65 Z1679 65),Z2394⟩,⟨⟨(R u70 Z667 70),Z3566,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1356,Z4146,Z1356,Z1356⟩,Z1850,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u1 Z809 1),Z3735,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1453 u61 61),Z2013,Z2786⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1039,Z4034,Z1039,Z1039⟩,Z1571,(R (R Z2298 u41 41) u46 46)⟩,⟨⟨Z532,Z3403,Z532,Z532⟩,⟨Z1194,Z4098,Z1194,Z1194⟩,Z1720,Z2419⟩,⟨⟨(R u7 Z701 7),Z3599,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1384,Z4162,Z1384,Z1384⟩,Z1890,(R Z2696 u115 115)⟩,⟨⟨Z872,Z3776,Z872,Z872⟩,Z1486,Z2054,Z2808⟩⟩,⟨⟨⟨Z431,(R u128 Z3299 128),Z431,Z431⟩,⟨(R u6 Z1074 6),Z4050,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1590,Z2357⟩,⟨⟨Z576,Z3443,Z576,Z576⟩,⟨(R u57 Z1234 57),Z4114,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1751,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z739,Z3639,Z739,Z739⟩,Z1405,(R u70 Z1940 70),Z2730⟩,⟨⟨Z903,Z3833,Z903,Z903⟩,Z1509,(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),(R Z2853 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2908,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z980,Z3878,Z980,Z980⟩,Z1533,Z2203⟩,⟨⟨Z474,Z3319,Z474,Z474⟩,⟨(R u7 Z1124 7),Z4070,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u128 Z1633 128),Z2381⟩,⟨⟨(R Z631 u69 69),Z3510,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1320 u89 89) u122 122),(R (R Z4134 u51 51) u115 115),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1836,Z2548⟩,⟨⟨(R Z787 u72 72),Z3708,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1427,(R u71 Z1988 71),Z2766⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1008,Z4022,Z1008,Z1008⟩,Z1553,Z2264⟩,⟨⟨Z507,Z3372,Z507,Z507⟩,⟨Z1163,Z4086,Z1163,Z1163⟩,Z1694,Z2399⟩,⟨⟨(R u70 Z674 70),Z3572,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4150,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1858,Z2684⟩,⟨⟨(R u65 Z830 65),Z3756,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1462,Z2022,Z2791⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u128 Z3245 128),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1048,Z4038,Z1048,Z1048⟩,Z1576,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨(R Z552 u44 44),Z3417,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1207,Z4102,Z1207,Z1207⟩,Z1727,Z2425⟩,⟨⟨Z709,Z3610,Z709,Z709⟩,⟨Z1388,Z4166,Z1388,Z1388⟩,(R Z1901 u69 69),Z2701⟩,⟨⟨Z878,Z3801,Z878,Z878⟩,Z1491,(R Z2063 u72 72),Z2815⟩⟩,⟨⟨⟨Z440,(R u128 Z3303 128),Z440,Z440⟩,⟨(R u70 Z1089 70),Z4054,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1599,Z2361⟩,⟨⟨Z580,Z3467,Z580,Z580⟩,⟨Z1274,Z4118,Z1274,Z1274⟩,Z1773,(R u128 Z2469 128)⟩,⟨⟨Z751,Z3645,Z751,Z751⟩,Z1409,(R u70 Z1947 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z925,Z3840,Z925,Z925⟩,Z1513,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2859⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z990,Z3882,Z990,Z990⟩,Z1537,Z2250⟩,⟨⟨Z481,Z3325,Z481,Z481⟩,⟨(R u7 Z1130 7),Z4074,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u1 Z1647 1),Z2385⟩,⟨⟨(R u6 Z638 6),Z3522,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1336,Z4138,Z1336,Z1336⟩,Z1841,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z792,Z3715,Z792,Z792⟩,Z1434,(R u71 Z1997 71),Z2771⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1019,(R (R Z4026 u51 51) u115 115),Z1019,Z1019⟩,Z1562,Z2268⟩,⟨⟨Z519,Z3378,Z519,Z519⟩,⟨Z1174,Z4090,Z1174,Z1174⟩,Z1699,Z2410⟩,⟨⟨Z682,Z3582,Z682,Z682⟩,⟨Z1376,(R (R Z4154 u51 51) u115 115),Z1376,Z1376⟩,(R Z1874 u5 5),Z2688⟩,⟨⟨Z849,Z3760,Z849,Z849⟩,(R Z1478 u125 125),(R Z2033 u8 8),Z2796⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),(R u128 Z3291 128),(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨Z1057,(R (R Z4042 u51 51) u115 115),Z1057,Z1057⟩,Z1582,(R u105 Z2307 105)⟩,⟨⟨Z557,Z3425,Z557,Z557⟩,⟨(R Z1215 u72 72),Z4106,(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1736,Z2431⟩,⟨⟨(R u71 Z721 71),Z3616,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1392,(R u6 Z1909 6),Z2713⟩,⟨⟨Z886,Z3823,Z886,Z886⟩,Z1496,(R u121 (R u105 Z2100 105) 121),(R Z2832 u51 51)⟩⟩,⟨⟨⟨Z448,(R u128 Z3307 128),Z448,Z448⟩,⟨(R u70 Z1097 70),Z4058,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1610 u64 64),Z2366⟩,⟨⟨(R Z601 u5 5),Z3473,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1291 u58 58),Z4122,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R (R Z1796 u67 67) u115 115),(R u128 Z2477 128)⟩,⟨⟨(R Z760 u8 8),Z3656,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1413,Z1952,Z2753⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z3860,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1518,(R u105 Z2150 105),(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z995,Z3886,Z995,Z995⟩,Z1541,Z2256⟩,⟨⟨Z493,Z3333,Z493,Z493⟩,⟨(R u71 Z1144 71),Z4078,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u1 Z1659 1),Z2389⟩,⟨⟨(R u6 Z650 6),Z3546,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1346 u59 59),Z4142,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1846,Z2580⟩,⟨⟨(R u1 Z802 1),Z3721,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1449,(R u71 Z2003 71),Z2782⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z3209 u122 122) u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z4030,Z1032,Z1032⟩,Z1566,Z2272⟩,⟨⟨(R Z526 u67 67),Z3385,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R Z1184 u8 8),Z4094,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1710,Z2414⟩,⟨⟨(R u7 Z694 7),Z3593,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1380,Z4158,Z1380,Z1380⟩,Z1883,Z2692⟩,⟨⟨Z860,Z3764,Z860,Z860⟩,Z1482,Z2042,Z2802⟩⟩,⟨⟨⟨Z421,(R u128 Z3295 128),Z421,Z421⟩,⟨(R u6 Z1067 6),Z4046,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1586,(R u105 Z2315 105)⟩,⟨⟨Z567,Z3436,Z567,Z567⟩,⟨(R u57 Z1226 57),Z4110,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1744 u66 66),Z2435⟩,⟨⟨(R u71 Z729 71),Z3620,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1396,(R u6 Z1921 6),(R Z2724 u61 61)⟩,⟨⟨(R Z896 u66 66),Z3827,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1502,(R u121 (R u105 Z2107 105) 121),Z2840⟩⟩,⟨⟨⟨Z457,(R u128 Z3311 128),Z457,Z457⟩,⟨(R u70 Z1103 70),Z4062,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u128 Z1617 128),Z2371⟩,⟨⟨Z612,Z3491,Z612,Z612⟩,⟨(R Z1295 u58 58),(R (R Z4126 u51 51) u115 115),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1803,(R u57 Z2493 57)⟩,⟨⟨Z769,Z3666,Z769,Z769⟩,Z1417,(R u7 Z1967 7),Z2757⟩,⟨⟨Z951,Z3864,Z951,Z951⟩,Z1523,Z2170,(R (R Z2885 u52 52) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
