import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2463257 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326229) (lf 155653) (lf 155653)) (node (lf 3825541157) (lf 1187942) (lf 3825541157) (lf 3825541157)) (lf 8412670172896167501956) (lf 69825364451359)) (node (node (lf 1433745) (lf 3424585) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 123157516910646) (lf 16040452263) (lf 16040452263)) (lf 14832738507) (lf 15839568036)) (node (node (lf 31337759301653) (lf 3506547) (lf 31337759301653) (lf 31337759301653)) (node (lf 136902151184567) (lf 125358956118106) (lf 136902151184567) (lf 136902151184567)) (lf 121510599237829) (lf 68726792429645)) (node (node (lf 14966595743) (lf 139271) (lf 14966595743) (lf 14966595743)) (lf 11732412989545260630046) (lf 12765570287405265141786) (lf 139104127525053))) (node (node (node (lf 1597603) (lf 3277089) (lf 1597603) (lf 1597603)) (node (lf 129204361732267) (lf 14227767320) (lf 129204361732267) (lf 129204361732267)) (lf 1646665) (lf 9371954918370892693662)) (node (node (lf 1450129) (lf 3490133) (lf 1450129) (lf 1450129)) (node (lf 3557187603) (lf 128655343566906) (lf 3557187603) (lf 3557187603)) (lf 7449731147) (lf 8121098343)) (node (node (lf 10404224882845128286226) (lf 3473789) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11584834533905444192282) (lf 15301738596) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 12617996333166656798742) (lf 1135037413527748780)) (node (node (lf 864779649745649808) (lf 13422878792) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115691389089) (lf 51133398294557) (lf 1153061708313116862))) (node (node (node (lf 1237127) (lf 3375413) (lf 1237127) (lf 1237127)) (node (lf 7315234853) (lf 116559507521576) (lf 7315234853) (lf 7315234853)) (lf 58829040083011) (lf 123710025212065)) (node (node (lf 46730922074131) (lf 3318163) (lf 46730922074131) (lf 46730922074131)) (node (lf 103366442524820) (lf 17047224446) (lf 103366442524820) (lf 103366442524820)) (lf 1712209) (lf 13282196226605658701896)) (node (node (lf 1946378261) (lf 11275378728) (lf 1946378261) (lf 1946378261)) (node (lf 11658617006051033448476) (lf 138555109113976) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 66526963769429) (lf 139654017663150)) (node (node (lf 95119098552483) (lf 1106032) (lf 95119098552483) (lf 95119098552483)) (lf 5033730115) (lf 121510733455565) (lf 3195139))) (node (node (node (lf 1679505) (lf 3178813) (lf 1679505) (lf 1679505)) (node (lf 7449485359) (lf 117659824472116) (lf 7449485359) (lf 7449485359)) (lf 129207314768067) (lf 6778806339)) (node (node (lf 1237015) (lf 3359083) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 14227914836) (lf 1515577) (lf 1515577)) (lf 5704933395) (lf 130857723322570)) (node (node (lf 14832345237) (lf 15033171973) (lf 14832345237) (lf 14832345237)) (lf 139100905971885) (lf 136904298930389) (lf 139654621479094)) (node (node (lf 56627600613411) (lf 12483436602) (lf 56627600613411) (lf 56627600613411)) (lf 46734412161093) (lf 9298154428528259072156) (lf 3178765)))) (node (node (node (node (lf 286739) (lf 3277079) (lf 286739) (lf 286739)) (node (lf 6789194545579406164104) (lf 16643981329) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47834058006599) (lf 123710025195735)) (node (node (lf 1695879) (lf 3195211) (lf 1695879) (lf 1695879)) (node (lf 26941189365801) (lf 12214730806) (lf 26941189365801) (lf 26941189365801)) (lf 15906513101) (lf 7449927779)) (node (node (lf 48932092846101) (lf 3408249) (lf 48932092846101) (lf 48932092846101)) (node (lf 136901614280873) (lf 136354072559706) (lf 136901614280873) (lf 136901614280873)) (lf 120960776315028) (lf 139104127639781)) (node (node (lf 12819095703) (lf 1105944) (lf 12819095703) (lf 12819095703)) (lf 140200686117051) (lf 122610245001371) (lf 139104060407996))) (node (node (node (lf 172037) (lf 3309861) (lf 172037) (lf 172037)) (node (lf 102816082649251) (lf 15301640216) (lf 102816082649251) (lf 102816082649251)) (lf 40136939708425) (lf 53332690051153)) (node (node (lf 1812111379) (lf 3424599) (lf 1812111379) (lf 1812111379)) (node (lf 3959840803) (lf 139650460008506) (lf 3959840803) (lf 3959840803)) (lf 100949364644900102929465414) (lf 8121016361)) (node (node (lf 120407194837147) (lf 3383707) (lf 120407194837147) (lf 120407194837147)) (node (lf 104466222637210) (lf 15704342630) (lf 104466222637210) (lf 104466222637210)) (lf 1777753) (lf 69826572574823)) (node (node (lf 2886000675) (lf 14362402902) (lf 2886000675) (lf 2886000675)) (lf 106115557171361) (lf 68725987057749) (lf 141304358969537))) (node (node (node (lf 79791760533807327459983364) (lf 3506485) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611234469) (lf 125355600674856) (lf 11611234469) (lf 11611234469)) (lf 58829979607107) (lf 123710025113761)) (node (node (lf 46732801155093) (lf 3440993) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 123158724870216) (lf 1499191) (lf 1499191)) (lf 62128917192781) (lf 59930565173323)) (node (node (lf 4093911069) (lf 12214902838) (lf 4093911069) (lf 4093911069)) (lf 106115557187741) (lf 66526963769417) (lf 7584211025)) (node (node (lf 125905692565667) (lf 16912539772) (lf 125905692565667) (lf 125905692565667)) (lf 5570617411) (lf 139103053766813) (lf 3326211))) (node (node (node (lf 918828892453732484) (lf 3309887) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4228243495) (lf 12080431156) (lf 4228243495) (lf 4228243495)) (lf 1679437) (lf 6913024035)) (node (node (lf 47830836387863) (lf 3178861) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772715033) (lf 138552693194836) (lf 31339772715033) (lf 31339772715033)) (lf 6107586627) (lf 1941613)) (node (node (lf 2214846491) (lf 835589) (lf 2214846491) (lf 2214846491)) (lf 9298023808194401697948) (lf 1117012018962530504) (lf 17249018041)) (node (node (lf 56628540137507) (lf 13422960712) (lf 56628540137507) (lf 56628540137507)) (lf 97926681115943859833552900) (lf 53332690034767) (lf 3293453)))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 1204357) (lf 1204357)) (node (lf 828759099802157192) (lf 17046683665) (lf 828759099802157192) (lf 828759099802157192)) (lf 98530627489893313900199942) (lf 140202833862863)) (node (node (lf 927837191354318982) (lf 3457359) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11216124826914660876304) (lf 12886425658) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 8707854109071898132676) (lf 61029808365639)) (node (node (lf 84628054252196339615170568) (lf 3506553) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1531963) (lf 15033221216) (lf 1531963) (lf 1531963)) (lf 1761367) (lf 139104127639725)) (node (node (lf 1318945) (lf 12080701492) (lf 1318945) (lf 1318945)) (lf 140200686117039) (lf 120960977551514) (lf 210015244632126))) (node (node (node (lf 1220741) (lf 3244331) (lf 1220741) (lf 1220741)) (node (lf 837765199746654370) (lf 16643981336) (lf 837765199746654370) (lf 837765199746654370)) (lf 972891882211819716) (lf 53332555800609)) (node (node (lf 3422740499) (lf 3359067) (lf 3422740499) (lf 3422740499)) (node (lf 33538661720085) (lf 14631305306) (lf 33538661720085) (lf 33538661720085)) (lf 16040730831) (lf 7584129065)) (node (node (lf 102815008776339) (lf 3506559) (lf 102815008776339) (lf 102815008776339)) (node (lf 1548349) (lf 17046683750) (lf 1548349) (lf 1548349)) (lf 48934106603545) (lf 69826438324303)) (node (node (lf 11476983971) (lf 15033491552) (lf 11476983971) (lf 11476983971)) (lf 7121298999747529801888) (lf 68725718556749) (lf 141304224555201))) (node (node (node (lf 237585) (lf 3424567) (lf 237585) (lf 237585)) (node (lf 12685025453) (lf 136350717116456) (lf 12685025453) (lf 12685025453)) (lf 120410416455883) (lf 9445746397716005191888)) (node (node (lf 99516339626131) (lf 3228003) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437260579666835947542) (lf 13422690376) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 123709085573321) (lf 61030076801067)) (node (node (lf 10805813403) (lf 1572997) (lf 10805813403) (lf 10805813403)) (lf 139100906021045) (lf 103972048106303450790821912) (lf 679987)) (node (node (lf 125906229469349) (lf 1187864) (lf 125906229469349) (lf 125906229469349)) (lf 13356277955) (lf 139103322218701) (lf 3482023))) (node (node (node (lf 253959) (lf 3178821) (lf 253959) (lf 253959)) (node (lf 11879702699) (lf 138550545711156) (lf 11879702699) (lf 11879702699)) (lf 5436448837) (lf 1876069)) (node (node (lf 84022336846697872777953286) (lf 3309935) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 66524279119913) (lf 125358687682646) (lf 66524279119913) (lf 66524279119913)) (lf 48933972369429) (lf 62129722712109)) (node (node (lf 2080595991) (lf 917509) (lf 2080595991) (lf 2080595991)) (lf 1564735) (lf 52233044189211) (lf 2072701)) (node (node (lf 100617059377319) (lf 14362484822) (lf 100617059377319) (lf 100617059377319)) (lf 125907840311491) (lf 69825498701911) (lf 3244303)))) (node (node (node (node (lf 1335431) (lf 3244315) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 12214255640) (lf 58827831894059) (lf 58827831894059)) (lf 118210990497987) (lf 122610245099679)) (node (node (lf 401425) (lf 3227987) (lf 401425) (lf 401425)) (node (lf 797232803100295312) (lf 119859250413626) (lf 797232803100295312) (lf 797232803100295312)) (lf 6376005711) (lf 7584145509)) (node (node (lf 32437673631771) (lf 3375485) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576115739) (lf 138553498501216) (lf 34638576115739) (lf 34638576115739)) (lf 12617996333166656897094) (lf 1135037413930598572)) (node (node (lf 10625756950164884652048) (lf 12483354682) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 140200551866543) (lf 53332555817037) (lf 1720444884026638398))) (node (node (node (lf 188423) (lf 3522861) (lf 188423) (lf 188423)) (node (lf 3020251173) (lf 100066832859176) (lf 3020251173) (lf 3020251173)) (lf 972891882211819656) (lf 12986944728738600452128)) (node (node (lf 10403111059) (lf 3178845) (lf 10403111059) (lf 10403111059)) (node (lf 11363464594523139899412) (lf 15705047146) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966972615) (lf 8121098313)) (node (node (lf 837756402579759250) (lf 1089553) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723570860077) (lf 139653681234026) (lf 68723570860077) (lf 68723570860077)) (lf 66526426882121) (lf 110620845065368920025317422)) (node (node (lf 55528894275619) (lf 1106022) (lf 55528894275619) (lf 55528894275619)) (lf 9445602264933327044768) (lf 123709890978005) (lf 1157564759124213952))) (node (node (node (lf 630813) (lf 3359035) (lf 630813) (lf 630813)) (node (lf 15906349229) (lf 102266661453876) (lf 15906349229) (lf 15906349229)) (lf 129207314784459) (lf 9445746397715736690848)) (node (node (lf 810733704834072708) (lf 3424615) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819308727) (lf 117661971955796) (lf 12819308727) (lf 12819308727)) (lf 1008921229322158224) (lf 13355938164155175485482)) (node (node (lf 10805813397) (lf 14362001413) (lf 10805813397) (lf 10805813397)) (lf 106115557138589) (lf 123709622509769) (lf 2039991)) (node (node (lf 8412526040113556504708) (lf 12080783412) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1613893) (lf 9298167940976811344076) (lf 3178761))) (node (node (node (lf 647199) (lf 3162439) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 109963377180726) (lf 11745452199) (lf 11745452199)) (lf 7315497029) (lf 7315693637)) (node (node (lf 963857191810515078) (lf 3359091) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115288719541) (lf 136353804124246) (lf 106115288719541) (lf 106115288719541)) (lf 12544200349672429731860) (lf 68726792478765)) (node (node (lf 6375596055) (lf 16912449541) (lf 6375596055) (lf 6375596055)) (lf 69823216705583) (lf 12765570287955625001034) (lf 208915598639164)) (node (node (lf 819750800901554310) (lf 15033573472) (lf 819750800901554310) (lf 819750800901554310)) (lf 125908377215173) (lf 52232909938767) (lf 3178773))))) (node (node (node (node (node (lf 155655) (lf 3162391) (lf 155655) (lf 155655)) (node (lf 2751766537) (lf 15704662122) (lf 2751766537) (lf 2751766537)) (lf 1630279) (lf 69825364418639)) (node (node (lf 1695889) (lf 3457353) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 125356540198966) (lf 16040583343) (lf 16040583343)) (lf 15906480331) (lf 15369535652)) (node (node (lf 48929945346069) (lf 3539315) (lf 48929945346069) (lf 48929945346069)) (node (lf 136901614297257) (lf 14630568026) (lf 136901614297257) (lf 136901614297257)) (lf 119311307415701) (lf 68726792429613)) (node (node (lf 10671579287) (lf 1187847) (lf 10671579287) (lf 10671579287)) (lf 106115691405495) (lf 122610379350219) (lf 140754468831452))) (node (node (node (lf 873787397950718084) (lf 3326241) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102815948431523) (lf 14362001432) (lf 102815948431523) (lf 102815948431523)) (lf 44535120453701) (lf 9371950412022486253726)) (node (node (lf 1712273) (lf 3539285) (lf 1712273) (lf 1712273)) (node (lf 3959873587) (lf 12483166266) (lf 3959873587) (lf 3959873587)) (lf 6375989319) (lf 7584145481)) (node (node (lf 10404368998033204142098) (lf 3506557) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105016045559963) (lf 136354743648356) (lf 105016045559963) (lf 105016045559963)) (lf 12617996332616565440534) (lf 1957999)) (node (node (lf 1008894837821505680) (lf 14227767303) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 141300197744825) (lf 68725718605901) (lf 141304359002361))) (node (node (node (lf 1368199) (lf 3391797) (lf 1368199) (lf 1368199)) (node (lf 7315365933) (lf 117659019165736) (lf 7315365933) (lf 7315365933)) (lf 58829979623499) (lf 141302345490649)) (node (node (lf 46732801122323) (lf 3342687) (lf 46732801122323) (lf 46732801122323)) (node (lf 101167217803412) (lf 116561655005256) (lf 101167217803412) (lf 101167217803412)) (lf 53331750412361) (lf 13282196226605524254760)) (node (node (lf 4093878299) (lf 12080021509) (lf 4093878299) (lf 4093878299)) (node (lf 11658900734477227884572) (lf 139654620758136) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 53332287332377) (lf 131407344681134)) (node (node (lf 99517145063587) (lf 16643981319) (lf 99517145063587) (lf 99517145063587)) (lf 5570601027) (lf 139103053766869) (lf 3219847))) (node (node (node (lf 1417373) (lf 3244349) (lf 1417373) (lf 1417373)) (node (lf 3154468903) (lf 119858847760436) (lf 3154468903) (lf 3154468903)) (lf 981897982156300482) (lf 6778806307)) (node (node (lf 30238247673875) (lf 3391851) (lf 30238247673875) (lf 30238247673875)) (node (lf 31339772813353) (lf 128657088397396) (lf 31339772813353) (lf 31339772813353)) (lf 6107619411) (lf 130857723322538)) (node (node (lf 14832607389) (lf 15033475168) (lf 14832607389) (lf 14832607389)) (lf 139100905971869) (lf 136903762026697) (lf 2039929)) (node (node (lf 30239724216359) (lf 1572881) (lf 30239724216359) (lf 30239724216359)) (lf 55531042054213) (lf 9298167940976408625308) (lf 3195149)))) (node (node (node (node (lf 548883) (lf 3326231) (lf 548883) (lf 548883)) (node (lf 828759099802173604) (lf 16644186232) (lf 828759099802173604) (lf 828759099802173604)) (lf 56630687899719) (lf 123710025195727)) (node (node (lf 1433759) (lf 3244363) (lf 1433759) (lf 1433759)) (node (lf 62125695672361) (lf 136351656640566) (lf 62125695672361) (lf 62125695672361)) (lf 14832738501) (lf 7449927751)) (node (node (lf 84626873552489231146975240) (lf 3424633) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136902151184553) (lf 138553095848026) (lf 136902151184553) (lf 136902151184553)) (lf 118761551593620) (lf 130307900350669)) (node (node (lf 14966579351) (lf 11274616839) (lf 14966579351) (lf 14966579351)) (lf 106115691372719) (lf 122060556427466) (lf 2089087))) (node (node (node (lf 303109) (lf 3457321) (lf 303109) (lf 303109)) (node (lf 129204361715875) (lf 835608) (lf 129204361715875) (lf 129204361715875)) (lf 5436416071) (lf 53332690051105)) (node (node (lf 3422724115) (lf 3490135) (lf 3422724115) (lf 3422724115)) (node (lf 1482805) (lf 13423345736) (lf 1482805) (lf 1482805)) (lf 14027448523) (lf 6912811049)) (node (node (lf 102814874558611) (lf 3408255) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844155546) (lf 917606) (lf 855787295844155546) (lf 855787295844155546)) (lf 53332287348821) (lf 69826572574799)) (node (node (lf 6644129827) (lf 14630469639) (lf 6644129827) (lf 6644129827)) (lf 141300197728433) (lf 53332555767837) (lf 141304358772929))) (node (node (node (lf 79791760605864921497911300) (lf 3522869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12684992683) (lf 11275124776) (lf 12684992683) (lf 12684992683)) (lf 12175256455500821782594) (lf 141302345490593)) (node (node (lf 46732801187861) (lf 3490145) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638441930775) (lf 125357748158536) (lf 34638441930775) (lf 34638441930775)) (lf 62128917192777) (lf 59930565173291)) (node (node (lf 4093878293) (lf 12482723845) (lf 4093878293) (lf 4093878293)) (lf 139101174472891) (lf 53332287234073) (lf 13577312605488510795824)) (node (node (lf 125906229436579) (lf 17046683655) (lf 125906229436579) (lf 125906229436579)) (lf 6644359235) (lf 123709890928845) (lf 3350935))) (node (node (node (lf 253969) (lf 3350935) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 128654940913716) (lf 7449468967) (lf 7449468967)) (lf 5436448843) (lf 7181459523)) (node (node (lf 47832447000599) (lf 3309933) (lf 47832447000599) (lf 47832447000599)) (node (lf 66524279136297) (lf 139652204838996) (lf 66524279136297) (lf 66524279136297)) (lf 6107586579) (lf 62129722712165)) (node (node (lf 2214846487) (lf 1089638) (lf 2214846487) (lf 2214846487)) (lf 9298023808194401632412) (lf 1117015867454570696) (lf 16711884985)) (node (node (lf 56628540203047) (lf 14227767313) (lf 56628540203047) (lf 56628540203047)) (lf 117111478853827) (lf 69825498701915) (lf 3326221)))) (node (node (node (node (lf 1335429) (lf 3522841) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 17046839422) (lf 1400875) (lf 1400875)) (lf 98531217785703672605851654) (lf 140202833862815)) (node (node (lf 1187857) (lf 3490127) (lf 1187857) (lf 1187857)) (node (lf 106114751783085) (lf 109963645616186) (lf 106114751783085) (lf 106114751783085)) (lf 1695823) (lf 61029808365607)) (node (node (lf 84628054252200188107210760) (lf 3539321) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 34638710399019) (lf 128657893703776) (lf 34638710399019) (lf 34638710399019)) (lf 52232775720983) (lf 139104127590605)) (node (node (lf 53328528793625) (lf 12214255623) (lf 53328528793625) (lf 53328528793625)) (lf 140200686117023) (lf 122060489179290) (lf 210015244501054))) (node (node (node (lf 1351813) (lf 3260715) (lf 1351813) (lf 1351813)) (node (lf 1053937981860438178) (lf 16912449560) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7969930299079227113608) (lf 53332555735073)) (node (node (lf 5570256915) (lf 3391835) (lf 5570256915) (lf 5570256915)) (node (lf 11363464596172608782372) (lf 15033958496) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 13893198023) (lf 8121000009)) (node (node (lf 120407194820755) (lf 3539327) (lf 120407194820755) (lf 120407194820755)) (node (lf 33539064504365) (lf 15704391786) (lf 33539064504365) (lf 33539064504365)) (lf 53332287348809) (lf 69826438324271)) (node (node (lf 93469629776035) (lf 15301640199) (lf 93469629776035) (lf 93469629776035)) (lf 9445602264933595545776) (lf 68725718556701) (lf 141303956119745))) (node (node (node (lf 368657) (lf 3506487) (lf 368657) (lf 368657)) (node (lf 15906250925) (lf 138549740404776) (lf 15906250925) (lf 15906250925)) (lf 129206509478091) (lf 8302034753247350751392)) (node (node (lf 117108525670547) (lf 3260771) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437233557518980268054) (lf 136352864600136) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 123709085556937) (lf 13355938164705535475786)) (node (node (lf 10537361557) (lf 13422862408) (lf 10537361557) (lf 10537361557)) (lf 139100906021037) (lf 123709622509781) (lf 203416228479026)) (node (node (lf 125906229502117) (lf 11274616849) (lf 125906229502117) (lf 125906229502117)) (lf 13624713411) (lf 139103322218653) (lf 3514795))) (node (node (node (lf 385031) (lf 3195205) (lf 385031) (lf 385031)) (node (lf 11879702695) (lf 139650057355316) (lf 11879702695) (lf 11879702695)) (lf 6241787981) (lf 59930162520133)) (node (node (lf 84023517438318590189256710) (lf 3408241) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 66524279119897) (lf 14362132566) (lf 66524279119897) (lf 66524279119897)) (lf 51132995624981) (lf 68726792478821)) (node (node (lf 4228112411) (lf 1089648) (lf 4228112411) (lf 4228112411)) (lf 34638576148527) (lf 51133398278171) (lf 68726792364093)) (node (node (lf 100617059360931) (lf 14630469649) (lf 100617059360931) (lf 100617059360931)) (lf 125908377182403) (lf 53332690001951) (lf 3260687)))) (node (node (node (node (lf 1597575) (lf 3277083) (lf 1597575) (lf 1597575)) (node (lf 58827831861283) (lf 12482723864) (lf 58827831861283) (lf 58827831861283)) (lf 927851487757353094) (lf 140202699612367)) (node (node (lf 663569) (lf 3375445) (lf 663569) (lf 663569)) (node (lf 3691421747) (lf 123157785346106) (lf 3691421747) (lf 3691421747)) (lf 7449747535) (lf 8121016421)) (node (node (lf 50031738724379) (lf 3391869) (lf 50031738724379) (lf 50031738724379)) (node (lf 11584834534455804051498) (lf 139653010145376) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 103366625961301253300994070) (lf 1067481769849749676)) (node (node (lf 123705863954589) (lf 1572871) (lf 123705863954589) (lf 123705863954589)) (lf 140200551866527) (lf 68725987057755) (lf 17249067231))) (node (node (node (lf 319495) (lf 3440943) (lf 319495) (lf 319495)) (node (lf 4094009387) (lf 102265856147496) (lf 4094009387) (lf 4094009387)) (lf 972891882211803272) (lf 12986944728738332016672)) (node (node (lf 84672462880915) (lf 3277149) (lf 84672462880915) (lf 84672462880915)) (node (lf 11363464596172608667668) (lf 1572976) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040714439) (lf 8121098281)) (node (node (lf 981871590655615122) (lf 196613) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723570860061) (lf 16643981424) (lf 68723570860061) (lf 68723570860061)) (lf 48934106505241) (lf 140203773485263)) (node (node (lf 29140078370853) (lf 15704342535) (lf 29140078370853) (lf 29140078370853)) (lf 9445602263833815416992) (lf 123709890977997) (lf 1157564758855778496))) (node (node (node (lf 630829) (lf 3391803) (lf 630829) (lf 630829)) (node (lf 8707709976289488486564) (lf 12886376500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410416439491) (lf 9445746396616225063072)) (node (node (lf 954848892909928580) (lf 3457383) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416639143) (lf 119860995244116) (lf 12416639143) (lf 12416639143)) (lf 5839167571) (lf 131407546245323)) (node (node (lf 12684894365) (lf 14362386518) (lf 12684894365) (lf 12684894365)) (lf 139101174472885) (lf 136904298930391) (lf 2089175)) (node (node (lf 1368103) (lf 12214255633) (lf 1368103) (lf 1368103)) (lf 46734143692867) (lf 8265136760400524181660) (lf 3211529))) (node (node (node (lf 647215) (lf 3211591) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 116560447045686) (lf 12819226795) (lf 12819226795)) (lf 7315628109) (lf 7315693605)) (node (node (lf 963870385950048390) (lf 3391859) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107974313) (lf 138552827412566) (lf 101717107974313) (lf 101717107974313)) (lf 12544182333624451366932) (lf 68727060930661)) (node (node (lf 6375858207) (lf 16912523388) (lf 6375858207) (lf 6375858207)) (lf 69823216705567) (lf 12765570287955625000986) (lf 1711436585126035516)) (node (node (lf 1384489) (lf 15301640209) (lf 1384489) (lf 1384489)) (lf 125908377247941) (lf 69825364451415) (lf 3195157))))) (node (node (node (node (node (lf 286727) (lf 3211543) (lf 286727) (lf 286727)) (node (lf 89462576903014139050622984) (lf 917521) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 43435608825923) (lf 69825364418591)) (node (node (lf 1302663) (lf 3539273) (lf 1302663) (lf 1302663)) (node (lf 8781505959783715651750) (lf 12214648886) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027432133) (lf 129757741613220)) (node (node (lf 31338296188951) (lf 3252619) (lf 31338296188951) (lf 31338296188951)) (node (lf 106115288703145) (lf 128657491050586) (lf 106115288703145) (lf 106115288703145)) (lf 121510330671253) (lf 110016382146554406048989228)) (node (node (lf 12819095707) (lf 1187975) (lf 12819095707) (lf 12819095707)) (lf 106115691405487) (lf 122610379350171) (lf 140754468831420))) (node (node (node (lf 1089541) (lf 3178789) (lf 1089541) (lf 1089541)) (node (lf 129204227498147) (lf 14630469656) (lf 129204227498147) (lf 129204227498147)) (lf 48933166964805) (lf 1843297)) (node (node (lf 1204243) (lf 3359063) (lf 1204243) (lf 1204243)) (node (lf 3691405347) (lf 136351925076026) (lf 3691405347) (lf 3691405347)) (lf 7449731143) (lf 7584145449)) (node (node (lf 87421711769747) (lf 3539325) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911211163) (lf 138553766936676) (lf 105015911211163) (lf 105015911211163)) (lf 14967054551) (lf 62129856929895)) (node (node (lf 2885984291) (lf 14228185172) (lf 2885984291) (lf 2885984291)) (lf 141300197744817) (lf 68725718605853) (lf 141304359002337))) (node (node (node (lf 1630343) (lf 3424565) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 119858042454056) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 58829174300739) (lf 123710025179297)) (node (node (lf 29139004497941) (lf 3375457) (lf 29139004497941) (lf 29139004497941)) (node (lf 103366241058964) (lf 117661166649416) (lf 103366241058964) (lf 103366241058964)) (lf 62128917192783) (lf 1925227)) (node (node (lf 6241361947) (lf 12080685108) (lf 6241361947) (lf 6241361947)) (node (lf 106115557187765) (lf 139654889193596) (lf 106115557187765) (lf 106115557187765)) (lf 48933972287513) (lf 139654017433774)) (node (node (lf 125905424130211) (lf 16644104312) (lf 125905424130211) (lf 125905424130211)) (lf 6644342851) (lf 121510733455517) (lf 3227907))) (node (node (node (lf 1679517) (lf 3277117) (lf 1679517) (lf 1679517)) (node (lf 4228243499) (lf 123157382692916) (lf 4228243499) (lf 4228243499)) (lf 1053955576194228418) (lf 7181492323)) (node (node (lf 47830433718291) (lf 3441003) (lf 47830433718291) (lf 47830433718291)) (node (lf 31339772813337) (lf 14227996756) (lf 31339772813337) (lf 31339772813337)) (lf 5839151171) (lf 129758144315562)) (node (node (lf 8117414157133615939732) (lf 15301640197) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7084401006900703232156) (lf 136904298930377) (lf 206716306915384)) (node (node (lf 56628003282983) (lf 1573009) (lf 56628003282983) (lf 56628003282983)) (lf 55531042086981) (lf 1826911) (lf 3244301)))) (node (node (node (node (lf 548899) (lf 3408153) (lf 548899) (lf 548899)) (node (lf 828755251310133384) (lf 16912449553) (lf 828755251310133384) (lf 828755251310133384)) (lf 56630687883331) (lf 140202833862875)) (node (node (lf 1695903) (lf 3260747) (lf 1695903) (lf 1695903)) (node (lf 11215841098488869093392) (lf 138550679928886) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15906480325) (lf 7449927719)) (node (node (lf 84628054144109948558278664) (lf 3449251) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 864792845495992488) (lf 139652607492186) (lf 864792845495992488) (lf 864792845495992488)) (lf 120960574849172) (lf 130307900350637)) (node (node (lf 14966841503) (lf 11275395112) (lf 14966841503) (lf 14966841503)) (lf 106115691372703) (lf 122060556427418) (lf 69826438225983))) (node (node (node (lf 565253) (lf 3162411) (lf 565253) (lf 565253)) (node (lf 129205167055019) (lf 15704342552) (lf 129205167055019) (lf 129205167055019)) (lf 5973286983) (lf 53332690018385)) (node (node (lf 5570207763) (lf 3539287) (lf 5570207763) (lf 5570207763)) (node (lf 31339638579221) (lf 14228652116) (lf 31339638579221) (lf 31339638579221)) (lf 14027448519) (lf 8121098341)) (node (node (lf 120407060603027) (lf 3441023) (lf 120407060603027) (lf 120407060603027)) (node (lf 103366643761306) (lf 16643981414) (lf 103366643761306) (lf 103366643761306)) (lf 48934106603593) (lf 69826572574767)) (node (node (lf 11208532131) (lf 14630838362) (lf 11208532131) (lf 11208532131)) (lf 141300197728417) (lf 68725987057741) (lf 141304224751841))) (node (node (node (lf 756683911430455428) (lf 3359031) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15906218155) (lf 128654135607336) (lf 15906218155) (lf 15906218155)) (lf 12175328513094859710530) (lf 141302345474265)) (node (node (lf 83417800140907063963435012) (lf 3514795) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 30239992635415) (lf 13422608456) (lf 30239992635415) (lf 30239992635415)) (lf 101553310987325458780586000) (lf 59930564976683)) (node (node (lf 6241361941) (lf 12483338298) (lf 6241361941) (lf 6241361941)) (lf 103916399665325) (lf 66526963769369) (lf 811091)) (node (node (lf 99517413531813) (lf 17046757502) (lf 99517413531813) (lf 99517413531813)) (lf 6644392003) (lf 139103322218709) (lf 3416479))) (node (node (node (lf 385041) (lf 3547567) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 12080513076) (lf 7449600047) (lf 7449600047)) (lf 5167996997) (lf 7181459491)) (node (node (lf 47832446984211) (lf 3342701) (lf 47832446984211) (lf 47832446984211)) (node (lf 66524279136281) (lf 119861129461846) (lf 66524279136281) (lf 66524279136281)) (lf 102157552558725185994768402) (lf 68727060930667)) (node (node (lf 4228128799) (lf 15704342533) (lf 4228128799) (lf 4228128799)) (lf 9298010295745849426076) (lf 1794139) (lf 141303956054201)) (node (node (lf 96218610196643) (lf 14228267092) (lf 96218610196643) (lf 96218610196643)) (lf 125907571876035) (lf 53332690034719) (lf 3162383)))) (node (node (node (node (lf 1597573) (lf 3162395) (lf 1597573) (lf 1597573)) (node (lf 32438613270563) (lf 11274616856) (lf 32438613270563) (lf 32438613270563)) (lf 98531217821732469624815622) (lf 122610245099727)) (node (node (lf 139273) (lf 3211601) (lf 139273) (lf 139273)) (node (lf 106114751783081) (lf 116560715481146) (lf 106114751783081) (lf 106114751783081)) (lf 5436465227) (lf 56631493189671)) (node (node (lf 84628054252200188107194376) (lf 3187075) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 34638710399003) (lf 15033303136) (lf 34638710399003) (lf 34638710399003)) (lf 52232641470535) (lf 139104127590573)) (node (node (lf 53328528777241) (lf 12214919222) (lf 53328528777241) (lf 53328528777241)) (lf 105015911309487) (lf 1810525) (lf 1720444884026638398))) (node (node (node (lf 1613957) (lf 3309867) (lf 1613957) (lf 1613957)) (node (lf 1053944579064430763) (lf 17046683672) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 936859236700815496) (lf 12986944728738600517712)) (node (node (lf 10134659219) (lf 3440987) (lf 10134659219) (lf 10134659219)) (node (lf 11363464596172608782356) (lf 15302393956) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14966972619) (lf 8120999977)) (node (node (lf 120409073901723) (lf 1089543) (lf 120409073901723) (lf 120409073901723)) (node (lf 33539064504349) (lf 136355146301546) (lf 33539064504349) (lf 33539064504349)) (lf 66526963769431) (lf 69826438291535)) (node (node (lf 1351717) (lf 15301927012) (lf 1351717) (lf 1351717)) (lf 9445602264933595545760) (lf 105180088500219139439820828) (lf 1157564759124410592))) (node (node (node (lf 630801) (lf 3522871) (lf 630801) (lf 630801)) (node (lf 12684992677) (lf 139649252048936) (lf 12684992677) (lf 12684992677)) (lf 120410282221763) (lf 9445746397716005191840)) (node (node (lf 117110136283283) (lf 3309923) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437260579666835849238) (lf 138551887888456) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 941365585509941392) (lf 13355938164705535475754)) (node (node (lf 12684861595) (lf 14227767301) (lf 12684861595) (lf 12684861595)) (lf 139100906021021) (lf 119311441764553) (lf 2089209)) (node (node (lf 6641602578041397330052) (lf 11275477032) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13624729795) (lf 139103053717709) (lf 3547567))) (node (node (node (lf 647175) (lf 3227973) (lf 647175) (lf 647175)) (node (lf 12819243183) (lf 102266795671606) (lf 12819243183) (lf 12819243183)) (lf 7315529805) (lf 59930162520101)) (node (node (lf 84023517546408279781031942) (lf 3457393) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 66524279021593) (lf 128657222615126) (lf 66524279021593) (lf 66524279021593)) (lf 51133264076821) (lf 59930565189677)) (node (node (lf 6375596059) (lf 16643981317) (lf 6375596059) (lf 6375596059)) (lf 34638576148511) (lf 52232909905947) (lf 208915598770268)) (node (node (lf 783718705347707014) (lf 14630920282) (lf 783718705347707014) (lf 783718705347707014)) (lf 117111747322053) (lf 69825498701903) (lf 3293455)))) (node (node (node (node (lf 1335443) (lf 3178785) (lf 1335443) (lf 1335443)) (node (lf 10994736874783114616866) (lf 1572888) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 963883583378350214) (lf 140202699612319)) (node (node (lf 1187977) (lf 3391829) (lf 1187977) (lf 1187977)) (node (lf 3959857203) (lf 125356808634426) (lf 3959857203) (lf 3959857203)) (lf 5302214727) (lf 6913040457)) (node (node (lf 50031738740763) (lf 3416479) (lf 50031738740763) (lf 50031738740763)) (node (lf 11584834534455804051482) (lf 15301656676) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 12617996333166656897046) (lf 1135037413930401964)) (node (node (lf 123708011454623) (lf 1572999) (lf 123708011454623) (lf 123708011454623)) (lf 9371810785588483047582) (lf 53332555816989) (lf 17249067199))) (node (node (node (lf 581639) (lf 3178801) (lf 581639) (lf 581639)) (node (lf 7315234859) (lf 12886278184) (lf 7315234859) (lf 7315234859)) (lf 1663051) (lf 12986944727638820388896)) (node (node (lf 1220629) (lf 3342685) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 16644571256) (lf 103915996881045) (lf 103915996881045)) (lf 16040845519) (lf 7583899689)) (node (node (lf 1286173) (lf 1089560) (lf 1286173) (lf 1286173)) (node (lf 68723570810925) (lf 16912449648) (lf 68723570810925) (lf 68723570810925)) (lf 66526426882073) (lf 140203773485231)) (node (node (lf 55528894308389) (lf 15704580202) (lf 55528894308389) (lf 55528894308389)) (lf 1597507) (lf 139103322218715) (lf 3162371))) (node (node (node (lf 9887797121271134814212) (lf 3440955) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1433647) (lf 109963242962996) (lf 1433647) (lf 1433647)) (lf 129206509461699) (lf 6913040483)) (node (node (lf 954862087049461892) (lf 3228009) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416639127) (lf 123159530176596) (lf 12416639127) (lf 12416639127)) (lf 6107603027) (lf 131407546245291)) (node (node (lf 14832378013) (lf 14630469637) (lf 14832378013) (lf 14832378013)) (lf 139101174472877) (lf 136903762043081) (lf 2089143)) (node (node (lf 25841275035683) (lf 12215001142) (lf 25841275035683) (lf 25841275035683)) (lf 46734412128323) (lf 9298167940976811344028) (lf 3227913))) (node (node (node (lf 9961593105864873607174) (lf 3227975) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 16040452267) (lf 117659958689846) (lf 16040452267) (lf 16040452267)) (lf 14027432139) (lf 130307497435301)) (node (node (lf 963870386419851398) (lf 3424627) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 136901614297269) (lf 139652339056726) (lf 136901614297269) (lf 136901614297269)) (lf 12544200348022960848916) (lf 68727060930637)) (node (node (lf 10805829787) (lf 17046683653) (lf 10805829787) (lf 10805829787)) (lf 69823216672815) (lf 12765570287955624935450) (lf 141304224653533)) (node (node (lf 2751782949) (lf 15302008932) (lf 2751782949) (lf 2751782949)) (lf 7822338331541218279556) (lf 52232909938719) (lf 3227925))))) (node (node (node (node (node (lf 548871) (lf 3227927) (lf 548871) (lf 548871)) (node (lf 97318121808009) (lf 1187952) (lf 97318121808009) (lf 97318121808009)) (lf 47833655337027) (lf 105784551419033653416149022)) (node (node (lf 1433735) (lf 3162443) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 128655075131446) (lf 1450033) (lf 1450033)) (lf 14832771277) (lf 129757741613220)) (node (node (lf 48930482233365) (lf 3375481) (lf 48930482233365) (lf 48930482233365)) (node (lf 136902151184565) (lf 14630649946) (lf 136902151184565) (lf 136902151184565)) (lf 120960776315076) (lf 110016824881924623227781164)) (node (node (lf 14966579355) (lf 196615) (lf 14966579355) (lf 14966579355)) (lf 106115691405471) (lf 121510733373595) (lf 140754468700348))) (node (node (node (lf 73733) (lf 3227941) (lf 73733) (lf 73733)) (node (lf 129205167038635) (lf 15033171992) (lf 129205167038635) (lf 129205167038635)) (lf 4899528773) (lf 53332690051161)) (node (node (lf 1543675923) (lf 3408215) (lf 1543675923) (lf 1543675923)) (node (lf 3691405331) (lf 138550948364346) (lf 3691405331) (lf 3691405331)) (lf 7449862223) (lf 8121016393)) (node (node (lf 102815008792731) (lf 3359103) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466222637226) (lf 139653278580836) (lf 104466222637226) (lf 104466222637226)) (lf 999917878962077846) (lf 69826572574827)) (node (node (lf 6644080675) (lf 14362001415) (lf 6644080675) (lf 6644080675)) (lf 106115557171377) (lf 53332555767885) (lf 141304359002305))) (node (node (node (lf 40134926082057) (lf 3473717) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686315) (lf 123156577386536) (lf 11879686315) (lf 11879686315)) (lf 58829979639883) (lf 141302345490641)) (node (node (lf 46731190542357) (lf 3408225) (lf 46731190542357) (lf 46731190542357)) (node (lf 846777897163456660) (lf 119860189937736) (lf 846777897163456660) (lf 846777897163456660)) (lf 53331750395977) (lf 61030211084331)) (node (node (lf 2214830101) (lf 12214255621) (lf 2214830101) (lf 2214830101)) (lf 106115557187757) (lf 66526426865689) (lf 7584211053)) (node (node (lf 99517413499043) (lf 16912449543) (lf 99517413499043) (lf 99517413499043)) (lf 5033746499) (lf 139103053766861) (lf 3260675))) (node (node (node (lf 1679533) (lf 3277119) (lf 1679533) (lf 1679533)) (node (lf 7449468971) (lf 125356405981236) (lf 7449468971) (lf 7449468971)) (lf 1053962173398221003) (lf 6913024067)) (node (node (lf 30238650343447) (lf 3457387) (lf 30238650343447) (lf 30238650343447)) (node (lf 66524279136309) (lf 136353669906516) (lf 66524279136309) (lf 66524279136309)) (lf 5839151123) (lf 130857655943338)) (node (node (lf 1302559) (lf 15301910628) (lf 1302559) (lf 1302559)) (lf 9298023808194401697964) (lf 1008925627905638600) (lf 17249018073)) (node (node (lf 56628540153895) (lf 13422362641) (lf 56628540153895) (lf 56628540153895)) (lf 97926681079912863791333380) (lf 53332690034775) (lf 3260685)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424537) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 828759099802173576) (lf 16912621692) (lf 828759099802173576) (lf 828759099802173576)) (lf 56630687948871) (lf 123710025195679)) (node (node (lf 1695919) (lf 3342667) (lf 1695919) (lf 1695919)) (node (lf 11216124826914795126800) (lf 139650191573046) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15906611405) (lf 6912794663)) (node (node (lf 84628054252200188107210772) (lf 3473785) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1116994424628740264) (lf 125359358771296) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 990910679573102740) (lf 139104127639757)) (node (node (lf 8191210140627843104918) (lf 12080021511) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200686117047) (lf 999920078253801626) (lf 210015244632158))) (node (node (node (lf 1122437) (lf 3195179) (lf 1122437) (lf 1122437)) (node (lf 129205167022243) (lf 917528) (lf 129205167022243) (lf 129205167022243)) (lf 99135164195684672269221896) (lf 53332555800657)) (node (node (lf 1812127763) (lf 3277145) (lf 1812127763) (lf 1812127763)) (node (lf 33538661834773) (lf 14362869846) (lf 33538661834773) (lf 33538661834773)) (lf 14966989007) (lf 7584129097)) (node (node (lf 120409073885339) (lf 3473791) (lf 120409073885339) (lf 120409073885339)) (node (lf 104466155389082) (lf 16912449638) (lf 104466155389082) (lf 104466155389082)) (lf 66526426882133) (lf 69826438324327)) (node (node (lf 11476967587) (lf 15033171975) (lf 11476967587) (lf 11476967587)) (lf 141300197695665) (lf 68725987057693) (lf 141304224751809))) (node (node (node (lf 900799099506311300) (lf 3408183) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879686309) (lf 11275206696) (lf 11879686309) (lf 11879686309)) (lf 113813212455107) (lf 141302345474257)) (node (node (lf 83418980732527781374738436) (lf 3195235) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437260579666835947558) (lf 128656283091016) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 101553901283135817486237712) (lf 61030076801099)) (node (node (lf 6241624093) (lf 1572869) (lf 6241624093) (lf 6241624093)) (lf 103916399665309) (lf 66526426767385) (lf 811059)) (node (node (lf 125905692598437) (lf 196625) (lf 125905692598437) (lf 125905692598437)) (lf 97322144410151951708749891) (lf 123709890928797) (lf 3449251))) (node (node (node (lf 647185) (lf 3490115) (lf 647185) (lf 647185)) (node (lf 91277957943850287122169894) (lf 136351522422836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 7315497035) (lf 106993846205060452603936802)) (node (node (lf 47832447049751) (lf 3285391) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638497305) (lf 123159664394326) (lf 31339638497305) (lf 31339638497305)) (lf 1744981) (lf 62129722712141)) (node (node (lf 6375612447) (lf 15704563818) (lf 6375612447) (lf 6375612447)) (lf 9298023808193998979228) (lf 52233044189259) (lf 140754200232120)) (node (node (lf 100616656707747) (lf 14362001425) (lf 100616656707747) (lf 100616656707747)) (lf 117111747289283) (lf 53332690001999) (lf 3211535)))) (node (node (node (node (lf 1204359) (lf 3195163) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 12080021528) (lf 58827831877675) (lf 58827831877675)) (lf 113812943986883) (lf 140202699612375)) (node (node (lf 270353) (lf 3342673) (lf 270353) (lf 270353)) (node (lf 106114751766697) (lf 117660227125306) (lf 106114751766697) (lf 106114751766697)) (lf 5436465223) (lf 13208364209366475784230)) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (node (lf 33539064487963) (lf 136354475212896) (lf 33539064487963) (lf 33539064487963)) (lf 52232641470487) (lf 1135037413930598604)) (node (node (lf 10625473221738958618640) (lf 12482723847) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105015911309471) (lf 53332555817045) (lf 1720444884026638398))) (node (node (node (lf 73735) (lf 3457325) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 98967321215016) (lf 1417261) (lf 1417261)) (lf 972888033719779464) (lf 12986944728738600517664)) (node (node (lf 10403094675) (lf 3490139) (lf 10403094675) (lf 10403094675)) (node (lf 11363446580124630417428) (lf 1572966) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040714443) (lf 6778593321)) (node (node (lf 120409073868947) (lf 1187845) (lf 120409073868947) (lf 120409073868947)) (node (lf 68723570860085) (lf 138554169589866) (lf 68723570860085) (lf 68723570860085)) (lf 53332287348761) (lf 69826438291503)) (node (node (lf 29139809902627) (lf 835591) (lf 29139809902627) (lf 29139809902627)) (lf 9445602264933595480224) (lf 105181121531399715726917660) (lf 1157564759124410560))) (node (node (node (lf 368669) (lf 3178809) (lf 368669) (lf 368669)) (node (lf 15906218149) (lf 100067638165556) (lf 15906218149) (lf 15906218149)) (lf 129206375243971) (lf 9445746397716005126304)) (node (node (lf 117110136348821) (lf 3408231) (lf 117110136348821) (lf 117110136348821)) (node (lf 11437260579116744491030) (lf 139651399532616) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1008921229322190992) (lf 13355929156955920744490)) (node (node (lf 14832345243) (lf 14228168788) (lf 14832345243) (lf 14832345243)) (lf 106115557138605) (lf 136903762043093) (lf 2040023)) (node (node (lf 8412490009117514285188) (lf 12080021521) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 111063963566275) (lf 139103053717661) (lf 3383707))) (node (node (node (lf 385055) (lf 3342661) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 12886392886) (lf 16040468655) (lf 16040468655)) (lf 6241755205) (lf 55531981545509)) (node (node (lf 819742003734659206) (lf 3482023) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11511308765289750265880) (lf 14362214486) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 12544200349672429731908) (lf 68726792478797)) (node (node (lf 4228112407) (lf 16644087928) (lf 4228112407) (lf 4228112407)) (lf 69823216705591) (lf 50033349713947) (lf 208915598770236)) (node (node (lf 819750800968704134) (lf 15033171985) (lf 819750800968704134) (lf 819750800968704134)) (lf 125907840344261) (lf 69825498701855) (lf 3326223)))) (node (node (node (node (lf 1597587) (lf 3211553) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 13422362648) (lf 102816082665643) (lf 102816082665643)) (lf 963883583311200390) (lf 8265145767599913156766)) (node (node (lf 1319057) (lf 3424597) (lf 1319057) (lf 1319057)) (node (lf 3557187619) (lf 12483084346) (lf 3557187619) (lf 3557187619)) (lf 6375989323) (lf 6913040425)) (node (node (lf 50031738707987) (lf 3441021) (lf 50031738707987) (lf 50031738707987)) (node (lf 11584825526706189451290) (lf 128658162139236) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 12617969311018801217558) (lf 9298226494919463764140)) (node (node (lf 123708011454621) (lf 13422362631) (lf 123708011454621) (lf 123708011454621)) (lf 9371806279240076607646) (lf 68725718605909) (lf 17114718399))) (node (node (node (lf 1122439) (lf 3211569) (lf 1122439) (lf 1122439)) (node (lf 4094009381) (lf 109962437656616) (lf 4094009381) (lf 4094009381)) (lf 50033081294923) (lf 141302345490653)) (node (node (lf 29138736029715) (lf 3277151) (lf 29138736029715) (lf 29138736029715)) (node (lf 103366442524836) (lf 16913006716) (lf 103366442524836) (lf 103366442524836)) (lf 8781650092566125297862) (lf 8120770601)) (node (node (lf 2214830107) (lf 11274616837) (lf 2214830107) (lf 2214830107)) (node (lf 68723570810909) (lf 17046683760) (lf 68723570810909) (lf 68723570810909)) (lf 53332287332425) (lf 139654017663182)) (node (node (lf 88255274378863047984037892) (lf 917511) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4765294659) (lf 123709890977949) (lf 3187075))) (node (node (node (lf 1286289) (lf 3522875) (lf 1286289) (lf 1286289)) (node (lf 4228259887) (lf 116560312827956) (lf 4228259887) (lf 4228259887)) (lf 129207314800843) (lf 7181475939)) (node (node (lf 954862087519248516) (lf 3309929) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 855785096552431766) (lf 125358553464916) (lf 855785096552431766) (lf 855785096552431766)) (lf 5704933443) (lf 130307900137643)) (node (node (lf 12684861589) (lf 14630821978) (lf 12684861589) (lf 12684861589)) (lf 139101174472861) (lf 123709622493385) (lf 1761463)) (node (node (lf 30239321546787) (lf 12482723857) (lf 30239321546787) (lf 30239321546787)) (lf 55531042021443) (lf 9298167940976811278492) (lf 3326217))) (node (node (node (lf 1302673) (lf 3342663) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 119858981978166) (lf 12819226791) (lf 12819226791)) (lf 13758980293) (lf 15839568068)) (node (node (lf 18143619768341) (lf 3473779) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288719529) (lf 123159932829786) (lf 106115288719529) (lf 106115288719529)) (lf 12544200349672429617172) (lf 68727060930605)) (node (node (lf 12819112095) (lf 17046741118) (lf 12819112095) (lf 12819112095)) (lf 69823216672799) (lf 12765561280206010400794) (lf 141304224522429)) (node (node (lf 3288670245) (lf 835601) (lf 3288670245) (lf 3288670245)) (lf 8412634141899923931268) (lf 69825364451407) (lf 3277077))))))
set_option maxRecDepth 524288 in
private def p2463257 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f406482c113b1341e33f89fc9a0b03ac28e4d03913603ac3eb88a50a3933ee67d82b49a030f8c27b4cff86620aca67ec4db09ed306e60d82d099f731ec4204cf9940e33de393878e99eb0c044ee4ceb99d6281a679c4db09f133c62de878699df1464201843499db1d644ee4ceb8d322802674c5f10f1d339e050809f010201fc1dc87590eaa0e7a181c0a1013a0c0c1084ce586e20ddc1db834b13c1338e26f84e117113386379877699bf260c49b80930182031c5c44cdd85461d4a2b3c403086a159a214c51f085204423e0c9170f812e465c8807c99b703ac1694cd985360b4266bc6d90daa11bc2254cd5818a0ad2415c0c91055334e3f0805c99a3179432b4ccf8ef230843b24b7396e6242a65fccbf141533364f889d11997136c664c0c909f1331e1798764971b32fc4f447bf8f7e2e32662c7d7114a330e5008cc18816146265eccbd13b932fe3538a00997b0e3c1dc48f181920ad239cc07d0e721fd446088f0910f085c10d857b0af2046c08f844908862e221b4c915110d0d9e1b4806306cd32ee3bc89190fae249c5bf4c0586be301265accb5197317443898782996b30a465a4cb7833e174c32a4cb58f061e142e98c0499672f042314cb18d4a2cb238fc48f00d2174c38f4caf89160ff2656ccad1592156c5624cad8aba15945774c9d993a32b451f86b1159532b635e86af149132ae04f80a313e227e42ad865899532bc434c8af2994f329c5278a3f0d46292a653cca70d7a1aac5954ca795a21a945664c9d993a2c82652cca10e261c545cc806919470d7c3c34ca18f061e141ae8b98993f2bf42ab8aea993b2b4435b8a4e993717ac5844b998b922e6264cc35b0581325e2978c34992b095c0344c9383da0832441c8f711053246374867e991f0ddc62f4c8d97f62422645c25500d13226607893a990f1dd4642cbf51231320e2f88c5f19032f9428c4c7f921a22a263ecba30a3131ee49488a490cf01f41c087f311de219a606c02b00520a6c6064c799006245440e4c518932314263bc2950761309e0168029184d230e1a282be8fef230c3e5c07d0f961fda63ac337063931ce27185e70af51f3e422831d0f9e2172638c29b056d31be2f2879298db0d443c44c6b826e0cba634c35b0f0d319e39a878e98cb0fe433f4b7196e22112631cb71113d318661a895498bf17c43c94c5d8f1e316e5fa88c498b300ac0148027022a0aec421880c98af09fc0484c558f9e23225cdcb9b124d314e2fa863b18a3126c3c74843923a210a627c911102323344084c4d87f21a0a625c331065131263978696988f0fd42834c458f9e242a40ac9151029310e3c984a70f2131062ca83310f0d304603e81230fde205e48b8816981f30440758c0e982b0d2c1944c0f928e303c60a4c3f8a3212943c74c3d8e561e3a61dc9070bf61f5c493879298730d441944c37857a1a1261ac02d005220aa619c1d10d0130c61fd80689057136c27d47d18fa220aa617c753108224a447c4c2d8c2a117c2c94c2b87de141a614c71500d1309e2d484fe984b1f5c493878e9847205c48b88049843242460fc91d123530763e6891b0ef12f76016802917b9306e4268840983317ac3c94c1798160aca60ac75912e9304e2308592909716e42c647d58faa212a608c959181e1d5c4ba4c0998122272607c9690d4225c2606c2b71817210c604c7cd180f24243b24c0586ba01a2601cbf70ec91f4e3e988a098030adc5ffc8a117fb23344244bfb923a22725fcc30503a2082a5fbc90717eb24a44934bf38b361de25f8c31b10b31f5c42c4bef8f4e1e0a5f6c29d17d700ac01482b697d30fe421d4be78e121e125f2c8a9121a24b25f1c7f110fb241443e4be18cca1d4a5efc4e30bf2103c28c4bdd89ba13ea5decbbd10852f6e1ad83ba97b31e9c5ebc35b0f0920ce477883297ab0a7419b82b297a7199c272875297a30fec28182c506b20d5c0344bcf89ba1d4a5e0c48117812f361e0846d08960f9c443891510e12f2e3418681091a0ff25e4c22f0dcd2f1e32f86eb0da9238648c892911c12f16241824d00d12f0e24185909783120c3c14bbf843e0caa5dec91d12112eee07780ed16f12ee651380c914c9236e47b88da976f02f427c4bb5836a1a125d9c3d90cfd2ec615a80c9144d2ebe1948bad831a16325d5c1370b192ea61c38328973f2e7c58a4ba781d60b425d2c1e7059d2e8e5cd88a49743123c3704b9f961e1a645884b9d8f9a210c15a4b9b8fae226a5ccc5c700d12e5e1aa8b86972b1b8c3738259090601a25c9c27f03652e463f78b8f80ba1f0e3e187e2971b1ef40074b8b88c21b925c4c00f00ba1ef448a87e0909b24a44264b878e221c3c0344b8588be2e0e30d858a97030d141944b7f86ee1e425bec41716f7116c1eb4b7983d207ac5bbc00f00fa1f0448b87ee96eb1fbc03e4b738eea2dc63e7891e96df2dac58a4b6d87f22b225b5c6a116212da655b8b678d422aea5b2c6a115092d8e1fc8b6183a21a0a5afca6916bb1a845364b5b95c22d663508ae496af14a45a4850707f22d565aa8aef0a922b125aac5350a722b225a9ca7705ce296a5a6cb4d16a32c8c5a7cb2d0d322cea5a6cb4d163a1a845904b4d8d361ab45954b4b95e214d45874b4996922d2c56c853515b92d2e2a0852f15dd2d265738af90a562c5a5a3c031016e054c09c807f00d1) (ReplayFast.packedGroup 6 0x376e2cd8ada9bb333dc6ebcc851aa937566cd8aea9ba7366c5724dd18cba2b7a3e0c7c1001d1f0e146805d0f8620fa43ac90510e9373e116832690e7245c4394dbd9b7a0ed26e6c34b0f0936fe0d781d89b6f36cc52f8db114f60a6c3d989ed144236dc1728dbe9b9706c41934dc985ca03ac2f8829b0e5233a4496890d108a214445488fd056e0b4c168852117a602fc1bf840f16f1371e2cd87749b8b03ac5104dc397ca34126e0c91d12361dda6dfc9ed12ae0cc41a58349068e0acc5748069036a0fdc3bb86e90d0d36f60be83289b771cbc3c74db9845e0c9a6dbc32902fa0ec26dac54d022536ce0e888c29b631d646d7cb5b15cd05f60be8151034536b62ca8d549b571a8c5724da98d322b926d3cae51b4b1a6456f4da395b214f45104da189c62b6a6cfc12b065136761fb867e8e330cbc193815517291c5e38b80670e3121e648a88789b371ca45704d9985460ddc18e4d9796fe29da6cac5c30f0e364e2c6858b04b205545e080689b23247c46485af0ef2052431b4d8f86fe363630287929b1703ac29d851e9b13175c2ea80689b0f17442e980689b0b17bc31d84970a31360e032806706c936062958cfc9aff0b0c15f815f01b52f2e5e58d7d806a1a0a6bdc8fb0ea5109621284230c69315e0e28680979f010c62b48a191422f3c46689009af300c401a850a9aef2a545498a9b1532340629f84dd1a0126764ce80909aeb0a7414d8a749ae7155c2844d71938a02426b7c7550eb62be26b6c65d0cbe2ca266ec1550b21315666e8c551a091fb648a87ec9acb0f4c2324d5d9612158c5634d338ea6315428c4927806200d4286489f80fa03c43f988ef1011193614e82b28bc31d546b08a010c9a17842e189ed142616f44fc85f1140e1ca42ca878f09b614ac4968927121a24a444f88a9118a147431b89d1130b03fc679464d940e19346b08511130a28043518d5d13d12e363aa8a12930b2e34326ca010c46028c04f805f00c2178c32686590aca3592326cd6114021444051809d130a020c3268a071ac627a4699843b08720fb420f4d639ac628025f4c56317d135ae3ba8d6998c613da6b3c90d113d35964f48d638d46281a407c90d101d35864f88d311a492206486888090ab21b442a4d5f8d361a9c4fe89e90aaa35226aec0a3013a2614041843908760fac20f4cf597ee1e3a672c0a1013e0dc46728cf507713396050809f19c9349e2998d268bc317846accceb13f935263538d5899571ecc4f248a59ab628022f0c6230146229404f805f00c232ac2ef86590bc227943d98a071a92282a6accbe913d132ae5038cab1a7135266a48be9814602745f44cc591ee23d2655ca07114a188c051809f013a017c0308a011ab219642ed8cc5087632aa6acca01140e017c030877d0f5a19fc2ed8cc587f232ae35189e8991b323427b48a58c462294312864d198a27c465585591ab12ff64508bfd0569356e394840b1a1b32043c74cc59a62282c030805f114a15842f0856513d227444f689f509c6193429485951a1a284c2fd8cc513b22f6c4f24cc5819233cc662889a97b7028404f830717b533be426889a97770b445dd82ce8fe31fc403e4cbd997a2792452c9f500be01842ed85df13f214a42ca88a51416158c2ab89e913e2179c2718a07099618d4464890d1152330a5c6c56313d21a8c50048a599de284c4e889f90a52028404f8a07114a331c4ec89e50f4e0d6c1dd86bb060a2752452c529114a2e344f848a5920e24a445284e30bce3452677c5010b2a33bc5c6c555171933be4fc85eb0ec614a44f8856b09c633bc48688c9125a356a677c0a3013a22a46774d5b8bd618d43c78749140d316e62d86369ab332fc4f44d57919218f2465c8cd1195355637687749aa706d43414d5191c21b526a7c4e31a09188e3118d0d9a6234326a6c6e90d01352e3d480a1013e0e3c18083b89a8b0cdc3bc4d319a62281a3ebcc7b11891f363e6891b0ee9188e6a287d7010601fc31085b90c4535163eb87571416281c6a285551a931ae44f44d45940e1ab46a289fc9a8f1ca43c74d458146027450386b917d227a26a1cc850ef135063ba8d3f990a1e3a69ec9f90a9a274269dcc1f118d34be06a82c48faf281c69787d69a7334c45054d378d5a27f269ac7450dc134ce34c89fc9a631a845004be397c601f2697ca010d423492696c9d1036a34ae06482b69a5314fc693c4cb0c6934963ab8a0a9a470b3c690c92d1a3f243442848d9921a236268ec5471a370324604cc0909f1346617989d09a2f1d942a389d09a1322ac466885298ab229c48e88fa913b136c20583e30a322e8c27b47d793ca31544f689f11a12282c2f2859513a21f5c4f8852f014202743b282e105e60bd44ec89d5042228040e8869b13f91f5e29784db0142027c48389090fae1f34452889d1236341467989dd0192276417c83bb06620d6c3bc8a0e9a2b3414688c75d13b932f6050809f05c20bb465e4c55810601fc030805f0c7e18842f187a713c9242e62a890a9a1327b468889d113e214c426d85e50b2a020c03f87590eaa277431086231a0a16f44528a0f0fae226c48c8cf31a120cc43bc4d1193e227b42f285951a22274263ecc7d19e5344668889d909b614c40648cf311361f5c4528d139a0a33b2688c30713c9343e45287d7118a18da686c7551415342e63d89069a13)) (q (ReplayFast.packedGroup 6 0x288a4cac3d307de26224c8cb1715f214dc518498d866e1bec4bd8b710eed262637089170e4124560d7891492f706f45ea494d8d32292a494c2c3058209540eb490d921a1dd248ec46107ad245e370824d0dcd245612481d4921b2a6c2cd8a98920b1ec465a489d8a5a2272011c9730045240e4ad89049203255c48148ff9292240247ec97b11fd23e64b188fc91ef25dc47c48ef92fe23da473c96f11dd23764a988dc91ab251446a48d3927a234a468c96b11a1233e4b388ce919b250446648c1929a2302435c95f10d500fe1c18c14805f00bc01f40918066239a026c02f0099013e017804e80930254024404b812a012a024c0370091012e01b804a8037006c04840198032024200bc0170121008e4e08022920b26a40114903934a008a480c995004523fe4e4802291fb26c401148f9938a008a47bc9cd004523be4de802291bb268401148d59322008a469c989004523464dc8022919f26d401148cd931a008a460c999004521ae4d68022810f021c0114085810a008a022c045004500fe01f80228113022401140418082008a02ec86b00b9003e435800e904721ac411480b90d6202a3efc86b0fbd2006435880080fb230403e483991de20e23f3c8ef0fcd1f2647787c88f8f23bc3e3488d91de223241bc905106d13b648284ec8f8b24143e248b7920a2372413c905104d201e48288068ffb24143fe47dd920a1f72337c9170cdd222648b8888905f245c41747fb922e1fea416c9151059200e48a88029123243444848b3923a35ea458c91d1165216e48e885a90df24a4437486d925222c2122c86d0489217e436885e902721b440947f3919a1fca1e7c8cd079d22ae46688b69133233445544a991ee12a23f5c8f70fd51d4e4818752912724043a9489191fa1d4a437c8f90ea520ee47f87528cdf233c337483991a619ba41bc8d10cdd1fd646a866e89db226427644a9912212a23f9c89309510f3e43783ce84df20ec1374245907209123f5c837048901f63fa807c8fcf1fcc03e405d8fd601723f2c7e500b91f263f3805c801f1f2400747c78f8e003a3e2c7c5001d2f4e35086a9149e07443538c4d15a12f4601a8bd096f300ec5bc4b578ec62d5a3dec02b0f792f363328c4897771aec65848fb8f6232da147c2e7181903ce01c80f281330264147429181320a420cbc097032d066604b8198819f00a4067428d81320a320dfc02b037d03d601c80f481e300e40784411807a104220ac03d0829104e01e841287cf00b41f348f5805a2f321f4c02d07d1133604d84cc8093009c02444cf8136133a025c0270095033601480cc91cf09246df48e38f5e3732454c307118521461828db289b31ebc5ed44d7806a32ba26ac0a309b1107e022841e883b011420e441b808a106a14cc0a309ad036605184d4806300c406c40dd8062037206dc03101b507de05082988343027c0d0404d807e0132027c03f009d068e04f81a281ef010407b40f9808203e207ec04101f903ee02080fa8087010c0fb43fd806a0ff206fc03101bd07e602181f883eb010c0fa43ff806a0ffa200c0350801076601981d883af00cc0eb41d5806607520bec09f02f91fbe23f8d648f7b19743338669001e06fc3de89151049081e6d78ae1040e0e245758ae50e521d5c56c838314f626944f68385070e0244249837113d625544d18791125a243442888fd0fde2b841858db31b491fbe52f829b17a62eec1728a208fc3247447d8be08f53117c37046dd85ca2e9a103c20711c51a3e47b88e6875f37043b242079b6229ec4f6895715c2081c1d7834506920d1c52f80691b5e0c2c572875715b227ac4aa89a30d322b7c1fb876f0eaa1a0c51085290aca23d457543af8fc2081e6d78db114f62b841d787ef06161ea43d98aeb15ca2b7434c8adf0eae36dc6d98ad9052a0eac52f85f119d21d143a0892d096212ec486885111521a3c21c8207064e1b74340468f853614a451082e501d6148434782d2875f0ebc471cac31b562b821d7c3af11c5246e6018ce8875f2b941a389ed12ae0d24034834514be0ebc6d88a7b13d625544d18ae116b61a645738adf06161d543ab83f70ede2bac56c8683144214a42b288f5836a372456e48e3875e1f864f68b5b15ce0c2c3b785651b790ebe6d88a7b1bfe0eac5728df715d60ebc14b82870fde27ac4aa8ae116b61a8c34c8ae715862b7c3d787b30eae36cc5748add15b2297c674829b125a24ac497890d123a23dc47e891b11c623d45e98d9f15c61bb43328be11aaa37a43a586d309c616b43f084c506d2112a6cfc9a513da255c6fc80691b3e1ba43ba859b15b604bc1944e058dbe16426cfc67f0d020fb40e28d9f0045211648688449c0717ec56d4e01923a238a6ffcdaf15ca37545728db715be1a645704db78f522bac3d98add0fde1d5c56c8ce9125a24ac486891d108a246c1858db69bfb05441da4dd595861a8c57047ef95ca36bc3aa8dd48fc737ac398807d0fde245c3f18de90df21bdc02e4dfb87da0f5a6fcc70b0dc211fc33f4dc19b8224226fbc7a91b5d37d60c383289be7138c56c4df1817e043a6f7c227064d1fb63f6807c9bdb09341194deb8b5e0cfc3bc4de98eee1dd419f833d0b5a01726f3c26d04d60b3a6f2c37f1bc717dc3c940c5818a0cfc15a4de1829a0ad23f4c05d11821fa26efc5fb09c614626eec6ed0eed) (q (ReplayFast.packedGroup 6 0x22c4459865d0cc2198c32f8ae31ca616542bd8579023a047c3e08e550a32226449887930f1e0de42508b749cab1adc71a4e538f061e1c1af8b869c9f24ac718c9cd1bff1d6453d489f853a37dc6ff8965136627ec5878b2715e22c042cb84e30a5638c45fd88b1116613dc679857b0af20f1406480c3023a11b47278519113e394624e887987ce21c443c87bf0cd2104a727c89918f624c446287931c970de470d489f8a32147424e84230c6a23145fa8793139a0de444f4e31925627343ac8a829bff0a746fb8e3109ba37fc52a8e4b1166393632e8a4a9c9724ac4e68e498eb228e26ffcdff1c8a2bbc723c54314453916298852b144d390e32e8e41939a38fe459892a9bff13746fb8dff1c6e2c6c5ef8e3d9256273471dc75915012f7e14e8bde9c6f137414e85971c6e229c46385190a3a18d431b8497191205ac71d82e305de31e42bd88b51ace38cc4484c7982d6046c08f819718f203c271dc09b092e00f40de84dd1c7619843318e331136228c43687d50af615e4326811b023e11ac7114e338cc6198432e803d09ee33cc1f180c31c6538ee04d81bd09ba0a7444888930ea622d43e987d50af615e4679864d023611ac06483331c73065c3e488209c6f165c26e829d17f622c44598bdd09ee33cc2bd85790cba1984331865f07c60f9406580c90186047471a851918f6231431a8637092a22360cb844d111a208271ac03d093a38ce209800f10fd37fe0de84dd12b62bf457d89f113de269c5778597155e389c463892b139a1e4c53e837b06f20c0470d82ef1bfd389e14e8e269c6337dc5868aff148a2bb471882e31c5538c626d81bd0a5627cc4d5895d1c3224ac4e68e2b8eb229fa70cc29d17f6210c45982b70c9a198433180cb01860ccc3df8cd30b4e0f9427b47fb8ff629446becb2311171a7c59647fb8ff62d246be8e1911162b7c5208adb15b2297c712c2f109c60a743b289091166383e32e8ae09117222c7078a3691170a7471284dd1c56222c5238b0f05e238be3b2890917bf38b4588488b89ba0a742cb8e2f12ca29244d982f10eca24244838911163a2fec45888b318f6232c33486650cce33cc27b857917be18d40618471089a1f144454e2f853a1ad43ae8e070eca292c4848e2d8cba22ca715caf11c531ad45214e27916619745794d7d8ff638446be8a9b1532179c54b4d7d9afa3882712cb010d6a2912710ca651c3b298c2f38a609afb0a746be890916961d747034e1195ba2b6c2f38ad89afb35f426e88b31c222c3c2f38af09c23197457985e7162135f65808aed09b622cc32e8b028ff72d246fb8d7d0ff62b9c4ba8b1714a2270c5918b09154a2d0457c8a6f0b2e137414e8e11125a24ac4988d67112222c44658e2119e538465528abd053a165c0de8a091386282c4bb89751c3a0b8451880c9056e2ffc67947fb9c3235f46fb8b491c220b843fd4d7d9afa2d0a711c333171138465a48e1115ce25d44bb8a0b162e29444e18a0916462c245528b4115f229bc2cb84dd053a2af470e892d125624c46b388911162232c27c8e218cc2198c2bd86370152050406487bf023a387e40e81969c3b0a7426e8597037a1e4c3c7837b06f237fc1778e1b1192231c6b38c7f112222c427c85190cc2198c2bd80a9094a2dda70dc4dd0b2e18d431b8c510fce20840cb813f028e15ec27c8d67116937fe3c98e1b1192231c42288b11bfe193270dc79306f20dec14e86350c6e31440c88b75076a22241988c050c9a11a4420886d10de15e4330865f089938467088e1994761ad454e4e17902e2dd2708c7fb1c2238565248e138d5a293a708c2f11c1f1ad453347fb8eca2424483891117f6210c4588c7b17ea232c3c9878f06f60de43fd829d17da383c5238a491482274c4c58a43148a138c28c85970af2147445984a509ee13e41e080a70cc62dda3fdca5f14ca263c4eb8a6314c2165c26e851909f218dc2bd851d094a051c05480ff16ea1fec0664e0f8eca241c5fa879306f20dec3c78911119631ec48488b1053a1ad456f89b313f62c3c5788b0109c614642cb88b30af2129431a83cd0d9e11ac5ba888908993836271851c9c1718dc62985a71721382651e82f114b5381e70382eb05e2295a703ca3705ce28e26ffc3150af537de6fb8dff15fe17ec5774dff8bd617c45764df796362bf42f38b0c9bd30a8c1674dcd962e166c5844dc9947a1ac455d4dc1845e1c625a5c76516961ad45238535148536fe4ba8b171386282459d8a310c6e18d40ca81931b7b13242628b909b6f2bd457b8af30e4a1b526d9c0d706b20b026d8c0eb0a4136ae6d58a3905ea28626d5c2ed05d628526d2ca470a9228fa6cfcb1b0b362c326becb270d6a29526bdc27d050206ca6b2c08f096a1b9c48b8230996f12e425a83d6996b062c07e4cb1895e1352657c4b9083d31261bb8a76982b27345448cf7150d303639286d297c3061c09c49b5810601fc31046f3936a2ccc3798b2097b700cc6be49cd86ee1e4a4e4c08b0e89271625e87451383022c31049b9937226f64de85490a9e289a4decac90a9a287a4dccb171462152c5694991933226424dac6ed0df62c7a4d8cb0f0b362c024d6ca2501d629fa4d2caed0b362bba4ccc99915de14f4513490d921a26943ba49a98a16058428349a58eee0cdc532859b14c526860fb8253048e1b8a4ccc5350a9a) (ReplayFast.packedGroup 6 0x1d645ee892d1cba22425eec793139a1e3c708872f1509146e14e8b1b12c627e455989df1626197c459892b0f1e1cbc58841dd89c62f740ee83710a3629c45a2829d18be24b4448865d165d146e1b884e31c4629cc62f851b1c9d388e1b884e3053a388c459892b0f26395652a8e4d8d3e2cc2711ce4d0cbe38f40de86630cc20dc42718c5f125a24c472a884518fe232c2ce85990a321474707803d1912388c72eca1d0cbe2f8a0eec4e303ba29cc538851b1cba317c727c92d11220a8c7274e5d86ee393a72cc78f1c6f1cbc534451b93b2251432f8a6b13be296a143c11f17110776271829d03ba295452989d512823934459892b04df28f44ef8a4d19ee293a0eec29d09c6146c71b81dd168a317c4968e551121077614e84e31cb221bc44988b3112234cc46288991156213c495885d007a383c31a86370a3a15ec2bc8793092e11ac0c8816b1582322408d811f078e38f4443831b06620ccc1da83b719a60b8418082870fda1efc5478de703ba09ba72cc65f1caa1e4c71e4e558cc6198432e84e3125a24ac63f88b10a3214742bd85791912047c72a4e37853a138c2778e5910de224c45988c5108222644958e0f0a3a1e4c71b4e598b2a197472c8b2e9c470bbc0728e230c99396632f8e3d0cc619840de829d09c6317c496892b108a31fc42d85190a3a00f4644878706620ae4326831d014e0b8c177811d1ca31f0440280f097c728b44e8893d13bd146e0de829d09c613bc5f1886f112622cc41d8d33118a210444c88ab125600f4707851d191238d45608e371c1e06f414e84e30af615e431b83150572193407f82e105c6146a71bcc89037a0a74271859d0b321d6454782e31a0a03b432682b7019e0ccc3fe87e49c6b05dc707803d06f21e3c25287e70fda1ffc4108e350af618dc08d8e369c6b0a742ce859919a60ccc15c864d014e0bbc0674be38cba2cbc32f86630cc206f414e84e309de2f8c42188b11c7a38d42bd811b023e0c5415c864d00520bbc06787f9130e1efa71ec97f14262ce44ef8ac09c6b165432f865d037a38d43c383310c9a0bbc50e4e3599ca2ca44ef8787127a0cc471a4e1186ee31247088a869c6f0c540cb8e3585de1932710c0af0b012f8e27188a70a3a2f8c28c4e11929227744ef4be3918e383c0bb892b0cc2197435b8b31082700f41bc878f094a2f8c2094e0f8136025c31d4bdd96362c644b189f914ca0a7455989df1626197c4598e3c93bf394c2eb85d506332e1c602878485530c641b882a913be28ec54e87550d6a2a924efcbdd1c2238dc3aa8b4913bd35de71a8a4493bf38844ef8aff15da136c70749df89ba277c2f38af9148625644f789a71aed38de5878af10bce2c0271ac6b5161138be4fa801b002e00644354bdd8eaa2d245ee8adf1646259452489b3161e299c5788b011c4f0bc414e84db0b2e1d94484890712222fec4598c7b1c4b232c28c8bdf8ff618d25eecb4917ba290456d8ad914be38945734bdd97ba2be4521895913de269c5768a6115de0bc40de84dd17bd2f7626d89df17ba385e51b86b514dd2f7626d8bdd1c1f25744d589f3148a2c246bbc1bd05e22f7e3b28e1912112f7614e84db0b2e38dc5288bdd10de224c4628907113222ac31b8b4b198e14742bd82e718f12f7632e8b2d0d6a292a4efca47162e2994178829d1c5d227e1f38879801e21da3fdc3cb092e13e427b80c3084611c443c43df8cba29a2154c2a907bd1bd614e88b287bf37dc54d8a951552252c4cb8a9d14b22a6454b85970a561e4c37a84dd125a2fec4588c7f1aee3604679857b0af210841ef80cb0186227a154cdf705522bac56f8adb15b2297c3c984e3053a24b47078890855337dc1548af115fa2bb4530879309ba389c49542a989b60aa45868aff160225744d589f3148a298c3c9852b037a24ac70c82ef14490aa626d82a912ca26cc5878a67164e165c295829d0f2624b449589311ace31fc44888b1119613dc6798519079615e431a846d0846030c72842a99c8a136c3fd8a73146e29944a187930b2e24b44958d6718fe22c427b8cf30a3214742bc83e307be029c15447fb8ff61e4c58d8e3714a91fee14e84db125a24ac6b38c7f112222c45ee851917be165c2bc849d1c650c663fd87551bee0c6454d8a951552252c4cb89df153a296454c8a970b2e137429586f517f622c46bb84f719e615ec2bc842107be032c061889f113231ec49888c50f261e3c31b816d094209b470b8120913f146428e8e5b02e222cc090829f0f8a206237aca95153614ac54c84dd0b2e277c4cb88a7118e24ac28c851d0c6a18dc3c9878f092e05ac13687cb0fce21fc44b881b0fd615ec45a8d671aee13dc37a842107ca1ca426747eb82d602bc09f81208deb2a5454c84dd1536165c6bb84f708420f7c209451b8236047445388c70c6a18dc0c8846b092a065c63c881d103e146c1da83b906d21fb45c783c706620a1c22682190dea1faa18ccdf7113e29cc52f8a3714ca299c4a1898f13ae298c530859709ba14ac72c8bfb116213dc2bd857907c60f7c08e811f0552146444c89310f261e3c1bc831909422dd445986630f810aa672d88b305521a7c71a4e5b8cba198c71a4e599256395e4e68e4f8eb2295a44fc29d1bee227c5758adf14822b7456c8ae9155a393c29b8a209c9f2b6c27189a313d625544ab89ed1c9e)))) (q (q (ReplayFast.packedGroup 6 0x2c6c57e8aeb161a29cc295859709b60a7473b8b3916621994459886f114e231c44d851d0c6e13e407f8a34884737dc2118ad915da298426e829d1cee357457a44238ce237dc73b895314d6297c5328a6309b614ac2cb8e57125a24ac4988d6718fe22c446584f909ee146428e85790af618d431b80a7077e110c08d842301fe0f9c066880110ed254e73b8df7053a254c73c84db0a56257a73ccadb15c22b8c2718e6292a70a7473b8df71cd2138c4a9895e9cd30a7456d8b0509b639a24a9c29d1cee37dc27189531cc629345f18759150d39de38487830f0a19fc2458e7582c6176a4a9cdf712a622644988e7292a7138c33885190a3a322401e829d15c2165c4a98e73939a39c63ac8a849cdf39bc56e852d159139be2958533158539b65f2878e9c7b165c27c4953925a24c46b3889111962f7a0eec1031bee07744a98a7114a62d14711c75919ff2a345978be3939a0ddc17181e71929254e6fb895312fe2c6c5098afd161a33fc294853317c62b5a67fc4e30eb238f45478b310cca2f7662a8a3492a737dc4a98a6317ba298264acd211bd12f762718a5b13b225144ef8a6b0eb2295c1518e6314d1254e6fb829d12a62bfc57784e3156627e44b189df12bf2c4c7318b1092a70a746fb895312be290c67f892d1a3e14a43b7875905c229f457983771749257e29485330a6e2f744af89f5158e2f8e1fc86830cfe26a43898c9497bb0a742718be3053a1d645ee892d1a3e28f46248a7705c60b3c0f38ab697c72f8c7318a2a92a737dc4a98a4319fe24b468f8af3053a1d6453e837705c62e926aece6315e5254e4a98ab113ea257c4ef8b051c4624b446c8d5d1605399e1bb82d09abb29143b18e67179a079c3558a7f1aba39ae180876e9ccf27d43b1840308162b1c6ae8e669cd3398c5814953853a138c4a98a3d128227544ef8a4d1ccb292c731c6650e5e22cc72fc92b0f1d254e72f89529cc334145444e5f9cc6199459586651402138c67b892d18fe146420186bd159a158c73349539cc2138c732892d18fe146420189530816397a4a9c95315562ae41fc87090cfd254e4a9856317d2399e1fc804d086d254e567895313d2277a732c78f0e52397a731c4e3053a22cc49582a98f1e0aa472f87291cc32ccc55d8a0712e6277a72fc96b14022adc4ef8b28855333dc3978b2a83bb13bc08186711bee0aa45858b1914e22d0457d8a53168a138c14e82f10a6a1d944848907108622c44598bf503b90aa61548e4f946e390e5378e298d7629b2154c2a916862bf47148b0c9c6b0fe456b4e2989c60a7452a82f1163614d43b28909116638f43328b3085530aa457c8e219486385e3548af299ff27c44ad878f155e277c7218af4855337dc70b82a91282275451e89df149a199452542a99bee385c1548cff12db25b458b4cff925a311467f82f10a6a1d9267fcabd0ff21994596483787e60f5a154ccff1162210c33882a9106e257c4fa8ab113be2c143328b02906f0bc45f6879306f20dec3c7874d09de07744d789f712c627e455989df162619ac33686cf0e6216043f8811f0f8907761788bed0f260de41bd878f0e9a14d43b28907122231ec46585190a3a383c01e83cb0d22129471a87f1036e077441b4e17853a385c5238a51148a14d42718d33116624ac3c7868b1495385e14e8cff1166138c57f895f13ea2c2429a82f10eca241c5fa878f1562277c28dc51b160933fe484892b05520bc43b2853512db1aa458842a999fe1e3a081cdf706220aa40818b2514ce2c9c5788b01053a138c4b6892d11222ad44b389fd13be35de58f8665163925b64b389fd0f1e2ad44ef8413963e1cbc58e41dd8f8a1b3c710410386220aa42778df7020607745858b1914e22d044bc8afb14a62d142718535082606f44b641dd83ba38a457c41dd9c2e37dc0ee8e4f1aed39761bd83791721393e14e84e310de241c7278b4308262952727ce4f1c27384c5284e4f853a138c459892b0f1e21bc483841319ff2af43fc8b4b8e5e2cb2209c2f1169507760ee8df70cbe38f4209895f13ea2c144ef8ab08827197c20989d5128229344ef8a3c88271d3427781bd08262af44a782f10a6a2d2c4b6c909120e244442188b118f62fd446585190a3a38d43c944138cbe1fe4178853516962fdc20947f992ee282c4ef8b3488271e4c1b881bd0cbe1d3414e84ef12da104c42188b10ff2277c04f80a114160edc1788cfe8ff31e4c012897705e22d2c48387f91221104e3c9837b0cc219743a688a7118e146470786b7082525b63c98b3512da0bc45a58909120e244442188b10ff331ec46585191c6a14720eec29d12c627e45238aff162e138c1788ab31696277c4848b130cbe22ca081c4ef1bee07744ad8afd15f6290c4ac89f113de269c5768a6115de06f414e8aaf13be2bd432f8e4f125a24c44228d1f1122232c27584e90eb229f41bb82e3059e0b4432682b703be0cd419987c50f7e1f943fc8599019e03fc08186369c9f1e3c721c72f15e5077627781dd161a25744d5895f148a27d45318b0b037a0a7455889df160a197c711892d108a347c44884e509ce1d6453f837705c60b3c168864d056e077c0758335019e1f1c3ff4e238f1e146e3978b0283bb138c0ee851b14e22d1414e8759151a390c597451b8a36299429b8a169c230a8c71f451b89c6146c29b8a35053a) (q (ReplayFast.packedGroup 6 0x14344fe87090fdd1fe613785c30f06249c1888e9d0ff21ad47508ca50e1233e45014ea18b86249c4fe89df163e33dc59047f98ff233dc59d4e9d8b861e1c3c18259124e27941b28d9302aa057c2c8850d096a1fbc3848dc99b922ad2711c5c30f0e0cc4493829d125a21144da8abd0c9a282c65281bd164509be2e1878706621e0c493829d062227545288d9304de24b44da8e0917c30d7c6028bc1091a16445f0850c84df170c49389d51b26179413749b5908a311415a8765017a14a428449578206255c5a289b50be21d5c57d49b59c46294a4abc31112ae284c08e8aea92af26d44ab8a409d37099c6084d938f0e364c3c1495792ae27b474d8adf194a2ab274dc6b115c90c6672985c70b920c62721cb870f0926d614e8311023a1d5c4da411d8b861e1c3c18259124e365408e87090e2601a466ec15502be16442868cb3896a1fba4dac5c30f0e1e0c12c83310622017c4f889b506ca1634672811718be146e28d831c823b170c3c3878304b2249c6ca811d02be01a45e0859117c302dc5f0411d84b2170c49385090a1a158c24683ff00d20f4c66e41038206047451b87571c85047608e8cb31cfd3a2e333866916ed386633687c116ea0de439987909aa71c9c5bf451b90be24ca24ac2ef144d0aa658887291629047614e82a9020604744be89cb142229545a28aeb161a13742cb875716860bc42a08765121224445fd8843116222cc4658cc909f213dc44680cb01860f1424a85ed0a362c9c367864d06622f9c59c866d0f8e1efc4108e9b19a51b3e1ec8d528a3706f470c4495878a15e431a846d092a334c1b487bf0cda113208ec2a902063a2c08e82f10a3617ac2fb85f515b625744d589f316161ad42a08b010eca2424483891117f6210c5fa88cb1d3a2dd43f887ed103a1b3c4468e25199213dc27c80cb171e3a6e2388e849c4b16ac2d38b8e911b0bc4400c29d1c491b3e56d854113e626ac4ae82f1053a137c27087c5036e0adc32680cb019213cc1998197171e18f42648b068a373a2c1788e9b0a821d94484890712222fd4465878f0d9e1ad45808b0b0e46200428d46cf8f260de41bd8e0f0f1e22c45fd829d09ba165c6008e1b116615e427b84f90c6e001c03a86cf08da032c4464e9b9d1638c63548ae0823b04745748b0b0bd638c43c98c01146538c62cb84dd125a359c6648a32823b047471885eb1d353a7e3948b7e9d3b0de43c887230e6620045824ce3836e06ec6714e319c623a6e3ab8b089d332ffc27f4e318f2638c45738c01146138c63c98e311d2a30062cb84dd053a0bbc0648cc91136228c43687d50af60c5415a428985de09160648c011991047649888cb125622c44968d67053a0c443ab8ae712ea270c5048b0909ba165c2f58891199215ec2bc811b023e047421e8e991646091459a88010e121e143c186e502c6092c13e85db0462122c0d78684848b0f3449588b11266221c3368443088e1b243e087bf19a62dd419981bb0512091274cc3cd0cbe198c3e0800f103e223c0cb863908d612542264e9789be13843df4e958eb228645f18a2a9d272adc5f18a768a97132c2a586349d173a2c5294e91988a331c50a4e8b948a17ac520859709ba262c49f89d3053a3a2c5268e91113621b45fa886f0af615e43c9878f023e04741e683790e46128440087f11492198c3e24e91942a33262a18cc89d170a747324e139d1222cc275c4eb0f890aa615481031d1629243ab8e129d170aa40818e8b0eae35f2747c9ff136e2e42745c6b50d522c72154ccb31cfe0aa46598e8b0bd629145848e8d8d522c0a745ccb31d053a263358e8789d222ca742c1970c7907860f281e116ed0aa665982a91d072d0c52a8e818d522cc2154ccb3055239fe4b68a46855332cc08182a91cfb294c5a08e7b8d522cba154ce4f055239a45288abd141625dc73d86ab15a539ee1fc85550a0e17546c48c051cf31c543c24e598b323962734c6a90d42293a72cc4c70c6935e60da8680855339642948d79053a2cb45258a0105521524178892d159a21141fc85070a16362405e8715176a0ada72cc2a9125a3114725cb2d1aba292a713c6830cfe095c0ea4e25866606ec1594cb38eae040a211c709084636243c14c7989d613a408e8b7688471c543c2825504961a1437186e507e612dc65941dd912215e42bd8e630cce11ac24a811b089a0da466941039bee040c33881dd08462ba45858b1914e2271c506897915f6294c5a284db0b2e14ac14e8bdf0f2627341bd8379151a1d645a082f10eca24244888bfb119613e40648e1a97bf14ac26d892d1262359c63f8e251121257e4e689538eb22a32211c6711bee108c5a4895316862c6c4be89cb14aa2bf45758b0d1c4e29ca4a9c423169237dc4a98ad915f2290c4f789a715da298457784dd0b2e0bc43b28909120e24445fd88b117ea232c27c857b0f26032408e8e4a92a7108c5a48df71cee254c52f8a3714ca29bc5318a6b09b6165c72c892d125624c463f8c451162232c28e87650af618dc17a82eb18f1254e6fb8423169239dc14e8e6909c6257c14e867109c6254c5ef8e63149a1aa459a495389c624b44988d6718fe311444888cb0a3200f473c876505e2290449f89529cf300f4573897512a53576178876497bf2ca467b8b2a92a7165c5ef48018e121b843c18785178239d2211cdf70846) (ReplayFast.packedGroup 6 0x2fac4ab88010c9a0adc19880c301921ad449c893503520dec1bc831304c217d42f8878d12a21fb45ba800d0fb2207441e8cd31c4a065c70c863d098e13240248099040a078458e8be712de358465242618a823abc0cb8e0a83530a742a087651212210c15b80c9018620044ab8beb1222232c4838bf5121e1f4442d87910f2617dc2fa826112a21fb45ba87d9103a20f466988171c4a065c091863d0642131c26481a900920264102426184c2099c13582050642048c35f88190fba012275fcc6716593af6596872916753aee08b858c92ef099c5c8488b911625da759c29d0ada00ac0de81b7037625dc2a087651212241c4888bfb10862fd44658957127224d44ad82b10f1a0dec1bc8e0b1d5e065c064895118a2319c39886350b4e338c3f48983916613ec1e287f492a315043b2890917f6254249ac935130632944d942b18a821d944838bf50f2617d42fb87911212210c4ab885b17f606dc015829d1d66216c5fd81bb036e06f4015829d0b4e389467187e916ea22cc399873704ce1fd41e2831b056213ea49cc939012632944fd4eb39d623acc26f84f71d730f144594eb38f8e1f1440d87f102463aca4bbc977141632945914eb593aa25045288e15994a3852759c2670641256e2a087651212210c4ab890717ea2fec3c787910bee17d41bc89518fda1fc45ba8cd31c4a0f7475887c483fb00942b68a3d12a2256c2f285f70bea2af44f289e313361504759878d0d6a07f43b289091086255c42d829d0f0a1e0c1988595063a0c6c7588e9a9d6715043b28909108620044ab8bfb129e266c4f1829d0f220de43f687f116ea334c71283dd1d621f140db8eb3056d3ac627080c318110f7626f83dd09ed3aae2a08a3092b7254414e879306f60de455e89e513c6266c4a785410eca242448888431196255c4008e0b1d5e065c064895b1d560ad2757c81d103e1fb47128ea198a218d24adc94f1336278c06482b7036e256a4a8c92d188a2af44a4c5410ec9104e754821c804b3a8401282e300e23a8417182ef13a23aea038c75914ed0096750807112a23abc75a85f70bea17c43c680251d62104a0ffc6b11655009614e87850f0607fc198835d0b2a17844208b99109a2164012893512720c7418d82670fce1fc4404894905a20b3c05780f303be1f1426f82889d6b3ad42098eb11d413ad63c2878306620d742f0864d173221045fa89cd12931d644a44eaf99ca01c2755c3311d561e1a4a8c1b5037a33942098eb483fb25440fe87151732364a0fec9511b2617240fe4ce595761ca455b4a03957233dc55d495b8f0a1e0c19885950a86032415a88490fa6232c66484ff0c6e18d474b819508e2334a209c951082627f43848a070e4e280a4a8c9670e1225bc393897288273adc65281fd970e104a038cea100e217942fb85f50be207f44a8879116fe0dc41bc8eaf19ca3ae414e895b1d7e2124408869f12d6256c6c985950f022e6412983b3076e0c0475e81911326276c2a180c90512043c3f384e1101203d275fc29d0c9a0adc19880c90f0e3af41d98253127a2e6275ec3011431256e3c2878306ba256c5cc4eaf8eb2365a4a8c92d108a193419887870f0a17847558eb112b63aba0fec0710bea17dc2f28ea1005606f40db81bb03fa1e445bf895119ca3ae24a8c79106f20a744a889e513c6266c55a87f116ea38946c98b990e2a1e141988a1d01920ad442487d31992137c27087c483fb3a840de80710be2179414e892b10b607f44ad8eaf0bc21e1c198858d022e339418e4eb78b92328a4adc75712b53abe652875715e107fe3c2878306620d742f082b51732032449e41fd9d5e25444f28eab1b2501c6750829d0f1e24b4422880103fe01c432682b7066203243c387850bc23aac7588a29127a3292038c37b0f1e24b414e892b10b6347c0de807103fa1e1c198831d02e20b443ac89dd1d5907f60de878f125a347c2f081fc9d6b1e0c2f08eb680e306dc0de807100d624b4422880112ae0a745f58931119624ac42d89e5156a3abc75587090f0e2ae455d83311d520ad418e80c302d21f143f285a7099218e2757c29d1d6907fe7508eaf06ee07fc6728ebb9d623ae63ac8eac9d6f1e143c1835d173200d4343896683ff0de43c7892d108a255c14e89e503fe193419887871d561e120ffc99b13c624b44228beb125e331475a86e9157636f40ff874a9d6b24b4422878506620ad4759c0c914393abe750878f125a211414e8eaf06620ad40648e949d5f3a843c7892d108a0a743c387850bc23aac75782b701921d647588eb312922f8c4b54eb3994a28a2758c6b10d3e2caa757c92d1a3e06f40fec1fd0eb237a4756ca8312923292755c95117321c5455d86b115693aa626f8ea78cd62242752c2250dc53a8e26d851c9d4325044ea8a3d194a2536524894d149d3a760758a149cfb136c4484957853a0cd406582b480c3040c4ab80611cf9388e15a8141063938666ca866b1c31365636a846f0db135f640b882f043a0c7c67cc0a9024533766338b2e968f1c343424061862201844bf8a1314aa2bac5a185c30f0e1e0c6c982590d6a2c9c652870919ba0d92030c06104de2b9a3fcc1970c7109be7188a4080c3170c493826f00c20bc45058abd194a35f2030c26f0b861e1c3c18259124e0c4471187f90bca36542c6858b00c2020c5058b470d6a))) (q (ReplayFast.packedGroup 6 0x2244368831e880b0a743b28405018a28c2202c765066e19340db897b053a0ad44008beb0ada18bc2ca85ad080918be4e1837906f60a7419b83dd00fa1fc45ba88df171e35f437b862f0c6a1e3c67b84c70d831cbc360462f93861e3451880bf0f8a19ac22086d2882b0de41bd829d066e35146f587770b2a16b472589bd108a22046228beb0c9a200415a897b036e2e3c3f487c9017a21ec3ff84050a52189c31787f30a9a033c00580ad1122000c20a8b748fe7142457344158a6a152435484150fea1f8c364878f0fe624c2202ce4b053a2fac4008337056a02f45c7897b06f20dec3b28ae713862c8c5ba850d07b20fe456984c3146202fc0238edf080a10ba725c29d066e28244f586b513f6392c29485491dc2279a725c7651212210c15a80bd0a1a0fe435f89e6937b0a744de8e4b0052009c4ba8c0f17d6153475fc84910220442725c9bd125a21746a285ad066e1ddc6f5837906f615b414e8e4b0072001401b89c30a9a1d944848911108620444008ed702261fa418f862b106a1e3c363821c9c9726f449683370eee1ba46a285ad1bd60de41bd856d1dc61f544898ebf0eca3ba42f88ce90e461f8c59a8e4b0e062c8c3718eeb922a1a0275fc5ad0b2a1ddc294854d0c4e26e475f8ae69dd315b477187d512260ddc3b28af91dcf1d7c5454e4b925a0de41bd8b8f16ea319c7254ee5971e08f475d831e9dc724b442e8d450b5a37ac1bc837b053a0cdc32688011dae06dc5c787e9063e2dd441a85f5043a1f8c3c749bd9a8a16b42ca8deb146228844c3893b0d6a28a476d85291dc226f276dc37906f63b6a75fcee116461c0c5c78ebf16e93b861fc85069dbf19344008b89836e2e2276ec4e7015e147276dc7651212210c4008b8f16ea17d47684ed987e6141a76bc29d10020ad43e480a91036048a768c92d1192207c7688b74911b302c4464ed5925a232440d88150fce20742fa8ed198a2065c31d4857804a215c58d8a551d233a44764c2ef14693a462d48d45123e211414e8337056a032451a4857804a215c7488a471d92125414e83371da21e4c5d8892c9da30a7419b8175063a21745d8c84517613b26523856d1da212544fb8961053a0cdc7698ec90f213b4e39b8b109da339fc523856d135e25844fb8ecd05c638ea767c29d123e2464422889110b20c7418d81ab0da2087402b81bb0246030c15c4ecd853a0cdc7608c431d9324b44958845183e216c4ab88011a8a0c742d88ec9102a334a760c29d066e1f9c3f6881b1d8235143bb85b10b66334c5f8c801047a2fc44204ec1853a247c48c884510b23b2418e4e91853a0cdc2d48d45123221645fa831d06361e443c98c5f04ce17dc7628e910a863b0c48f856d066e3b041718ea09d83099c422829d0c9a200415a8ec9036e13c440d889110661b4410e4e918b52351448c8bf50f2617d42fb8791066e0a7442c831b04ce0c7449188cb123e21146b3856d184e393474889d313161f9c5ba881b0246032c15c84f9034a222a748cd671c9a1e4c2fa85f70f22099c422856d053a3a4417789cf130e3b02765c0cb05713b063f38b7510363b02748cd671c9a1e4c2fb879104ce211414e864d12ae200415a81b701923a42762c5f50bee16a46a2891f188a3b1452881e112913b162b68ec50a82150c5184ec9853a255c15a8ec78186048a762c5a91a8a247c4228d67053a0cdc613894505e2270c5048b75102e3934760c12301960ae427c81b71115393627080c309f125162d48d45123e359c6138923119624645fa8c45108a0a7419b89490c9a255c40082b5138628240db80c31289215e01283771c9a215c71d4c3f8c0630fa640c6031902319a42bc3771d82392217bc98b13a61d8c1ee87ed10ae0bdc0648cf31d871d5c5214ec19d5e3ad61778eb386ee3a82757c5a91a8a247c4228377053a0cdc15a80c91d431d6450c4e91939e261c4a24e4d9c9a291c52885a90a823514748891e9c9b25b464a8e1985e238561778a30893718dc3c786350322126c1da83b90fda094440e836d027a065a64ac5a91a8a247c6228845053a0cdc15a80c9129228c24a2c10307bb17d475041038fda0f745ba4025820600944a24be18b861e0c3c38be11b2525165388a37128a32545334e0b9b7a18d264ac69f14d125164ec894519293826536872914d133763c387850e2a2e6264acca514b5258e2a087ed16ea38944b1888b1811258e06380c107bb334c1ee87c08fb317c475140258206009458c8a47156627e44b18ca5161e1ac458a4061962a1c9c5894025820601840128a53168a1f64519497f9c4a3324445c4df09c21f023ecc88b0fb22d024adc0af01e91f662a187d90eb22a343ab8afb0be2136c6e18c5e926b1ca40f38c950f21222e06482ef0a8625e450689c7053a15b46638909120e210c5fa895710020adc0db82b112b60dec1bc878d19ba25420d8c1b104611f661bb89528fa315043b28909108620044ab89111196241c5fa81b70562256c1bd83790f1a0982012c061004a040a0fec7090d01009601281fc84d7136c57e41fd83fa2952102cbfd19e507f65608a1312fe329404cce4d164d012635f8ad6804b0094024809913aa25045288e151c1107861798a148133012401282f111162af2024c025053a15b40fe8eb51d66222c2a087651212243c4838911108638043e88bf51196) (q (ReplayFast.packedGroup 6 0x17c451884ed8eb21d5c53e40079d6615b414e8337100a03d46c2891f1232211442c8bf517d6193440082b5063a0c6c62f87910f2606dc05482670bee048c40c881b0ffa20cc067821d0e5e1b4444884ed000e27fc6f84d85900a0a7419b8d450eee16542d68bf100061e4c496892b1262203c422885b11962fac32682b5063a0c6c0db80bd015214242948e0f171e1f943f48ed7112a1ff441a807700f205c40b480cf043a1bb47764c1b99122fac60d89468007351431586270be20cdc76e800310f71d5c4f740039a8a18ac31385f7066e1ddc5f885ad100a0a746c287c9000600e401b881b0246261c18e8113101e2172402c29d066e388a07ac56d053a0cdc07a8805123e24644228c4510b22fd45f5864d10020ad418e831b18be1e443c981b70152099c2fb81231032206c3fe8833019e0874368889109da001c6f88a09100f153466348058ada0a7419b8d450eee16542d68bf11c9620143c9892d125624c440788451a3e216c4658beb0c9a0ad418e831b171e1f943f481b701523b5c44a87fd106a01dc03c817102d2033c10e82d10dda2a2c2a68eec900b3514402862712ea0a3e147894681eb15b414e8337059221ec48f8919101e211442c8bf517d6193440082b5063a0c6c62f87910f2606dc05482670bee048c40c881b0ffa201c41980cf01ea0874368889109da001c6f88097012a36d4504487b8ada0a7419b8d450eee16542d68bf11c963b943c9892d125624c4407884510b6232c5f5864d056a25ec18e831b171e334c3e481b7017a02a476b8895105a1ffc03b807902e205a4067821d0dda3bb42a6887a9ddb18ec0898047099d3b966a283370c4e18ac4028edd98b224ea402cd450c4e20146c2876513853ace6078eb305c637fa75acedd019e048c15c8171036e148428e83c90f893ace14e83370eb229ec7598e239bd6247c48c884510b2388a759c9eb12aa15b414e83371d661e4c496892b108a347c60f885b05a2351418e81710b5a3b5a759c9a313d625542b68df1144138c66f58b71018937c62fa85f7053a0cdc6c2891f1232211442c8bf5056a0c7418d8791017e3a6a6c2c5f50bee0a7419b8d450eee16b45f88b8f0fd22dd44758d850f2224b4495884510b63b5c18e4d85853a0cdc39982670e5a0c6c382885d108a25ea5f8c29d17e1303e7188ae6900b0a7419b8909120e307c421885b17ea35146f5831d0f2616b42fb8ed6840700941bb8203147220145a5c75914a1237e49188cb0c6d20162b681e10c6519be402881f16ea065c3374633931624fc4e9837906f60a7419b8a150a9a1d9448489071222307c421885b17ea20446a28deb0eee193415a85ad048202fc4ad8b8f0f92334c3f4878f16ea206c41688eb0fc61cac0918705063e06e410e420390ae00941018eb50c652026294876e8d830bbc7504689817a0ae2053c0a709ce1472337c63b1b0a125c27380f10a4118ce01288571c32080a056c7e7015a1ffc00480ce8c632d2c59a462f83760ae220ac0bd0403080415c420386ee10141018529082a278c73589da882b1014101852906f20ddc1bd856d053a0cdc20a884517d6193440082b5036e02f475980c50a6e041c05f8ed50a1216546a289211232248c347885917ea232c25484410c721e3c6288b751ce21cbc6be44158ada217448f892d082a351442088490b2a189c31888110c5e14dc3198df1007200dc4d189a7021602f46b946338052009c607810a8c5f24ec1bb89870f1e15b43378c671ce1080e1bb8203098f1d644ed420386ee15b43448eb3040612a63ac899284070cdc14e8845056a02fc062864d036e25ec4008beb0ec60de41bd820312422464491868f10b22fd446584410f1e12a476b8cd3063e20b431787ec89531e3c1bc837b053a0cdc2d683dd0c6a01f45ba8dbd098e237c3608d7c88830de41bd829d066e17d43c687f116ea1f145c78d7d08821bdc33586d284070cdc14e8845056a02fc062897b100219345f5837906ee0dec6a287770b5a3b5c66987e91dbe1fb447585f504060c7c42f89330f1e1f8c3958704840721145f580c50b5a334c3f685f5105a1f2440481b7101e3b4410e88910fc61b3427283c90f1e03d449784a90c66080c0894ed58eae2b622abc55714453b46365821c8d1315b442e891f125a35142ca84151082212463d88110d123b4401e8039006e268c0888113017a18ac6b98521134d3b467398d450b5a0cdc3bb8deb0ada256c6f84e738052009c60781109be31e3c2b6866f18ce39ca337c37906f61f9c5ba881b0cdd256e1bc837706f60a742fa85f10c561f9c5ba8c59103620245c7823d063e048c4ad8df08d13261c2b684151082247c6a285ad0b2a0cdc3bb8deb125a21741bc837b1daa3b94768878f127619be6a285ad066e1ddc6f5837906f60a745c787e3047a1c0c18f812301660024005886f0d1219ba772c37906f60a7419b85e50bea2dd449d8ee4882b247c6a285ad0b2a0cdc3bb8deb125a21741bc837b053a2fac3268801056a3b8c76b81b719a602f44d1831f105a35cc10e89a70d8e33a2202c40514121aa44ff4405866e0a7420a891f108a0ad405e897b1246232c48c8bf510b224843478c451102101443d8ee98d52153451549bd87f21a1a43dc52915ce2c8c3fac50b07f226e2317c731043902b63f38b750ffe35f406780ad0152) (ReplayFast.packedGroup 6 0x31fc5868b1b00922d0c4898a350eb22a3c36885370cf11b463ab8d4f15f9126e7488b1a820f001c01281070936291c52283e906ee28e40f08b4a8937041c003802505de126c51383e91449126e08382ef144e041c17782f105c60b8400380250da2220c4c38a250b3620246a28923119624645fa837906f60dc43b883111c1e1d6424d8c489107386408342038b52376a083c007004a041c5238a450b360fa46a28377123e28e462281dd1695011e26e80c3112215e40d3804683bb291c3b2854d1429041e003829d004a0cdc0838aff03ba080c42087d510b22fd4492831d0f2615c46a2420383ba25b41018add053a0cdc3268801056a06dc05e888312322fd43c989138eae37da441caff13ee25844d7829d066e0c444868d4508f616542d287e51ae637dc577879309c624b4495889110b60c7408f87c51103199c588420395fe0a7419b859f1a8a2ec448f41dd86ee2a043ac896c820f001c012810707d23a3458483e913e626ac4ae8805040613bc5128df10f2624ac60f8d84820f0ddc44181070faa24946a2859b1c55041e441837906ee0dec14e833717d6193440082b5036e244c2cd85eb1a8a247c48c892318fe21b45fa88cb1d4238c405f8881020e12a431c809b18a22dd473887c109d20772440c5eb1c1e18dc44080ff007a14844c0c757134d251670783dd0c6e1fb40a38e1e92270ddc715488386f20dec101829d066e101c2cd8d45123e24644918845188a21b45fa88cb17d6193440082b512f606dc05e8857138628245918a310feb38c405f88810a521fd2440c5eb07ba18d45ba8b8f0f8211ac274857890af1d9435485290fea2c72203cb09080e247c6228ee90ec9101e4f989ab12ba101c3ea89130eca153451244079a8a165414e8337136a3b8a101c29d066e080c1f4895d135627cc56d85a91a8a246442c8bf506361e443c98c4304ce17dc76043e98b3617ac6a28c850f250f3e2d48d45123e24646228bf51292326c3c9420386ee044c7578dfe82d31134447805d1302003a089cc0f06f20dec14e83370b5225146a28541123e2464584897513862824422886d17ea17ac26e864d056a1e3c2bc8891036e030c023c4a1079a2dda003c00714aa3b2442b800715d62954508897d163615b414e8025066e0f3c40281691686080c42088490faa21644088925063a0c6c6a28777047a16b43e4881b015e28d420385290ac62b5c02381130222064c67c40af82e202bc091420382d22d0c14e833707d105a657586b5164e05a43ea8925122635143b28595040505a657583370d6a2c9c14e82b5017a05a46a2891f188a30443b24169866e0a7415a80bd10022bac35a8b27100a28444be85950b5a26d4284850d0fca217429483f90ffa0c743b28ad71dae02a4488817102d2033c408804702250f3e42b800714aa2c6c14e8025066e01245a183cf123e21141f4c2b512f60fa459346798eae2bf21f4c0bd15d60fa42b1888087d319e428543cf95d629540248b430ada0cdc6a28deb0eee16b437483cf108e2104424888318f620441f48703164e19fc33cc3f911010fa65758a11139625f45c787e510ea28d42038529193e158c56b80471d6a0fa41b98759151d0fa67258b7508123a6c28c867907860fa275ac17702da044a74dc4c3081210ba725c17b0bde2dd2203c595080e220656b86ab1661101e7708098879f165450889cb12fa0a743268801056a06dc3f480bd106a35cc284850d15fa14a42b183d9146a2b5c05f80471dbe139420383cf1c6a0c7c42e888118fe10bc31485189c6b05cc76b43cf84ca087476886cd079e224a024caeb053a0cdc35a8b270092247c4228c45056a1d9405e8c118a52152471a850a80931ad45938aeb1a8a165402487d512261d94101c5290a923b8456b4049866e2bac35a8b27053a0ad405e850d07f20122003c8570ada00940038a47040612545b6c9f712c226bc14e83371176247c48c884510b22fd415a831d0f221e4c621814101523b4c0ba8c1091770a7419b8d450eee11ec5f88839028a053418e88b9856a211442e4203892a0ddc540837b04061d6458b48398b6a1f2445d420395ba0a7419b86b5161e080c48f8845188a0ad43b280bd0a521afc5b6850a84072b7419b86b5161e27dc4b0829d1a8a1ddc2ca89b510ba080c0a682b50faa244c3b285290d7e3b84564420388f60a7419b85b5117222f445d881500ba200411e86f910820c7c0918009001602cc354883910dd001e42b856d053a009419b8203000e274c49f8e9b1c961e4c496892b108a307c42d8d451bd61ddc18e831b0b5a08f43f287fd104e3ad45288a1505ca392275ac2f31d69233600c88cc9d6b08f476e80cf0572069475a4edd801202a415c8eb58cf606fa725c5f1148607847254e9b927e274c14e8337100a3a6c3c9892d1256211460f885b0c9a0ad46a2831d063608e40d280a90b5a1f943f487c9104e20d440d81bf02463384759c07704393a6e402898b13a60a7419b85f70bea3acc48f8919108a21645fa82b5063a0c6c3c880a91d353ace2f88a430bea17dc402898b127e274c19b8d450eee16b431389770eca392e3ab8a5092ef0a7448489071086216c5fa864d06361e441208976800f001c17182f105de3a845184e238a52155c707893b0fca1f243fe881b1d6936d615c80a9019d23de00c88f68da3))))) (q (q (q (ReplayFast.packedGroup 6 0x2ada222c1970fce208218ac2f10f260de42a68cc7088a242448888431162232c5f689b51c1e1aec4df84a5160e30045a58b8f0b3218d423585790afa0c5463c81b70c99129625287cf0b86155477089269803319c59544a58b86153466389111196241c63d890910860bc43c9878f053a2bdc60084a50e62314c29080ff056a0adc19881bd166625fc5904c0195ee153466389111196383c3e78b4b0b860bc4663890910862fb44838c7b1c020a7449383f90a1a02f446a82b5056e16441988313036e10f43c4897f18021ba428e8b330e9a1b5a600c0e50f8213944598983879614624adc6a91655249e35a8b2091ab054c05b803084c309843e8c8d514a1098614481a905e615343b28909108617c42f585e5004a0a7418887d1148a290c1308555147e1ae452747d1835200942a682f30eca242442185eb1d1a0bcc2f2829d062209842f88e170aaa1aec3e7c6bf15a10a2673d8a5284c3170c49385070a1216342c580bd02a602dc09c83d308fe0ad4046807f066211945c387888353285435d8a2e82230a743e74025804a39fa01bc7291621009614e802502221e4c3c7837b06f200dc4e9898b148a294452084dd0b2e15045278cf70e562d2c44481a905e6346a01bc79306f20dec3c7826105de00dc4aa89eb13462b9c56d854d198e1114484891115ca210c465872b136a2d2c5c78dbd0b3218d201bc79318020a2458485ab0b4e00da130c2610da32b94158cd9b0f1d09863c987d10b2e16ac2d3895d135627cc58482f10a8235746228eda8353137470d88c9118e359c44888b109ee15e41e2846d089904462f585f70bea25744d589f3148a2b6c5848541035211146ae86d1022224441bc8b4b11961f9c7128821032e2c1c6de863c804b00941588261149e22343c7426184c2256c607497f8e121e224adc78f0b56169c75e80378192150c177879306f20dec3c7829d198e1114484891117f6210c4658bed056e383c0de81b7006e1fa403a8c670e62338c4c142618f1e09846e947cf866a3782130c78f0b563af43c9837906f61e3c1788541088a357448489111086232c5f68e0f04c21dce4df8729136d0ac62ca829d0bca17dc2fa86270562274c49f898b14a229042c68117142a0bcc66380c91212210c42d82b5066638945a5879106420c7411d82671c4a2dd2158c2b11b5e0bbc313862b01921dcc04a8a09022a313c6ae477385de17d42fb85e50b2a15b414e81a912ea270c2c681170ee61e4459d872d16ea389419987cf10011dce0d489c312ea169c2d582ef0c4e18a42fa878d1696389419988011676211c42088490516331442c881112b61d2a158ca211462273c158441b87aa12cc20d42b18c4e17d42b682f1088a3574484884317da38943b98987169506a62fa85f7006e0de4158411185e215046ae890910862fb40d440258ada0a7401281110f260dec1bc897f13a624fc4c58a5114820bcc2a08cc7019224244888a4f1086232c4ab82b50c6a0ccc6de497f8f260de41bd82ef051225544f589a315ce15346638445121224445728843119626d4705428985de1e4c1bc837b0f1e0a742a180c912c633544ba89c316761cac5a5881712fe0ccc0dd880105122104270888b10b2085418f8057024525fe4e1897505de150c06489631b7e23246b3884512fe06dc15b4cd585de150c0648963198e00dc48888cb07b904460888c9f94a2326e5278c518d42292a608c7090d0904460888dae93af1a8457049b5853a0cd466a411185de15b42a180c912c604443c882b1167615b417785430192258c48582b18192150c17785f50bee0a746638037121201cc42182b1056d258e04d8097012a18f408a880f119104461bc85f50bee235401bc0c90a860bbc14e8cc7088a24244888bfb108620445f682b7036e258c01c8037022100960128a14931f293c446c72914950096012878f1ba61f4675587d11412223470747d18f1e1f4475e490b8e522cb23e8c79306f20dec17884450da2357448489111086232c5f682610c6e18d40cb881f137e13245c74025981e3aac01287d10136025c504863d111b242c6ae40259d560094446809b012e355a46acbbb16751f462b68a310ee724ec4c381a985e21f440d440259d5622343b98024911b31146ae8a308ee728c4368c2f10eca2ef44ab4025919200947558a31088b0bc444640499b7a3a12012ceab004a00b4014897509fe0bc45ff8bec804b00944e186bb137d00961bc85f50bee1fb440e81970c7a36f45174007804a001c5398a3714ca1114531859b1c9e1b44496892b1262347c4658048888b001c0128a7313ae263c4a18a65146e15b446a89b5125a24ac4988d1f183e216c70088cb009216b42d7875914ae0a8c1bb8bb1171e334c40a882d142e0ba41688de901ce038c05781df03c60c7419087bf16ea1dcc10e866b0e6211143694bb186721ddc11e831a96970dec1bc8b748093307c3bc833114b6012450b875714c214dc31b819116961d6452b82a305d22e9a5a5c37106ee0ed41808a56936b001c53988d514ca012472b496d8546399a46ac0071c9d220e069816490131e4c1bc837b0ef21dd431a83dd067211d45c846d194c629942f58e568cf338a451b410793b2005c00d801911a901262f8875714c1001e0128007020e012224dc0ff0c6d012652a8ec914aa126c6cf8d45123e) (ReplayFast.packedGroup 6 0x247c422862b12322164490868f198a359c3c685f506f20dec5a587f1102e0c5410080c30196048c18f80490dfe0a2c10a874b11161f143168891078a13da024c29d1a8a246442c833706f6032c2fa8b4b102e17ac0618123063e0de43f38821123e21143158923119624843478441009206ac2788890862b0a7419b862b0bd62f5415a880112ae06dc061844084c316a45104057866e0a74177805b00ae268c2d480c91a8a02b65b882b480b727ac2d480c90a86258a02bc29d05de38c42f5833700ae351448f89211232211434788590c562f5415a88010cdd015e14e82ef1c621e342fa85ad0b5218a44aa862f15c9011e2a88047100a24645fa878f0ee6201449188cb106624645fa878f123e21141bc837b015a015c02d8261062a25146e9853f0da21f2c22288970c721d2426746d18e561cd459543158b52374a056c8051246232c419891917ea0a7419b891f108a1b4405680cb040102b63c7829d066e2114315837906ee0dec42383150fa1011e4028923119620cc48c8bf50f1e0a7419b891f108a18ac436885906f20dec5ea82b5100206dc3b980ad0b36011c6e9483393d616a44d240ad866e0a7442282b5106602b40658ed4815b1e3c14e8337108a18ac1bc837706f602b40618847169635f475487c0908f1cd473840ad86f20dec0564833866e0a7442282b50c560ddc41980cb1bfd20ce3c7837906f620cc4a2852b015b2b9439580ac906716b42d48e5d0e562b92402c3771a8a16a43138ae48aa30cdc14e82ef0aa2247c48c884517ea0ad43c780c91ba5154614e82ef1c620de419b8d450eee16b42d4859b12aa27ac4d18ae50dda1bfc72e87e90e5620d43c7892d1256211442d8bd51c6a25da0a3c4e50a31000e01284ad028e244c2f885f70bd60cdc14e8551106628bc31382e30006201448f8919108a347c42c82b505a20c7405480f3184602ba419c3770c4e28ba3fcc75914f918ae014802b0571189e3528e708aa317dc2f58337053a0bbc71885510c4e000c48f8919108a216415a8bd510020c7418d80bf036e048c40d883317ea1e4439687270439189e177829d1c620cdc1bb86271a8a247c4908919108a1a3c42c8beb056a2f5440080bf036e12a42f885eb10f61102313c78d053a0bbc71885f10bea179419b85950b5a189c315862918b21fe43178113134d18be5a58e5d0c5e0a2c37f8847198a1d2a3fcc11313dd19be05f81b7088115462f884158eae2bda0a3c4ad004a105433781471256307c4c18d44828f009425684150cde261c3fc878f0e561e4c1bc837b19ee009425684150cde13bc19b8763053a257448f89191246211442c886d1196260c51289a50fce2d2c457882f111215440a384448aa318e431b84cb0992154427188910af20f3422649a58136025c31c49838b3628924aec3111a8a37ac48685ad0b361bfc4ae89f31cb91fe601284ad082a28bc337c337053a0bbc718866f0ff224b4495884518fe307c15a8beb1a8a02f405f85950b5a166c6b989ab13e6269476f853709ca260c44847f9939a1fe43c749279a8a34ec31a47f5856a351405e85950a1119be58383e90aaf0ddc3e84415804a12b43fa8927125a24ac498884518fe307c42d88cb145e261c19b87770dfe35142d685951bd615b4277829d0aae361418e8e23082a14222abc3370eee1bfc6a285950b5a37ac14e866f0aae26d2337c37906ee0dec19b829d0cde26d2600c09b1b7919be2948e0f0cde24ec5c749b58a1202f410082b4828f015c14e8147027e0ae44bbc31f036e0872493ca2f0f1e1ca4515485792d23a3a3fac56d004a13bc2568337053a0bbc71887f5125a24ac4988845183e216c4658bd517d60ad44008d451b0a1ddc0db80bd017e16542d6837b06f214246b985291c1e3b5c669831f105a3b4410e88b30dda26fc57b84e51dbd1fd6012878f139a1fd43fcc7291ce11fd64e687d18eb22a22256c025000e12b452987af14791ad626d8518862b2dd43f38e2510420c52256c4ad167a1a94597467b90da2312319c6bd15a918be17789b510022e3a256c007004a1ebc55d86a5156d12962568298879f17ac5584261853a0ccc31741dd8ac63b82089cd7311aa163207ac4a50b1500960ee8a51004a385458b8a51066e0a7407a811315ce0f3c2d48d45123221645fa831d06361e44130879281eb28244e18975162e294419b829d01ea2c246e683e91a8a0dec1bc891f1232248c422886d17ea232c5ea82b5100225ec0db8b23146202f43fa41dd9cfe0774203c2f103c109861338ec483bb009419b840503ba24b44958845188a307c5ea87650eee06d433d86e904c229046d289bd149109860128405181e00940ee892b183e35142cd840683bb00941308633148a166c6a2891f188a0772319c98b127e274c2b686330f26310c2fb86b5100e285235ac805066e242460f8d450eee16b44bb4261804a10141308c0e880b16a44a48c211a89044e0898c950809098601282610bd6101e74680f589de101440284ef080a03d2130c4ef066e1ad414e8793080a101c2cd8d45123e211462282b5017a215a012ce7f004a1f420d4c59d04c10096012892d188a201c0d44025804a39fa144c1e71621098608d857a804b09843c78ebd051209843c78025131d12960c38590804b1aec01243159b7a1fe2012c02504c20c54517446b8d52)) (q (ReplayFast.packedGroup 6 0x2572440c337053a21645fa831d12ba310c0ba8ec08d8f0c6c36387908d7b168c2d28e5c8d6f246443685788ab7217c4924415823e046c06741df853a001c188896f03be294c4ea8941149e1eb420a85e50d7a14a42b0855b0aca28545208a43147e032426d85fb148a16f435b8ca51ca6292452683e30cbe13ec3fbc7d311251af651e87ad1282275414e89391cd6293451c872706ee1e444968d1f0d7a0b441728a148d7b1eb47358a391d3a3b0a20aca3d053a0c4476187ad1282275449c8a4d1496258c73181e389b629020efc96f000e10540ef8abf0bca0c443d681e30ab6159435b8201155d1ade2de87830f0e360c12c836502aa056c2c78657095603620f1c7ad062217940f182010c671d5c55742018bf62ac20f1c5bd0caa1e0c3c3815b04b20d920efc7b303be2cf410081e289db16e428442018aca18ca0f1ce6b151a2cbc1bb82e31269077e35b81e30aca32740f1855b0f660a7431286bd05de08041648377183613b42f285fb111a257c0ef892c8d7b2744511893d0bf63294512420183c6189410084ed8d7a32b2100c6710f6617942fd888d0eb222020f1c7b31cd6078c27682e30f6639ac0f184ed06ee08044968d1f1bd2079c3588b1c84031ecc73581e309da188c10045178fee181a276c6b1150508065bf87270d62259c49c8b1e83c71ecc73586230ce2078c17184ed0bf622020f1c7b30bca23ec3118973125a347c0f183771bd2079c4b5890483c725dc3d98e6b1369077e68f86710c0a180c2fd88df006a22041bb82d11bd200e428b80ed03c6077c3f88201112125ce4d289770f6639ac4b9872716fe26d24b9ca8713062dfa4afc671006a1c9c5bf88819d5a29fa35bc7b3140e25cc440855b0aca2bdc56885fb160e329435b8b2091031ecc4b98a0712722ccc14e83111cd62a241bb895f1642197c3ab8b2b15ee1cbc4408e3f0f21257e2f288fb12e6281c482441592de10544af498f8ba61e1a257c6550cb612bc06c495f8eb23a4a20ac96f000e10544c787b312be24b463f8b6d0a5215842ad8a3315d22bec26d8d0512a52db67358cfe93eb19b43e2498f931e1a9435e8acc936b1af453c49a58f6600cc38485e10f05263e3d9856512ee39ac3588b1d17c62a0a4c2c78f19ee260e3948b2892ef1ecc2b2862317b624142e98ca2882b2cf420a87b312e6281c49c8b33053a0c444408e63165525be43d8c9e9273394c2e9893892c71ec44a089d517c2277c5228a4d09c639924aec37912af1cb43c8490b8e2630a2446c09f014627d42de8656806b00cc582896f194900ce4468709006600d434246239216027c05186230cb525161fd80d89273394c721835d1b0d242e04f80a30cb123c601e80390a3d237e49c89f29173017444b48af92161e3a446cbe706be2412440c973140e136c2718ae517c22c1a43dcbbb12b62cea423c0c909f520ce2af85b91dc12016344877319a61ff62d686fd0ee91dce2d786d186761de2003c0070c511a2619c866f8dfe1dda317cc7f1ace2614751462d925a24c424dcd6718fe232c679849b1d4518a65368a370d4a29a22a8c1e71bd10bde1e9847f07fd015e46a850c800f000c0038a551d92015a04cc6a31661015e52a809914aa3a045a180570faa249417b8d44892b072434042f794aa2c6c2d48aeb0b2a2cfc24a856305ed125677082f680af295419b829d092a015c52a44f191be351202bcb3f17aa06d462682f6800f000c0038b4500ae12b63d78ac0892b0c5457544418fba1f9218ac04914690bde35e8ad6840319ac3e2405780063a0a023c3f9006f155428340258b861422001c003000e00940238b19148e2c5402b820105ee00dc3c842f795ba0cdc4fb8961053a24b44958845183e216c6a28777063a0c6c5d8859f0b6216cc37486fb0f921fa4587828b903620d434081b50572030c2798123112201dc130c1ab1da1080624a820109de2db42b68912842b0a742ca85711ae60c7405e88b8840313bc19b89f712c226bc14e8793125a24ac60f885b1a8a1ddc5d8831d06361bf40a2883919a6047c2b98891035622043df4057804a000c1bb8e3a808f1ebc5594003804a12b419b8003008e29042d48d45123e24644918d67108a2fd44658057131e1e4202bc29d06f60ddc1bc8a150192150c17b82b4808f000c2568025008e293c1f4805702cf22343c8405b983e213a02bca45127e274c19b829d125a24ac4228c1f10b635146f58777063a0c6c5d885950b5a1ba437686fb022e084c3f287c90fd22934413881b106a1b8c2c68591096e015c0918009015206fc15c405782ce01dc310821d1ae606943444047800600941bb8e48800712b40128003008e0fa419b805700b617dc2fa82010b52351448c8bf50f22261c4e7829d1232216418d8267063a247c422862b00fa1f9c5ba883510363b3c270888b024606dc765420180ae288202dc337053a1e4c496892b1262211460f885b119618ac6a28deb0eee0c745d888330b5a16a437487e515ca1ff437d8adf0d0206d46da405787d20cdc14e80570f26016c2d4804916e2351202dc2ef00b60a7471883e912aa268c6f8405785de016c14e8e31066e24b44958845183e216c315804917aa20046a28777063a0c6c57281b70b5a1bb43f48ed7106a3aca024c2ef11e1011e023805704c228844e789870bd628bc14e83371a8a) (q (ReplayFast.packedGroup 6 0x3bc16841bb83762e22204c60308121462651c7270f21212635080228853136c29880c911be0ad4420884918f620442144c9f89ba14c466585fb1a052f6e4538c7f183e22c449689678ef20cc4629401180222f6c4b34c95815a1dda398c7310fd9322e1bf82d102f21e4a337c33d0cdd039e1bf80e705a131e63b28d0b0a3d31662e1850c98a717ac3c9857b06e2045c1944c4f86861f244324c318a5e1d92614c65d1a65308e2d88774880b0b9c202444b8782112a610c0ef0a390d063e488650681306e2058d8a981f21bc4834bfd86f6378a10ac2f304292fc62978cf288e711c42398cfc97c7053c0a58cf2977b1cac2fa878e97771c8c3cb41758c0605d20bdc17b0a3d2e762f38d2696e30cdc1d74b6d83e20e2c16f4b1f86fa379c3c84673983e1dd45fd88b30ce613da331c18d030e0caa330c6610cc61efa4c5c98b004526d644988991b152696351802293171a64468498389b614c40648cfb1a0925ae26d8cc10fae34a2252c437094a10ea00ac6990045004e69387cd118d00460098011002a008c34c896a92e721bc48c496f8a56136c6828ba31991258e25a859092bf154c28449418e1a1c2c034493f86c20d8c034493d8f0a1e0c3408163191524d63558ad6926704742e187870f060d4c1aa848d00d1249645988a691f7137447cc597199122063528a54908f136c29888468d831b0456b8ac116620c2c3558a548d83220459386c107b21d64547829b16621d5c57e82e107f22bac26d8ac1061628d452a80eb0a6203240f382d319de13ea475c91f0eed237e26d853101922ff427d4881910239521e8c3d1083d22fe3528b3e91771a6459f488d8a62332a400cb9d109d1b063b58a350d821d5c57e8759151e03ac14d8b3105c22004420884d05a6079c52a888186162b0243dc329065e092c1b748018eb22a3c14d82e1056e06d43418ac1164e0c2c0de8a548fa30ca4125832e8d8f1a6459846c1817a03242858aea8c4f0ca4196827b1bd9181e0e8870d0e160afc161815f00d115d64fc8019002e23e22abc33d0e061dda28dc663053e22ca0bdc03d171e05ea167c84d10de0b44167866701c6039c5bc40f7830603da0bdc4a302f62dd2134c2d104d20b4a05fc0bf05420ad220ac5090a16058c61844138bfe319a145c54f0a762be20efc5ff0f1d06de2fd8af082cf13742bd4049800e077c0028a4f036e01240b3893f13a60cdc14e892d1256211460f885b1a8a1ddc344831b063a167c2d885b30dd21bec3e487e90516292210ac5470192331c5de82b4835714bc7514049931624fc4e98625042a29440d580491256059a1e5c1a5047208720d5ca41131624fc4e98337053a1e4c496892b108a31fc60f885b1a8a1ddc344831b063a16540a286fd0df620e43e487e90fca15cc08f87ff105222440d581bf0f8a2f5415c83cb017a10546b98101021214845214215927e274c312821502cd099e11c81be842b0cdc14e892d1256211460f885b1a8a1ddc344831b063a1bf437d81450f921fa441c87ff105215cc44881ab037e0acc15c82f3082906de1bb8a390eb2327a0bac72b0812343203ac2b91d8e0c7a039c1a7037d00160ef800710f601cc1338413000a0b8c3604049866e0a7460f885b1a8a1ddc344888d063a1bf40a28838800b155c10a8575066e0a7403a81b7042a15d40028841009100166a285b30d1216c43f48835066e1ddc376859f053a21645fa888106362574002821c809308546a285b30d1215d42d887c9117e0cdc2cf8075053a189402482b509e613d40ba8ed70a36181c18e803d0072217463f851e82eb05d40bc831d10ba347c1688ea080eb01e403a807b0bfe3b3210ac5750aae08522bac29d0eb2306a2abc6a513fd12a60da8d4c842b0cdc14e86250aae08540dbc91f1232211468f885917ea2f54400831b063a25743c881b702ea1c9c10e883500fa00e416884a8842b0cdc6a288bb0bf622344d18215134d155e2ff8c43190a22ea209c62704cf01cc4df8971140a155c2098561145e2b941778266882728144b889bf0aea1f44133c337053a1b1c48f8919108a21645fa8bd5056a200418d831d0f22310c0db80c302ea099c3f8807d0f8a20d420946c7866e0a746a287770b6216cc5f887e9171e23ac363870512f6210442c8bf506360c743c88c4302ea099c5ba46c7853a1b1c4228ea9056a030c76f46c790ba24b436345758aea0bbc517457595ca28144b889bf066e0a7431288df123e2464422885917ea2f5415a880106360c743c88c43036e02f4054817504ce1fc403e87c509da20d4583821d0aea3a9a46fcae5140a25c419b8d45117617ec10a8af68c5700a40138c8917d63afc49d4073866e0a7446f89250f2624b44958845183e216c3158d450eee1a2418d831d0dfa1bb40a2893311f601ca499c06b00da01bc2638be31d1d01ce422829d066e0ad40548bd5036e05143158d1f0fd220d410e807700e6098c76b8edf1bd215cc44886671ce1249646f862786ee189a47dc2ef1d29237e19b829d0c4a26fc4b88a050aae1e4c496892b183e216c6a2877717620c6c18e88df0fa30b8c3e848df828a11ec3f488eb0fca211419b829d12f62f5415a8705036e02a436587c51c263aa441c488d8c0217fc19b829d1a8a1a242b885a30b4a0c745c7885f16ea24cc4ae451b866e0a747668ed70a36) (ReplayFast.packedGroup 6 0x17c4f6809313f214ac26d85a919d627f43aa8a01142627663948ebd19d1126e48f849b1245275669283038606017c4f6809313f216a467589fd0a82356448f8d67188a345c4ea80bd09fe0f6434182bd13b127561708ceb13fa0b0c0e889d505ea2742181cccd13ca017c4f6809313f216a43ba8d190106020403f810700be27b418189dd05ca2742181c2e10106020403f81070606275417789d08607352c5098a0712322fd448f88451ace024c4fc85a90142027c1818a01036a1ca43c8837113a20ec40648cc906621d4415c4d198106020403f81071a32282a666cd5f00be27b404989f9199a3b1e2a189d09abf359c48f8d5980be27b404987d913f13336041808100fe041c02f89ed012627e42d48d5919991a463488ce89ab3349402f89ed012627e46a4c5410b522dca683c3371929028e06482e50569017e02f8a0b1a0e027604080a1013a352410780a30eb207e26a4c30b13c9017e04989f9010201fc02f80831a92041c4e8854d198e35644848907183e2fd46e38e2f1abe00c446a87771a6e0cc44f089e517560ca42f2837107121e4c5094d5f9402024c67589fd0106020403f8d49020e27446ac850d07f21d8c2848d5f0ad53a762fa8c669a9333ac4fe8a011a92024c4fc89d10a9a33ac4fe8d0703a23a7428182c3058a0b84755c331075d3a7667589fd16c2341a6acc09313f23564749c91f1ac331144034d598b2a1dd269bc3370eed34560e88d11860a0afa683c9d5140233ac4fe86a90d56282c5f489e883af06bc0eb4ce7845e1b8a66fc7a718d1330e14d82d28dbb0a6c36e4cab87760d2c67347d98b521dd2311c5f109b616a43118518835b14ac3ec40a38142027410881ad041d024e04989ed195627a40518a0b17d23562051c0a3012627b465589e90abe027421d8a07012627b465589e907f234da65fc29b056932f627185fb198132ae74e89e50f6632fa4cac5a50b462e3a49bc3f31329229600e813882ef1e4c0bb851c8f9b19bc5c846238f9a229a2b4c5b30ef10a962d883e109ed024e4528a13195627446b0853101260a945058cbd0ec90a964528a131956188c6b084db13a214c47558a0f0146027c2f085650cae27a42f28e93054a229c66142a589b614c45fd8c1f09ee1dd41ec83e30dd2341a049ccab0146027c68a85e50cae17847558a0f195622945098909183e34542f280a3013e195c2ca875d13ba358426d8bfb13a214c427b890718f6344428f83bf09f2031c311851109de024c49b856908421de43ba84790486017466f8877054a34e633983e69a2303ac6884d15920e31ec4528a131ac2136c4e885311a2922965038d391ac232ac31184db13a214c4051809f0bc2159432b89e90bca2292762c759073932ae6988cab14151cb63968ec386fa1e42760c0e90c0a147261fcc7b17ea30fa75fc7370f213af6496892b1ace307c27b8eb58eea3ace1ec8c909d5f318c67c4b7396e61d92756c0db058927664e882e105e60bd44ec89d503a20afa755ce9d0f5a3a52753c4610b153a8602581149d3b3a5431185651ac627a271ec4dd1c793a6e09b832c9d2b34c450548b99172133a749c08100fe020c2d4859f13f218347174d6b8b521bb46b54e918b3e1dd2747c5a91aa93a3609b85909d0b22cc4278ba69d03138c71f8d7c9cff0df439687969cf710e41e8843a87e31c2c1f886e109760f5a733c3831cca054c5c04e6585f20b02156c4f9055a1d9272bc22f0dc92e4e16182bf02be2e4a72ac2bf069f0d341a780689ca70b0c15f86810d06057c2468b9384b201a2303ca010c0e1a024abc6db04ae2e4c38c425f84be255a727c7750ef21bf419d8cd29c970ca41978163049601a2724c8ab1261390e247816300d113ae27484ea9c6b2e1c1b187869c63143433e82c491ff277400c8017003623fa714c05d11da1c124b1c9630b19234e4e880190036005c4694c29853630a2712c4c90b4e37c2711c15f006124ce3518a6c8aa32bcc2a88a96828f0efc0a34011802224ca49fc011127d242e008890a928300444a04e1f8022390a4efc01113bd181e0088606927b004449e4415802210526c9c0111b2533760088cdc8633004418c4ca1802232825f0c01117c1386e0088e52884700442114dc180223702043c011010d0216008808480830044020408980220222022c011008936260088d889b0f00446c3471980221c626bfc0111afd1c7e008871e994b0044652490580222412602c01118092e660088b98978b00445e24069802201a25cac01117292e1e0088b86972f00445cb4e1982c6055c19543ff891a0ffa70bc5fb0f1d385623f84629c2709241184e0b82ba068a09dc157027537fe16082c50612075a49cc011127137c62f886349bdb147c251851c99a31474668810e92731ec449c4de385fe0b7a0c1c18301f137862fd8cf69bb7102c27185e70a3136fe3018c669b7b0dc43c94da589c636926dac72f0f2136962fd851c9b371c8c3714d858aca1dba6bec5fb0f2535ce27185e70a3935762b284369aaf136c28f4d3b8cce19a43e24d1b8b16343625e86e082df05b40b78792854f0a9c27088b29a171ba41d74cd18322334216ac92d01d6347c16a4d0386a20b1267fc5311a0933ee2cf877899f313742cf84f899df0e641934ce3845a0cba66ac827037d332e141839c995b08b41cc832e9713)))) (q (q (ReplayFast.packedGroup 6 0xc2791c383065123be00b801b11dd3c8641387e49e3f118476349038036005c00c89029e3b1aec5254f1b8b2a3aea78cc06907f6141a78bcc1f1b8d3c5612781f69e27072c1614e138c1e384a31ccc5d0c713c4626d8d329e1f09cc0fb4e19891e1ebc70c83b702ba01a4786c24d064d3866247825300d2386413881f69e170c2c1d983b5052e057403447318e661cc2784c547198d3c1e2cf857e9e0b0d641ab80689e0716342c5812f08b201a26f7c3531bdd3c0650e82ed14ed3bfe1ad82bf0f0a31a412b848f0e353bf60e286829df71ebc4ef499583860afa35ec6fb0ee9154653e85511485077e4848907183e2fd44ae89950d7a1cac0ef46bd86f61a2435e87ed1c9d26564838bf512ba242460f86890f26310c30087ed16ea26547274ef98d422bda77bc22b00313bd657b8ef38d422bca778c59b18a53bbe1a4834700d13bb63c48ee986aa0d4c0344ee58f0e1e0c1aa890a8887110c5c849c9811a2722721c3531b1131360e28c4c80bf017c7214e4b80be392a5c9c05f1725395602f8e549ca7017c729493980be24e2008c05f002124fe02f893e9217017c485403580be00d24a0c05f1281387e02f8e1e93bf017c4ef403380be00ca49ec05f1279105602f84149b27017c6c94cdd80be337208ec05f02390c6602f83189943017c6504be180be2f8270dc05f1c35108e02f84229b83017c6e0401980be006200bc05f002d006e02f801a9b13017c6c44d8780be361a38cc05f0e311c7e02f871e994b017c652490580be2412602c05f18092e6602f8b9897a3017c5e84bc580be2f12026c05f0099013e02f804e80d3017c0344b9580be2e525c3c05f170d2e5e02f8b969dc7090c1a0413b865a0c9c0c2813a981f136c6078c3096f3137c2708b789dbf017c2e285c100d104663f281190fe13b7602f893f0f0a095c16248f780be006c47b4d7180be186c30e8d709db7017c6c4871c9daf017c0e88c330d0612345c94ed58d422cc2144c28915010d3e02f834e919b017c00d88cc9da71a8455b4ed1950a2a2c767c6a1151137d60c68df48b97017c2e585cf00d13b362998cc09d9717042c84ec98e122d32763c6e50dc209f41184e998d322a7274ac6a91475230602f8019002e006c4604e5b84f608c271ac05f1c6a1e0a719c1610581284e02f87af063124ce185875514da29cc53487290eae29844998a5d0ede1ecc3d78e3314ca29c434c8a671c6e297c2958a129c6f017c1fc8ee10cfe1a0c4d4848f04ae01a2719c7b319d22992259c4b307aa118a22ec02108ba08ca709c05f08b201a42df81290b1937c60e28d7a9aff195432b855901b135963768a6a9ac704bc1964d5f85da295a39cc18d0e7122e63508a688e07062405d43e58b5217c444e852b09b624b449589311ace31fc60f88cb19fa33cc28c87750ef237c41f2814b081e1c0c45c4d5992562dfa6a5c37705460b5a698c69914d934b6227863699d733ac5334d1986ee345e459892b0f3133b66768a7292af017c2308459025e04dc0348957010d33b671b8a6a8e73182c08344a197ea21b43c9878f0af209b4250873899d7297434e8a6899a30a8c5b649e993d2299a655ca590546295a5f4c48108c92f3e26d8b6d92e61dd2507caa3153a1a6454f4a0b8b26162c0ab813893fb018c2f149f98d3a1a6456849f194da29a44f6c6a314b927a6536869914d127966d48ae08407080c56e859f15fd26764ce89e1963a2c844eec6a3159526764ce8b2b13a31a74568499d8d321abc56644ab895611f414c4983964a23f63fd8b2e91470a6c26d80eb019214c41728ba7109e214c5fd8811113213e42ca8cd0900320045d347fb8d322cf23a0c05f0032006c00b88fc8e7f1a7c52946c1959a1abc59546b18d62292a317c74d0ff5178626d8e32800b07ec00240498f160122001c2ab0005111614d84448bbb017c0a980688bb31cfc047874089b3176403285dc800b1e2c002444f8a6218ba024c2ab0091000e3c5800287e3113c1f8444585ca260a1e6c097088909e61e68e5a84c312f46b241b185fe2db20c1c7550d8103de11e8260817309e40d8409f835e384a04ec0b901ed024e02f8019002e006c468408380be2672040c0b9030501fe5e7805f9a62282c041808100fe1364083805f13a20b94676405f8106020403f84d9020e33ac4fe8d6313d234c45058be913da279404989f9013e0c044ee89d10536150c064809d141e017c2d486e90d0219fc0da83d91d3234aa04ecd311416279404e85e10f5e02844f0875509b2024c00340a186961e1a04fcd3114162794050809f1a32228c50787af1955228e041808100fe136408389dd053633ac4fe8d6313d21d5c4f88be913da017c68b86e911461a043ea8d2c9a3334c43ac8a0a813b34c404e8a0a9a2713fc0da83d90d0d2e361fc850c89b333ac4fe8d6313d23a544f2875713e213645078d17113631ec5f489ed1a322e3426d8d1313a12e3674a875713e2024c4fc85f1171934f61bb8de89a4b16a46c04d1780be1ba46b189e919d627f433f8d1707f227b268ccd6313d233ac4fe809313f234645058be91d8e27b268cc0931a79345e67589fd012627e402f85a90dd22ecc6c04ccd803a072c6bf4a138b52136c75e4a078bd6166c31a4a018be233da4eac52117ca317a181c01f0271017e02f83031415017e50389d513e2) (q (ReplayFast.packedGroup 6 0xcaa650c7af19412efe1a98bbea113422459e508f860e0afa846c60b0c1e006a845ca810b5229ea844cad50d5e2c92843cae515ee2a242228a2ea10b0d141839083864e09c41d94545a1062b142a28a22a10714b42988a1e99b729ec66d8a20a1030d3c1935037868e087c81b507f89b6330283ec2eb147941ee07a8d1b2016006a83cca6d162a2bdc5729067151241de4b78a2e850b0a541425075950e2bd42228a2c850b07b4142507389b6398a838cfe70f1d41be14d8214a0db162c2c6847f025e01a2835c223036541a67f38d3e926b2cc449a8a549103220459f4d518dda35446ee5067a09a2b92832c22f065d418e09a860f0b1d3dee7bd8018a0c30d14756505f9cae022482ec6e120161d124e0c08f1381416e0248a66a0b332ac5079057809229b45348a37142e295c0f3872905d20ddc6918b7ea0ab3fc479987ef20a702347b44d35a016346c69a50518d462b227c4ce6f158a3e2456c504fa01a2b82808d01115f5413659e85a9162940368068b2ea0972fec67e50498ef2411e7e08a909fc71dd47f18ab8a08b18242c5504399ca1e3a29cc0eb12d90a2e29c828b0a7a2b121d3c2c3074e0b12688cf051a2140e660a903915414106551804914d935966b28a6ca07f3d4c800503d954e2a6c2d48a949e933d245a1426b84d62baa81dd0030f1d40e667b8aa29a37117c68d50378526096a686c45f1a1940d654d85f1152d0db617d82be84a309441b65033938a162a818c45f0c16162a817c31b205b05cc091502b95e63414515502995ea341451650278d4a2852812cad1145e2a247a68d8aa0472b745778a651056289a7e2cda315f22b9c2988a309b473f146d15021863e0c74132821ca03f2a5c8088d449bfb05546fe501d8dda2dc280dca7919822a1280cc2a31a65405e5708ad915ba3b34561501581a23e9a809ce0f13ed404657785a915b1403e1518a8a808302d4020500d8b522c424f2c9e515bd402e370827d0dc9402617382f31431401e54e8b7f1505401649589cca00740043948a89139a2a8a800ca9f139a2a1200ac0170126006400a4fff83da06ca7fecafb15d229c44158a3284431cf411086e29ff71bec69b4ff9839a0afa7fbca830d322a227fac29507653fce19b831e9fdf04a40998fef00d13fc62c581870b213fbe7528084995735d46554fed86ee29ea0c3c1871ed114e65118539143d3fae58b8a310a862b9a7f4caa706ee2a327f3cfe70e521c9c5944fe796561cbc5994fe5860e0b0225fc60b097d3f8e3768aba9fc32a0c1738a669f7b089c3724527873a06347de409d813a149a7efcafb14e22a347eec6dd14653f6e7b782270dc61b9422f87449fb31b947ebc3250b253f5654386ed15113f4e7d18afc9fa3160c37084bd0e893f3e5528d4514dd32963d78ca4862b295418a8a729f9b16fc0344f999f9a3e643ba4fcd9a8a3f2e5368d5514d53f260b0816305893efe0468fbe8cb30e841d186589f8f2a54575804914bd3f162a3852f14453f0e3d38ca49f830cdc52d4fbf811e0e7a7dec08d030a1fbc2c941ff83fe2c727ddc34f05891b1e3638b3e9eff2a9459a8b4116763dfc5374fb995ae1a9c5984fb79f623eca7dac7790b522b8c6ee8ae49f672cfc52a86a516613ec63148049153e28ec3528aa28ab70a742ad4f6d954a2d0c7b68a509f5f11fc1e983fc9f5b2cbc7d5cb411f531a8459e4fa79e0a0b127d2caa7168a01245384fa3952e01245304fa18a5a356a7cfc6a316753e7606880ba9f3739cc49d4f9995421bb45514f9796721bb459f4f9595562adc3518aba9f272a4c54f86a315453e460038aa897db2fb44a54f8f8fde0f4c0444f8d951e0b9c5394f8b802e008a7c4c53f15dd262e4c588ce9ed302dc7b44d6b96922b9c5a08af909b635aa379c6f30eed3e1e5938ad70d3a2cc27c2cb3b1f072cb47c0c6a315a53dfe3768d369eef1bcc7bb8b249efb09fc7bdc22903653de61cc839b00313dde59b86eb16793dd659386ad167d3dce56f8ae10d3e29027b8c7930f223d443948f529edf0a0c13d86e29edb00145374f6b800e283a7b4c15302712d565aa8ad315f214cc58b4f67853a31d27b2c1b30eba010a7b1cae509b62bda7b0cae30cca2b82144c289148d3d7e60287889ebb3c147adc2f9057d3d6654b84db1529391e7238ade932b0c244ca4f4f95aa3d3c59e4f5786120afa39fcb250e7e2cba7aacb4515f617c458c4f439e862bc27a9cb110be22bca363c6c7164d3d4659f8af70be22c527a7c6a3165d3d36595840b15a135de56b8099167d35b66b68d769e972c6c575852b15f935ae59d8b3515ce35ac58b4f4995f217c458b4f47852e096a7a2c7890f060d2c3dd4f438be22c3a723c5a9161d39167238e45144214dc56e4e4795de391c56c4f418eea2ab42d48ab29d1704bc0af832c859f0b3c437837d1d153cfe0f38cda9e7b0e240414015802a233a6b1c34f1ac53cee13f839c9e732cbc2cf8b02931f0dcc1ba8b74858f074418282c6920b1ec44c7890491df00644774f37852a0e2c1dc4f3597320d742e485bd007e0e0c09a81a3076d3cce4b187ef0b213cc62868507017a14a460582b49e5f33f427b84dd15d93cb6045808d0e853cae27185e70a6a1462143c1c51795046e08d82868ab70cdc69b855b06393ca640a812097df2fbc793c78706be242a792c50b1352) (ReplayFast.packedGroup 6 0x32ec496892b0b6616c460f885b232719bc69b8cd3102a20b48c94c7598ea24aa8cacaab0d5628f28c5c6a315a9416e74f8afc9ca33ebc33f41798816136c4228c7f11220ae483f851f0cce19a406181791ca12f2e0e58bcaa0b33ebc6b4d00b153b027c37249dd8d4a28ea4c6cd69209125ee448866515711af64c187570d791b0634f8a4e8d7b1af48c286c1163a2c8454e89dd16421ecc2b287550ede2c9c183830b20b51b06507897b0d7a46144c686c091bf0a8c19b82e511bd26363d985650eaa1dbc5988301060e0c2c82c497b8d7a46143d9897b06021dbc2b289f892f727e432e86bd230a1ecc2b2876f05c20c1c1858cab0eaa462c8b28753131a1f544bd8a4ea327347c1518d9911220c6c05780f703d6352a8c8cca915ed26d61358ad715fa28d4547840b1369463e1728a1c8d7b1d5435e5185a30a2ada8c6c6af143d462e34c8f62a2ff45fc55a5185957640fe34c8ab48d7b2e7c8c28b2f0d7a24645fa903e8bc32cc44b48af31ea614ac26d8bcf0a320f742f0503f8eae2cc43ac903ea3132d1457d8f552215461e34c8b26a30b1d5c8c287fb8ff62c928c2d14d229e369c7228f430eb236a27a1c5a922be2bc45148f430c5a33a28c1c6f51255460605b815301b52ede3a88bb7058145fe34e8aaaa2fb136c5574e3386b238ca8bdcae9152a2bac65d8a7aa2f3274459551778b8e2e6449f82570f0945d60aa858ca2e733748a0893ea2e333c42de8c051782162a8b7c3bb1f7e05fc03f516d8fee13da892c7ad0b7a33c43c1893f090644928b5cca10f5e0c1c1ad8c69173245a612b82be948f2c3c34f8a46a2cf0b8c1778a18a2cb32ac52c905714e526368a69059164e29545478a7305c626328b1d041167d27464e88b20a0b71a6482d5161967a1ca45a2515f96421ca45935123a24628ca8aec48f0e41456e7f38725167145662dc85610a0d3e2e00c8f8aa2af03f405d51558d462b5a8a9c45922a316ec2c548cf802e233a8a7c8bb164d453674c8aa29b531e2c8798da90d3225c45028b151ea2453454449b5854626d2641c40b190545361f289cc83c7078c5214fed9fda2a528a5cae30e5e2baa8a4c5bb08a2162a8a3cad50d56294a8a2cac30d5629028a1c24f04aa0eda8a0c7130b8e1e0a796cf2d222544fe17482d284b7073c12d43198f4e0c6289ec391072623da5e7c5a9179d39f673e8af8a2772e643be81d30d0930de2868d9b121630dc3c4513992161e24342825506c944de6078aaea26b055403447a58b7a1e946c95133950229ec52b8cc914310f7e1ef8a669f3319746074f1b8d76293263ac29d183e216c7cc8f1b18e912ee25d84b707ae0222898ca9f15462a843768c0ca25f3f342c647a98e761ea2896cfcd1c26162a895c66707cd432680f8a609e3f118475390c91e3d44a60e78b46981b199460650a98b8a3b7c4a08b4704921b8a48bc45f122d2e56854877486d7117c4c4424b972a092c1b546bd96562c7482786bca23b3d8c88e8a88974311645d05127852e0ec2892c48f0b15448e5748afb111a29c2849c39b214602126f4ca95212637a453d45518aa2290c1758a7c99b72b848498cdaa243041c19b88c0a23f07a43df511d854622ca467c0190036233a88dc29b1e6142862c290a0a2330e646e08086a22f3f043bb51158b1a3da4286507b88c241ea6cdc0631b35444e1c9861d0f4144467f8850ca21f2e1c2e4910d972e1e1a885c4db1cbd442628491070a0d1f7e3ef8876a20f235479951058a9a151c56e510394b20bcc50d5101844e3a6a87fcb990efa0a5c1d94e5f8dea397a87ec137011138160978e051ac543ee3d88cf0a1f31b7c0d950f7817a3b7287ac1cd00d116de02e88bd0b6d33661738cd882b705640ad82c08ca316ec2698650a1e71a6457b50f185fe0e0c16f50ef84f60ca2876c21f064d15d600d8574a1d73bbc1c283b6a1d3026c04b863ca1cf0e0c872ceef21ad0d361a68ff89e3f008478f50e385ce2992870c461122d1c0e8518703002d437e6b184590dc9358e6b180689caf395c6dc84591ddd07d60fa82dea1bb3b7c78150db869e435a466c0171199436649f8788a1af0ca4193812f21ad399e78283831cce0c9c86bc22700d115a65cc8f028a2b0cfc2b441d78492075a208c49f08950f2625185150792104286ac4591ebd434e06a850ca1a343440e98b9912fd434612a8709039624fc22c8ec6a19f2a8c5bf8a88a19b183c2c650cb8b6616c466950c98b26055c4a050c79faa0bac52786ed14993a5674a8a9e976b210c60f8d3717aa1ba45da50aba16e3b7c02b4d9b81ae42aa42ec85d125a0c6c3c882131b35431619b829d0635430e17882f5142d430651d82eb14e942fe19b8cbaa17b3bbc79150bb9fce1e4285cc3471e1942de76f858ca16b006411950b386a62e62858cc6d03a62e62857c46107ae1b8425d905ca15b321c3c850ab9dbe1432854d0a50da5429e2c6858b025e115403450a58b2a10f42c550a3826e2eac3e883290b263b7c7e681630902178a5becb7d0111194e1a38dcb20d50eb632883ad0ca523de00b88f69b9f3dbc6e74fcd8b763f32850c7d11dbd116e22d801a93fb019c4fe509f86520cb413d8232a13b09541b74929860e24a284dc01b026a164a84ccc491581425e3528a46a12b0d3c75650939482079c53d50819f76092484050919dde))) (q (ReplayFast.packedGroup 6 0x3262145c76305151176047845c889711b422540338f6200ca1e9c3d31c29017e12c805e92e70a742d489731a8944de26d8cc90c6a18f42f98196a25f030455e51258d4a294288fcfa9165d442e34d8ab4a1ef17c46dd505981524082815c9732091081689b8abc818303048158757040940ae3d68d938b7a364a7e0c9f915953ede3578b1c9f631c2433f90590d01081606082051f6e3f747d8875514262aec3ac8a911c8a42647e08f7115c22bcc7a98a85125a136c63f902a9f832ab465487291b2e24b463f8a1d1f8229da82dc69915053ede7d880c1040a416c415ca1315223394384867f07b2284c3ac8aad1c8a365c4968aaf1ace31fc7db882b1439416e06082051426461281fcab3155e17c48854fdd8e1243443404fb18eaa03041028a1315810d9634c8aca840b1d5c3ac80c106ca1eb43aa82051f622aa2102c0c106ca1ebc557875501820d943d687af21322b047b8892d18fe2ab426d8fdd05463f041028a2a9fbb1ebc53b4fc181d606b45594fb794ca285c52b80eb035939867228f6315ee28bc7a88e609f63391454d8a971eb22a8c50d8a75154217c46e18a009ee740ac5424ebb83a61a02729d03f156d37160e78680917722ec5984d2d8f5e46121b2c0c106ca1d6469643658b7a4494678878304b245c48ba83649a5b03046c980c10b8e1724696890b127934b60608b990b8e16543aa8d2d22ee24fc7ab916b0eae391455b914d1ee62aec8ad91a109b6461c6cb892d1ace43dc27c4d2d8eaa03048c28fb71732328412982570b8e301418590ff22de082a523ca471621348634c8a289893371456c40c18eae030235ecd2112d9043e3518a9281831af4624810f060e03043d9876f0aca34b478285bb0b163ebc241867e9a5b0afc16081d3230244ba4a9d14515c103063aa80c1165e2bec5a28f5522c21e3c4968c7f12a62ba426d8b190a561fe66828a3281831af4087875501822bcc8088af715fa1fe463ac729152e2dfc4958c1f0eea1ba4619919e81831d6406086bd13d6139a060c7590181139e3aa84e715d50db60e8836c89cf2b643ac84e69837072c72949eb89b639144f58a9f15362a8c53a8a1b0be21ca46e1878e93d7391426d89eb16222a147a9902b17ca323a4f5ce4513d61ca48d1892d1262232c60d82a314322a0484585f11a59306e4968c7f1a3e136c4488ebd2006422c513837701d6147c16bc69505ad27ae8018b1489cf2a54570895513d62b7453d8ae51fda323c2f882a3125a24ac68f8c7f183e139c40249dd8d4a2902273c9a312aa39145108db101d6341420682d709ce447a060c6bd1892043c183875516622aa458d826b15d63d2c59f8a8f018228d24bed155166103061518a11139625f407580c1109e3b5c52a81e7227d03062d48bfb183e22cc67988050cce19a406087be821f1d6408749b5853a136c6a28ebd123e3dc46748dbf1ace22444b089af13ee2d2c72686670cd21f0249dd04f145610a66a28c6311190816513919b1459043e62486bd0ada32ac75d8625021e2a9c4bc8a0d15d22bec5388a8d146614c417280eb0eaa2d147f4896d1002213c199833517f622347fe84770b6d043e655810f15e62b6454b8af714fa2984511833701920b9415a884117ea1d5482d410f8f661d540878205153e2a8c3518a930aca1dbc18589dc840b203426d820514d229cc52b8a1722ca38244998b7f0aca24b452e8c7f1835081640687b3195615b419b82052326415c185876f0aca10a48d648df8d4629e2214c33709b60ddc4008a2b139e24ec8bd4205866e1ecc54788df146a0f6429880c905ca03ac33f8205085225042ca8ad7033e159432a480d95c22bac52f8a7b15ca3fb451087290dba34843c8410f8eaa1ecc65586710ada26d454f8a951eb22aa452c8a751542286c3f0853101920b940758fc11f62452c406810f06620c2c1b88191076926d63aa8cab1fba136c4da8c7514d2295c5358377229531d67f387b319560cdc8c9905706161dbc2b28c75235b29e43518e7098eb0ddc63a8b7ea3272a248c98a2e936b1ecc7d989b523570c2c6c24fdd9fba2baa8c9c377100303241728800a2971cbc3f0892b0f213f766558ae112aa27ac4d18a5f14f63fb4571914b14420cdc36e82e5109e347c421885b0fc224b405f8bd5218a13943cc81a50432180c3028b769d773aec5538b1915f629c45468755168a323c7f4892d1a3e3f7285fc6a514a53aee35e87551d762a5454d8a9720062aa275dc7551d762bcc8088af714fa298457e8729217d3aee35e87551d762b84588900316613aee35e87550ada46a475d84db200625844fb8a81162a29948bdc72906ee1e44495885b183e24b419b8cbb0b6616c48c950038a56136c2d485f11d7a400c6744ebb95ba297c53d8ae5066e323c394917b1256165442d8ebb1b3146a658d8aeb14e616a46a291a7923e359c8d2c88d1469468e6748b7f150146865798af7233f1a94521519d942a28bc3528a2a91bf2bac5398a8f11be28d28cdc5f11cc5312655f86bd18922adc55d913123331a9451e51978d4a28e2898c3091dad26d65988b390cca26d2367c0c90a62359c422882b0d9e0aea7e0c53115462a7c5508ddd123e248448c8d670d1e30fc41586a311ea44c2624c7590eaa2a442b68fc1156e2aec556894f13c62abc53b8a5b1582339426d8c491b2e) (q (ReplayFast.packedGroup 6 0x28d418a84451e6e2a3a325c7b30c7e3944805463f8aca1f8a1b2c5e506ca16f43d68cf10f060cc455b865d0cca18fc55a87090eb241d231fcf610e122b7a1b2cab70bca1834556874f0e9a182c32e866506ca2b048218ab5125a31fc31f8afb20fe2b5231fd0431256307c496884505560cdc6a291170dd219fc3408faf036a417415c8b3315ea2b3c27a8d5a87532f9483f43658cba17943068aad05560d9c3a7860b0aca2b048218049125a24ac4228c1f0752192c31f864706ca2afc1558337222e1ba433f868107ee0f441f681b5039e071421c82b900d200bc05e812d02c90ea62b2876f05c22ad45578abf066e1b3c50e43658cba2ad2107c07509ca17941078ab70f660d9459785bd194a328487d8b1d16563014357848907522b321b2cae115e62a7c19b8a2b088a39c2107c07509ca18342f2820f06ca2aa237ac75919550d967ac8aa30e521e3c3ac892d1aea2242107c07509ca18342f2829d041e16f43d687830f0e1bd46528c050912369c1d4919109b62744449889920fe0d921d4c5650cb60ea43b746f58f5a16f43c38331155a45f414e88b312561bd2186c76f0eb20c3237ac7591582426484387290f31083e14e807509ca18342f282ab0dea1ecc406820f15f62d1426d889311662264495907f15aa15948b087991cd63fa2107c2ab0c1e182c30685e50dea20343d985e510ba0c2c3b785290c8a1594027887112060a541dc807f041d21c614e84db1a66102c7a68f7115ad217619b829d055601241358c2f062921060268e7a901b203456c46f5955a1bd455747e383061dba37ac4db0fc62b02272c07509ca1bd44208819156d210637a8af315c22a7c49d8b2e8deb1d3c2f2865d0eaa1bd440c8841132e2a5c4a58a9515362aa481e8bdf0f1e1ca455148418eaa17944208afd15ee2bec3948d3f203d21063a687550cba217433486670e9e1794420887116362c6443cc75913d521c615588411c8a21c44bc89c7168a2cf48b08a331ab61e3c4968bdf1ace31fc2d38ffd035a0f9c072887890e3391415591a90b5210a44da8729145d217642e8ad890bf342436e4859966e0cdc83a4841964a391c2148a288deb2a4437a8aae9057027c37146f58eaa199432e86f505562b0455a882b15711bd6556865d0bca2afc37a8ab2903332945098d6c8deb1d34155852b0b5241244c68927123e00b4317cd6718fe18bc28c44e580ea179427289b716222b844b48af3153e14ac26d829d156e1d5459886f51122224c463892b123e1f4c87f8819201a2024597481994262ca45008b2a89cb01d42f282ab09ca1d5440c8afd15ee1ca43c7892b183e432457d8ca5195120662f2885f10322a8c50d8859153640f4420481990be1d542f2829d09b6391440c8a131166229c3ac8e6122b6397c400481989b621c440c8b151ee22c6a438d1612311217e3aa885d855620363ac880c90b3329474c484192de1d6453a481989b625ca400ca351a0a2a3a1b9c01700360dca272ca91155a1d5427247e3a306410a272cac115761ca481f44cb802e006c00c88dc89871114620896e86e70064480423d98aa29da0bdc48905310206272840d1a6501d60608b2d098644bc03a8b3b154a15b432e8b230cca00d45a08b3515f22b9c26d8a0912ea05ec5a1917b15160aac7b68aa515f228c421491530b2a3a9c818858d010206c43a288f71fde04a44a0417b96762a943ae8a8b066e0a7457c8ae709b628244ba8a311f8a0324051842901d60b942228801108216c42d98c9506e631ec37f817a80eb44bc26180c109962c8c48280c1154a0a7457c8ae709b62cb45a0833710de1d4c44889191082217c11e87e316861ddc37480748fc72a9414e84db10de210419b875d0fc508f61558f7e80eb24b45528337053a270c5048975055615b43bb8fcf0a2a36fc42e85b11cba2d2c1bd8241047a205c03a47e39516028c51844cb818219c45a644a78d1e20ea24cc4a709321d2a261c0c115ce2a945968af9055615b45a490850cba19945918b35225e05e43b88fc30e1207f43f180070cfe0fdc0e78b991ebd05e659d8665166a197459186690cce2c5c4e18a0912ea2d0419b85a90ef205e448f89231282359c465813d1a4a39343df881d10e244dc23884cb07cd05e62d483370cd2199c32e829d09b61de4214891f1232248c6b38c7f10b2232c69290ff1c9a0f643df87c50f821a1c40e8871103206d489b84710c5e0f9c28f8179098602bc4c78f66a10b03045738aa5210a44ba87fc0cb0b5613e2842cb1715f2136c5968fb192e62d0459d8fb120473f0c5a64fb196863d247b8c7291cbd3c1e06584f88fc72d047d88b2282f314b40bc47338e661f8a727c6891c9d383e3c58f7090030a6c4004c37a10a30da3c0c78111c532e626e8f06920b1ec44828cb91809202670788089c0b38140344703826e1c0a317c03d0c5d320e2998c8292d73914811460783a2181a29fc53f12d532062078c80a107017c87f4e19870a420a00ac01b00291e063c08e1892af1b7c4ab4edd80ce3b72712c52b1c4900161558004a10b44ec8b95081870a421282ac0672101405603290149cef141482a4d07853a341a211c4231ced41fe296907ea2331cf488c4ff3853a3fca79bc2ff1e6d3b6e2478eda9bb714cc6ed40358f6200d23d2c60d0f4911b62e18506882311b42084e1585f2) (ReplayFast.packedGroup 6 0x3d548b0823d15190a261448aae975b07447ab4a038d82280c358c6b11639280e49d86c196421b04595493b8d3224ec58e4289851246124f5c5f11fce1e5a4eec4db18f921c640c80191ef221c2387c3510e1e44046f78087010a3b12387cb9918da1c3c70249d98e4245745e149a18c5e2b824cbc36516210a263aa828885fb0194031871c85ab0d3c034812f213d0a26144876300ea268417e875922622adc44082d50c5f277457242d5956617c4501892d18fe17c426d8e45132e341450e428993421d8c03a913105fa1d644cb8a4921b60dc431782e105122764556428996360a2451382d51c1d27664f58ab70a56136c55d8ac113b22afa317c34f21b6395416081d32302358c034822d02c203441ce862f0b21292638584592016417469a8fd107e2164c09b905e93d716a455f4997951a29ec5408a8f0b52136c29585f11d7a410a293c70b1ac50bf68b98351132e274417e89eb0efa17245cc90b11d5a04dc74d8c39043e149c34349eb86a231b448587130e2a04bc6b18c390c4e08a45d6839c85fb27441a882fd18360afc858890b025e189a4e8c70921621a024d0c9a1155d26d614f889e934326843aa8ce5158126864d0892d156633a43aa8ac08fa31f4411949a1955a46143b180751ace31fc52d8ab309b6287444685a9157e265c56085f119fe01c2072c88d108e03944d047df80961f7c1f349a18b4e227a4cdc12f065d265e3d18cdd131b4504774497b8b5625ce0ca863692771a9452448dd8f0642cc3c24879873621c240cc819026e32b2438c13520ca022c30e8859212521761cc839b01052166230909a90331cf4116911908c21b9a406c8f518191fe63c9878f06e21c8c6e0468b8be2136c295868b185118be230822f0109030606087590c1a17943178ae115e62cc454284db200224b463f8cff145518be183914f0c5e3fdc6d384db0ff2217410647f98f66361237ac4f50f66030430685e514d2298452f8a731c121e3c4968c7f20fe29742b2864b0eb2459227ac0c10c1a13d454f8f59152a2aa43ac85e5152e2a8c394878f125a31fc367ca7519fe286a27aca5b230a1b3c27a8ab68d9f1eb48b944f58eb213d406086cf155a2abc3068abf21321794821892b10b6307c4968c7f1a3e1d3c5d886690cce253c4cd89e314ee2aec37a80ed0f7e1f1472785b10b661f9237ac74d0a461a546a544f58eb203042f286cf155a13d455746cf81821834560462fa1e62bc227ac4db14ee08361518e4080eb083403a803514de2d345968b3b04e64492273c5a917f6307c75a8d2484e70c1476b420d80ea2af20f8c1d1183605e6108820d04e607e203ac0350182179403a81790e9a1d3c40c81f116222b84579900d165e14ac3aa8b3104c22fec60f86731a4a1f647598b1c84c324ac3ac900083e301d401a817910321d3406085e50eaa07c457d8ae916322d1429591610f1e24b463f87590ff22a320f8c03500ea05e40f887590eaa03044e28819138219942f284f504c22bf457b901115ea1ca46a086e90dc6027c340426189ce09844f58b1a84c303044e289c1060e306c8018b391dae26841308df90c423c140c68181076113d632e8b9f229e2bc456f852b1e850d9684b8b1483e305e440c874d14c2297c53283df14e214ac2d48ebd0eaa29cc7048ce882f303042f2817915c22bcc26d875516621d6454f8a851c2240020bcc17922d61d540f88a97152a2a9c5548879229907c63ac916b0eaa03042f281f115f62ba458c8b4522c22a3426d823d8a561e3c4968c7f0ff107c63aa916b03e22bf457b901114fa43cc63a8af083e31d5406085e5047a139c4f581f0862b0a8c54041f189b63d2c0f8423d973e453c6d48da71506136c1518e3f191d07c65ee8a8e82f303042f28a6114be136c536875514e61ca43c7892b0dea22ca03acab700ea199432e874f0e9a03042f280350eaa296c0bc8ab51fba2ce4501897b125905e632e8aad155e2ad43ac8ab31582400c55f407595221d6455680c10bca391450e8aaf09b608f201ac56d055601d42f2820f15ce2be44ba8a09165a2a9426d829d02f2183c305860d11ee2d0c18a83650cba1994591803516820cdc59d872922f601243c78a8b052a06c417f892d125607c4070820b108a31fc60f851d036a3f3c27a82b886cb2be41b28b2c89cb24145a643658c1a2d0c26d85e51ee22cea0bcc20f154a2cb457c8ae700ea15b45a483650cba19945918b35062a13944e081790e12343482e8fd121a913965918b1709b62a944ba85e505563f0c5a085a91f9e249c317891e86cb083c58b8aa515ce2be426d8b2d1f620c5655e820f80ea1794272860d041e1d3c18a8a97153e2a545548a910f662a8c394878f125a347c63f907f152615943ac864b0ede29d451d8a1b05c23cfa18ac60d0c16183c2f2836510320c545708af301262cc459783370d9e2b342968b2b009220343bb8ddd0dd21bec594905d1ca22c72406c91f123231fc5fa8ea3200203840d846cf8d9e2cc218ac8190556199440683150d9e217442c8afb22c22b5483f8c7f125a1e643ac8fe890b30cdc3ac908710b21ca43c7892b183e1ddc3748e5120b9217632e874d15e22c847d08aca8d9f1ecc2b280490c970c2c3b743158556206440686650cba1ecc3a78afd168a23bc5938b39066e18fc56b907f114e210c3258941033e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b1a072c07d0342182c3078f950f66039432085bb1f9a0764258801483b30a4c87540e580fa0684305860f1f2a1d643d985e501ca00544f288dd2102464426d8c7519fe229c5fd884313e2211c14d80c905ca22cc15b867713c1039603e8f950f6602840d087590bca03942009081070a1ecc7a781d9194e0c2c7fa44018c1e182c846801700321fea0eccd770662329c10390711256307c0ec89f081cb3e540d08a491dde03947d7858918720cb2191c22712821b92142c7ad051107c60f88ca683b3421c6ee907483831eb44c68786834301f40d08f950f660c8c2008f771f0e42240e085950b763bbc3ba891917ea42ec1b88f0b194d070620083231f2a2eac2c6858b026a04bc8c08ca70eb201f43d9830b03820d1416041c1809e17640ec8eef00d2386414b845b042207044c541d980ce11440ec8015070a08a4142440180fa3e542008fcd0963329c1858297039e013c10844018b1a162c0978faf074330bc33f848300d10c8e7ca807d0342316c19190890b2a16ec7e68eef07420e1c1c2801506e23f6c1b586e90e4642b47c343a19f9a44046dc8400864701f40d08c5b13ca3e543d98bab1d4e262c3ac88dd11d60dc41c38385002a117c2c78bc9064612c432b83a1230231d41609191114633aa475cbab1d4e262c4f290891cae36e43748331068a31d4475884513e2028e14d80a298eb28ac6908a2e98b701f47ca87b3149231d475383fd0bc6117c06c8657033e316a2f1cea71756417c2f1858e98eb29242df8fcd1282089c7ed8fbd0b0e4242631c1d3212924767e68f02897724645fa8ce50f2110064c584611d4e16ec2008989123a12ec20e4c5b985e01a2620c36f0d0130e636f867e985f1a0c12b867e97d304d486648dd9fee2a1242cc859026a428c832808490b3022c046885883431eb42de8cf111ba02841aa8ee909122f0432b906303412f767e08acc972341a43ba4a478176037c34549eb92ca26cc4fd8b90934b123c38e487d94e22a3414d8a71151a28cc434c2e51a551fee26587f7934a024a3c0c7af0f0202823e6cb2f0d3a2c92380c12f0d1743bc19644858d5629720ecc1d902f110e655d9199156d0a6621c8437090a0a620f8c30903e119ce2c98be90b19037e0af80de80fb1d5c03e436f84b20dba1f2cbf520850a2688788dc81cb34d42f1859080fb1d54072919101ca0a243b1807500fa21448d0407d81ca0a246528ad920221d8c03a807d14c10e066918790815b02b43bc43658fee332203ecaef15fa329457d8af3134e27bc4ac831115ee0d9457a86650dda1a8c6aa891f1242246446c868f17ea36dc67b8e0f04ca17dc2fa87f100fa21f44348381053621bc5bc83c917990d966528afb14922bbc57e90e506e20e1c1c28e0f120624ac22f8c1f0fb21ba46868fd881cb1d541b28289060e1d8c03a8345058202f4072916b07ca17864f28b9f0a562c745958b2f209e1bec6798c630fb10f96072828906ca27945cf852b060e1d8c03a8345058202f4155831107ca16a4679889b17f6359c5fa8c7b118e247c2f086990eea1c047a8891f0b521de43ba852b1d46404c6448d911dc51786593915f19d10f96144836522d603943fd43658eaa03941f285e11eee1f345cf89e506ca16a43ba891917ea2f0c8a745e181ca0a243b180750f5e32841a580a11d6e2e6412985e1148e0c2c84183bb070e068a2f0c0e513ca0a243b180750f5e02846508b9904a63cd41f280e50d8e14ac26d87af014216542f8867306161e041b889eb0bc224b463f8f728bc30c2c2f8852b13d617844968c7f089e409c73046738a561ebc050859506960ecc1dd8371032217862f88c5b13d50f963aa80e50512284c5cf89e506ca1d6436385a909b614ac1f28a69163a2cac542829b0df619cc3ec88a7118e24ac48f8d670bc10f967fb8bdd164229b4502897107ca1a2c6744bdd8be216a4394869919d225944d98a6706e70a6c5ef4365930603963aa828901ca1d8c03a885113420a24652876300ea039442888a903a60c1c1a282c106e608f405e87cd06ca14ac2d48cf31136359c5fa891f0eea3e5c5e1c5f120e108f611e8b2e86e702f41a28a4921ae01a42ee8371070e0e1472281610c5e1d04477857506e616a42f88793173633ca317c45f0b2103963aa80e4847b42fc59e40e5847a0a24652876300ea1f34072862e8f9b2c445958b3116522cbc8278dd7140103961448ca5047a03945328961135e27dc58a8b1b16262c6471d86ed0cca136c14d914b1cc622445b6837f06fa180c48f85b10b661f32072c0e514e62d147cb85a9234e1dd2072c52b09b619c47f385f10f1e24b44958d6718fe307c61a88f1035a3b3428c840d01ca16a47da8fcb19e60abc5ef40e58a5630d42f884db0ce229c459b8e63053e0394519423d8eaa1d8c03a8289047a2b84317c2070c5d08f61448ca50eb208f45888a6916622a148278f5312de28aa5d8ca4921c9178e0978940847b08f43b1807505121d646528a491dde435c1c38385178629cc58d8a8f176223bc2f285e297870a2411e8759194a2f0c1448ca50ec601d45ee85e514923bbc86b8387070a15d42f1c45f0bc52f7658a87290eb22a0426d878f125a31fc67f8a269787136c29585a90be23af4674872920f1178e2c58593025e178a5d8c5a912de28d211ec4db051232943ac8b19168a) (ReplayFast.packedGroup 6 0x2ae43298909120e307c63d8abf157637741988229010e20dc20186a115e628ac6d88a848363262c1fc8c36816b1abc4c583f90a1a02f430b8b5711aa16442558c6b07aa316c63e8b69006202d40d84c5785e63cc20d8cc57036210d262bcc5705fa1ce63508b3d14da0cdc55142fd8e722a7a018c3f900620bf46324c7d8d5e262c1fc850d11aa164462d861718d602f45ab868b06621d7462bcc5714d631f45434c5798ae29b45448c7da012446a62bcc5712121a843b28b5f05ce2a1262bcc1f1086315c6ee9009197e2a3262dc61d0c36262c323801718b6119243dc32902be21ea635c6af18c73f0c5b446598e261962195cc6b065506560ca819383263002195c50d11aa0caa1eac3d5195d11c623b84710c69196632c8d830f1110d6026843498b701941fa803098af29ac5368ddd14e100c6018850c98830e4439e87a0844325041104c3990f223da5f0c6a1165d2ec65958a69153e3fec58e4acb83a62d1a533c5c30e220d4c3c440818cce0202524c7a713bd291e816831e8deb1a8437a4a01965226363508b3293171d544758f84895312a45ea405780ae1632475c6cf0e01210648580690f12095434047d1a2162ada114c01904523de4193476394d22cbc173901c8e7329a419b8b2e8e071a84594470196561bd63538ad08d9f1a8435c8acc8d5f1d545a646598f4e2f82099c1330ce5194e78087648ca31ae4565464f8d5e2c8a325ceef064d192635c8ace87a30f4414c46478c36187400d45d99fe2142227ad051162112ee2b18f9480230044236432b9c460caa258c5630531116e6cd806888632a5c54a8f590d9d0c36374867f1eed0b366a1878e850b1f44197420f94ce2bc454186dd145107c61f18ac5111a287a0f1caeb234a2bf20ecc68b0e0507065628ac915a22804567419b9992298207dc7af0141037e533829b150501860308b1a81831d543ab801580fa1d8c0608015041e13d437a80918f66024200ac07d01be1ecc060801501230c1c6c2401580fa037c0608759002a0e141c383710f6615943258d8505c202443058739211a23bc00c8017119a024c47f829b1146008a048c385070e1964268801b0032005c466830d0125005603e80df0f66030407d80910c16183c00a819b0f66159432588408337134c3248eef03b21c04034409181be01f43d980c10aca192c3c080fb03821c5c2ec90a30ca23bbc1ab8327026a04bc04880690ca640dc4c5819b0029070603e80c101be1ecc2b2864b009a43942dd84d3206239ea07dc07d01be1ecc06085650c9601345d880fb0c16183c73d84d30c923bbc1db832704e2091c85a40fb8aca1ecc32586511dde0d5c193812f122a01a485c868081bf03ec50180df0eb2116c0f880c100fa070432382fd03c60d3c38e8c63049a3a6a0f1c07d0182037c07d875908b607c43238fb306e215942dd84d307ee120c21884030b16179485d892d125631fc46c8285156e078c0f386a5179a2cca0f1ca4303c629342918bcd059a1f82142c4bb151107c603e82850c9e07c4475834f0e42018c88084b091d716ec22c906319960e7413d86e68c9f29240f8870d1f9a358c11686df20c60e7222dc0fb1b9203ec06f807d018215940e0845b0c8e193c26983f7009a10ea327c34f1e1a1c72323c6810cfe072c0e983f705a9178e59584bf166516f63528a4c897f199436a44bba32e2a1222dca4921b507c67b78fdb073a3f343078f0281f703ec06f41ed88aa124207dd1312309037e8c2875901f60dc403e80c10aca070406f823d158207b425f90bb0b2a24ac55d8be9183e0e74047827b03e21ddc1988e9b0b7a00847be841f0d160724097806909a60fdc21841f18dda2ae20f6c37108b63dbc3748941025e1a2c19884ba81bf01f40e080c10eb203ec1b88abf03e22b0425f859517d20e7407e827b03da04dc74d80df017512fe85d892b183e3f8a0f8c07d01f60dc43ac81c1157e12fc7b786e90e1a25047e6812f0b1a179434583310c8207c225fc07d01f61d6422dc39d0c1e116c386891c897712ec3bb445b9fb63f345f4430d8d4a008a0cdc4d1082e116c25f40fba30a01f406085650382066c026830d01f6023c73d864f0c8e2eac47540fb833601f40e080c10bc61d6402180fb0106182c851898c8bc701f40e085e2833701f406087590336022c07e81ed026e291a0f6c08b011e30e404381ed038a3dea61cc3ed185e3f3485385e51582410c5bec92d13c331fc4cdcaad155e29dc50e836f89b633fa0cdc0c100fa1d640e085e301f6020c30590a30336266c0e282fd06de1a0c6e583f720d601a24cdcc5703350dbe17e836e83372df41f6808881f707043078135214603ec0c7819b10f5178e4cd80830c16178a4cdc60f10b123ae2de8229064e0cbc475812f188116f671383ed010d07062de81c08bc7117c2f185bf06463f324c6c99b187227841f683f70cfa263404449e193c21a0a61cc68113c32454193499b93361a0c33f82fd2139266e1f683f7011223ac340898da0d61c72475c91513364272451c1e70ff71ca41c04677866219063c98c850eed12c612b909488033f3485343579c9616320c1c18314e507c65758afd151e29cc2228a3481cb2eac114821f214e021a060c07d0ec6039410784f50dea1d640f880c1141d07c603e8763041e1bd402781f083433c141ab84590e16)) (q (ReplayFast.packedGroup 6 0x1dd43b9819106721bdc2f943758dda0a8c26d8765181e0ebc48489070cd619b419d8339183e213463d8d550b6217cc1ba8b888c2f16a426d87651812242448389110052307c63d88cb1d1e3f2c3ba861721d22a2414d8eb101961bdc37c8c0f0fca19ac4fa461b85ce186a2f9c7e519a61f142f980ed04d1103e091831e835706ac55e42fb8d461bb4406420585f63b5a0d5c75d00621d040d58ab9155e2d2455684db0fa22adc55f8665156629dc54885a9081e0a8c374820522da40ac83e865187b2193e0e8868683572abc0d58a768657139c4848652835700c45a4874106560c4455b8ab3157e2ae433285a91e02278c4a78c31040a242414d8bfb183e1de43ba8be30355191e12482328c3b2d4c6558c0e8c370a6c6074617807a00e46ab89a68be71fb43df80ed1bd9133e35c86bb147d0f5626783d51675133e267864f15a5039601880c101c9103e55f8a7705462f3c55740e581ca103c6b745ef8d0e074489244f1952a150454d44cf8d5a1942207c40f01ca1d6c77c440f81ca1d6c579429385ce2d7a072c25d006215b428880e505262cb403a8819020b2d0459a8ae7162e28244e18511167604146b58e8f0dda17bc2f989210f961a3c447844b18190a4e0188511169203941498b5b169a103c3ae8fa90d422c545518a89080a139c53689090eca1aa417084979dae293a207c51116922c4454f8b2b165e1d74542840509ce29a448487650d760b8418cced714950b1e7b4858c85271abc07288190a2200c45a48b4d05261a843548b3d209a2ccc5278abb058e21444848a6d0eca0b9c3ae8a8885272cac0d086bb123e292c6228765156e214453482e70eba2a120d5c6f71dc506865888b2b165e3a3c59441918be63082072c0310a22039403a8c631699039607784ab0696039207fcb331656199401889090eba4472072c0b501ca2e62077c0310182187430d80ef0c8e35c40498019002e2122077c03101821d7407f88190c2e00c403a8ef5099e03fc40c8617006201d4207831907222d2439e85e509e2136c12e911f0b5216143b28ed1169a0b8417382ed16be306c2738df90342229c46386b5035623c431a863701de125c0c883cd076204f414980688b0b16a426d8909120e24446228bfb18f6232c6c88cf30d6a06ac47886350c6e125c2c248c19546220e3508a9e89e303fc40c861700622dbc03a44cf81fe206430b803116b601d2207c0310c2e03fc40c8b6900e90cae0188aac81ff00c406084f10c2e1794018856d01fe2cb403a832b020b2cd45a08ae715f22c5c5a48b3b1ad61bb474786a3123e248463f868f0d6a303434c840f11e903fe30b8ef50c2e00c45a484f104ba179447584210d5e1d0407f8a05137e2c545999067167a2cac5a686a9149e0b1c45388c7121206ac35a86370c6a30c4207816b020a1f2c1e6889700b2133a163c4db17f6307c3f08cf30ef202f419882af058e2d7a07fc7030d422c44597900d1d1e247c4918d6718fe232c67981ab0c6e03fc5154741a04613c2359d11d15450cae3d3839106960cac3c346af80622d6a2c2c16b01fe0f322c1cb110d4e2b22278c031018212ae5b48abc87ab2b443598b2086572e642c28bbe861f2c4456e8ac920fe2bba112c12d1105065682383ae806300c40ca898a84430c3c1d840318eaa262c19580311dbe30bc3574139811a117c5054031844200c43aa8b851d4e162c2c6845907aa366c8698069027212ac88a8085038e08945a38f651a222ad455e869b156d12ae01881351e7a436a09cc08b103204e21eac057044300c449382210b061abc76f85c5215225045a3873d1539088649380310442366c2868ff108b201a456586ae8443249c278861d0c361d541108d710e82230408388d322420a7462b42218c2e249c2868ff107aa12ac018845908c2262c3578c3701a608840344c37810e3bf421a4b71965e29a45b88a9e96af40246af8a16924f13c430e861b00621d5440c88711ae2191c3cdc01717891966350809289e300c43aa85c318b213c47f884590cb2366c5c390d88cb329245a6913902be25fa278c79b051100c64c58031032b1d544198b4c80631d544c5832b032a00c43578d9b074230bc76f858a86570fe45a64195931606541fc86ae832b00c4357819500ad082e0e7820a8453019422a80850271068e0e5868481cb0e6487640b581ca33ba018c98b0d5e0fe40d18031016a06566178ede816b262c1fc8d9b16ae1432018c755016a068c5528d7104ba2c5c59d89c312ea1abc30b85e514de00c42ca8edf0b8608dc5a089911462249c0ca84f080631d5459a8b3b13160fe430d850d1fe210f4018801f08ca19645a08f7f165a1bb4490868f181900c64c58755186e00c20d1c755016a35c44c586af07f218741cc832b1b36068c55e834504520c9a195c755016a35c41cc90a10eaa02d46b8839916762cd44c586af07f2143419588d504261a2c59683310cca1c9462d8d511681316e3aa8c379f862af25e2c849012506c63ba8abe816b02d43578edf13160fe461740b593161abc1fc850d016a366c0d88b5787423fc20d8c6af016a18744c583f91b36068c30d81b107120d1442883270452024c35488cc845309c43cd83b683631abc05a861716ae06c44c583f921a6366c286861d0c361794041839904521624194832f057a2f1434242298eba) (q (ReplayFast.packedGroup 6 0x37dc29f40ff8f5a1e143c185d1127d03be3508b42816b0b0472a80d704ae01a203dd15b166101060b6816b05a100c601880c100f6183405a80ef035603fc03d860d016a08c43ad80310656063c01a8a6f22a644f4620804111ed06ae07f8abc831f03fc05a8819187103fe05a807b0c1a03fc077c08f0e7606ac07740ff816a08a407f81f900f618341958c410eba1d6c0188ae515ee2cac544813910f20e4c0ce8aa30546454c8968041031e450c536868105ce3e6459041f981fe2aea0c7c25304b20eda07fc0b504520cac03d860d0eb61d7407f81f91da6454c620820b04ee1e7c357865900821a845798a850a5e29a4173839904fa2422020c07b0c1a44b40ce8c4100623c141db8297049e091c12983a71eca2e2c0209181031d09f64218c1f16e229a42548bb084ef01ec3068ed31882444c32c420b81fe220a0fcc32b17c103fe19580fe8357117c39d807b0c1a2f2448e859321c243f209cc01b1f1503fe40c887110f2006c3cd40b582722cec3ad875d02722a2c018813915ce2be426d8b350ad22d043768b2d0e4a199405a8aa505462244472891f075902d6018813915ce2be426d80b503562cd42b48b410dda2cb4392807b0c1a2af41c487a1096e162c07f85950426355447084be816b04e405a88f703563cb455e41ab827201ec3d58abc82731d6c5008ef50eba09f413b81ab1d9e02d413e827702722da40d5837509b6199403d860d0eba452417d82e105ce2d74782820b0b2a07e486090c719a1082e046807b0c1a0b1c16041f99f9a2d3414b81f904150bee332875d006230c448482fb0d650dd60188b5883571d74018896913fe2b844db8a9f150a2cac29781ab06e904e63ad8229016a04e41c88ab90e86444a09cc229016a04e44818f2d155d04e613b80b5045204e21cdca1b0146296209cc0310eba04e4796839a827301ec306801b003204e21cdca91155a2adc53b82a30cca303c30e82e120fa3b5c8854277940202d413e8229073601ec306827715760e243d084b7169a162c2dd8fcd1dde42e419382490d0109de11480b504ee09f400d839b1f15100637b86f90fc90eb603d860d17290e6e03d860d04ee1bb432c8ed307121e8439184b70b1616542dd8fcd1aaa3bbc85c8921064e1a3c1098249097e2f1c3408b1c873330c477943918036005c00c88e686af28f417a8a1c86331a8451542818dfa308a13ec569223d09de03d860d073604d41ab85bb0b1903fe332807b0c1a0c9c77783450b7629bc2c5829b087a22444728c0c816b08c43ae875b0062101405a80ff15ce2cd457c8b2d006a2a2c55284db0cca29bc151886f12322cec3528ddd14a20cc455e8295060a0e441d940ff806201ec3068231016a09f45728b2b16d20e443d08aa315122bdc13b828101fe2d3461886a905ce293c5fc8a6c84fb1c0c2028031016a1a8413e42fb8dda01ec3068c1f1c0235548528c0c84fb1dc44b489ff15c22bcc4db8a9f150a14bc3b183750d5a0b841758319163902d6018840500f6183411883990f421d6c3ae827d064e0cc405a8ae7166a2be459d8b2d1516136c3768ddd0cca248448c886f0d1e0a6c6068a6f087a45441a740b5846201ec30683990f4209f419383310eba10143b890a300622da47778345068e16ec200858b010e11f41d685290be602d45728a8905f629b22f9cae3150e29ac8378a2c816b1bb435680b51fc237c470345698f4a01ea202c2311f5a0cae03d860d1b250bee14d8215145d0a4e10a8a2a846301ec3d58abd045301ec3d58b68816b1d944848c1f00f618341d787750b2a0cc405a41a18cbe2ad203dc031018201ea0c8cfc91d5904e600b86731416005c114846480f71d6c03d410587b213fa072d10514421504513407b8062039403d807481df117c48b86e702720074118407b8eba3bd40188b4900f603940778b4d020a06845ad819116de230476884050d421aa45af86f5149e30cc0e8830512821a0c60d901507da008a144c6892196393a0d0c03116b63ea40c8cb11165e2a7c542840514d2139c484876505c20bac3038a4a820b2d3401880ef16922abc0188aad157e0cac55940ef9dea1d7403d80e500622d245a68fc30e123f740fe867f19562d4c0da83d90eca24245fd884316b633f42ca897f06620acc52d40e580f6039407780310322041461c873b08be2e0c2c989fd025e2e84034419180f603bc0c8879f0342117c7eb86e6834306441c4885c832301ec0c8873b0f522e1402f8ba121ad06460c880ef214601ec42c80e5003600645e2419181de01ec082c2890ad21e746f7407b83221d04018856d165a2d0459a8af915ce2c5c59d8d6b020a3a3c03d89210d1e1a6417d41918eba3bd40d08741006206420fccc1b03f106465a48b5b1182136c88f829316562a245a6904d140a2c5459989bf12e21994151861703222db48b686e90ca2431a149d11f16d61c0c5a48e8f123e31143b286a11da206ae1768a2a83433bd401880ef16921d040d585f30712428c072911f03422c541c480310c2e0d145c08327025e0a4c5a6461796662a2453682e70c2d06860188b490e8206ac07785f30712428c0728b4d03420d145c08327025e0a4e83081cb03a608ca0d0c1a10eca0a4c76841a19212307c35081a08be72b8410386a9148106461518765181e2424483866b0cda307c4268c7b0ef2) (ReplayFast.packedGroup 6 0x3c2c1c48913040e23bc2a180c10b2a136405a87af11c6123c1a58f0b06e20e241c18795125a1e4c53987570f391e562a184dd1ace31fc47d91331a0a29cc5368e09126629843ca855d12622974465854a91df081c26e80c109b202d43d788e3091e0d2c785837107120e0c4738a2f142e286451a8729053617ac3ca8e63125a28b44488be70cba28a2473cb11160629a459885eb0f2624b46b388fb145523862f58d4091a7171406048cf865242e40ab8068919b15843fb85091db22206069808490f3141c28483f511aa3bbc194487181822b845818c9f0b2a03ec79c486b86960c9a434c29b10d121767538bab010915a62b48b2e90b331fc6b382311f120c3c105901690a73abc7484849845e0cb2417c73706f21e4240cc6671d0d2036517853d15ed0a2e1458af9146214ec56947f78b963c623e8c6810cfe074c1fd80688f83035c2e785088f5328d43938a2c8f4b28bc2a38ae481cb03947f5427b9cb609ec1dbc387002d021e53f859715010216042808681130c146d98f05076d021e0448087002d11f623e86e0825304a42c8479f81ae14323cec26b15fa078c5d188008f372b9c2cf8b0887732d041668b4284a30ed41dc8dfd04a11db612381f68ec714f46a747418abe3b82387c5f9131d168e2d1877a88d711ac51e46b39afa2f946d246af9dbe4442313c0390076330c4c9426d8f1e09b43c945d38a6a18da08fc82f0f82047c81045d1831e237a168c2d11216174c1aa87868b7b0c1c3d9876e89af14f43b244b18e121e0c33f83d1891624f21a8c69916050646047839c816b06442de80b5003e007425887a30f5e1eb41a88bad0ba201343ab86af0d160ca4313897f0e121d643b3839d0cfe02341e884d68d5f16f42e884b10f5a0d445d6804d016a04ac05b890b058231b43b685db090e122c21d8ca68c4f0d44196909f00c6019c12685db18d9174605a84b106a2035469782c103a61db46c485088b7b02d400f801d09621e8c3d780c10aea2eac74690d30e1e32ca05ac4b1016a34b2265ca271502370c1a940db95b62b9453d8c490e521d0a05ac4cb01b631b438a870906a22eb405a80c10dd212c43d187af0f5a02f48c0832d0652427c109837103961a0c1ec85d111023f9c3c8892b1c0212fc2de85e28ba328ac5988b0315c22c447f385430b2e1742265c351099612c205ac0db18da12c41a8819112161c4c06b80b51a061db4287c67d0a1d064669684b08277141c284848d0bb9036e25883510efa15d409d80db1b1209243b482be81b706440d7824901b60584265c7690581036e06d80691bfe122c33f44b186a21e1c26584b10aeb170c06044cb86a21e143c3848f060200742658e1f00d2189c05b8edc8997018c0b08dfe89630d443c28787091e0c0409d824d1b1201a40c88161035e37fa21bcd4715e50e4e5fa886d18a50c061a887850f0e2f9c485871502ae3f240e5909e85d71bec6e342458df20cf43bb41398dee1dd2083c47109ed024e17581e71a79011602282d081072e1c3c4402f87ba008e1e686368037165c26e8244802f006c00c8017004600bc3574045972e0e4a017c0830eaa1d0425885750f661d5c4818019002e006c0118139008a00bc477876f11a60b841858301060e233447f810701d6024c35581e70996330c21b884f10a60f645fd8899108e1a646d289010d66233a3a1cda50bf639b2382c4e30e091d063aa88ef0eae240c00c801b002e12c42ba85611202136c2b284cb004604e404980c11c5e1c162fd8d5a89631d5400c80170036008c47780930e521d5c31288ef0e0a132c48185f102721e3c4968c7f0eb212c44698d0511fd12c63ab89030032006c00b8045005e136c25889008e0b006400d80170fed1c0e6848cc28273024c381813911ed1c0e04985290032006c00b8045005e008c34c86a3119e132c21b83f91202234c2988757120504e635081388d931ecc46a83070edd17362af85cd1dc11ace419886a8d5f024c35088f687b72bac2d48b44858f035c71842af8f6646aa13ec031160d03364f98031142102ae60f8bfb09ba33ec3ba84f70486052c23c8cd30f9201743ff887711da0f6c05580cd055e09f416388b28157002c0558d3887b72fec26e84f708f222c41f183db0e0a09f406680ab015222cc3648cb884fb2fec27b84791c9a09f43df449f801602a465c8167093e1132356c5f10bce2a3c0188a7e8d0f2a1454787290bd61e3a339c7b30ac21dba335c56109d919866cf8b448cb32bbc57d859b15d9194e8458a8c8ca317c462f8be50d6918862fd86b484d709ac01882308343068455c461f865a0c9c0c28cca8c1b0dc4193861c846318341188ad88c3b426454846178b3e42b2306c2311b4117ce55f859f155904960928f9c8ba31e444968d6709fe2ab22b4cb4522c21e3a28dcd07152112a63ba877908de050c77144059b2e2a421dbcff900d10eb607585371ae50e9e0608b0c87271e1c3888d868723074c03443758b3a25ca1a9cb151622351c58d432b95be2c042cb8b0e8407080c5858b190b2e2ba217dc7ad05a31e143c183531b0d0b1e330866b0e0909f628d829f0e0a19b4459418b8316093a13bc06912163672127c61f00621882105c231041613e2118c4dd09b62bb2114d12700d1082e1018597161507e61fc89a883570c1c6d9418f8ac638da0b6c62515fa)))) (q (q (ReplayFast.packedGroup 6 0x35245b7467785ce33948738ed08a4f1d2431a441595ca2ab410386bb14810cbe37486df065e0cb41b8867687e307644a0812f0e1a0fc21cbc2d90e1207644a0812f0e1a1c2c59e8b1916820e5c57483f19dbe16444b186df065e0cb4745818d082a14941274397938e00c45a28a7112f2179409e8541072e0fc454682e70eca2424483891110862fd442688cb1cfe149c2d38a0d12f20c4409e887d047e313a293c29b0c6e18d402084c5180208fc43483cc87e304bc1f84397825e0e5c54683f1a17a2afa1cbc29b042a28ca0b1c12f072a005c6fa839702c60cbc36f812883b3250409781d91092058c2c641d9928204bc609870d0e1221741f8808500be05840ec42d9928204bc38685270dbe164c3868941025e1c2c1a7868b006237d400b8c2d05b218bc7338e33060e1d82293c52721bd0b660188d0d0e1625041a790db1c0a058416082d903210fc642e845f0b26055c09b806907e202123dcc4db0a5e30fa38fc52f09b6323461845e38bca41c2123cb3b048e29b41ad82bf169a074428142ad8bd641c2123cb3b053a0a6c5518a8906960e0c01f886b022e1c7c3d887a7162a2cfc2f182ad048e05f41d842ad8b2a1d445cc8d89160e2b942f5854102ce22d46b38c450559178e14e8aa305362a2438f87a7167e1ec458a838310d60d2c59d87891d921ba41098fe70bc623943cbcc45100e28ba38fc383069602841d98784891f0d6c634878502c245dc4858257170e123c38f8edb0bb50ece24783b507660574129806884fb144431285e704fa3d4238bccdf091e1e122c2c37d1bce1e5a281c95b149d13561f6808484eb09d478a414f8a6a241c2c28bf504d905260a4814f0ba50ea62fd83a91af90fbe17b83ee87eb166c47043ef926e0ffc370434d91fe3bfa16ac7870bae387a011c5f111362fec6b38bf5187e231c6c88d8f04da008a15ecedf0a0e142479983f50bb907360e6830b2309073606082d5004a073447e80310eae46445cf8f77133a158c88485950eea24645fa8bc30d8d07b63518fb6839b009406082d5057a26540f6876f0eb2158c0e641ed857a00c401280c105aa0d343dc41cd809e1c5c0bc81cd1dbe0fbc869850d1b360214034845503da32c426a90a720a6163a1f7c50305810d364ca87670582022406a85c11856021216ac2bd018219ac8ac85b91cee3ccc05b834d1ff2265416a83ef01090d365d580c0857b03045ae91590cd616e473b8f33026a02dc5d68309057a0d341a7906d07ea0fbc305804f010a324c00b4bad81822d745d5d1590cd616e48834b5d866200c40128f77173e23f43bb891917ea1d5c7bb919116ba2f0c5934b5d8eee24645fa8bc3117523f60128b25004a23f2356cb5d14ed04ce54086ad14f9007e00f85931f1e3c9200fc01f011a04ca328c3bb076605fc7054025804a03022b3cca3157112ee29486250ace1942012cbab023a1ebc5d68e77097600925d6cbab023a1ebc5d64bab8b8603ec5d58bad897611b25d5c5c301f62aec799812f1ca60fec4858eec8c7718ec3eb8d0497471a94522427f8f5a0b42021c27f00850fa61bb83e89743287452d82ef14792e5e50b8a35172b012450d4b8994662c646648ae880370a6c00d43e587ca2baa5c2d02714552e0e3518ac69143228447d4b5da31e296a47cc5eb1b75111e5158b03162223e45344443888e110a5acca450bf629525a9cb0309ba2b825a3ca7d09c629fa589cafd09c62c32565cfed15d52a7645383ac947f02ec042439b94ea0e6c54a4a0b90e228aa500ca69053639c24fec309058127d657985fb160506de0db8b0087a30f443c148cf891e017c46741e183c228da4d6c2e91327079c1c041938c6e064c31a48ff8f5e0d6c70d88ff1c3d262e230808492e7298470e85f1006229ca4b6c0eb05d23414684896c8a7f179c29f496f9c9215ea49ec0211795249e72485789227063412740ff8f5a03fc4898363121524763c18e750f09244e3c287870e2a361a481c0d10109184e38a8eba8c2318443094901a3020b020fbc3b5077609d40fb48ff860e38ca309c613002d23de0c78d7691eb0f4c25b86e291df384c07a48bf917e2cc23cec79d14e51ade35b87748f4728bc5448af701d614c43594191811a06423cac6e3096e1b92256c5190a3e179c4d64395872a338a0b6c0c102da0f962cb8b0c879f1e5453983cf15d6158c25687e2879f13bc06084ef0eae1e5453983e5079e2c6c5868df70b2e1d643ce4795861202d43ab8aa915fa12b43ac876f166228d454785290ac6159413580c1226237dc593865d18a90f963d6863e879f1d5c7a540718182136405a879514b61e5455980c10f2a2ac4060859509b21e5403888ef0f462b041e784dd07ca332450e43e587ca226a0c2c32d064e06141ce44c38e52385a038c4c30f2a01c2261c7570985238e5638b030d462c1a261c8ef11c61e5406084d9016a165411888f1143a2abc2618a5a91e329945778a27111a2e8c67f48ef8f2a2ab2471c7550f2a2b040608795156217ac55947958182136405a8595040e0d2c47187af091e3c2c1c183890f2a298c57f8a7f12261d5c57688e792de28923cac0c109b202d410387af11c6123c1a58f0b06e20e241c188e709ba1e5458d8b1514ca2a04394829b12261e64496892b11221f8432e8b1317ce2c3a3cac0c109b21ebc471848f0696) (q (ReplayFast.packedGroup 6 0x366a0cac76505c2079435d8ed718a105663ba904f0d42419a0a8c03500621c2400c807f0e1a250437481511212307c3bb877506621654163893d02b2179478f822b0b1904b60188b2d16762d0c5528b1715161ca45bf892b183e1f640968ae682b324244838c1f17ea1dd481d815587b62c6a0a8c76505c21bd43038ca680eb2cb403a8b3b025b366c1fc8f80825300640188b1b006a2504384859507b6366c06b867d17a21422089c7091f59043e8b08b2e817716a466440358e12006403f86e9006a02ec5f08883117234dc48f8c450d42034e5888807145502ee59e8b15154629b469b8797123d00d60188709003201fc3748035167a2cfc59d8aa314da34dc48c875717ea3d443ac903a806b00d40188709003201fc060807515ce2d045a18aa5165a2c5c53787290b520cdc65d8ee6806b00c4384801900fe1c344a086e91dbe00d43da8b4116862a945968f6d14de1ca469b8919157a2fd43c78b7f0f22179454583710b1a0bfc0a88250806b1d5c0188035153e2cbc59882fd1ea619041bb8e70806b0774018915503ba462c01a810e80770ddc2ad40358e52077401a892b183e34dc4f640358f1e2dfc2f281130eb204ca00cc0d9006a20cc01d8f830e1a3f3401a903102aa005c06c87090176250403f815910660064145803b009e1ba40948085025a034c425850d09da190c322867d044a0d9c0ca90c304423cdc64d422185c205e46d541958d422dc2094c9410e1a3f34818812902aa005c1cb819482ab3f3447741298dbe04a477b40bb8e1a01fc01a8159003203647e6803112821c2c6cd80d70cfa02ec0428c1b058a1d840aa82db21f2164205dc0d7006204b45c980bb05ba1d8201dc8330e022cea01ac0d9007600d459d81e514da07ce1798a2e83cb0b8424b82f5145d00d601d82e10032036403f81e5165a00d453786a51dae29420f2c03b05c21a8435d8a4b0c0e03be5af82f3145500ee00c80d900621c2403f8941027a1ba4077803b03e636bc0f28ef315f107963748709128204f4018807f01b20064077803b03e61c347e686250e16136c1108b41168625d45048aa5165a00d43948a6f157a3c140f282df0f1e24b4495892f18fe307c662907f05021a245c7883f112a0e542668fc519010e563a586a505190b7e504897500622d0c2f286050c063a9c3f6828912322fd45bf8a8b05f20fc20f2c1e503d6294454581d11eb9088676a8c3112122fec64b890717ea307c29784db007630fc3508a9f165e27fc4ae82810d12215c72e8d8c83e725c40f940ef80320364018870900fe250409e86e901de25c44df81f3940a2cf459f8ae516762cac55182210eee1dd419c85b119a607cc4838bf5105e2bdc3dc8e5d1b1a1fb200cc70d1f9a2504822860900321634230822b825a0212110c91f188a07ce3d2876481df03643868fcd128203bc5968ae103e6247c6228c3115e6411430480190b1a118409688d083e71c24597807f01b22cb4374877705fa2adc35d8a4b060a181a077c0d91b5e036403f82210062036407786e90e1200c403f80d9045625040f9870d1f9a1ca416f87911256307c35087771a6e2af41988a6f05f2306c16080d113163fc216fc0d900621c242b6807f0c4a08ac394894103e61c347e6870b06f60de435089c314122af416f891917ea1e3c2f28ea7072a145c288803514de0be478283f19836240c160439581b236fc3af8af885bf28244ba89c3027a0a043448e5d0ebe2be47e284db190108ae3508b4083e7088407786a115160a8c1bb81f284431a8455241f38d421fec5a141958456006400e80d900621c2403f86e90ec207cc0d981cb1f4a3db40188fd3011603e45cb853d04420e2c5d08194844314f416f82e1075e1ce45b8401981b21c347e6807f006225043858709208a18248188e130dbe163400c85dd02aa05446bf87b70ebe0e5c11081cb072908860d98fa700863c3c1104397838a3ffa1cacf6d22c63b5416cc2d9065f1aec51d42d9809219e20eccb95142d056623083f30d5d037654a8a5f15d62b2c19b864081b31c347e680d9003a233406040d99282037406c80c101ae19aa06ec70d0e16177433580c081b31c347e6858d0bca18243ac80c10cd625040ac80bd0e1a3f34818807f00621c2c38486e901ba07742b080d90cb61ecc47b8a5b02c740ec30e86ad125a146c68f8fde80ff1c344a0812f05b201fc0608edf07e219ac46680d31c46212203fc1d9128204bc018870d02c618247e6860f0c16005c116859108c21b6c38c83951d1601fc1978b3f16860e5c8ab8084872f3dec0e286bb14a90cbe0ec81630c1e182c4a0812f0e1a3f3400b85910e161a2c77787090bca0cbc55f416383b21794374839707e2058c59d8b1715ce1f6448c8bf5006222bc5a1416387e20e5c018870905b207642f289410e161ba420a852702c6190442e416380621794374867702c63e343c9892b183e1dd43ec90e30ca5058e2f2812f00621ba485e8163158218bc3c98595190d19de09783310dd2312c0c686770c5e1a2c00b4677831a0cc42ca868b002e30b433b4527928204bc1b88c4b0a4d19de5a48b728a4f0b640ec85e500620e5c1f884150dd21ddc48c892317ea232c33b8a6d14e629942d485410a4e1e3a33bc70b03b21794018839707e21054374867710bb3b5459f46778eee24645fa878f0cee) (ReplayFast.packedGroup 6 0xc2c0cf83b506623bbc3bb891f108a31fc1cd812506ee17ec53f40f181ba05640b880f081bb08c45988b0d15fa167c06e417182e2288c50f8a2b075228920b8c0c910a60882078c1e514e503765398a8f15ae28d40f1840b113631ec6c540a781ba2ab410180a701e21dd448f8d670462391427c8bb912e6332451189731992179c51240f196162c642f38afa814f037410181b1040608c448f8d67014e2e2453840a7923e359c06e8abb040608c40c18e4509f22ee41188e450592248c4658635098a247c6b384f71246232c238863709f224644368c7f15622abc35b857b1ae6029c0a3844f089a05c4078880b111d060e4f0891e81bb080c33887551bee1d640cd877512322fd40ca8183040e03720cacaf7086e2bf20c1cdf712322fd41a989231196247c63f8d67040608c42958cfd0a3214740ca8183028e11c4212816b07ce065c4118876833737dc1018979138e29c45748b1915f615a41b98a8c832b37dc101823103361dd448c8bf506a6065457282b115d5066e8918b9b0ad106566fb891f0306359c227819a82f721f457440138eae063c01a80190e1a250438587090dd2004c0ca85cf0ac20344284813b0eb21d5405e815f10921ab408988f70a3605ec0c884e314c1004e3ac80130a52063c00c875504222c5457f8b1115922bbc3828b1a84231c2400c818f0eaa044c6fb80130a521ba4471859b1b8e247c48c892318fe2fd4465863504222bf458988008423063c3c7874916562b4465e8af68027016c0c7804f006a00644a087090dd226a433e801306161d543b78179042237dc1d583a5022636e447b903b1256307c4864013831e2aec27a870900322aec0c786e9157e2abc5558ab10b36179c009422197062c0a0c8caaf02530804821892d18fe049450e853b1555044e59e8b45165e2c2c56a8a3315f601fe29d870480b71d6438480190eaa00d43748113194e06440c7805b0dd2006401a87090eaa10e40898ca7032201fc3ab812880ff1ecc3ab8d8505c2063c03f81e5044229fc53d82511509088614d822504422b6457982518b3e1ca48564225948a228c58142219afa24b44958d1f183e3a4466d405b966229cc5868a55151e2bac2cf829b05c61dd402d8ba483cb298c704861714bd06465a28a71165e2a3452991610321060e48c892317ea232c31b835282a3111c5704113994e00d421c837102a205943aa80190e121ba40c185650aba044a0c1c16506e210e43aa803500321c24374875702a22b2c08987b30ede060c7f481d99956415c0ec8fa314b229d454c81ab8b3e327a089ce4502263e420a8c9410e163bbc6dc83291c4e04ac26a411382a2044a0cac7b30b9e15840cf84ae83230a6c171899282ff425c588417b94c6341c54c4165831e329a096d19f15e504967b9901b0a3a33040758a1e806b1d5401a40d18b9e233201ac75901a200d4898870b009a0d3c00c870d12821c243748757024a04b40bd83710c1a0ca411685dd024e005c7dd867d02fe24d455881650bf62aba0b2cabb156e0594821417f8aca134421d417b82b22b0455b87290f2205964958c1f0d4a294c5208e911489056603e8b3e825b035c2e785610a1e3eea092c0d10e1600d4384834f025a1d5c55f80191bee1c344a086e9024a0ca419381570bba04ac36f82c71f76021410182311c8a19f43ba8aaf07ae247c265840318fe12b2092c03501a21c2c384834f025a1d5c55f9131009a00644a086e906e206440bd8159045a1b7c192839d031205fc092808502ca3eec72a80d70ed604a473d893482cb1c2455f80191bee2504374867d07ae100c20e818f09b2080c722812902ca2abc57580bd13b90566068819106e21c2c01a8709069e1d5c55f9131009a006438689410dd20cb430f81570bba1b9c16382c1096604a43b58299126904b611781cb1b723df40c240d1806a44c4385834f0e12006438689410dd206ac18388a902b63334160867d025a02f406885dd0f660214196832904061b7c13d875707ae37dc20b8859123e24b43ba856882272d145538b2f14a628cc7f48a8d054645844d640759e722b8201ac7090032250437487570eb200d42ca805f02c23f24160867d060e1dac30e8ac1135201fc55f8075215a1ca44fa40358032250438587090dd200d45c9867d0f3e056c89887590eae08c40898f05025a1ecc6fb82031c8a05643ba8151123e2bf463f880082b32d145538a8d15f6294c4b68a3282a3080c6fb8231025240ec75e8aca825b0eec13a83b48253383c1018c8682271d643ab861d158201d44fa919900ff1d643ab807c80eb1d643ab8b7d207500d689887590eae1c2400c89410dd20b84183876b0c3a2b0401a87c100fa2afc03a8ab680fb2b943d18b0680eb1ca4202892d1256347c60f8de91d222e8a01ac709158218743748abf1576383c496892b1a3e307c5598ab70d461f64555818f1bd100664a08019006a01d403e88d31b36035c33e85090ed60b0a03ac7091f5a006401a81130ebe264403f89410dd201d40ca8909183e1ddc3ba83310b2a04a41638f408253250403f8019006a044c3af80750dd200c43848991032a242460f877706621dd44838bf50f6a0be4094815b1c1e0dc41da4113806a00643868941022614a40728edf01ae1422089c6e9128201fc00c8709006a044c0968151032a242460f815907f2))) (q (ReplayFast.packedGroup 6 0x1a6c42b450f817a35e415c450b983e34dc37484f505e6273a27ac84309db35e45ea40738cea01ca26cc3f90abe142a1e1c3c31d7113563d889de898303e4196449785e628d2223c135175110ce26285e90c6910662aa80370a1626a4026808500d210642194439870a402c22c90e48417082c34040f581ea093c2c5434d8cfe30bc38e42d5869a390c16a43db90ba2d0a1a6d10d0f050c963308779168908f62dc8be882bf09540af8068841707140e78069045642da100caaf0402266a096c1b714522a0c1b78af081e3016c360805b0d62016c49d4091836e1a644fa407d8122016c078875700fa1d6406089e5173e4644118852b18ea37dc8c88b9f1f66237468288a718fe2fec496820b20761fe424b407d9f66016c07880c100f903c618387af069901f66fb8f7704062e444c1405b9f6601f421c805b01e21d5c06080910eb237dc1018231047a3914838892d125631fc60f8e611aaa40a454340f1818201f402d804d1f663f9c21c87590eae111c0968a5f14c63594530859f01e104b602481d9035604b453d8a1914fe29f4542859f064904b67f389a1170a04b443880eb0a621d0c5d141ab945e2b945838a8903562bda02dc0c108720f6c1838c1b00b61a0433f81d307ee0fb478284d500d112ee6559056891f3214748444796162cf45748afb14662cdc6f08531125a359c63f91231ffa377c10183d9080635721edc0130d020f6c33f443b960a167c57143f19c062b621edc91507ee0fb425b407d9f6601f4060843b134228f424784bb1fce265c1ed8d6707e21a945a9844687b724b455b878f0bd60f6a25dc1fd0e12245433f88f50dc912c649888cb125a31fc6b38d810a5630d471281471c9a26d45ef443b89b2123c060807d1f661ebc3c080fb09621d643ab83710b2a3f9c1188df70f3224b44988d671a3e31fc4658e45226639842768635098210ec52f8ad90dba288221dc04d1e5e0f6421d84bb025913b64788adc89b301f40ec8007091f25dc21c407d816a01f47ee802480fb184c13b836300fa0afc7e487690f0d01f6309827706c6123c3ac80ff016a121c3ab807c891f0c1c3d7848f058101f67d9861d00fa37dc5be8566890f07f43848d690cfe0f4c1fb83ed011e027c25b42c385862c32219c487086505b6575816d166113564818fe4896f1b8c37284b708c513466bd87448023004406043a783b20124314409989a22cfc04c81e309aa29cc56b8ac10f6618fa0f1cb3f12fa135453983a712322ce445f8a5503c61d5c3ac818f151e2c9c0e6829b0cbe2c4c43741e389aa29cc1d3891f1ace05543ab81e289ab2cfc59886a514aa44c48c343a78d8e0e9c47b8aea874f0e9c5a284d1967e25f41e78fb2874f2ce459f86ed09de1dd42cf83a689971ad482588a680f73f9c265875500f5132e7f38755167d12ce26e87e0895f226c63d8da4893728bc5838b1509362bda256ca2f160e2c5457b8a6d09372a2442f83ac892f02f4494447180f62cfa022c7ad0089113e19b80a2886f2a0458d806116fd1096212868b0b1a164425a8016884b04d45d740cf819e002482c441d881614ec6d84405883a0d866c483610809107620e890b01ae0d8c718441d8cfe0fec86c44059b12074c20282c4882b0fcc34244059b12074c2eb890b0a0a1a1215dcc0b05750fc65838a2f11f629b21edc6a5160d0ea62d287e4874b409457b416ba2ce285c1748a568293138c2fe80e90a3902c62f3859b1212241c4888c1f18f6232c3bc8243116214d4271851d0292174c87488b30af605ac0588cd3062e3ca21cec53512350e5e26b8bf71c2d0e362cf80aa82ef18140bb438b87160e3400b43958192344c434437382de06621b3c2e70536322a1a7c6810fa2074c0e580d085bf180c61e41d9953e283c16f8a9501822a647c981d90b3e165c5538a9b0f5a12c44bb875515422aa433287590eae03fc30e8cab1d022a5a0ecc1d915210c964468b9b098507665078f9305be030454a83250aca25dc3aa87570b7a0abc3ac8aa703b22aa2192c2df152a286c54d85431546030454c8a9f0eaa1d5c5548a971bee18b426142eb8b2e14fa16fca0f031e3e4a16dc59b05b50b763eb8dda85b7179c6878dda858f0c1c77f42c38bce167c24d82ea856307446a642998e9e1a54169428b8b863d7c3dd878280f313742bd8579093e048403c844c818f16cc0638c08850f30c44848c1f0b621c7c23c877484f717dc0b7863681572fec0558cf884eb0a8406182b684c3155471b4251828e0f9a112cc0d0ade1dd2110c4e318a908462f88260841713bc10541258a2204920f2c5370c7506c62f889d4833f00c4857419b806234d20cac6a10bdd064601082868307150c4bd41378a56188a00ac031002903565098024810b0354042412b82560212098c131010903e609b8084816f02dc04240a5814a021200ec01d01f105c6522859f148105662f98ab08253140c06ec6a11e39029e51580358d4228ba009c019128204f438587090dd21b1401a805b00261d5c053875501ba2cbc5858ae915f62d148b085fb1c2e24b463f907f15aa0abc55f40f18bf6350206ec0dd055e1d6452d8aad158229dc50e8ab1155e17cc64f40dd8eb208c406d80dd01e21ecc0c840db95d62b8456c8a21158614ec06d40f18a8a0374078812915da288c42980c914c104a61b882310252) (q (ReplayFast.packedGroup 6 0x1de42ca80f709de11ec337850b10860a744ba8b091efe2c8c7b6907b18ca1a0433f850f036a0fec3f982b90416053441c86250a4a15aa07bcc1f0a16078c2278975023e2b9c144882d102a14545a1843b066e1de469b885b10860a74002843f057213cc061821d116603dc18e444f8876307c08f8d370df619bc19b8ddd0ef2216c207844f15d600140a2c43f028a3fcc1e981a519aa20c221fc02b183e34dc37d83370ef211ec3378ddd0a16216c14e87c90fd20c9440d8829106a22cc0df83d3016610fa227c40f0056307c69b86fb066e1de423d866f1bba142c42d8843053a145414487e9102a20b441483d3043a0ad417881bf001210fe0d2902e843b307c28a83370ef234dc42d829d09e6030c459812302e60872207cc1f066e047c3bc8d3708f619bc6ee850b10b6210c14e864d05720bcc014814d0f921fa43f2881b0ffe20d406784f3018622cc10e80f7139634ec59840f786f20dec07b840e843b43147b3821d01ed10ee60f833703c6047c3bc8d3708f619bc6ee850b10b6210c14e856d19f616943cd8aeb12aa268c3e487e90fca1ffc41a8005033a193415c82f3019d067660f83370ef2169469b847b0a16216c14e854503390f2e1e590c487a70cdc14e831d1fe609941e5411f983e00c408f83d3066e1de469b86e90ee22aec0ac86fb156a319435c8aaa87a7078c08f8abc833b0c94459411f83c6067408f875d0ab9047e3ad811e837716544af879a823f0a740f1819d006213b40ce81e3165a1d744218bd50062078c0ce8b0915f2138c14e88b3034e2a2c59d89751386142c458885b183e0cdc40c81bb0ef6090437e811f02360c74387857a8377078c0ce8af9066e00c458484e3053a22cc32e8b231086113c15a80bd0f3613647cf8ad2833b113c3d580310a1622c442d8843183e0cdc14e85270aca2fac5ea82b5017a14c4308843b0eba1d6c0dd89bf160e2a245958af71032138c45981a70cba2c840ce873b0f420dc427a90c51ece1ba411c85a30235067658384e3137e06d400b819d0ace1dec37482410d0a047c1e986e504260c6c18f898f023617e421f85788acf16542cf86570caa2b942af89450a1906ee421829d17d6307c337850b066e1de469b847b0222017445e82b517aa113c31280310ace26ac2da8a7f15da2c0c061861b0cce06ec1924567983e0cdc3bc8843053a165415a80bd03c6159c29485091f89159e19b8843183e19bc3bc811110b60a745f58d3708f6142c3e487ff056a1fa441a8cfb019e02fc3f28bd50eca241c4268c7b0c4e151445981a70f8a408433385711ee510ee2278843066e0a7460f85270aca0ad405e803116661bcc3bc843b09b21922298c843066e0a7460f844f0a4e159415a80bd17aa2fac018850b10b614c45998b0513761bcc69b87790cde11ec088843b0fca13642a28acf11661afc1924531811e0cdc60f856500621dc439e87790ace167c2988f388acf00c460f8337053a34dc3bc86e90b2a1b841e98f31176a2b9437d8ade8acb1d748044527983e0cdc6ee81f300620cdc60f8ddd160e26fc4b8884317aa142c60f83371a6e1de42d2840108f6142c42d8337053a149c2a288b28abb2a2c1728a308a4f19b437c85268aaf1974578453f938625d45bb44ed89da2c2227ac371218a084c37144ed95f213b4596444f889e00c460f83370ef226c427a81e31b9a34dc37480310ee2080c63286f5160513d601881e3183e0cdc3bc8dcd089e26c45f9853f183e34dc37484f48a4f216c74486cb0a4d15162b984eb034a3fca29fc2f3144d14d658185318d422c1a227c031089d149e08d831e889f307c19b8d370df6113a276c4e30fc1078e3aa81e2864b0904790807280070c940018c1f066e1d545868cfb15d50c9601881e382aa000c5938c1f1ff62cfa0aac00310861dc40aa8325006203042b081e3006228d419b80130d021d640da8a8f05ca1932192c1550006307c19b87710eaa2c341928cfb0ac22baa227cb1517e62c1a0aac0031086307c19b8771053a1d543f18d370ef21ba42ca8681036a0ae405e8ac10a121ecc0aa40039086307c19b829d089e000c2b087f5000613b43d9844f0ac20b843b744ed9086307c1558abb1a6e1bec3748ab509da1d64356451b85ca1af44e640038a16216c4218c1f066e34dc3bc847b00063fec2ab8ce1162a28bc4b88bf30b5e1fa43e48759106a206c5448d9906ee0b948628bd5017e0f2c10ec0770245000e60f83370ef2165469b847b0dd2113c277850b10860a740018b1112c22c3c58a818f0cde2b243ab868115de06d415c80bd029a142441c85290e09000e60f83370f161de42ca8d370dd2113c421829d06222fcc10e818f00061d5c471850f0a1a0fec1f9851b04161a044e289c11055146e2278c1f066e1de42ca8bf3031e1d64471829d108634dc374850f0a1a216c7ea8d99022e3cca10ecc1f066e1e2c3bc85af17e6142c42d8b1d12ca2c848af8ddd0cde201440a882d0eb20cdc1888a83200e36641bb892d015e431468f8d4b03d207ac10e444f8182210c28d8adb144a113c715451b983e0cdc15583110a362ab43c587710ef23f1c10182af0eb21d5c06d451b983e0cdc67d450b8a1628243ac89db140a210c60f8d370dd21bec4fd84ed05ca273a285c05500a201b4037805300d6142c4f5806f00da01ac02a805100a6) (ReplayFast.packedGroup 6 0x1de3ac8e711512237c3ac808715021d5c53e8755001229fc2fd8b4700ee00f45468e7102e603fc65584871cc62a1a0b9c7591512416c73840878eb22a24738905b0eb229fc3ab8a7d0eaa00242fd8077207624b463f8e711bb629e43128d67168e063c02d8a7b2262021a03bc759007a2a34544875714fa39c43aa800902e601940318185150201dc53f84c3125a31fc0ba8755001239c43ac875714fa00f45468a8902e601dc53f84c3125a359c05a806500c606145a388dd031e29ec043c087226501de1aa857500ed061617d804504fe1c6a0bacddb14f105ce3ac803d151a05cc2ca8e7115121a8c53c88dd04ee019c420417380721d6401e8a8d016a295c544875714fa39c43aa800902e605d453f85fb09861a8c53c818505f62a047fb8671031e12c453d4185921623720bac0250aea2e1c0cd41738eb200f45468a891ce21d540048757087a05cc00a802508b2299c034417394fa29fc5a385fb124e130a01ec759007a2a220a2c20b039e07140c5858900d2220451f40c1810a39dc3aa8759030a3df4193403d807a1d6473885d11fed00f63aa80090eb21d5c53e8e71018229ec53f803d14f23fdc544805b098624ac2738a81055e29da01ec7590eae29f43aa8009018229fc2fd8a7b0b3e08c44a38e71081614b444e907f028a132c4538c7f07c2307c458892d0af6050402885fb0e0a1de43ba8dbb00790516205852d13b904c62dc80148247403c5524111a0022cc2086c2710ed900be01c826d1b2200ba057c31b0642050c05740f79c4230c413740cd89ba165c2a08c08812b025451c409b95061a6c54240958d522a1201cc039136d00f61218e28807326fc04a8981007a00e43aa89ca80ff26f40e78d88807b270c35089be807300f403f89ab09c600e42fd852318fe24b428880f70e5226fa04bc0510b36371c3bc85790af6090c23781431c5101fe4df807f012b1a844e1407f818201fc2b085b9012a26fa008c0c10ac21eb400840958d321a8c4d98ee1133d01fe01889cb135e17c403f8c7f125a351c4df407f8062272c4d785f1007200f42908537130d01be1158a3e80db08bc1138131024e115c034406b9c9a03b4257405596fe04cc3c74053911e1132013c051004e1104025405180a6014402a806b00da01bc0a28a0910ae01fc4f980c1019a02544f3883302e9025603f89f3028a282406080cd22b20f6433580bd139e05cc4f7806b00da014c037805100aa215c04a80970136102c29d842f110a204c08680eb098d033603f80cd139e05cc4f7806b00da014c037805100aa215c4fb81230a6e404c4628bf519d21ca4502407f828a282403f8755142101fe4e78111028a2824502817313de01ac036805300de014402a885700fe279c34c85631c6e27ea088c9cf028a28244f180c113e605cc1188a0513de025c04d811113ee048c0f284c6822305cc4f7806b00da014c037805100aa215c0a28a090222274c3aa82af142201fc4f3417593d61a645024173828a1d5c5044145828a27fa0b6c55503f102861a580a1029b233c3c2412b825601a20a2c6a11409048e2f385f10199047e0e8811d86b63d6a088c06b00da014c037805100aa215c3528a0482130d6c847410183fa040430987090cfe35a4243847f1f5e362486c410193a2434207bc9ab1c2e269a068c25f0519033e17984d6818b00241ed40bf80322764113832c813301a42e58c4680ef04bc21240099f6600246bb82af158101ce33f868107f607140e780d100d100260048b3f166222ec593818f22a900265758a350eae3ecc0608df71636150c1f28099167e05b456b83cf168a0024593801318661d643ce402985aa0472004cafd15d603041614005823e001400481e31d05002606280bf03f6047c00280730056142c42d8c1f066e0a7458d8bf31a6e1de4120847b0f920c9440d88b300ee00a400481a5148d031608f800503c62d0c24b811f000a210c19b829d056a078c5a18fb9017a28d40648aeb09b23dd205fc11f000a078c5a18843183e0cdc3bc8497022102ce1798a1c80ef307c19b877900e6216c8628f67034a15cc014c073183e34dc12083370ef211ec285802b0fd220d43f288270f92206c42d829d037e338481080b3024601dc0b983ca800b01cc015802903c6142c42d8843183e0cdc14e8b3b137e28bc0028d370ef2033c1798215018a02fc120847b0f921f9441c80f71036209c4038ce1037e241c0d28bf5063e2ff409140f7983e34dc19b877908f601cc120802b0052142c42d8843053a0bcc06287c90fd220e4714881b106a201c0dc9021120e048c5fa8bfc819f01cc60f8d3704820cdc3bc847b0056142c0ce83a880e700a419b88430c9a078c0f98b3a8053047c0f1850b10b6210c60f8337053a34dc3bc8ddd0cde1ba423d86fb01ee13bc0a2856d0b4a01cc32682b9005202f45c787c90fd21ffc41a80cf05e6042408089c316862c8c6e68c6503762b4c57c84e302ea2d2c3594073828a216c60f833703c6047c6ee866f0ef234dc23d850b0b4a00ac3f4883507a615cc414829d05560c44459807303f61aec7b6414581ee13bc60f8337023e1de469b847b0cde142c42182ab029a103c015814503f60bc400381110c4a20e20a2c14d081e307c69b86fb066e1de43378ddd10b605120a6c31105561dc460f81e3023e34dc37486fb066e))))) (q (q (q (ReplayFast.packedGroup 6 0xa220cec0510801066e01c889e831b01443e1418580a216da0c0c051068105d602880390a2d05ce0288039131d046e01c80510235058e01c80510e61057e01c8051059d0556028803903bd04660288039023105160288ee2827701445bc4131807201442504103807213aa07fc039111503f601c8e9681eb00e4028895081b300e40288b4a81af014401c8e5c81ab00e41e640c18072014408140bf80722022007c039001d02de01c87c6811300e43e2408780721efa042c03900a22dd2039c03900a21fc2037c05100721fb202ec03900a21f2a02bc03900a21f9a024c0510f91010e028805c807701443f2402980a22e3a012c05119a5008601c8bde803f00e43de401980a200e439940158072014444340118eae00543aa8759003204c433591590ac200447998e77026a007c09d825904ae093419380211db21b2405b8f3b036500868ac81cd008641ac07c83eb1939007e3ab80150032456409880111e66158433586c9003e054c76c87f7092a02da00fc011039a3722008c757002a00648ac8131003e0084008819b05ee0abc8c24011803e00643ab8131206200542b0915900221d54246872104b200943a286db0506435c2ec40258032004400f8757002a4564246872104b21ba43aa8021004a27a433580bd026200243ac83ef055e235442584250bca058a012c757002a15848ac87c10612009424690f5172500961848757002a15843e08131206219ac008875520f6066c2de808508b2070c4ca8e5509a2092a010c01f00321d5c0989031002a15848ac866b0eaa00843e0802520f6066c042845900d2071c2688ea4804b1234034825904ae0afc18391848043007c00c8757026240c400a91590cd600443aa800913d201240ec823d002e08b47458021091a01a412c80bf21ae255c141898880431d5c0989031002a08f400b822d0cd600443aa907b03363dbc6e784390dc6116443d815f09a202da00fc0190eae04c4818801522b219ac3aa800901b20fec0398681069e24540af86e30e8a373c1d34019803e1d5c00a8019031e461200fc757002a00642b180290eaa009401d800703b23bbc010801f0eae005400c85630052009406a818f0eaa00ec00381d91dde111c86b8385002e117c1b880090b2a3b7c48b8fbd0e461ba4856873e807700943ab80150032158c014801f031e00f43aa8009126646445cf85f100763b7c63a80eb0a360764777844721ae0dc41c286dd002e347c48b892d177500ee3aa800901aa1d5c00a8019031e007c8c88b9f0be2158c0128933007a1d6407f81d920760ddc496892b1a3e078c7ef40258eae005400c85630052022401240298b82311a012c757002a00640c79191173e31d400f802903b200f43aa8009004a24b468f853905d22532014c757002a03540c78345115203fc7f281d71dbe14141968257038e067c07c40258eaa00242f887570eb2383c81d8ce906e222a439181d70e31007e3ab80150032063c47e875500121d5c01280150032063c5cf91910be23ddc0e6807b0ac60af4033801f1ed646146a08eef0b2a00860438508803f1d540048757004a00540c791910be23ddc2b182bd00ce46141838f051a820b0415f8595038e141c1f5808480331d5c00a802900320094010801f0dd20964126825704a63d3c01d82bf058a0c1c61783f3018100ee03d803d0eaa00244f8803b065a07645bf8155125500ee3aa89f1007a002408b80570076076202bc75500f600241938371215a16547ca88d502fa14243b3876b0775007e014867f00ae008401486810392074c00c8757002a1d641f985010a0a01bc51f8cb5003e03f2037c757002a00a41f980210d02073c0e481d30eaa03e40b94057804200a434081c903a6073c00c8757002a1d5400487590cfe3ccc1f980f900ad008600c80290eae00543aa80090eb23b7c03780210d0219fc79983fb07e601a4115812f038a015e25d81d8804300a400c806f0eae005476f80250dd2008479983fb07e619f409d80690ece1dac115812f00ae1fbc07a4057807a1d5400481d906ee1d646558117011e3efc11a8dfd03662afc35681db0ab633b41c040218dd200a400c806f0eae005476f80250eaa1d642868507017a1d9c3b5868300ae23544e0859112c6005c2418465031a06040af8021050a0ed40ec8abf0d5a341c52d406f8eae005476f806f01ae1644799848308b5035e3ab80151dbe04ec3b58c1b01ae366c28683a1016e03d465b858a81af0fec33e8b9280df1d5c00a8681039619fc79983f304561f4200cc0290eae005400c868102ea3b7c83d8d1b01ea1164034814501ae072c037822b031642da0a2c757002a00a400c81751dbe346c07a845920f61a040a280690eaa07540b990dd025e244c8324175805200643408755039e074c12481c904aa2e2c2608173800e0762043c8d5084900a601481cd193900a60148755173e1d5c8c8800917ba14cc01e808718ea03ac8c280ff141e0ddc0d881ed1e9903fe3ab80150eaa03fc03384591d963c0c0cd80f5138a12e42468bc90a1a2dec05b40ff8eaa1d5c8728385070e005c1b5845f2065021e3aa80090be21d5c00a803d0b2a170403b8c8f03b2410c6de90e480ef24b44988c7f1196349c595841d145d00a63ab8015004a170c014876708da0bdc0cd85910e2204ea01ec759007a2a3403b80d514ed) (ReplayFast.packedGroup 6 0xc3ab8df70f1e24b463f84e30121014e4588c1f040635543ba87790af615e437f86fd02860f1c24e804300a5024601e87550eae00440018df71a0a1d6463a812500fb44c403cc18f00b501160018755001e29c45348a65001227a47048a6d19d21a8c4958a5d031e139c52f400f807a003c15181d9016a0a6c3ab8a61000629940088a630eaa00247048df70f1e24b463f83ad142d003e3aa87570022000c6fb80090eb2003c821892d18fe01141004077961e0cac56f896516020bac29581ad1c4a33f4076819a808b003c3ab8aaf0eaa1d5c00880031bee0024821892d008a224463f8ab7156619747668ab5031e2aaa03ac2d70a45011655784e31561003e3aa87570022000c6fb80090eb21ebc03c800f04623bec03b804500f61e644968d1f095a32a4256820f09c60d42022c7af00ee3bec163400f80f2000c008803d0eaa00243ab875900ea01ec77d800f016a382424d872914162bca007c0030eaa1d5c0088df7007a00240ec820d0022000c3d7807900ea01ec77d84230eaa1d5c6fb80090eb201143948ae1001e0442022cb2b0cba2c82007c7570022000c3d7807900ea01ec211800f0eaa37dc01e892d008a31fc1b740798f5e00f43aa800906e20ddc05081d880eb1d543ab8011000637dc01e80091a2e1e644968d6718fe01e4022836f15de2bb400788fb00ea298203cc0791ada3bec6e88ae080f31ebc008800300ee108c7b0407780ee01c62ea8d89180a39e2022ca2f0f5e1d5c02280770b2a01c451140779e4e1e0a038c0750ce213bc517892d18fe1ebc3aa87570022000c6fb803d001201c448e806500ce09dc18789f100ee00e2038ca2f0f5e242c389871502c205740ab807106162e12038c05f002613bc63f8d670eaa1d5c00880031bee1d641d983bb03ee0a54038839f1f7e1dbc0c484670a52146427b840307b20f5c34181c5147d01d63d7830717ae31a4719890a808b1ebc3aa87570022000c6fb80091ada386c2ca800f008a0c1c5eb8e33170d0116277892d1ace0f7c0a8892d18fe197483f8039161d003e2ab8af28007004401e875500121d5c3ac81cd046201140018939120a003c157807d00f2268403a919c80f3000c0e68045001e0abc3aa807d120a00f43ac829b140234c406f40759ada224c3a9862911321f540968869037a290c5ac836e801f01140018905127235b43d9875700220734118803d0eaa00243ac800f0b2a361c1ae878504ae45e40848ceb0536224c3e988991baa04b403a81f1019213f203ad18d0259003e0228003120a24e46b6807b0f661d5c00881cd046200f43aa80090eb203ec63481d919560ddc68b89f513f206da001c757002200f43aa800901e201d400181fb001e02448a384850d562b1403c8ac68123003c03a803d0006079c0fd80f1039a00443aa80090eae1d640b5805b012227a48c88c7501d61c0c1b7400f800607ec03a80f10eaa00443ab81cd046200f43ac8ad914be056414d82e319b6213c459865d00b62b7a001c0f1008a1d5c00881cd007a1d54004800f07e22ba452f8a41040e07640019004801f01d407880450eae00440e68231007a1d540048759001e2bb45858a4514c60c2c1578ac7081605c40c8804f144a05e46c581b5114e210c434417194c62c0434c81aa801f03c402281cd002200f43aa80090eae003c1578a371486294c0b88c9f1429003e03a80f10eaa00443ab81cd046200f4004800f14c229c452e89430bf6167c83f80b798fe06c2007c0450f66073401e87570eb2003c57d8a43061646440c8876f0a52013c5118179019206d467c8bff10d1003e01e87550012003c56a80798b3e327c50f400f8eaa00242fd803d053601d407880110eae07341188759081614b483f8c291e22020445386650cd2210c0078b25166e004c34081b502f5003e2968bfb186a22c42fd859f000a33e4152806b0196003c05b888f103601e203ac0f10eaa00440e6803d00121d5c5798b0315c201d45348c9f145503c63aa81cd008a03c40d08ca683ab2c0c5978075036322d448f892d0af615e44e681b0834306843aa81cd008a03c43ab8011046200243ac913103aa2bcc4fa8acd00ea2c7429683e319fa226c63d812483ab44c40d08755039a011407880110eae08c401e800923222f74048840b0a5a41fc4538c7f17f624b40eb81d9068a07543e641d786ee40643cc865d22bd0756898801113fa1a7405e8cf9160106863aa81cd008a03c40ac913113c905660e6895281e30abc0784045839a2ab40088ab1039a004401e875500121d5c3ac81d50c3a2abc0ac8231016a011413f8a5b03420a6c45988a7040107563aa80090eae07343ac8aaf0bf633945be879882b305640ea8a5b193e28720eac1d5039a1d548c2913100b5075655b919522fe18cc3ab8011039a08c401e875500121d648988201156228745568a5b114e17ec64f829b0fc211142ca815915720cc44bf41cd839a46140c78f95039b19cc18581650ce60c2c4a68673060e27a4170803d0eae464463a80eb03fe00f414d80110eaa00240f382d31a3e1a7c4968b0109862c82048d1910bf60244583405180a214fa0e4c0510649071e0288e288387014471c4039807212c20ddc03900a20e320dcc0510072110a0d9c03900a2219a011c039004502ae01c80510155064e01c819283630144254419f80a2)) (q (ReplayFast.packedGroup 6 0x606244847c82f70e141db4179808206620b8c95d00de067a0b7c0030a6a2c220a5c14b030105b6334808882d72cc40188b0282d317948558df6828b2444465813707ba06ca017cc45026e00ba05fc8c9123e24b46c886350eea1de405f8475028904862598ae68003002c000812082cb11e40e341598bce174a0a8c29b04d104e65978b111d26371a09bc9111196241c5fa827a825b073c4de41258b5a04e2090c09107cd044e49888cb1a522b1401c8a5c815302a40a08120821f03240dd41098676035a081c4cd0086225a07dcb41166a2cec59686650e4a3542078c079162903b637688e5123e0892043c0871049037e77d80df07a9036e06d80df9492135477d870903fa19fc1fd83f3180a0a2c25b897f0492362206dcefb1699023e39580848117023c045824e816f1e9c3c3878501b602dc2728389071e2a2c5528b35165a19940188b0914621d6c0088af91322088205bc4e50f4e0ecc59d8b2d016e29bc1829124816f2c5c0188b09166a16545a78b231216175c57384dd0eba2cb43328a8b053602da06dc7a717ce2d3205bc365146102d60b08363058102ae0d4867b06e902966028f468143086410b81b8812f17942c78df68123010c43b407f85ba2e7203bc077089901ee2eb807a80fb011c0b6807b921601fa03cc27d15ed01de444808480eb0e447ae406b83a226f202dcd690d09014e03d8630808b023c17f838b18ed00f6515853d15e5008e8048c1680271be437b802480232c5c57c8f490bce00c4584400f8b0215f4081859d0075000e001875500261d5c0078abf008a00446fb803d0012016c55880531566166c55b802314b5016e0098a1c80a701143aa803d0022000c0098ab105561d5c6fb800900a6166c55940539566138c07585371ae6253c05b40458c66004e3ab8013008a29843ab8a23001e1d54004800315de004432c8af31bee2bdc8c88021226201e4562404580261d5c511800315de0044576804500a62fec47d8ad9031e4642029c75500121d5c008801300062bcc6fb892b0f1e1ca457b40458eaa00243ab80110026000c577800f144619645798df7158a2bdc010c72918ba152a009c7550022003c3ab804500a6004c51981130006003c58c8b2f09c600f414d83ad114e2fec47d8ae9031e38b45924013808a1d543ab8011000637dc010803d0536002402984e300b601ac0098c8901da01d42618a2e80eb24b44958891183e22c440c86690eea1de42bc8089067e0cf4237803a802701143aa87570022000c6fb802100a6138c035801300ea2e7c1a9818f125a2b2463f840b0a4501d6271803d05361d5400483e903b201d44598893112224ac455891f12cd01d627187550eae00440018df7001201d4453892b0d22148a03ac4e30eaa00443ab80031bee00f40048c1f11621de42bd8331022e314c194892d06e2347c63f807480d7016c02980030b36289a02dc0210026011402984e3007a0a6c155875500221d5c0018df7001203ac172851b00b601ac0ec85290a6e14ec2ca8ac903ba21e44d883710cba3a12035c045007a0b9407580210026014c14d875500221d5c0018df70012008c05a805b89c614743a188a7115a22cc42a869305a5008e14d84e31cc60b940758537075a016c3158743114e19743948c1f1162025a010c04500a6138c3aa80110eae000c6fb803d00122c442cd83e903b228ac29b8bdb1a09004e022805309c600f414d87550022003c3ab80031bee00243ac8203002639bc03b896916222b84566805b193e01ac01190ff1a0233f41528021078a317c6c7826d005e211463f84091ae601cc42b82cb01120cf40d382b2805f232401740779bee002403b8e6f09c6320403e8add202e2b0c63f82db190624b46c8816f06fa035203ece6f09c601f44b0830f1592229c6ad80aa80fb01ac2718c810536020402d8023184e19a432e80210112363c136807280ef002464f80da80b7138c74088b311220dfc45388c712560eb401740138842000c008800f0406011402984e3007a0a6c3aa87571bee00243ac81ab002619c434c86fb13ca2e7c2f089690d6e2f3c09b80c304f1004e001800f0eaa0044101804500a6138c01e829b0eae37dc004805b12d22c445708b1d0a56008464f90710046004c5d98cfc80b701143ac8755001200443ab81ab0006003c210820300a6138c01e829b1bee398c39484c31a820b34496892b12621ba437f86fd06620cdc19f8d6718fe2244458881911960764334857b0af201dc08b805b0cfe0ca4196868b040e1a041f68387035e00e4052801712c2124c0b44053807a01143aa8011001e1d5c0018df715fe014c10188e715b5014e00888e300222c0c0c78b010d322c1a022c011008a298c0088b030eaa2c1c471869900fa2c02022c00f000600f43aa800909c60114048810f00a6037c15483ad0141037e001875500221d5c6fb80090eb2229c63f88b1125a40ec1a983451de1014e022800f0eaa0244087800309c600443ab8df7007a00241018e4500a634144538c7f17f631840d840538eae1d54001800f008a391400882030122043c2718df7007a0024517872912d22c440ea8ae1004631fc27c8621017a014c7f28345042102463aa80110012000c3ab8df70f1e24b463f803d0122391405083ad016b14ec5cf818f1591028663a913102c902463aa80110012) (q (ReplayFast.packedGroup 6 0xc18e890503fd003617281e280070cac0ee800f00120c740ff800300e20732005c6a303bd000e0ef820304aa1084007800906560434018820d03be080c37886ef043a079c374800311ae039433284dd1122239444988ab10de226c2cb8725042245b427c80910bda17a4052800b001a11241df857f0db21a5c0a08263018102961ec81dd04220f9c43b8043019606540f2409189ba15e40b384490121020610e81e70b2e13740ef821103da00441258e45014a020445a886f01fe059c44d842109f202461f38141012103fe00881f903da08c40db40a59c8a45b2009c6810cfe24541e8848b0efe0c240ab832c801f0734374832b03ba04340078121046e0294009834b0f12008617482db1b8a01a2009c32b03ba04340078121046e08340f381df0042029442881e503f6014c10e81ff002602be3af820a8027199410880af125636d474e8de506fa01740378085111e004c28a833f0196247c49088451d52224434782b901fe069466b40af8b521bdc37c86ed04222fec60f87e10a2a004c0ce802901fa22dc0578db51d3a37941be8084815f07a4108892d126223644658bcd0d8610b4215842709fe18d431e80c90bee070a052c32b03ba04340078121046e014c0ef81e7041a06ac16b820b039a0d4c3328b7f12560a9c42d892d11223aa468f8377043a084410186f10dde02946cc831b0432086c07e808906aa04642d5813f06c102961bb86e906621e2417482db00d2073c05282130642050c1aa881501fa02bc0f48d4a86c317d4262863885af0434007820d03ce077c3af8020846f08340ef82d703cd048e772878505b63ba2010c1ed002241ca007c353039a0cac0ee821d0dd2003c1a587890b2a0b8c10185eb03be048403d81f90042078a007c1df0246073419581dd0dd2003c3c4835b180a0fec286850711aa08dc17b400f843a17ac106872f0cca048c0d5810d04221ba43c4820320e20cc437886ef1cc6003c495423798ca14940f8412383560cac10681df03c6087417185eb1b1208dc0ee83610b2a1dc43c582111b7624c4465800700f607e411280211cb20dd4091431f85d20c7a185c55507f200dc0d189a906c21064033830a821b04340e643558de21bbc0124123808623b438340bf8bd602fa086c10d04160cac0ee8123053607944288120821b04341a9c31d03fd0d4629480e51dc208921a7c8d50a1a14241a2c3f90ebe07c21a0c43d05f5043619581dd0dd204340d5829d03ca2f6400482f906b608743c480530b2a0d8405a81e701ca01d45db82db0453226c2f58c24821b08741a58383007e1e243c28327022e055c0be85950f4e00240298341068a0b6c114810c868b0d2c1c1832705f20bfc77543418ea217ac4b7878e863f0b6c03441afa3020cb434581ae85af08742f584dd1cc50b0616b82c1002d0bbe3c2878305b630120d6c2ef03c5003e4588e01001e15dc2b981ac801f22c442d831f0d9a086c007433b824634620c3c2fb030e05ba19cccb30fde414c17b41ad8db215e410d84e903590cae3388322864b133c3e78a4e8647083410186eb03b90c7610686ed04050536655834b02990a463b281e481a30344148414f8be2053a0decce7037908be3d3822e861f018c191430b8ada177a184c56d0bb50c1e2b6846282df16440b742fb8b1605ba17bc58d02dd03e607c816e85e317040b742eb8b8a05ba174c5c902dd0b9e2c3816e825f04bc0b74135826a05ba171c5c302dd0b7622a816e85b7171c0b742d78c3205ba16ac60f02dd0b4e305816e859f18240b742cd8b7e05ba165c5bb02dd0b1e2dc816e8587117c0b742c18c2a05ba15fc45102dd0af6230816e856711640b7412b85ce04aa157c59f093d042619c8108854b0c4481d40c78a8e031a14cc25922d10a5601e8f72839315440f640998abe0262052c0670149034e06981de833723040d5402d805a066a015c02b039108be1ad871680db08bc036428f851e0842146c7a504050a2e2c1821c85132dbc10e428589e206aa141d103035509fe5ad81e684fb2d7c0f241e183c2088213dcc97042109e62c7816e816702cc52d42718b2605ba12bc1df04ab1a8c0fc41218406077c35282208007000c09040118006004205bc003016d03ee00180fa8247000c091405180060142123c003048d06560018194849b000c1dc424b800639f2124c00316a108f60018fc4846b000c7b6423180062d52115c0031e89089600189b88443000c528421d80062c5a108c00312e9083e00187ba841b000c59a420b80062a2a101c0031675080600187b483ff000c5a041f980062b4a0f8c0030ad507b60018af883cf000c57341e5800629ba0f1c0031461077e0018b2c83bb000c59141db80062d320ecca2b0d3628a20ebc5090a1a15541ff40e58006039201ec003007a2cb20eac03d075d07460018f01157907360018abc838f000c4c841c5965e000c7d541bd8dc601b437041bb800612aa0dcc35b06c21e1a0dbc40b09c634ca0d6c11b001d03a627181ad112203a447280a0806300c40b7400f801e16642be40a18daa028436941af835e191a0d8ca15075a290a0d6c4e3124a14720d5c1d9154900260048b4283530a6428f410d821a0ec2038c7a700e2063a0d0c26d028906461be8ebe831f1e9c5f74189845a1c62095c29b163d01b6116822700da005c229845d0255) (ReplayFast.packedGroup 6 0xcb406f8765120e2fd463d834d02f601540ce434d8bd60d34350829486d704644bf40df8e1206ec63280de80fb00340ed834706d60cb47f3807d01ca1d944838bf5055a0dbc2f283750d422a145bf8a9e86eb096c1ba81cf063d0dd6091825b0efa1a0212dc1bb06960bdc12d878886df00343b289111196241c4268bf51212210c1b781ba80fb076c03e88ea86df40e460a82a5040d0dae00681db068e0cb41b780e50eca2424421836b0d4209fc0fe8a85145603240da8c7086d7241c5fa8a5714be38245bf836a86df06ec03e80de86d702a40bd8a58865b0d1c144432383760e0c435406d83760e0c01f8def10d608b40368135025e005c5c380690dc212f419140db81b606ea054c541120e2fd448485eb011f165c6f2808f102e02a2190c1bb06960c8404182e905b601a41138def065a0e8c4804149829206ca1b2cfe7219d0a96147800d0ee233dc5438a2d14d60a6c2c282151a56060c11f819382d2064a0eec1dd05ee04d400b41af83760d6c46181af1931070635c81c0833b40d4218405580aa0a943c68e0e813b0bec17b841b013905ee04181bb05d20b6c5c38069044e0672041c1bb06961e2404180ed05861b7c0bd886a86c728bc2a68b1486c340e42f5836082a72a2458a8aa306ee054a1b0c4371535078686181e086bf00d43b2435583760d4e1ad8d1486a31aec5268d5314710d3626e8df2868f06ec19dc90503b506e60dc81ba82db23ec0f14131894e1b52020c5ed008218da083c81902da22ca03bc5eb09ba24244838911026e2fec4588bf50262232c08384f70af209b420983c100ed0ce653d854115010cae2ca8c08820f169c08340a989ba2fec45884f90152059a191c2db02590a3e147894284f709ec4ac43219c6a0ba416d893f1c3d048e772812305d2242a18dc4dd0b423c1a16ac13505aa0bda149cae1052629a2186cfe70f2224b462283078eca09fc2a383190519040e239810285af134c1fb82d685cb0dbc0f1418588ee0612153c1e703da136c11e82a685af0acc24842bb987630c215cc12f00d10a9e76081e2852f26646018236850708943b242638a0e1754252423183e22354118850684b704bc485425384a635f477942598f2a0c1a129cb3f1afa2bda10dc21b0a1108ee50d83ad152d08de70b878f0bd62bba118c16f19660bda10dc1870672141a10cc99d040a0c92050c2b302dd00560f384dd0d8a000c108883b1122345c34788b506f61b5405085a10029084e105833b0355083e10e88f90011054e60c82e3041e054c60287930f22179417d82b31fcd054e3c98c190bca054a0ebc0f119462bd20a9c2e30f120bdc17d90bb010625fc15e815303ae383a107c2e30f16083c63787830f0e096417d82f7178244d20eec2c305f5006e0f1820b001a006c0f241c585661b920dec1bd1701070e0028d58836f359c448912b09f906763ca8195844e3ef40bd82e7212105a62d585a706860124432410d852e0d1c113825a811f1cb46f2808f0f1d00360868b57001a07920a1c90b06be02da0a0c5fb0b3e376209fc069025e0bda09ec2c305a60bea017c90717ea17ac2cd802e825b0acc17d411986be09da086cb57041503b6097816e81a71a94350822081570b1c3a0407b80be01ec05580b38abe38da055c1c7080e1d944838bf51cd22cc45958f53130901ee090805f87f23134130805f0b9a01ec0e38b8d017a31945b086830dd2242c0da8881015602cc10681df040607940f680110cca1c940e6818f001241c4496892b108a31fc70086d3087a20dc15b84030ea21462059c0ab00be01ec5c683f90d0606d46178b61017a09842e680b304fa071c3b28909120e210c5fa82b7053629dc3ae80d3018902ce0558c4d00be01ec5c68c65121622041de813d07f21a0c0da86e9185e2d8405e82610b9a071c3b8818f04fa0aec3b28909120e24444218e0117ea204415b8f9b0e9e0a7414f82a10112218c1a1823b01a62ce423886d481570fe45b080ab16be029e17980a68157098402f807b171a0fe45b088d518ca1ba428385cd041a077c10181e503c607b410e86650e4a0b940e6820b031e00fc004828321ee24b44958c451c021b4c21e80ab02dd025e8388f530d4203c202fc26116c6017c5c688d501da1d04062835107f23194186834d0906025c83881c5125a24ac6228c1f0eea043401a80b2821b1d94059c21d0b3605ba02fc05f1c6d00d613e8cc7006a28aa02fc59516c603b413083f90a52157c062811900be04b408680b30ec90436062890717ea034e0b49070816709f401a80d280bf1654062811904021ba44d2805f04a604343b280b305c2194208cc20d040607fc0088dd8821b03144848907183e2fd43ba8f5520e103b6018826104fa071407480ed023204342718ef882330984594803d165628ac3b286ed121204e460f8dad0e81043607680e904c209f4086875d1d9d043614d898d0fc21a84484880d0ec903b6130827d038a00c4106800303be080c0f181ed0cca138c3ae820b053603ac3f0889116da229c07685951c1a1d041a840e984fa03a40f182e50eba0432074c56504f902ae14e85290abe034c01a8211041a000c10181e303da0874008872509c602ac33280e8806b0bcc01a410da012082a07fc17b0651030607c82f6814b0b2c166806881230df4037400f8bca0bda001c1cd0646)))) (q (q (ReplayFast.packedGroup 6 0x1a2023c1bb000e00fc66f83051c6500fe00381bb03b6063c2ca890500e209f43ae8037007e2a2458a8af715ca03c483b403f800e076c0dd818f120a1d7402280710f1600dc1358999001a1654338827d00621d94484890712222fec4268c7b11962dac01f85e71de501160dd87a719560e240a6403f8c6a132435c843313ae23ec18d84f71c9a2d9431b804101aa065c134881d103e200c439825101e500de3ad8006806b037c02f4007800e2172010c1bb007e04bc48580210455007638481bb01060c7c16d8194800f076c1a381bb008e001c58a801d06b6047417c81d3048e00d418f84050ebe25fc59580791ec6398c5994035800e28bc0ed81bb008e007408f8a4f05ea385405e8347162a03342028ae4803b001c02381db003a00d401b9040806b001c01a801d068e2c545178a6d100e241c5fa804703b6013c7f3878f0ebe03c201ac01d068e001c58a8a2f14da201c4838bf5008e076c06f82e3009a086c2f18076803b0d1c0038b15145e29b4403890717ea24245fd81db11f601545724007808e076c1a381bb006a001c08f8e15023a0be48c081cb03a6007418f875f02de0bdc25a818b01160e2c0fa401d808e06ec01a80071c2a460401f81db023a074c0e580bd05f2047c1a380e5003a265c2f580450f1e1aec4968a411ace38f2022c7271e3500760dd835b0e1225fc76380b509020c22003c347008e076c00e8007008a01640cd81bb007e0c8c0978135121608ac18f82e7043e088c00b80f9082e37ea02cc01d064900de0dd803f064604bc48a890b0d01007601b8347006a011c0ed8fe711d60074144827d03360a7413f831905e63c2410a830d1212241c199833506260dec1bc88431c022fd46958bed177a03d406b81a70d4236545944045806e0d1c5b582ad0d4224b413e8d61145500760dd82ff06960e0c01f832302fa0114893823304ee07bc093875f003a378a01bc347006a011c0ed803700da013c003832e809f01b40dd82ff009e07f40e7831f06d5013e38481bb05de013c02c897f063e0ba416d91291f5e0ff4370905d139212f4181827080b306ec602835d0756071415980b91ad2082201bc1db0e120d1c01a80e5008e0b2401b81e1000e1d9403089070bd62fd413687930d4205142cb8ae0806f076c3848047037623ac0fe867f039e0fdc1f6811904ee25fc0ab815d007e01146b4809f04b100d60ed840501b6011c0ed8347006a0b8c026821b00b207847f380770bca1e3c4968c4505060fe401b819c80ef0b8c17b88d5068a143202cc1db01b60162026c2e303760d3c01f403581b6076c1a38035009a01dc1fc8185033901de01a81e100ee17ac06d8347044a1d944838bf519ee192201ac0770bd6036c0ed834700be3f9c112878f125a311401a828280ef036c0ed8347132e016602f88ea808f076c1a3804715122c54517836305da01f45728765120e2fd403b805914da02240918364811306ec1ad8bf506c213742cb839280b30d1c58a82ed0eca241c5fa8b331bca2444465884d121238044218bfb15ca25c40ed8671014621a409580591fce2dfa02cc23f019223ec3b88169199239341ee84ff0e9a137c037807300ba21844748089111e0d0c0d2844b00b21c1c36b407780fa011c1a38363151228bc1768765120e2134484884317f62b9458a81db03761b140548a6d06b60d544bf8a4f0b2a01dc1908aa301262caa054c0c9014621a4198810480fb076c2028047068e076c58a8a2f01be29b4403890717ea054c03e82e30bc6096a03eca2f14da201c4838bf500ab037c156404783b60d1c02a8dab008e03943b2890717ea02a4080807d02460d4474a412383760d6c18081af07460ca48c0812f20aa242c18f822a820302a402381db02460c84080412383b606ec0548709068e011c07280551b561d944838bf5038217ac60c878f0d420dc439181bd200102a60e08347008e039402a8dab0eca2424421890717ea213448888cb000e02a40eb85e5036a076c74a812304b616543be826f0cf203946d587651212210c5fd8b65072a2e120ebccf7054a2b8a0e0c34700aa265a0dac0a9068e011c0728055132e36ac3b2890717ea17ac35d8cf7149902a602a8047068e001c0dd81db0e1202a40728dab0eca242442181b5063e0b6c16c8195832a0b0c18741b592fe020c198839a820b25fc0da8595020a3042054c1db0e12011c02a8347000e03946d58765120e2fd403085eb0f1e1a1c0548dd280c30d1c0728a2714ca2b7454d80c909ba0cac115404783b6101402a8dab03b60d1c06d8047133206743b28bf700c1067603d827c80c3011c06d8347133201546d5876503e2241c63d806105c608c42844061846e018439387a9150e0eb457a404780aa076c0ce82e3008e0c920cec0db00aa01346d581db068e01f44968c4505060fe40c2c55504c501f6156899680ab076c0dd835303f6076c33883470ee2003403e8999051e01540ce87651212241c5fd88431c022fd40c2836f0bd617c42fb85f5026625cc57a8a2315b2075c1be8d530e4e0324051886900de017411f8825111e05a40df84ff0cda069420886d8830b266400687651212210c5fd828f1502289c0308a6515de25ac56e82970192028c4348bf117c608fc0c2419d80aa0d1c03e8999001a076c02f8765120e2fd40e04055868e01f44cc800d03b6) (q (ReplayFast.packedGroup 6 0x1b3c71b829280431a8400c401785aa04f400b401d858e1d043af806c80332cac7348a6d03e607ec00c897114da2cac001862503b61d943388909120e24445fd8c1f000a2fd463d8811154628bc00e82070192020428a8031167e00843af8af71ec6223414388470b2a008c35383e70fbe21dc08a882306e5008e1de840d028e31e42f280e1018207bc878402194da25c43b28909010200c459f8c1f145e076c3388a890536008c35387651212210c434890717ea21341b381910536307c28a80c91222204448788db0042319c39a84a300aa1d3427084df0d2e07a404381be80ab1d944848c1f0a2a03245fd8d1d09f622cc2d88001003d008602b807310421f740bc8ea0803b00643b2890718f6076c001801d167e00c43ad8af709c61d7405983a4803b28bc00c8765120e31ec5fa8a6d121200140ed8b2b00aa2bdc6df8061003a008439b839680c3000c02fc2c70e8223aa02ac1db0006154c04e40338c0a0dec3c9401983b614a4517828d0a9e38dc5684003806e04a4144801904fa00c40198b570b36015400181c7051e1d9448489071222307c458800518f6232c6f5866f1b8e1bf4024881b00e23bca001c019006209f40198b5703b6028c03087651456000c48486e917f623ec02f8ae080c31a8402ac019006209f40198b5703b62cac4b88a89015228bc3b28909120e020463d83ad15ee1a9c050401984fa0a24062803316ae015404f87651212241c60f8bf51bd600643378bbd0d422a143968de50ffa215a00cc03316ae027c3b28909183e37ac48888cb120e2fd414781db16562a240c88e9d053600646f28b33010a008c01485ad0eea11d4503806080470cf43bb82410045018623485ad1dde1dd43748475021a18d403485e5025e0182038cc731ae61fac0ac405f98ca23aa019c75d04fa029c06280330ebe0a240e38765120e2fd403882c9012a076c3508af31ea62a7c1ce814f20e21c8c0488dd28067076c1648b15145e0d8c403807100be241c5518bf50ebe03c457b8e0f20e209b43c7814f028a00cc6e98595069d02a64cc85410a920282051c1db0a5215042a480a111d638dc4eb40a195a20984572409f83b614a42a08207013b38dc475405596be00dc062805505522a6c0e18a8080ab003402a807111810156062800d03b614a42a08549013a38dc02a8a92813b0ce41428dd3038502564cc829700be0aa2048c3830e32089c01f870b05e20fec1598181092100fe15c90bc806f00dc350803e811f430c0d681e48117167c68e4089908a311415b82908107123c3c7408197f6043c67c407d99ea30c203cc4dd0b3e14bc1438c31057632044848109183900b626d866517f638043f08847111a1b4c14f82a108ee0f040164077983e38043ba86d30b2a0d02038c005180d01b61638553059e0272030c271058603fa00cc909120e307c5fa8deb048a049400c802480bf241c5fa8c190bd6166c0d04055800a24243b2828b0a922b5c566805514f1016e1c1832680b3058c761806e8033379400c878f0f2217d40484055800a213c0e1868d1a79000e001813880a7000c07d404f80060932026c00305f9011e0018200808b000c0ff403f80062cf201bc003165d00d6163803503ba0acc116864a806b0b1c17d4033920e2fd416481450b2a028485e4021829235f200ec5fb0ec5005626e810680270cfc2d980cb0159001e2a38a2a8007001c09080130376001c10181ed03b619c400a800900622414038818f028600dc05b84e30eba0114602834b08d2120424581ab00b6077c001820d0cca1c940988217010100560ed8013000e07b400e81e709b600cc1068053002a077c009800703762414332820b0022084c73188510536079200ac00703be001c0dd81db023e07940198053041a00740f38671002607b433280210bf600d43d882d103560a7400a40358bf61e2c101821d041e1a8c2cb80388043001c0dd81db023e07940198053002607b400e81e709b61e2c48280110042397c0d54033800e077c0ed81bb0066004c0038011003a079c0f6803f041600d4172403f8f16076c0dd8033002600747228007002208740f3867103da080c08f81e5009e165c2618705007100de00381bb06b602da01ac0131c8a001c0f38011043a07b410188a718fe24b464781ab011e05ea009c1bb00260d6c68a81da802706ec19d875b0ebe076c00380090026014c106800303ca003400e800703be19940f3820b053619c40fd8009040608440f1803503560ddc6a98381125a24ac0f488451122380407e8869097e20941334035800e087400481df0cca079c105829b03c62284072820304221dc418883750bca0b0467b825d125a24ac49888451c02232c43480a3097e060c11c8192803b001c0ed8203006a095a009c03f0e12001c01b8047046a0074009822a808f037c01fca03006f001c004821d03ca080c06d803703be1ca40ed800703ce00240f1804f045223ea01bc00701b6079c004821d03ca080c10581df0e52076c01b801d03563a7c4968d67108a079c0f180e5015100de2f5878f125a359c0b640078376011c00389051405001e02381bb000e00fc117835b19be1e9c018804d0612018c0b0815d03ee385417080370a0602540bf80f7120e31ec35d81b0809b011c0dd8007007e1e9c0dc8a02808f06ec003803f045e2f6418280470532) (ReplayFast.packedGroup 6 0x2c48383068017002c76780108043000c13f828901ca25242d48909120e2444667813717f6307c5fa88cb0662309c1ee8d1502e2140a00fc94702aa2a2200ecae1159637a200dc00305f2018c1ac815b06da07da004c06712820acc7634005800a002200bc00b14f9004e2d986d080170ddc1518bf5109a002c4e64011953e2a141bb82a317ea2134088800b963e310c005400d800a33ec0a58cf88017322c0ba40098b3602fa002c2ab0007000c0e68003156e1a8455d8003801600343ae800303be080c12a800303c60794008800b011e088400d803903ce08f40f681df0406002439480130ce200341648421000a06ac01680170bf6012a002c1df03da136c64087290422011414e80050852229c49585b102ee1e440b880d9123e21cc6b3824b2256211a009c0030491004600880e90015004600181df043a080c00482490e521a6400981e7003607b4008802319d1006e005875f0019004e001820300121ca410e804500261a8c0fc83f9003632441fa401b800601140f2800903da33a449580050356002c006807b007e1c2c632401380060072005c00303be004c018820303ca01140ed801b0eb607b4271875d0416002c0fc80b3003e167c0f3401f83ce0a6c0f681e3047a2234075889b109a31ec0d4886e8037000c0ef820301a6004c01880030042079c26e8045043a166c0ed867103be080c0f281fb0eba082c14d81e301ca006c4508027199219a419e889b17f6007c0df884d118e038c412804108660544037402183b6000c10180130062011410e859b03be00840f6807f03f207b4018804518ca078c3ae86e904163c5c54e40218006077c00ec01d0405004e001800904060794108804503be1ca402481e7005607b426d804d0356004c26181410bf6167c495820d0106013c45886e90dfa1bfc19f85790096009421e820b06d2417414d849310321132009c0030406077c12a800303ca080c004804903ce00ac026824900420114028831d041a00b40ef866503da136c10880450536004c3f0824b16da398c495891f0b62181430180590cde0092016c003041a011418e842103ce07b426d820303be1ca4338862503ca08440f1823d005a320445388f312560a9c3c881b304be09943a58053097e0cfc19e88e51ace040a028c00303ca080c004804903ce00ac02681ab03be0924010801701a500fe777803f044e016a01ac2cb00a1005e01a80a500a23bbc034812f0d16005a028c70b05ad01360f681df0422011414e8005066e24ac019895d05be05c448f884504960ad4333866901860142015c0030406077c01580d2809701142cf80090f1e013c495833111623c8c08b816680570154001804903ce080c0ef82490042079402281e300960c7410682550cca03240fd851100121ca43128211008a1d7c015820b059e0a6c03b801300c2325442788d711e624ac19e80e70f1e05d424c84a301a206345e6883d0b6207a407e8b6c8097079c0f1803500ba0954015c4dd019207ec00487290c4a084402284210ebe082c14d8013005617fc300806100ae01cc04288210fba01340cc804b123e2464407815f01c6042a030c1eb06fa0e0202ec2cf014a04b409f402b808a167c26e801300121ca4108878f009e020c496892b067a1bf44228891007600ac13a801480ab000c004820303be1ca40f280450356070c0574049804200e600182490406077c0598254806b1c34086402383da01142d480090406079401184210225009e06485a90ef202b448f87511ace02ea010c0030406077c06980030012080c0ef872903b619c410e81e5008a00840f680110d4633a40fc892b000a06ac01181e700f63194374894107ea0d2409782eb01da0bdc16186df0cc6093a011c5a9007100860fd80030042079c0f180e5015e000c10181df0d4601140f2821d0b52032414d80ad067a004c004820303be1ca40ed86710422008c37e82811a8242b448f85f70bea0df46b388d90112017405d8e4d003e21fc1e4813b0d2d008e014803b004621d44968d67036e13fc26f83e6804737943968e9d01090086001820303be076c00ec26104a900666e387750b3e2b72001c037004203bc13e80210006076c00e80190d9e02cc02a401d800600640ed8021004e2a1414d807102d600745798023006a01b430286030092018442b86ff067a0752038c01315c202ac367406183b60a1c02f8ae080931cb41be892d1a3e311466c85130ec900d614d816b15e628ac0678907109a2e9c1b88060804f006406e800303b6008c010816b0706018400e8af3003201b42f286050c06012401e835f1212307c33780270a2a0cfc5708ddd006a2ca2024c38308d20a1c777803f15c2016c0e790b9058e088c20a80c0804f07ec0b5838300c22bcc4b48625009200a4410883f112a066436786b9004e1334515803d019e243c4838911198a2fd440880d1022a1d2c06486e918ca2b82036c1db00fa1b3c0598ae080c31c8c7f381890e32005c11380a4803b000c00c801d00421b3c2ac81db1c6e015657080551455007600c80dd0ebe0084542829b00622cc44b481db0032000c31281fb003a28ac1498ae10a8e032419f8f091212241c4888c1f17ea204402687db103e0dcc08a86b90095015626e808a809b19bc14085150051008e13e81db00321a8454f804d053a001448487650a52))) (q (ReplayFast.packedGroup 5 0x2400280310f1610843ae800b001a1d6c135823d0eca24245fd8c1f11620044460868904fe167c604828119f6004c3ba84f7017a0cc4021803b0dd2000416288771ad2005c21e8015062e32e2006c003001600240ed86a104fe1aec5158b291496151c3768eab1a29002e00181db16561aa41398a4e801323ac0ed80b3006e000c00581db0512002407287651212307c7a086e91866002c2354009801223aa005c8eb0006076c0028031001a03943b2890912222fec60f88b1102200647cd800b16222c5454d8a2715ba1a240cf86fd0dda13740638cfb19f20da401d8331017a0abc7328315020d002e60f8bfb084219c4018859b17e6090c00587730eba003c37e803b10ea1a8400bcbfb150a2b8415184dd09ee0f0c1f3400f97f62cac5728a8909ba13dc15187e102c90036144800983b6003448480050eba0022006c76504c22662004c003000a00c42cd8c1f1162371c5f986e9048601ac18589990eca241c488884d18f6204446580091f361dcc00686fd086600a400784e30bce3cac63980b10af20a541e386690235003e53e8173039100360788af715121d8c517400b92962a8c54a82810019002653a823b153500160028ab716ce001601b885d0006076c460800b001200140078765007a2f4c11e400f920e007c5fa837704a500160048005001623040ed800f002e368c3b2401792122fec008815516562bdc03c8ae4801f000c17c8db300ea019c04c821880130014312800b1182076c007805f002e0074004801b066223ac1fb823d1a160082004c2cb00ca002200ec0031182002c0028625001e076c02f80171e0a345200bc0f71212241c5fd8c1f17ea213400b8011003a00cc3dc817116562a240498a4e8037076c4608005001e017c0018d15061a140c1bb8b64801f000c002800b03b60be400d802300ca018c1ac82cd1cca0db466685dd120603dc4838bf5001e0af40c3400f801e41c2011c00303b6002c0028075004623aa004c009056600944a0905c804b023416988a504f1008e165801b006a3f9c01186e9090600942f2878f125a09fc622807d07322bda012c00304f2460411e8eab1cc9008e26983f70596124415f82dd083e10d4010c64f0005006e00180ab0431001600588c113321d944838911188a2fd44088e0f06ee008400d8237055200bc7398004804304cc81d401b8006002c4cc8765120e2fd402381db05f2006c03a80971282002415986e103463c4c4e489c509163da413c401184f62552005c8c103b6002c475826104fe167c3af83071212241c00f8c1f17ea21345bf8d3d0eea1d1c3468b2a8017144446081db11d609843af80210c4a) (q (ReplayFast.packedGroup 2 0x4094885100050006000800506ae000c0008005000e0742002c001000a037451782f5149d00160008009000a002e13980028013000c003c20503b500160ec82ed0135000601b8005006200240008abb03b6002c5ad859f001a247c62287650d42001a006c00305621dd2005c46b000323ac00181db0ce2) (ReplayFast.packedGroup 0 0x81cd0002077c124800b01a6080c000cb6903b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2463257 : (runProg 6 (evenMask 217) (s2463257,get4 s2463257 0) p2463257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  intro h32 h52 h58 h59 h61 h64 h76 h115 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2463257 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3420,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u52 Z966 52),(R Z4004 u115 115),(R u52 Z966 52),(R u52 Z966 52)⟩,Z1745,Z2398⟩,⟨⟨(R u71 Z302 71),Z3654,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1155 71),Z4069,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1940 70),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z530,Z3840,Z530,Z530⟩,⟨Z1408,Z4133,Z1408,Z1408⟩,Z2154,Z2770⟩,⟨⟨(R u71 Z721 71),Z3939,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1555 u32 32),(R Z2302 u61 61),Z3204⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3472,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1034,(R Z4021 u76 76),Z1034,Z1034⟩,Z1799,Z2433⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3713,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u57 Z1226 57),Z4085,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1974 7),(R u52 Z2652 52)⟩,⟨⟨(R Z601 u5 5),Z3877,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1454 u61 61),(R Z4149 u120 120),(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R Z2195 u59 59),(R Z2805 u120 120)⟩,⟨⟨(R Z786 u76 76),Z3956,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1619,Z2336,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3563,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1076 6),Z4037,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1858,Z2465⟩,⟨⟨Z425,Z3756,Z425,Z425⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4101 u32 32),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2011,(R u52 Z2668 52)⟩,⟨⟨(R u6 Z638 6),Z3906,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1502 u32 32),Z4165,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2235,(R (R Z2854 u115 115) u120 120)⟩,⟨⟨Z872,(R Z3972 u120 120),Z872,Z872⟩,(R u1 Z1647 1),Z2360,Z3319⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3598,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u7 Z1120 7),Z4053,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1895,(R u57 Z2496 57)⟩,⟨⟨Z474,Z3801,Z474,Z474⟩,⟨Z1375,(R Z4117 u115 115),Z1375,Z1375⟩,(R u57 Z2074 57),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z677 70),Z3923,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1525,Z2261,(R u123 (R Z3050 u115 115) 123)⟩,⟨⟨Z902,Z3988,Z902,Z902⟩,Z1704,Z2380,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3427,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z998,Z4009,Z998,Z998⟩,Z1751,Z2409⟩,⟨⟨(R u71 Z310 71),Z3663,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1164,(R Z4073 u120 120),Z1164,Z1164⟩,(R u70 Z1947 70),(R u52 Z2595 52)⟩,⟨⟨Z543,Z3859,Z543,Z543⟩,⟨Z1416,Z4137,Z1416,Z1416⟩,(R (R Z2166 u105 105) u122 122),Z2784⟩,⟨⟨(R u71 Z729 71),(R Z3944 u76 76),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1564,Z2317,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3495,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1041,(R Z4025 u76 76),Z1041,Z1041⟩,Z1803,Z2437⟩,⟨⟨(R u1 Z373 1),Z3719,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u57 Z1234 57),Z4089,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1979,(R u52 Z2656 52)⟩,⟨⟨Z610,Z3881,Z610,Z610⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z4153 u115 115),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2223,Z2811⟩,⟨⟨(R u1 Z804 1),Z3960,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1625,Z2341,Z3297⟩⟩,⟨⟨⟨Z163,Z3569,Z163,Z163⟩,⟨(R u70 Z1089 70),Z4041,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1869,Z2470⟩,⟨⟨Z437,Z3760,Z437,Z437⟩,⟨Z1322,Z4105,Z1322,Z1322⟩,Z2025,Z2706⟩,⟨⟨(R u6 Z647 6),Z3910,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1510,Z2240,(R u52 Z2865 52)⟩,⟨⟨Z878,Z3976,Z878,Z878⟩,(R u1 Z1655 1),Z2365,Z3327⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3611,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1127 7),(R Z4057 u115 115),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1905,(R u57 Z2503 57)⟩,⟨⟨Z481,Z3810,Z481,Z481⟩,⟨Z1383,Z4121,Z1383,Z1383⟩,(R u57 Z2081 57),Z2753⟩,⟨⟨(R u7 Z688 7),(R Z3927 u115 115),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1530,(R Z2273 u76 76),(R u123 Z3085 123)⟩,⟨⟨Z913,Z3992,Z913,Z913⟩,Z1718,Z2384,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1003 u116 116),Z4013,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1768,Z2416⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3684,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1189 u32 32),(R Z4077 u32 32),(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1952,Z2606⟩,⟨⟨Z551,Z3863,Z551,Z551⟩,⟨Z1428,(R Z4141 u115 115),Z1428,Z1428⟩,Z2170,Z2788⟩,⟨⟨Z739,Z3948,Z739,Z739⟩,Z1569,(R (R Z2327 u105 105) u125 125),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3521,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1051 u69 69),(R Z4029 u76 76),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1846 u116 116),Z2448⟩,⟨⟨(R u1 Z382 1),Z3733,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1286,(R Z4093 u32 32),Z1286,Z1286⟩,(R u71 Z1994 71),(R u52 Z2660 52)⟩,⟨⟨Z618,Z3885,Z618,Z618⟩,⟨Z1481,(R Z4157 u115 115),Z1481,Z1481⟩,Z2227,Z2820⟩,⟨⟨(R u65 Z830 65),Z3964,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1634,Z2346,Z3306⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3575,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1097 70),Z4045,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1880,Z2482⟩,⟨⟨Z453,Z3769,Z453,Z453⟩,⟨(R Z1345 u59 59),(R Z4109 u120 120),(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2042,Z2713⟩,⟨⟨(R u70 Z661 70),(R Z3914 u32 32),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1514,Z2247,(R u57 Z2928 57)⟩,⟨⟨Z886,(R Z3980 u76 76),Z886,Z886⟩,(R u65 Z1670 65),Z2369,Z3335⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3632,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u71 Z1139 71),Z4061,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1918 6),Z2541⟩,⟨⟨Z495,Z3824,Z495,Z495⟩,⟨Z1390,Z4125,Z1390,Z1390⟩,Z2121,Z2757⟩,⟨⟨(R u7 Z697 7),(R Z3931 u120 120),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1534,Z2280,Z3158⟩,⟨⟨Z929,Z3996,Z929,Z929⟩,Z1725,Z2388,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3445,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1019,(R Z4017 u76 76),Z1019,Z1019⟩,Z1774,Z2421⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3701,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1212 u120 120),Z4081,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u7 Z1967 7),(R u52 Z2648 52)⟩,⟨⟨Z583,Z3873,Z583,Z583⟩,⟨Z1440,Z4145,Z1440,Z1440⟩,(R Z2191 u59 59),(R Z2801 u120 120)⟩,⟨⟨(R Z763 u32 32),Z3952,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1575,Z2331,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3534,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1063 6),Z4033,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1850 u116 116),(R Z2459 u64 64)⟩,⟨⟨(R u65 Z405 65),Z3742,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1294 u58 58),(R Z4097 u32 32),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2002 71),(R u52 Z2664 52)⟩,⟨⟨(R Z627 u69 69),Z3901,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1490,Z4161,Z1490,Z1490⟩,Z2231,Z2829⟩,⟨⟨Z854,(R Z3968 u115 115),Z854,Z854⟩,Z1638,Z2356,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3589,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1103 70),Z4049,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1886,Z2486⟩,⟨⟨(R Z468 u76 76),Z3787,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u123 Z1355 123),Z4113,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R Z2062 u120 120),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z670 70),Z3919,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1519,Z2254,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z896,Z3984,Z896,Z896⟩,Z1693,Z2376,Z3351⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3642,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u71 Z1148 71),Z4065,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1924 6),(R u52 Z2553 52)⟩,⟨⟨(R Z522 u76 76),Z3833,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1402,Z4129,Z1402,Z1402⟩,(R Z2140 u58 58),Z2762⟩,⟨⟨(R u7 Z704 7),Z3935,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1549,(R Z2297 u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z950 u115 115),Z4000,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1733,Z2393,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3422,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u52 Z967 52),Z4006,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1746,Z2399⟩,⟨⟨(R u71 Z303 71),Z3656,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1156 71),Z4070,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1941 70),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z531,Z3841,Z531,Z531⟩,⟨Z1410,(R Z4134 u115 115),Z1410,Z1410⟩,Z2158,Z2771⟩,⟨⟨(R u71 Z723 71),Z3940,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1561,Z2304,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3475,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1035,(R Z4022 u76 76),Z1035,Z1035⟩,Z1800,Z2434⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3715,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u57 Z1229 57),(R Z4086 u120 120),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1976 7),(R u52 Z2653 52)⟩,⟨⟨(R Z602 u5 5),Z3878,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1457,Z4150,Z1457,Z1457⟩,(R Z2196 u59 59),Z2806⟩,⟨⟨(R Z787 u76 76),Z3957,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1620,Z2337,Z3291⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3564,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1077 6),Z4038,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1860,Z2467⟩,⟨⟨Z431,Z3757,Z431,Z431⟩,⟨(R (R Z1319 u89 89) u122 122),Z4102,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2016,(R u52 Z2673 52)⟩,⟨⟨(R u6 Z641 6),Z3907,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1505 u32 32),Z4166,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2236,(R (R Z2855 u115 115) u120 120)⟩,⟨⟨Z873,Z3973,Z873,Z873⟩,(R u1 Z1649 1),Z2361,Z3320⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3601,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1122 7),Z4054,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1900 u69 69),(R u57 Z2497 57)⟩,⟨⟨Z477,Z3803,Z477,Z477⟩,⟨Z1377,Z4118,Z1377,Z1377⟩,(R u57 Z2076 57),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z679 70),Z3924,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1526,Z2263,Z3052⟩,⟨⟨Z903,(R Z3989 u32 32),Z903,Z903⟩,Z1707,Z2381,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3430,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z999 u116 116),Z4010,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1754,Z2410⟩,⟨⟨(R u71 Z311 71),Z3665,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1176,Z4074,Z1176,Z1176⟩,(R u70 Z1949 70),(R u52 Z2600 52)⟩,⟨⟨Z548,Z3860,Z548,Z548⟩,⟨Z1419,Z4138,Z1419,Z1419⟩,(R (R Z2167 u105 105) u122 122),Z2785⟩,⟨⟨(R u71 Z730 71),Z3945,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1565,(R (R Z2323 u105 105) u125 125),Z3211⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3512,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1043,(R (R Z4026 u76 76) u115 115),Z1043,Z1043⟩,(R u52 Z1805 52),Z2439⟩,⟨⟨(R u1 Z376 1),Z3722,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1269,(R Z4090 u32 32),Z1269,Z1269⟩,(R u71 Z1988 71),(R u52 Z2657 52)⟩,⟨⟨Z612,Z3882,Z612,Z612⟩,⟨(R Z1478 u125 125),(R (R Z4154 u115 115) u120 120),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2224,Z2814⟩,⟨⟨(R u1 Z811 1),Z3961,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1628,Z2342,Z3300⟩⟩,⟨⟨⟨Z164,Z3570,Z164,Z164⟩,⟨(R u70 Z1091 70),(R Z4042 u115 115),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1874 u5 5),Z2471⟩,⟨⟨Z440,Z3762,Z440,Z440⟩,⟨Z1328,Z4106,Z1328,Z1328⟩,Z2028,Z2707⟩,⟨⟨(R u6 Z650 6),Z3911,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1511,Z2241,(R Z2883 u64 64)⟩,⟨⟨Z880,Z3977,Z880,Z880⟩,(R u1 Z1656 1),Z2366,Z3328⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3613,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1129 7),Z4058,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1909 6),(R u57 Z2505 57)⟩,⟨⟨Z484,Z3816,Z484,Z484⟩,⟨Z1384,Z4122,Z1384,Z1384⟩,(R u57 Z2083 57),Z2754⟩,⟨⟨(R u7 Z691 7),(R Z3928 u115 115),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1531,(R Z2274 u76 76),(R u123 Z3088 123)⟩,⟨⟨Z916,Z3993,Z916,Z916⟩,Z1721,Z2385,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3439,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1004,Z4014,Z1004,Z1004⟩,Z1769,Z2418⟩,⟨⟨Z315,Z3686,Z315,Z315⟩,⟨Z1191,Z4078,Z1191,Z1191⟩,Z1958,Z2607⟩,⟨⟨Z552,Z3864,Z552,Z552⟩,⟨Z1430,Z4142,Z1430,Z1430⟩,Z2177,Z2796⟩,⟨⟨Z746,Z3949,Z746,Z746⟩,Z1570,(R (R Z2328 u105 105) u125 125),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3522,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1053 u69 69),(R Z4030 u76 76),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1847,Z2450⟩,⟨⟨(R u1 Z386 1),Z3735,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1291 u58 58),(R Z4094 u32 32),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1997 71),(R u52 Z2661 52)⟩,⟨⟨Z619,Z3886,Z619,Z619⟩,⟨Z1486,(R Z4158 u120 120),Z1486,Z1486⟩,Z2228,Z2821⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3965,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1635,Z2348,Z3309⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3578,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1099 70),Z4046,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1881,Z2483⟩,⟨⟨Z454,Z3771,Z454,Z454⟩,⟨(R Z1346 u59 59),Z4110,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2048,(R Z2721 u61 61)⟩,⟨⟨(R u70 Z664 70),Z3916,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1516,Z2250,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z889,Z3981,Z889,Z889⟩,(R u65 Z1673 65),Z2371,Z3337⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3633,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u71 Z1142 71),Z4062,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1920 6),Z2547⟩,⟨⟨Z496,Z3827,Z496,Z496⟩,⟨Z1391,(R Z4126 u115 115),Z1391,Z1391⟩,Z2124,Z2758⟩,⟨⟨(R u7 Z700 7),(R Z3932 u120 120),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1545,Z2283,Z3178⟩,⟨⟨Z935,Z3997,Z935,Z935⟩,Z1727,Z2389,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3446,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1022,(R Z4018 u76 76),Z1022,Z1022⟩,(R Z1795 u115 115),Z2422⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3707,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u57 Z1220 57),Z4082,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1968 7),(R u52 Z2649 52)⟩,⟨⟨Z590,Z3874,Z590,Z590⟩,⟨(R Z1450 u61 61),Z4146,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2192,(R Z2802 u120 120)⟩,⟨⟨Z769,(R Z3953 u32 32),Z769,Z769⟩,Z1576,Z2332,(R u123 Z3243 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3539,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1065 6),Z4034,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1851 u116 116),(R Z2460 u64 64)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3746,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1295 u58 58),(R (R Z4098 u32 32) u120 120),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z2003 71),(R u52 Z2665 52)⟩,⟨⟨(R Z628 u69 69),(R Z3903 u76 76),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1491,(R Z4162 u120 120),Z1491,Z1491⟩,Z2232,Z2846⟩,⟨⟨Z856,Z3969,Z856,Z856⟩,Z1639,Z2357,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3591,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1105,(R Z4050 u32 32),Z1105,Z1105⟩,Z1889,Z2487⟩,⟨⟨(R Z469 u76 76),Z3789,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u123 Z1357 123),Z4114,(R u123 Z1357 123),(R u123 Z1357 123)⟩,(R u57 Z2067 57),Z2729⟩,⟨⟨(R u70 Z673 70),Z3920,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1520,Z2255,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z898,Z3985,Z898,Z898⟩,Z1695,Z2377,Z3352⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3644,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u71 Z1150 71),Z4066,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1925 6),(R u52 Z2554 52)⟩,⟨⟨(R Z524 u76 76),Z3835,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1403,Z4130,Z1403,Z1403⟩,(R Z2141 u58 58),Z2764⟩,⟨⟨(R u7 Z706 7),Z3936,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1550,(R Z2299 u61 61),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z951,Z4001,Z951,Z951⟩,Z1736,Z2394,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3424,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z972,(R Z4007 u120 120),Z972,Z972⟩,Z1747,Z2401⟩,⟨⟨(R u71 Z308 71),Z3660,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1158,(R Z4071 u115 115),Z1158,Z1158⟩,(R u70 Z1944 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z533,Z3854,Z533,Z533⟩,⟨Z1412,Z4135,Z1412,Z1412⟩,Z2161,Z2776⟩,⟨⟨(R u71 Z726 71),Z3942,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1562,Z2306,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z35,Z3488,Z35,Z35⟩,⟨Z1037,(R Z4023 u76 76),Z1037,Z1037⟩,Z1801,Z2435⟩,⟨⟨Z368,Z3716,Z368,Z368⟩,⟨(R u57 Z1231 57),Z4087,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1977 7),(R u52 Z2654 52)⟩,⟨⟨Z607,Z3879,Z607,Z607⟩,⟨Z1468,Z4151,Z1468,Z1468⟩,(R u123 Z2202 123),Z2807⟩,⟨⟨(R u1 Z798 1),Z3958,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1622,Z2339,Z3293⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3566,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,Z4039,Z1079,Z1079⟩,Z1864,Z2468⟩,⟨⟨Z433,Z3758,Z433,Z433⟩,⟨(R (R Z1320 u89 89) u122 122),Z4103,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2019,Z2700⟩,⟨⟨(R u6 Z642 6),Z3908,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1508,Z4167,Z1508,Z1508⟩,Z2238,(R (R Z2857 u115 115) u120 120)⟩,⟨⟨Z875,Z3974,Z875,Z875⟩,(R u1 Z1650 1),Z2362,Z3321⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3602,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1124 7),Z4055,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1901 u69 69),(R u57 Z2499 57)⟩,⟨⟨Z478,Z3805,Z478,Z478⟩,⟨Z1378,(R Z4119 u120 120),Z1378,Z1378⟩,(R u57 Z2078 57),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z682,Z3925,Z682,Z682⟩,Z1528,Z2266,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z905,(R Z3990 u32 32),Z905,Z905⟩,Z1710,Z2382,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3433,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1001 u116 116),Z4011,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1760,Z2411⟩,⟨⟨(R u71 Z312 71),Z3666,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1184 u32 32),Z4075,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u70 Z1950 70),(R u52 Z2601 52)⟩,⟨⟨Z549,Z3861,Z549,Z549⟩,⟨(R Z1422 u76 76),Z4139,(R Z1422 u76 76),(R Z1422 u76 76)⟩,(R (R Z2168 u105 105) u122 122),Z2786⟩,⟨⟨(R u71 Z732 71),Z3946,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1566,(R (R Z2325 u105 105) u125 125),Z3231⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3517,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1045,(R Z4027 u76 76),Z1045,Z1045⟩,(R u52 Z1807 52),Z2440⟩,⟨⟨(R u1 Z377 1),Z3724,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1272,(R Z4091 u32 32),Z1272,Z1272⟩,(R u71 Z1991 71),(R u52 Z2658 52)⟩,⟨⟨Z613,Z3883,Z613,Z613⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4155 u115 115),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2225,Z2815⟩,⟨⟨(R u65 Z821 65),Z3962,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1629,Z2343,Z3302⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3572,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u70 Z1093 70),Z4043,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1875 u5 5),Z2473⟩,⟨⟨Z442,Z3763,Z442,Z442⟩,⟨Z1336,(R Z4107 u115 115),Z1336,Z1336⟩,Z2033,Z2710⟩,⟨⟨(R u6 Z651 6),Z3912,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1512,Z2242,(R u57 Z2926 57)⟩,⟨⟨Z882,Z3978,Z882,Z882⟩,(R u1 Z1659 1),Z2367,Z3331⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3620,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1130 7),(R Z4059 u120 120),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1912 6),(R u57 Z2506 57)⟩,⟨⟨Z490,Z3817,Z490,Z490⟩,⟨Z1385,Z4123,Z1385,Z1385⟩,Z2086,Z2755⟩,⟨⟨(R u7 Z694 7),Z3929,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1532,Z2276,Z3097⟩,⟨⟨Z925,Z3994,Z925,Z925⟩,Z1722,Z2386,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3441,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1009,(R Z4015 u76 76),Z1009,Z1009⟩,Z1770,Z2419⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3690,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1194,Z4079,Z1194,Z1194⟩,(R u7 Z1962 7),Z2610⟩,⟨⟨Z553,Z3866,Z553,Z553⟩,⟨Z1431,(R Z4143 u120 120),Z1431,Z1431⟩,Z2181,Z2797⟩,⟨⟨Z752,Z3950,Z752,Z752⟩,Z1571,Z2329,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3524,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1054 u69 69),(R Z4031 u76 76),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1848 u116 116),(R Z2456 u64 64)⟩,⟨⟨(R u65 Z396 65),Z3737,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1292 u58 58),(R Z4095 u32 32),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1999 71),(R u52 Z2662 52)⟩,⟨⟨Z622,Z3897,Z622,Z622⟩,⟨Z1487,Z4159,Z1487,Z1487⟩,Z2229,Z2823⟩,⟨⟨Z845,Z3966,Z845,Z845⟩,Z1636,Z2351,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3579,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1100 70),Z4047,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1883,Z2484⟩,⟨⟨Z457,Z3773,Z457,Z457⟩,⟨(R Z1347 u59 59),Z4111,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R Z2060 u120 120),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z667 70),Z3917,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1517,Z2251,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z892,Z3982,Z892,Z892⟩,(R u65 Z1679 65),Z2372,Z3339⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3635,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u71 Z1144 71),Z4063,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1921 6),Z2548⟩,⟨⟨Z500,Z3829,Z500,Z500⟩,⟨Z1395,Z4127,Z1395,Z1395⟩,Z2130,Z2760⟩,⟨⟨(R u7 Z701 7),Z3933,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1546,Z2289,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z947 u115 115),Z3998,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1730,Z2390,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3469,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1027 u5 5),(R (R Z4019 u32 32) u76 76),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1797 u115 115),Z2424⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3708,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u57 Z1223 57),Z4083,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1971 7),(R u52 Z2650 52)⟩,⟨⟨Z596,Z3875,Z596,Z596⟩,⟨(R Z1451 u61 61),(R Z4147 u115 115),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R Z2193 u59 59),(R Z2803 u120 120)⟩,⟨⟨Z775,(R Z3954 u32 32),Z775,Z775⟩,Z1585,Z2333,(R u123 Z3244 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3545,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1067 6),(R Z4035 u32 32),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1852,(R Z2461 u64 64)⟩,⟨⟨Z421,Z3749,Z421,Z421⟩,⟨Z1312,(R Z4099 u32 32),Z1312,Z1312⟩,(R u71 Z2004 71),(R u52 Z2666 52)⟩,⟨⟨Z633,(R Z3904 u76 76),Z633,Z633⟩,⟨Z1499,(R Z4163 u120 120),Z1499,Z1499⟩,Z2233,Z2847⟩,⟨⟨Z860,Z3970,Z860,Z860⟩,Z1640,Z2358,Z3317⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3593,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1110,Z4051,Z1110,Z1110⟩,Z1890,(R u57 Z2490 57)⟩,⟨⟨(R Z471 u76 76),Z3795,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R u123 Z1358 123),Z4115,(R u123 Z1358 123),(R u123 Z1358 123)⟩,(R u57 Z2070 57),Z2730⟩,⟨⟨(R u70 Z674 70),Z3921,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1522,Z2257,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z899,Z3986,Z899,Z899⟩,Z1698,Z2378,Z3353⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3645,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1152 71),Z4067,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1935 70),Z2586⟩,⟨⟨(R Z525 u76 76),Z3837,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1405,Z4131,Z1405,Z1405⟩,(R Z2142 u58 58),Z2767⟩,⟨⟨(R u71 Z714 71),Z3937,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1552,(R Z2300 u61 61),Z3198⟩,⟨⟨(R u52 Z955 52),Z4002,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1741,Z2395,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3425,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z989,(R Z4008 u120 120),Z989,Z989⟩,Z1748,Z2404⟩,⟨⟨(R u71 Z309 71),Z3661,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1163,Z4072,Z1163,Z1163⟩,(R u70 Z1946 70),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z540,Z3858,Z540,Z540⟩,⟨Z1414,(R Z4136 u120 120),Z1414,Z1414⟩,(R (R Z2164 u105 105) u122 122),Z2779⟩,⟨⟨(R u71 Z727 71),(R Z3943 u76 76),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1563,Z2311,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3491,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1039,(R Z4024 u76 76),Z1039,Z1039⟩,(R u52 Z1802 52),Z2436⟩,⟨⟨(R u1 Z370 1),Z3718,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u57 Z1232 57),Z4088,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1978 7),(R u52 Z2655 52)⟩,⟨⟨Z609,Z3880,Z609,Z609⟩,⟨(R (R Z1476 u89 89) u125 125),Z4152,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R Z2218 u105 105),Z2808⟩,⟨⟨(R u1 Z802 1),Z3959,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1624,Z2340,Z3294⟩⟩,⟨⟨⟨Z161,Z3568,Z161,Z161⟩,⟨(R u70 Z1086 70),Z4040,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1866,Z2469⟩,⟨⟨Z434,Z3759,Z434,Z434⟩,⟨(R Z1321 u122 122),Z4104,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2022,Z2704⟩,⟨⟨(R u6 Z644 6),Z3909,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1509,Z2239,(R u52 Z2860 52)⟩,⟨⟨Z876,Z3975,Z876,Z876⟩,(R u1 Z1653 1),Z2363,Z3323⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3610,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1126 7),Z4056,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1902 u69 69),(R u57 Z2502 57)⟩,⟨⟨Z480,Z3806,Z480,Z480⟩,⟨Z1379,Z4120,Z1379,Z1379⟩,(R u57 Z2080 57),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z686,Z3926,Z686,Z686⟩,Z1529,(R Z2271 u76 76),(R u123 Z3084 123)⟩,⟨⟨Z907,Z3991,Z907,Z907⟩,Z1716,Z2383,Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3434,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1002 u116 116),Z4012,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1763,Z2412⟩,⟨⟨(R u71 Z313 71),Z3670,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1187 u32 32),Z4076,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u70 Z1951 70),(R u52 Z2604 52)⟩,⟨⟨Z550,Z3862,Z550,Z550⟩,⟨(R Z1425 u76 76),Z4140,(R Z1425 u76 76),(R Z1425 u76 76)⟩,(R Z2169 u122 122),Z2787⟩,⟨⟨Z735,Z3947,Z735,Z735⟩,Z1567,(R Z2326 u125 125),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3519,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1048,(R (R Z4028 u76 76) u120 120),Z1048,Z1048⟩,Z1821,Z2446⟩,⟨⟨(R u1 Z379 1),Z3729,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1275,(R Z4092 u32 32),Z1275,Z1275⟩,(R u71 Z1993 71),(R u52 Z2659 52)⟩,⟨⟨Z616,Z3884,Z616,Z616⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z4156 u115 115),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2226,Z2817⟩,⟨⟨(R u65 Z824 65),Z3963,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1631,Z2345,Z3303⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3574,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u70 Z1095 70),(R Z4044 u120 120),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1879,Z2475⟩,⟨⟨Z443,Z3767,Z443,Z443⟩,⟨(R Z1344 u59 59),Z4108,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2034,Z2712⟩,⟨⟨(R u6 Z653 6),(R Z3913 u32 32),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1513,Z2243,(R u57 Z2927 57)⟩,⟨⟨Z884,(R Z3979 u76 76),Z884,Z884⟩,Z1661,Z2368,Z3333⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3629,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1132,Z4060,Z1132,Z1132⟩,(R u6 Z1915 6),Z2511⟩,⟨⟨Z493,Z3823,Z493,Z493⟩,⟨Z1389,Z4124,Z1389,Z1389⟩,Z2117,Z2756⟩,⟨⟨(R u7 Z695 7),Z3930,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1533,Z2278,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z926,Z3995,Z926,Z926⟩,Z1724,Z2387,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3443,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1013,(R Z4016 u76 76),Z1013,Z1013⟩,Z1773,Z2420⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3696,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1200,Z4080,Z1200,Z1200⟩,(R u7 Z1965 7),(R Z2620 u59 59)⟩,⟨⟨Z580,Z3868,Z580,Z580⟩,⟨Z1434,Z4144,Z1434,Z1434⟩,Z2183,(R Z2800 u120 120)⟩,⟨⟨(R Z760 u32 32),Z3951,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1572,Z2330,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3531,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1057,Z4032,Z1057,Z1057⟩,(R Z1849 u116 116),(R Z2458 u64 64)⟩,⟨⟨(R u65 Z399 65),Z3739,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1293 u58 58),(R (R Z4096 u32 32) u115 115),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2000 71),(R u52 Z2663 52)⟩,⟨⟨Z625,Z3900,Z625,Z625⟩,⟨Z1488,Z4160,Z1488,Z1488⟩,Z2230,Z2824⟩,⟨⟨Z847,(R Z3967 u115 115),Z847,Z847⟩,Z1637,Z2353,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3581,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1102 70),Z4048,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1884,Z2485⟩,⟨⟨Z466,Z3786,Z466,Z466⟩,⟨(R Z1348 u59 59),Z4112,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R Z2061 u120 120),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z668 70),Z3918,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1518,Z2252,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z894,Z3983,Z894,Z894⟩,(R (R Z1687 u105 105) u113 113),Z2374,Z3341⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3641,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u71 Z1146 71),(R Z4064 u32 32),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1923 6),Z2551⟩,⟨⟨(R Z521 u76 76),Z3830,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R Z1400 u32 32),(R Z4128 u120 120),(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R Z2138 u58 58),Z2761⟩,⟨⟨(R u7 Z703 7),Z3934,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1547,Z2294,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z949 u115 115),Z3999,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1731,Z2392,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3470,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R Z4020 u76 76),Z1032,Z1032⟩,(R Z1798 u115 115),Z2430⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3710,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u57 Z1225 57),(R Z4084 u115 115),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1973 7),(R u52 Z2651 52)⟩,⟨⟨Z599,Z3876,Z599,Z599⟩,⟨(R Z1453 u61 61),Z4148,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R Z2194 u59 59),Z2804⟩,⟨⟨Z781,Z3955,Z781,Z781⟩,Z1586,Z2335,(R u123 Z3255 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3546,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1074 6),Z4036,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1854,Z2464⟩,⟨⟨Z424,Z3754,Z424,Z424⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4100 u32 32),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2005,(R u52 Z2667 52)⟩,⟨⟨(R u6 Z635 6),Z3905,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1500,(R Z4164 u120 120),Z1500,Z1500⟩,Z2234,(R (R Z2853 u115 115) u120 120)⟩,⟨⟨Z868,(R Z3971 u120 120),Z868,Z868⟩,(R u1 Z1644 1),Z2359,Z3318⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3596,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u7 Z1118 7),Z4052,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1892,(R u57 Z2493 57)⟩,⟨⟨(R Z473 u76 76),Z3799,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R Z1369 u89 89),Z4116,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u57 Z2072 57),Z2736⟩,⟨⟨(R u70 Z676 70),Z3922,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1523,Z2260,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z900,Z3987,Z900,Z900⟩,Z1701,Z2379,Z3359⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3651,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1153 71),Z4068,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1938 70),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z528,Z3839,Z528,Z528⟩,⟨Z1406,Z4132,Z1406,Z1406⟩,(R Z2143 u58 58),Z2768⟩,⟨⟨(R u71 Z720 71),Z3938,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1553,(R Z2301 u61 61),Z3200⟩,⟨⟨(R u52 Z964 52),(R Z4003 u115 115),(R u52 Z964 52),(R u52 Z964 52)⟩,Z1742,Z2396,Z3417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2463257 ok2463257)
