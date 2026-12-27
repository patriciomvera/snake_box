import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2438192 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3424565) (lf 286739) (lf 286739)) (lf 12684992683) (lf 972891882010476680) (lf 1071984270166769830)) (node (node (lf 1252017190694215698) (lf 3195235) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 11363464596172608782356) (lf 16040714439) (lf 68726792429645)) (node (node (lf 4228112411) (lf 98967321215016) (lf 4228112411) (lf 4228112411)) (lf 12819341499) (lf 1117015867454554264) (lf 132507057660081)) (node (node (lf 125906229502117) (lf 125358956118106) (lf 125906229502117) (lf 125906229502117)) (lf 141300197744801) (lf 53332690051161) (lf 3195139))) (node (node (node (lf 1679517) (lf 3277119) (lf 1679517) (lf 1679517)) (lf 7449468967) (lf 120410282221763) (lf 136904835916005)) (node (node (lf 119307817394325) (lf 3309933) (lf 119307817394325) (lf 119307817394325)) (lf 12752191654) (lf 16174948557) (lf 139104127590605)) (node (node (lf 35736342749209) (lf 1474612) (lf 35736342749209) (lf 35736342749209)) (lf 68723570810925) (lf 999920078253801626) (lf 1693419987324829752)) (node (node (lf 127005338427555) (lf 128658296356966) (lf 127005338427555) (lf 127005338427555)) (lf 5033730115) (lf 8302034753247350751392) (lf 3260685))) (node (node (node (lf 3422773267) (lf 3342663) (lf 3422773267) (lf 3422773267)) (lf 62126769446957) (lf 7315497029) (lf 136905372803241)) (node (node (lf 102815008792731) (lf 3252619) (lf 102815008792731) (lf 102815008792731)) (lf 11511056563710483300376) (lf 51133264076821) (lf 61030076833839)) (node (node (lf 1008894837821505688) (lf 128655343566906) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 9298023808194401697964) (lf 68725718556701) (lf 2072701)) (node (lf 128104447402149) (lf 1459221260487139394) (lf 57731139264549) (lf 3227927))) (node (node (node (lf 46732801187861) (lf 3227993) (lf 46732801187861) (lf 46732801187861)) (lf 3959857203) (lf 5436465223) (lf 131407546245291)) (node (node (lf 6241624093) (lf 3539325) (lf 6241624093) (lf 6241624093)) (lf 136901614280873) (lf 66526963769429) (lf 1076488969238724782)) (node (node (lf 55528894275619) (lf 123159530176596) (lf 55528894275619) (lf 55528894275619)) (lf 12953575583) (lf 139103053717661) (lf 141304224751857)) (node (lf 837765199746654370) (lf 15503843527) (lf 129757943210148) (lf 3309863)))) (node (node (node (node (lf 1335443) (lf 3178809) (lf 1335443) (lf 1335443)) (lf 12684992677) (lf 1044953874766004360) (lf 62129454243941)) (node (node (lf 10671562903) (lf 3391845) (lf 10671562903) (lf 10671562903)) (lf 103916265447573) (lf 53331750412365) (lf 132507057873125)) (node (node (lf 6375858207) (lf 1376296) (lf 6375858207) (lf 6375858207)) (lf 35738222026797) (lf 51133398278171) (lf 8892402629997261095088)) (node (node (lf 1368103) (lf 138553095848026) (lf 1368103) (lf 1368103)) (lf 106115557105825) (lf 53332690018337) (lf 3293443))) (node (node (node (lf 647199) (lf 3408193) (lf 647199) (lf 647199)) (lf 12819243183) (lf 981897982156300482) (lf 16175145191)) (node (node (lf 7969822190145161576596) (lf 3342703) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12752044182) (lf 6107603027) (lf 8855504637150434525356)) (node (node (lf 10625612834976808796184) (lf 126455917625396) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115557187765) (lf 53332555816989) (lf 140754200363224)) (node (node (lf 1384489) (lf 131957099724906) (lf 1384489) (lf 1384489)) (lf 5570650179) (lf 9445746396616225063072) (lf 3211535))) (node (node (node (lf 10403094675) (lf 3342667) (lf 10403094675) (lf 10403094675)) (lf 11216124835161333678124) (lf 13758980293) (lf 1925227)) (node (node (lf 102815008776339) (lf 3449251) (lf 102815008776339) (lf 102815008776339)) (lf 12416622745) (lf 12544200349672429731860) (lf 7449927727)) (node (node (lf 3422855203) (lf 116561118134336) (lf 3422855203) (lf 3422855203)) (lf 9298023808193998979228) (lf 123709890977997) (lf 1711436585126035516)) (node (lf 6789194545579406164104) (lf 117111747289283) (lf 57731139018789) (lf 3195163))) (node (node (node (lf 99516071190675) (lf 3440987) (lf 99516071190675) (lf 99516071190675)) (lf 3959840787) (lf 7449731147) (lf 68727060930667)) (node (node (lf 14832345243) (lf 102264782405656) (lf 14832345243) (lf 14832345243)) (lf 136902151184537) (lf 1549291054346960920) (lf 62129856946225)) (node (node (lf 55528894341157) (lf 131955623329876) (lf 55528894341157) (lf 55528894341157)) (lf 35738356260897) (lf 6510338139) (lf 141304224686273)) (node (lf 3288703019) (lf 14564253893) (lf 1892455) (lf 3195179)))) (node (node (node (node (lf 17716936713) (lf 3359035) (lf 17716936713) (lf 17716936713)) (lf 3288719403) (lf 58829979623499) (lf 62129454243881)) (node (node (lf 18143619751945) (lf 3408231) (lf 18143619751945) (lf 18143619751945)) (lf 103366442524820) (lf 1513271052884099148) (lf 139104127639781)) (node (node (lf 14966595743) (lf 126455112319016) (lf 14966595743) (lf 14966595743)) (lf 68723570860085) (lf 12765570287955624935450) (lf 811091)) (node (node (lf 1324083581899038754) (lf 131956428636256) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 7121298999747529801888) (lf 12986944728738600452128) (lf 3482023))) (node (node (node (lf 1695903) (lf 3547567) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 5436448843) (lf 15638257833)) (node (node (lf 1269787) (lf 3457393) (lf 1269787) (lf 1269787)) (lf 66524816023605) (lf 6107586579) (lf 62129856929895)) (node (node (lf 106113677910169) (lf 138550545711156) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665309) (lf 68725718605901) (lf 1153058409375531192)) (node (node (lf 57727649128485) (lf 138554572243056) (lf 57727649128485) (lf 57727649128485)) (lf 13624729795) (lf 6778806307) (lf 3326223))) (node (node (node (lf 29138736029715) (lf 3342673) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607919) (lf 14832771277) (lf 61030076801067)) (node (node (lf 2214830107) (lf 3187075) (lf 2214830107) (lf 2214830107)) (lf 16711688377) (lf 121510599237829) (lf 132507192090799)) (node (node (lf 6644129827) (lf 125357211287616) (lf 6644129827) (lf 6644129827)) (lf 4362592287) (lf 139103053766869) (lf 141304224653501)) (node (lf 8560118009301034107016) (lf 15369609413) (lf 13134550210374361710628) (lf 3211553))) (node (node (node (lf 117110136283283) (lf 3211615) (lf 117110136283283) (lf 117110136283283)) (lf 31339638579237) (lf 14027448523) (lf 59930565189677)) (node (node (lf 12684861589) (lf 119856968712216) (lf 12684861589) (lf 12684861589)) (lf 34638710399019) (lf 123709622493337) (lf 13577312605488510795824)) (node (node (lf 99517145063587) (lf 1835104) (lf 99517145063587) (lf 99517145063587)) (lf 11806208975238511067168) (lf 6376087631) (lf 141303956119745)) (node (lf 4094042157) (lf 14027382921) (lf 13208364209916567371814) (lf 3457325)))) (node (node (node (node (lf 630813) (lf 3277117) (lf 630813) (lf 630813)) (lf 3154468903) (lf 12175328513094859710530) (lf 66527500738601)) (node (node (lf 101715094462613) (lf 3359083) (lf 101715094462613) (lf 101715094462613)) (lf 12819308711) (lf 15101206735) (lf 132507057823949)) (node (node (lf 14966579351) (lf 138549740404776) (lf 14966579351) (lf 14966579351)) (lf 35738221977629) (lf 14832853147) (lf 2039929)) (node (node (lf 11745435815) (lf 128658162139236) (lf 11745435815) (lf 11745435815)) (lf 9445602264933327044768) (lf 123709890961569) (lf 3227913))) (node (node (node (lf 1812111379) (lf 3342661) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 5436448837) (lf 16712016101)) (node (node (lf 50031738707987) (lf 3424627) (lf 50031738707987) (lf 50031738707987)) (lf 35737953443865) (lf 51132995625029) (lf 62129856897071)) (node (node (lf 123705863938201) (lf 119859250413626) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472877) (lf 53332555767837) (lf 1925339)) (node (lf 89464347826477860678582280) (lf 55531042021443) (lf 7181459523) (lf 3195157))) (node (node (node (lf 46732801122323) (lf 3424597) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607913) (lf 15906611405) (lf 13355938164705535279146)) (node (node (lf 4093911069) (lf 3416479) (lf 4093911069) (lf 4093911069)) (lf 106115288703145) (lf 118761551593620) (lf 131407411994799)) (node (node (lf 11476983971) (lf 136352327729216) (lf 11476983971) (lf 11476983971)) (lf 12953575611) (lf 123709890928797) (lf 901214)) (node (lf 58827831894059) (lf 1630279) (lf 130307766132901) (lf 3227941))) (node (node (node (lf 117110136348821) (lf 3408225) (lf 117110136348821) (lf 117110136348821)) (lf 29140480991253) (lf 13893198023) (lf 62129722662989)) (node (node (lf 1302559) (lf 128653061865496) (lf 1302559) (lf 1302559)) (lf 34638576115739) (lf 16711950553) (lf 132507192107217)) (node (node (lf 125906229436579) (lf 1966192) (lf 125906229436579) (lf 125906229436579)) (lf 141300197744829) (lf 123710025195679) (lf 1157563659344150720)) (node (lf 7315365933) (lf 15638143173) (lf 131407277777063) (lf 3309873))))) (node (node (node (node (node (lf 548883) (lf 3473717) (lf 548883) (lf 548883)) (lf 11879686309) (lf 1044949476048404616) (lf 127558852591782)) (node (node (lf 152834129715218) (lf 3260771) (lf 152834129715218) (lf 152834129715218)) (lf 11363446580124630417428) (lf 16040845519) (lf 68726792429613)) (node (node (lf 6375596059) (lf 102265856147496) (lf 6375596059) (lf 6375596059)) (lf 855787295844155546) (lf 1794139) (lf 141303419314385)) (node (node (lf 810742502202319010) (lf 126458467762266) (lf 810742502202319010) (lf 810742502202319010)) (lf 106115557171377) (lf 53332690051153) (lf 3219847))) (node (node (node (lf 1679533) (lf 3309887) (lf 1679533) (lf 1679533)) (lf 7449600047) (lf 129207314784459) (lf 15638257893)) (node (node (lf 119309428007061) (lf 3342701) (lf 119309428007061) (lf 119309428007061)) (lf 12752191638) (lf 132506252353741) (lf 139104127590573)) (node (node (lf 35736342732825) (lf 119858847760436) (lf 35736342732825) (lf 35736342732825)) (lf 68723570810909) (lf 1810525) (lf 1693419987324829752)) (node (node (lf 15503515811) (lf 131956831289446) (lf 15503515811) (lf 15503515811)) (lf 6644342851) (lf 9445746397716005191840) (lf 3293453))) (node (node (node (lf 5570256915) (lf 3162443) (lf 5570256915) (lf 5570256915)) (lf 62126769446953) (lf 7315628109) (lf 16175145129)) (node (node (lf 120407194837147) (lf 3375481) (lf 120407194837147) (lf 120407194837147)) (lf 11511308769138242289688) (lf 48933972254741) (lf 7449960527)) (node (node (lf 1008911880453079196) (lf 131953878499386) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 9298023808194401697948) (lf 105180088500219139439820828) (lf 208915598770268)) (node (lf 101716705222823) (lf 13758931139) (lf 59930162520133) (lf 3277079))) (node (node (node (lf 10182836931263069331474) (lf 3277145) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3557187619) (lf 6376005711) (lf 1071986469458493610)) (node (node (lf 10805813403) (lf 3383707) (lf 10805813403) (lf 10805813403)) (lf 136901614280857) (lf 53332287332377) (lf 1974385)) (node (node (lf 29140078370853) (lf 125358553464916) (lf 29140078370853) (lf 29140078370853)) (lf 12819325087) (lf 9298154428528259072156) (lf 141304224751841)) (node (lf 1053937981860438178) (lf 127007486173379) (lf 127558718357668) (lf 3424553)))) (node (node (node (node (lf 1597587) (lf 3211577) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 1663051) (lf 66527500755045)) (node (node (lf 10671546515) (lf 3424613) (lf 10671546515) (lf 10671546515)) (lf 101716973625493) (lf 62128917192783) (lf 139104396091627)) (node (node (lf 10805829787) (lf 119858042454056) (lf 10805829787) (lf 10805829787)) (lf 68723839311931) (lf 52232909905995) (lf 9445818464107209818288)) (node (node (lf 56627600613411) (lf 125359358771296) (lf 56627600613411) (lf 56627600613411)) (lf 141300197728433) (lf 53332555800609) (lf 3350935))) (node (node (node (lf 647215) (lf 3440961) (lf 647215) (lf 647215)) (lf 16040468655) (lf 1053955576194228418) (lf 132506789404841)) (node (node (lf 7969822186296669536392) (lf 3375473) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1515577) (lf 5704933443) (lf 9298240007368015970476)) (node (node (lf 10625756950164884652056) (lf 128654940913716) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 106115557187757) (lf 51133398294605) (lf 140754200363192)) (node (node (lf 31338833174565) (lf 136355146301546) (lf 31338833174565) (lf 31338833174565)) (lf 6644392003) (lf 6913040483) (lf 3244303))) (node (node (node (lf 10403111059) (lf 3457357) (lf 10403111059) (lf 10403111059)) (lf 11216124835161333661736) (lf 14832738507) (lf 61030211084331)) (node (node (lf 837756402579759250) (lf 3473785) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711622837) (lf 12544182333624451366932) (lf 110620845065368920025317422)) (node (node (lf 6644080675) (lf 1572928) (lf 6644080675) (lf 6644080675)) (lf 1564735) (lf 139103322218715) (lf 17249050861)) (node (lf 8560118009301034123428) (lf 125907840311491) (lf 59930162274341) (lf 3244315))) (node (node (node (lf 117108257235091) (lf 3178845) (lf 117108257235091) (lf 117108257235091)) (lf 11289668610479358230546) (lf 6375989319) (lf 62129722712109)) (node (node (lf 10805813397) (lf 105563317338136) (lf 10805813397) (lf 10805813397)) (lf 136901614182553) (lf 1549304248486494232) (lf 62129856913489)) (node (node (lf 10773132750418941878306) (lf 136353669906516) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 35738356228129) (lf 53332690034719) (lf 141304224555201)) (node (lf 3020251173) (lf 15637995717) (lf 61029942616163) (lf 3244331)))) (node (node (node (node (lf 11342651529) (lf 3391803) (lf 11342651529) (lf 11342651529)) (lf 3288719399) (lf 58829979639883) (lf 66527500754985)) (node (node (lf 48930482233365) (lf 3424615) (lf 48930482233365) (lf 48930482233365)) (lf 101167217803412) (lf 14027448525) (lf 130307900350669)) (node (node (lf 10671579287) (lf 128654135607336) (lf 10671579287) (lf 10671579287)) (lf 68723570860077) (lf 12765561280206010400794) (lf 811059)) (node (node (lf 1324114368627269666) (lf 136354475212896) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 9445602264933595545776) (lf 12986944728738332016672) (lf 3514795))) (node (node (node (lf 1695919) (lf 3178821) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 5167996997) (lf 136905372803301)) (node (node (lf 32437539397651) (lf 3482023) (lf 32437539397651) (lf 32437539397651)) (lf 31339638497305) (lf 12470404363979179180050) (lf 7584211051)) (node (node (lf 123705863954585) (lf 105565599039546) (lf 123705863954585) (lf 123705863954585)) (lf 106115557138605) (lf 68725718605853) (lf 2072811)) (node (node (lf 57728185999397) (lf 138555109113976) (lf 57728185999397) (lf 57728185999397)) (lf 111063963566275) (lf 7181492323) (lf 3490067))) (node (node (node (lf 46730922074131) (lf 3277139) (lf 46730922074131) (lf 46730922074131)) (lf 106114751766697) (lf 15906513101) (lf 58830516477995)) (node (node (lf 1946378261) (lf 3219847) (lf 1946378261) (lf 1946378261)) (lf 12416524441) (lf 121510330671253) (lf 132507192058063)) (node (node (lf 87650737709102135901454371) (lf 126456722931776) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228341807) (lf 121510733455517) (lf 141304224522429)) (node (lf 1400875) (lf 15369674949) (lf 13134568224772871192612) (lf 3277089))) (node (node (node (lf 99516339658901) (lf 3318163) (lf 99516339658901) (lf 99516339658901)) (lf 31339638579221) (lf 14027448519) (lf 68726792478797)) (node (node (lf 14832345237) (lf 123155503644696) (lf 14832345237) (lf 14832345237)) (lf 34638710399003) (lf 16711885013) (lf 13577312605488242360368)) (node (node (lf 125905424130211) (lf 1867876) (lf 125905424130211) (lf 125905424130211)) (lf 11806208974138999439392) (lf 6376087583) (lf 141303419248833)) (node (lf 7315267629) (lf 15638143175) (lf 13208337187768711561254) (lf 3178801)))) (node (node (node (node (lf 630829) (lf 3309885) (lf 630829) (lf 630829)) (lf 4228243499) (lf 113813212455107) (lf 66528037642281)) (node (node (lf 119307280507029) (lf 3391851) (lf 119307280507029) (lf 119307280507029)) (lf 12819308695) (lf 16174948559) (lf 132507057823917)) (node (node (lf 14966841503) (lf 102266661453876) (lf 14966841503) (lf 14966841503)) (lf 68723839311925) (lf 14967070923) (lf 206716307046488)) (node (node (lf 127005338443943) (lf 131956697071716) (lf 127005338443943) (lf 127005338443943)) (lf 9445602263833815416992) (lf 141302345474257) (lf 3178765))) (node (node (node (lf 3422724115) (lf 3162439) (lf 3422724115) (lf 3422724115)) (lf 62126769446959) (lf 6241787981) (lf 136904835899561)) (node (node (lf 10404224882845128286226) (lf 3473779) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524816023593) (lf 51132995624981) (lf 7584211023)) (node (node (lf 123708011454621) (lf 123157785346106) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472861) (lf 68725987057741) (lf 1925307)) (node (lf 89464347826477860678565896) (lf 55531042086981) (lf 7181459491) (lf 3227925))) (node (node (node (lf 29139004497941) (lf 3490133) (lf 29139004497941) (lf 29139004497941)) (lf 864788446912544936) (lf 8707854109071898132676) (lf 13355929156955920744490)) (node (node (lf 6241394717) (lf 3441021) (lf 6241394717) (lf 6241394717)) (lf 106115288703129) (lf 120960574849172) (lf 1080995317913796814)) (node (node (lf 93469629776035) (lf 138551351017536) (lf 93469629776035) (lf 93469629776035)) (lf 106115691405487) (lf 139103322218701) (lf 901182)) (node (lf 58827831861283) (lf 179225630400578) (lf 128108474179749) (lf 3309861))) (node (node (node (lf 810733705035423890) (lf 3440993) (lf 810733705035423890) (lf 810733705035423890)) (lf 33538930286613) (lf 14966972619) (lf 62129722662957)) (node (node (lf 2214846491) (lf 131951596797976) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051498) (lf 15101272217) (lf 132507192107185)) (node (node (lf 99517413531813) (lf 2031736) (lf 99517413531813) (lf 99517413531813)) (lf 106115691389105) (lf 123160269275294) (lf 1157563658807279808)) (node (lf 90673421238059478307651620) (lf 15637979273) (lf 131407143297191) (lf 3195187))))) (node (node (node (node (node (lf 548899) (lf 3506485) (lf 548899) (lf 548899)) (lf 12685025453) (lf 1044953874094915720) (lf 130857387475110)) (node (node (lf 87421443301523) (lf 3309923) (lf 87421443301523) (lf 87421443301523)) (lf 11363464594523139899412) (lf 8781650092566125297862) (lf 110016382146554406048989228)) (node (node (lf 4228112407) (lf 105564391079976) (lf 4228112407) (lf 4228112407)) (lf 1548349) (lf 52233044189259) (lf 9445818464107210014928)) (node (node (lf 1026915284316102818) (lf 131956025983066) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 106115557171361) (lf 53332690051105) (lf 3227907))) (node (node (node (lf 13691617436) (lf 3350935) (lf 13691617436) (lf 13691617436)) (lf 11879702699) (lf 120410416439491) (lf 128108608659625)) (node (node (lf 6789122479188201341064) (lf 3285391) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12349390998) (lf 16175079633) (lf 9298240007368016167116)) (node (node (lf 53330676293661) (lf 123157382692916) (lf 53330676293661) (lf 53330676293661)) (lf 95507501207548606221221916) (lf 53332555817045) (lf 141303956185305)) (node (node (lf 15503581351) (lf 136354877866086) (lf 15503581351) (lf 15503581351)) (lf 5033746499) (lf 9445746397716005126304) (lf 3326221))) (node (node (node (lf 82814444134824463330082835) (lf 3195211) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11215908654132681343016) (lf 100344827939109294114947140) (lf 16712016041)) (node (node (lf 102814874558611) (lf 3408249) (lf 102814874558611) (lf 102814874558611)) (lf 12953526453) (lf 51132995510293) (lf 7449960495)) (node (node (lf 2617548835) (lf 136351925076026) (lf 2617548835) (lf 2617548835)) (lf 9298023808194401632412) (lf 105181121531399715324264476) (lf 208915598770236)) (node (lf 128105521160359) (lf 14295802051) (lf 59930162520101) (lf 3490073))) (node (node (node (lf 10182981046451145187346) (lf 3359067) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3557187603) (lf 7449747535) (lf 1941613)) (node (node (lf 10537361557) (lf 92369177608216) (lf 10537361557) (lf 10537361557)) (lf 106115288604825) (lf 66526426865689) (lf 62129856946281)) (node (node (lf 55528357437477) (lf 126458065109076) (lf 55528357437477) (lf 55528357437477)) (lf 864796144299262110) (lf 9298167940976408625308) (lf 141304224751809)) (node (lf 1053944579064430763) (lf 126457663250626) (lf 129757741613220) (lf 3457321)))) (node (node (node (node (lf 1597603) (lf 3227961) (lf 1597603) (lf 1597603)) (lf 15906349229) (lf 50032947060803) (lf 57731273498665)) (node (node (lf 86871620378770) (lf 3457381) (lf 86871620378770) (lf 86871620378770)) (lf 103915996881045) (lf 62128917192781) (lf 132507057873101)) (node (node (lf 10805829783) (lf 123156577386536) (lf 10805829783) (lf 10805829783)) (lf 33539064504365) (lf 12765570287955625001034) (lf 9445818464106941382832)) (node (node (lf 56628003282983) (lf 126458870415456) (lf 56628003282983) (lf 56628003282983)) (lf 141300197728417) (lf 12986944728738600517712) (lf 3416479))) (node (node (node (lf 148439304618014) (lf 3473729) (lf 148439304618014) (lf 148439304618014)) (lf 11745452199) (lf 1053962173398221003) (lf 16712016103)) (node (node (lf 7969822190145161576584) (lf 3408241) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953542185) (lf 5704933395) (lf 9298226494919463764140)) (node (node (lf 10625756967207516225564) (lf 131953475846196) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 106115557187741) (lf 68725718605909) (lf 140754200232120)) (node (node (lf 31339370061863) (lf 138554169589866) (lf 31339370061863) (lf 31339370061863)) (lf 13356277955) (lf 7181475939) (lf 3260687))) (node (node (node (lf 84672462880915) (lf 3178833) (lf 84672462880915) (lf 84672462880915)) (lf 106114751783081) (lf 15906480331) (lf 59930565173291)) (node (node (lf 981871590655615122) (lf 3506553) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953526441) (lf 12544200348022960848916) (lf 132507192090855)) (node (node (lf 2886000675) (lf 119859653066816) (lf 2886000675) (lf 2886000675)) (lf 4362592315) (lf 123709890977949) (lf 16980484285)) (node (lf 8560118005452542083208) (lf 125908377182403) (lf 13134568226422340206660) (lf 3277083))) (node (node (node (lf 99516339626131) (lf 3277149) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 7449731143) (lf 68726792478821)) (node (node (lf 12684894365) (lf 116558433779736) (lf 12684894365) (lf 12684894365)) (lf 9150449853405299277976) (lf 15101272277) (lf 13577312605488510992464)) (node (node (lf 10773348923201055662114) (lf 138552693194836) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 11806208975238779568176) (lf 6510338127) (lf 141303956250849)) (node (lf 4094009387) (lf 14564335815) (lf 61029808365607) (lf 3260715)))) (node (node (node (node (lf 11275534473) (lf 3440955) (lf 11275534473) (lf 11275534473)) (lf 4228259887) (lf 58829979607107) (lf 66528037642341)) (node (node (lf 84628054252200188107210772) (lf 3457383) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 103366241058964) (lf 123709085573325) (lf 130307900350637)) (node (node (lf 12819095707) (lf 131952670539816) (lf 12819095707) (lf 12819095707)) (lf 68723570860061) (lf 12765570287405265141786) (lf 679987)) (node (node (lf 11342766243) (lf 138553498501216) (lf 11342766243) (lf 11342766243)) (lf 9445602264933595545760) (lf 12986944727638820388896) (lf 3547567))) (node (node (node (lf 13825851550) (lf 3195205) (lf 13825851550) (lf 13825851550)) (lf 16040452263) (lf 6241755211) (lf 16175145189)) (node (node (lf 50031738724379) (lf 3359091) (lf 50031738724379) (lf 50031738724379)) (lf 66524279119913) (lf 1744981) (lf 7584211047)) (node (node (lf 123708011454623) (lf 116560715481146) (lf 123708011454623) (lf 123708011454623)) (lf 106115557138589) (lf 53332555767885) (lf 2072795)) (node (lf 89464347826477860678582308) (lf 1613893) (lf 6913024067) (lf 3522835))) (node (node (node (lf 29139004465171) (lf 3375445) (lf 29139004465171) (lf 29139004465171)) (lf 132503030833321) (lf 14832738501) (lf 13355938164705535475786)) (node (node (lf 6241361947) (lf 3375485) (lf 6241361947) (lf 6241361947)) (lf 16711622825) (lf 120960776315076) (lf 132507192058031)) (node (node (lf 11208532131) (lf 128655746220096) (lf 11208532131) (lf 11208532131)) (lf 4228341791) (lf 123709890928845) (lf 1153060608667254972)) (node (lf 32438613270563) (lf 125908377247941) (lf 13134568226422339960868) (lf 3359011))) (node (node (node (lf 117108525703317) (lf 3342687) (lf 117108525703317) (lf 117108525703317)) (lf 33538661834789) (lf 14966989007) (lf 68726792478765)) (node (node (lf 14832607389) (lf 125354526933016) (lf 14832607389) (lf 14832607389)) (lf 33539064487963) (lf 14564368537) (lf 13577312604388730732592)) (node (node (lf 99517413499043) (lf 1884262) (lf 99517413499043) (lf 99517413499043)) (lf 106115691421873) (lf 12913153249393756454942) (lf 1157563659344281824)) (node (lf 4094009381) (lf 14564253833) (lf 13208364209916567142438) (lf 3211569)))) (node (node (node (node (lf 147339658756124) (lf 3162431) (lf 147339658756124) (lf 147339658756124)) (lf 7449468971) (lf 120410416455883) (lf 13282196226605860044900)) (node (node (lf 88520954929289) (lf 3441003) (lf 88520954929289) (lf 88520954929289)) (lf 12416508055) (lf 132506252353743) (lf 139104396091597)) (node (node (lf 8191210140627843104918) (lf 105565196386356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311917) (lf 122610245001371) (lf 206716307046456)) (node (node (lf 15503532199) (lf 136354743648356) (lf 15503532199) (lf 15503532199)) (lf 1597507) (lf 123709890896033) (lf 3195149))) (node (node (node (lf 5570207763) (lf 3211591) (lf 5570207763) (lf 5570207763)) (lf 35737416605737) (lf 7315529805) (lf 15638241449)) (node (node (lf 10404368998033204142098) (lf 3506547) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524816023577) (lf 46734814781461) (lf 7584210991)) (node (node (lf 123708011454617) (lf 125356808634426) (lf 123708011454617) (lf 123708011454617)) (lf 139100905971885) (lf 68725987057693) (lf 1794235)) (node (lf 97318121824421) (lf 1459212463857246274) (lf 106993846205060452603936802) (lf 3277077))) (node (node (node (lf 46731190542357) (lf 3539285) (lf 46731190542357) (lf 46731190542357)) (lf 1080961229026328744) (lf 1695823) (lf 13355938164155175485482)) (node (node (lf 4093878293) (lf 3473789) (lf 4093878293) (lf 4093878293)) (lf 136902151184565) (lf 990910679573102740) (lf 1080995317913796782)) (node (node (lf 1351717) (lf 1736788) (lf 1351717) (lf 1351717)) (lf 106115691405471) (lf 139103322218653) (lf 770110)) (node (lf 10994520702001000833058) (lf 13893165251) (lf 130307497435301) (lf 3211559))) (node (node (node (lf 954848893111279762) (lf 3490145) (lf 954848893111279762) (lf 954848893111279762)) (lf 33538661720085) (lf 16040714443) (lf 68727060930637)) (node (node (lf 4228128799) (lf 136349643374616) (lf 4228128799) (lf 4228128799)) (lf 11584834534455804051482) (lf 136904298930329) (lf 141303419363561)) (node (node (lf 125905692598437) (lf 2064508) (lf 125905692598437) (lf 125905692598437)) (lf 106115691389089) (lf 122610177917086) (lf 3162371)) (node (lf 11879686315) (lf 15638143185) (lf 130857454854342) (lf 3375413))))) (node (node (node (node (node (lf 141841429446674) (lf 3522869) (lf 141841429446674) (lf 141841429446674)) (lf 15906250925) (lf 1044953874766020744) (lf 1908841)) (node (node (lf 10268893331) (lf 3375461) (lf 10268893331) (lf 10268893331)) (lf 11363464596172608667668) (lf 1712209) (lf 110016824881924623630434348)) (node (node (lf 6375596055) (lf 116559507521576) (lf 6375596055) (lf 6375596055)) (lf 35738222026805) (lf 52233044189211) (lf 9445818464107210014896)) (node (node (lf 1026919682631049378) (lf 136354072559706) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 141300197728441) (lf 53332690018385) (lf 3260675))) (node (node (node (lf 385055) (lf 3375425) (lf 385055) (lf 385055)) (lf 11879702695) (lf 129206509461699) (lf 136905372803303)) (node (node (lf 7969714099905612644488) (lf 3309935) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104465954029718) (lf 1080987069898670284) (lf 9298240007368016167084)) (node (node (lf 53330676293657) (lf 125356405981236) (lf 53330676293657) (lf 53330676293657)) (lf 95509714830349899919622172) (lf 68725987057755) (lf 141303956185273)) (node (node (lf 1035923583082487970) (lf 138553901154406) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 5570617411) (lf 9445746397715736690848) (lf 3162383))) (node (node (node (lf 10134659219) (lf 3260747) (lf 10134659219) (lf 10134659219)) (lf 11216124826914795126824) (lf 14027432139) (lf 9150666052579048063144)) (node (node (lf 120407060603027) (lf 3424633) (lf 120407060603027) (lf 120407060603027)) (lf 12416622761) (lf 12544200349672429731908) (lf 7449927759)) (node (node (lf 2885984291) (lf 138550948364346) (lf 2885984291) (lf 2885984291)) (lf 9298010295745849426076) (lf 123709890978005) (lf 208915598639164)) (node (lf 128104984289445) (lf 15369543875) (lf 55531981545509) (lf 3162395))) (node (node (node (lf 86321931657363) (lf 3391835) (lf 86321931657363) (lf 86321931657363)) (lf 3959840803) (lf 6375989323) (lf 62129722712165)) (node (node (lf 12684861595) (lf 98966247473176) (lf 12684861595) (lf 12684861595)) (lf 136902151184553) (lf 66526963769369) (lf 62129856946257)) (node (node (lf 55528894308389) (lf 128657088397396) (lf 55528894308389) (lf 55528894308389)) (lf 1581121) (lf 1826911) (lf 141304224686305)) (node (lf 1417261) (lf 14027382981) (lf 1062977070777794724) (lf 3162411)))) (node (node (node (node (lf 13020446866) (lf 3277113) (lf 13020446866) (lf 13020446866)) (lf 8707709976289488486564) (lf 58829040083011) (lf 66528037642343)) (node (node (lf 1253401) (lf 3359079) (lf 1253401) (lf 1253401)) (lf 103366442524836) (lf 1513262256791076940) (lf 132507057873069)) (node (node (lf 12819112095) (lf 125355600674856) (lf 12819112095) (lf 12819112095)) (lf 33539064504349) (lf 12765570287955625000986) (lf 9445818463007429755056)) (node (node (lf 56628003266595) (lf 128657893703776) (lf 56628003266595) (lf 56628003266595)) (lf 141300197695649) (lf 12986944728738600517664) (lf 3449251))) (node (node (node (lf 1433759) (lf 3522881) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 1679437) (lf 136904835915945)) (node (node (lf 7969822190145161560200) (lf 3441009) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953542169) (lf 6107586627) (lf 1957999)) (node (node (lf 106113677910173) (lf 136351522422836) (lf 106113677910173) (lf 106113677910173)) (lf 103916399665325) (lf 51133398294557) (lf 136904768684216)) (node (node (lf 31339370061861) (lf 136355548954736) (lf 31339370061861) (lf 31339370061861)) (lf 13624713411) (lf 6778806339) (lf 3293455))) (node (node (node (lf 1220629) (lf 3211601) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 14027432133) (lf 61030076801099)) (node (node (lf 1286173) (lf 3539321) (lf 1286173) (lf 1286173)) (lf 12953526425) (lf 12544200349672429617172) (lf 132507192090831)) (node (node (lf 3422871587) (lf 123158187999296) (lf 3422871587) (lf 3422871587)) (lf 4362592303) (lf 121510733455565) (lf 16980353213)) (node (lf 8560118009301034123400) (lf 14295867589) (lf 13134568226422340206628) (lf 3178785))) (node (node (node (lf 117108525670547) (lf 3342685) (lf 117108525670547) (lf 117108525670547)) (lf 33538930286643) (lf 7449862223) (lf 59930565189709)) (node (node (lf 14832378013) (lf 1245208) (lf 14832378013) (lf 14832378013)) (lf 1531963) (lf 136904298930389) (lf 13577312605488510992432)) (node (node (lf 95119098552483) (lf 1785946) (lf 95119098552483) (lf 95119098552483)) (lf 11806208975238779568160) (lf 6510338079) (lf 141303956250817)) (node (lf 7315234859) (lf 15638077639) (lf 13208364209916567371846) (lf 3309867)))) (node (node (node (node (lf 368669) (lf 3522875) (lf 368669) (lf 368669)) (lf 7449485359) (lf 12175256455500821782594) (lf 62129454227497)) (node (node (lf 88520954929301) (lf 3309929) (lf 88520954929301) (lf 88520954929301)) (lf 846777897163456660) (lf 132505178595533) (lf 139104396091621)) (node (node (lf 12819095703) (lf 136350717116456) (lf 12819095703) (lf 12819095703)) (lf 35738221977645) (lf 14967087323) (lf 203416228479026)) (node (node (lf 127004935774371) (lf 126459138850916) (lf 127004935774371) (lf 127004935774371)) (lf 9445602264933595480224) (lf 123710025212121) (lf 3383707))) (node (node (node (lf 1543675923) (lf 3227973) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 7315497035) (lf 132506789388457)) (node (node (lf 50031738740763) (lf 3391859) (lf 50031738740763) (lf 50031738740763)) (lf 66524279119897) (lf 48933972369429) (lf 62129856897103)) (node (node (lf 106113677893785) (lf 1523770) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472885) (lf 68725987057749) (lf 2072763)) (node (lf 89464347790445215167578120) (lf 46734412128323) (lf 6913024035) (lf 3178773))) (node (node (node (lf 46731190509587) (lf 3391829) (lf 46731190509587) (lf 46731190509587)) (lf 132504104607917) (lf 15906480325) (lf 13355938164705535475754)) (node (node (lf 2214830101) (lf 3391869) (lf 2214830101) (lf 2214830101)) (lf 16711622809) (lf 120960776315028) (lf 131407411994831)) (node (node (lf 11476967587) (lf 131954281152576) (lf 11476967587) (lf 11476967587)) (lf 11732417495893935505438) (lf 139103322218709) (lf 7449862207)) (node (lf 58827831877675) (lf 1026937276964839618) (lf 130307766132933) (lf 3457315))) (node (node (node (lf 117110136316053) (lf 3375457) (lf 117110136316053) (lf 117110136316053)) (lf 33538661834773) (lf 16040730831) (lf 68727060930661)) (node (node (lf 8117414157133615939732) (lf 126454038577176) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638576115755) (lf 136903762026649) (lf 141303419363565)) (node (node (lf 125905692565667) (lf 1917034) (lf 125905692565667) (lf 125905692565667)) (lf 106115691421857) (lf 123710025195727) (lf 1157563659344281792)) (node (lf 7315234853) (lf 15638077637) (lf 13208364209366475784230) (lf 3244337)))) (node (node (node (node (lf 1417373) (lf 3211583) (lf 1417373) (lf 1417373)) (lf 4228243495) (lf 129206509478091) (lf 132506789404901)) (node (node (lf 119307817394327) (lf 3457387) (lf 119307817394327) (lf 119307817394327)) (lf 12819161239) (lf 15101206733) (lf 139104396091565)) (node (node (lf 1318945) (lf 116560312827956) (lf 1318945) (lf 1318945)) (lf 68723839311901) (lf 14967070875) (lf 206716306915384)) (node (node (lf 11745419427) (lf 138553766936676) (lf 11745419427) (lf 11745419427)) (lf 4765294659) (lf 9445746397716005191888) (lf 3244301))) (node (node (node (lf 1812127763) (lf 3227975) (lf 1812127763) (lf 1812127763)) (lf 62125695672361) (lf 6241755205) (lf 16712081641)) (node (node (lf 87421711769747) (lf 3539315) (lf 87421711769747) (lf 87421711769747)) (lf 66524279021593) (lf 51133264076869) (lf 7449960551)) (node (node (lf 864779649745649816) (lf 126456320278586) (lf 864779649745649816) (lf 864779649745649816)) (lf 139100905971869) (lf 68725718556749) (lf 138554170359994)) (node (lf 92919941079177) (lf 1459221259950268482) (lf 1876069) (lf 3211543))) (node (node (node (lf 46732801155093) (lf 3178841) (lf 46732801155093) (lf 46732801155093)) (lf 1080969475564880044) (lf 5436465227) (lf 16040960235)) (node (node (lf 6241361941) (lf 3506557) (lf 6241361941) (lf 6241361941)) (lf 101716973658265) (lf 1777753) (lf 1080995317913600174)) (node (node (lf 29139809902627) (lf 119860995244116) (lf 29139809902627) (lf 29139809902627)) (lf 12953575599) (lf 139103053717709) (lf 7382745150)) (node (lf 10994736874783114616866) (lf 15503777987) (lf 129757943210180) (lf 3227943))) (node (node (node (lf 1237015) (lf 3514795) (lf 1237015) (lf 1237015)) (lf 11363464596172608782372) (lf 14966972615) (lf 68727060930605)) (node (node (lf 6375612447) (lf 138548666662936) (lf 6375612447) (lf 6375612447)) (lf 11584825526706189451290) (lf 16711884953) (lf 141303419347121)) (node (node (lf 125906229469349) (lf 123159932829786) (lf 125906229469349) (lf 125906229469349)) (lf 141300197744825) (lf 1843297) (lf 3187075)) (node (lf 11611234469) (lf 1044953874766020804) (lf 130857454854310) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p2438192 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x222e464888a970b18cc3974ab98e5a1cbc31f877a941b19dc55c8a0d0e852c46588875a97070b941c84b81916220b25bfc62d0e5d2c0e3188b0296fb15a43ac4b7b8de622c645988b096f31c6c57084c696ef188c2ef4b758c6a2b0a5b9c17f0c4a178a5b8c66716d92dbe31a870e96db16b42e747ab8f5600b251aca350e352dae30f85de90fb21fc43e4b698cd21d0a5b3c6650bc12d96188874696c7272c33b89d6941b283446a48ab91c622aa5b0c9d70e392d7e2c78b5d8e8e299443c4b5b8d6216cc2f7485b89ce216a5acc16714152d5e568870a96ab138438d4b5389c227125a8c4e3169f049c2c74b4d80be0a0a449c8c911251e5e316872889871c5c45a87970ffa221c14184c30ba12d2e272805f149f293c2644b4989ca017c5868720918f0d343ae485b857a049c38f858f10b6231a5a3c3050e8d2d160b38286945b059c5164b4384861bba5a0c6af0e112cfe170872a95cf2b9c2e74b3d93f2173a4e9c71713a61c8259dc1a30c092ce60d18602966f1acc59ac34d0eb52cce3598758905f0d3453047958f2a20ba4eac9d511152cc6165828e965f182c38d4b2d858a0e6a595c6190e352ca629b8742964f1d9c3aa4b258b5a19bc1dd85cc9647189c3b0872a964319b43a249f38b5a199c30a85cc8f03234c3c047838f060ee44f949ef93de00b258fc65d0cae10dc20b4b1d80b60a0258dc6bf0be12c661588261060e09fa3cdc79b00392c5e1a5875a962b0c6c158878f8f1e1d1a4ebc9d7118d2c4e02f84c88eff0adc38f477d8efe1df2588c34b060a0e5a587c9d710b12c364668a4509911e3e46d878f118e1c7a3c6c7430f1a235a585c31b0e8d2c2602f8280960f17344eb888a960b00b436587af10e6229a3afc34d0ebd210e468884286870ebc22483d686830d0c00f8340957f128c55f4b03859a2c060ce81ce94970cec5254aff88a6113c2ef4afd8daa06842ff4afb859a0a8257cc13b0aba168a57bc459004a15743564af589f225c2579c45507ad2bc6172813d01592bbe27d85a695db0cdc1484aeb87c217f2568c6af0eb1201e4038ad10e392ba612c839295cf27e438d478d8f1a231438d4ae5802602b2571c3d309b92b8651f88c495bf0b8c3964add89fe1cba56dc3fb09b92b665068886904300b41ab87ad114a208256bc17f0c6e178256ac4ed09ad2b4e0bf86370d121782550c4631541296616c8a5895a31e5446747b186520a3a3c5c02d0f161ec2567c31105f9215e42b88d910f12b3638a84ca95970b2c3974ac98d3200923f1c8c90fc52b1e16a86450e5d2b1655e874695870f4c2ef4ac18d3a1c3a55fc6990e1d2a6e34e8a9a957b27544004abb93aa216255cc6b5156f16ac2f74ab58b5617ca559c5ab0d6a18242f84ab186b20a8a557c19d0bfd2ab6364875a95571ad43ac4aa9846600d242dc78f10f51e4e42d87470f26237a553c6270e512a96165872c95471ffc4144aa188ca1d6254fc6c70eb12a7616e872c8fff23643ff488991b2222254dc69f00491f1643f87c4953318fc3944a978d7e17da54ac3cf09a92a4e3c788c68f8f23443e34a91918e23244154a8f8eba11bc3ad4a8d805a02f43d487c991a61f22545c60709e61cba544c6770c12282a543c3cd08360eca542c75904460d5a541c34b0eb92a0635d875894ff09641cc4a7d8d7a1d6a53dc763059613e43964a7987aa009253bc2cb05451f9618587468f231e443f24a758e2e1ff447188b487930f2426a4a738d460092538c6c714df15b43ac4a6d82ae078a535c5670eb129a63a38a67918a299646c88d694c70b743954a3d8c8a28f2530c5690eb9297e16282a2945728ac3f24a5d82fe0a3a52dc5670eb9296612c839a94af1abc3ad4a558c8a1caa529c795100d293e527885694a31ffc527c78d149b231438f4a4b86720092524c8c511b21ffc1414a47858e0a92522c79310b5290e3b2872c9483216c43f8804947f236442b4a3d85c21cba51dc88d100528e62d986bf0bdd28de35a875a946b17bc519ca0d118528c646388c9115d28be2938746945b16ac2e84a2b9166232a514c4ef0e511f7e46087de944f1d94512c2d10e55288e17d88118f2e2042510c63507a6102250fc6210e512876279872894370b7450cc76f0e5520fe460883e942f16cc38b49f793ee1ffa50ac2cb0549284e3b6872894231f343f6c8a50fd9283e130831104fd2836471888e941716ac2e74a0986660092108c21103b9281e1d08433082e0efc42188d1106528162f185e108ae1a6c0124a03890227f2500c5ad0cce195a4ffc5ad0cda195244cc8e3113127f611b803493f716b432e49f9911227de46c88c493eb23cc02f8924912b22cc44a49db93b6001a446c791111927ce3c0800693cf001c0b489e693e3113401249ef8f5227b600e87830f3927ae35885f08efb1df400349e9800e279e00e877d11a21e6a4f2c6150b9d278e016848f13c31e9c468884c93bf19dc4eec31b0e89276e016878111a61ea24ecc7a90059275e3a189d58f1e236a4e9c8b511c6230a4e8c2d30159273e307871c939b067430149cb8c2a1c724e4c9b70e3d271e03b84d8938b183c38d49c382fe178a4e0c9290c1e24b24dfc9650c1e25a24dec4df136e26ee1e984d4937326e44ce89a50c1226ba4dcc9b9132e183c4cd49b98c1618544d149b792f625744dac4e112e1) (ReplayFast.packedGroup 6 0x57c0a94c73831a062c4ed4c718d122dd2637c5e30bbe31b6105818298d7090c1b64c69861a058c13f4c678c721ca261cc4b1095e02dc4ed445f8fae14342878bc30b6a10c422f80b50832305e421879a971f305c4be8b8f136e30744ae897b121225bc49089710952149415a871f118a233451f883110fa1324287875d00be02dc61c4c65856a1c7a631c94912d21a5c38385ff0bc2095c0d18182971f30745c74c61931e2f0c4c64c5f92ca2f0c4b34c5d8eba0d34512894e98b718e45124c5984860ab41b64c57817a01943dd87ca98ab1abc3824c4d8c4217f260bcc1712fa30743ac873312ee2ccc35f897912ea1a5c30f8ac2982f25cc626897d183a25ec4848921056a186460b816704c2231444487ff0e6609fc3ae875912ee0c3c186835506a616b43618c538b9e276433789ec98a30d54627c35313dd305e15a8c16989b30744be8b8f918e252c39989770eb22ccc35f823d92f20b4411e897486130b445c7872c847b189c39541fb8f2e254a0ebc165061208f40eb81fa988313dc6204c4b817227a261ac4f71869312639988f8988f0b444424c4585a2310e279872c98830b5c3964c3f84c2212a61ecc1d0eb907ee33881fa98770b5c3954c3986a60d346154c37929623bc61ac2e90e5930ce09487890fa5211e0948419108e1f4a618c3bb098d30be3e88128984f16bc6134c2d8f9e04a2615c4a90a4a16342c78aa10f421f4c09480d101ae143c264885910d130a648482b51241309e2d889da984b211420c4c2398460aec15889009847241415a891c98431d7460fc34d1295220e1838882983b25c42b4896e9837264c2938986983311d423f8406982f1c7460ac97318271864484448b891a122c4f74c1180f20cd41484c0f846208d40ad41a183421812606c99d164226aa605c6290bf9302623f83e4963716cc58d4c078d621952602cb93180719b42e64bf78b5a1732468c8d1135219b44cd4b97805e15ea51dc1190119238e1e7840091b30f1420048bf917e25ea469c6170c362672468c6690cee2662460c98b09ce23d245fc8bf12e1219e43388c10e85232626c80f309a923063a28311124a149c49148bf89ce23ba459c009116522f61888677116a22ee55e874490e7055c43948b98c361c7245ac167141d22ce03888a585260a44104818490cf219c3a1488589e62dfa441c261055a059c13f488189e621fe31c872e90e707fc0c148679276149c49c486582ca282a430c60d147520961128bf6803b209400e402d90e600b2003c873000d1ece45287b28f4322943d04789914a1e223c3c8a50f0d211e45288468f0b23043c2485391822182406c8c110191f6646087d88f8323043e047bb91821eea3ccc8c10f3116f646985bc84d7234c135484591a621123f4c8d30fd11ee646987b8903b234440e47e791a21f9a3ebc8c90fad212e46c8b9690632364433481391b2204a3eac8e30fa91eb647187ac902f238c4324045906201123fdc831102d1e9643f87a4888b22cc22241fb916607ea0a9c8b302a51c5e45f87168fe322f438b47d791721c5a3eac8b50e2d1ed645d87168b7b22042de47b3910616f23d7c8850b7912ce42984b2888b212c222426b8ff609aa0fdc7f103f5054e3eb81528f5b1f540a940458f6a01123d2c7b3008900b63d7802c8f431eb4016401d8f4a00723cfc79f00391e263d0801c800f1e2400347878f0e001a3c2c785000d300630786070c2624545ffc17f17fb0f4c2f14bfb88b20092506c60914192b662d58ad8973f27244c94b49856e2d224dec71913792e6e2d58b9e952f16cc54b4b59859e2e6a57cc60d16b108463b58af8830f07fc0c341e983d208425c8c44917212fe631d872e97ef07f412f4bf5824e0abc1b74bf38d661d6a50bc493080122de46c88b7142d2fc624184750e192fbe38384770e1d2fb60098406913f22cc44f4beb91ae1c7a5efc1bf0805226e00980ae9003232440047a991b2226a3cecbe30d8600b43d488d30f3a2f7c33a867300392fa61e885e691af235c4624be780a20252347c68d0d1e00925f2c0df0e8d1e9e3d3802c97c714f45f0c3230e8d2f7e3a2874306460c8429d801c97bb15bc3ae405b80b60c8c1404bdb81be0a023d1c01d10e61e8a5ecc0f30b412f5e334874497ab149c4af4bb5976a1bb25e9c56916652f4629d8742979f04ec1cb4bcd8b56258a3c0c781000d20de46088369797013c140483591a620d20c3c157030d2f2600980a4978f149c3a148d791b2235c3a24bc589be1cba5e1c6bf0eb1278624889e100592f061e385de977f042c0718140977b190439548ab8c761caa447c8ab111d2eee3b984a50e192ee6166832914b92ede3778bb58e8a29944564bb3804a2b261e885de8d4f1a6c56446a58d4a008c353483b91a220ea5d8c5cf0baa16bc1de4baf833a0a825d6c61716852eae0d182a897530f8430140d991b621ec29e874701b2163a5d3c36314052e9611881e28abf15842af80249747156c2ae80249743046c1b24b9f8c161c7451985f2973b0a4c14780f100f92e6e1b0808905452e664a0830b12a92e5e45b8716972b05cc2f04a3b82ce28ec5ac4b938b5616b44d047a791a21e9a51dca3b04fd2e461d7842a971f13cc4c34ad98bde2b642e64b8d84c209fa5c5c66d0e852e2612186f4970f18242e6485991922162587cb0f098d)) (q (ReplayFast.packedGroup 6 0x14ec188874517c60d4c1aa826113da1e740b181ef0d0607cc17f80bd0086000400187d50b7a17ac2f681b48f5f0d4c1aa856d13b227b433a86538e7225da1e0c8db1a150ea618882610f5e236c4008281009e2e340af815d116a31a446f887d11aa204446e889f15260d4c1aa8503199e194c38e83c10c36006429e805501ae034c17f83a91a131644617caa113c10ea6549871d0c0e15b43ab802d0f561fbc3c281df0b721f5c1d486550cca25744b989bd87a6179a329c4df12d6267430ec3d309b10f0618888db10022e340af88b504c20a0463488df10fa235440888dd06a60d541e0853b0b0234044f6879b0eb20bfc4ec87e709131b0c0ef43c189ce0d341a98355078227b43e889d9025215b455085908783139c1a6835306aa098418883c10eb2111424486c30b2232c461744458f4227643de8cb100ca00f401c87d70ca20bfa1e0c4e706a60d5413083110ada161c3d0878b13b21ef441c8cb100ca19cc001803d00720f043eb82ff0ca611120dcc6bf049218740c981b88f5f0d4c1aa826106222d945f185230a7626f44008a93171a31a414088b502be1e8c3c4804f0f7a343426f85811a12139c0328003007a1ebc3eb4d0989ae25aa3d7c71d0c2634243d74d0d84c20c44140804f116a1c7c4b58cab133926f64de8d0f1a19344631a85e09a1f023c45f4d0d8a06342c52988cf199d342e40a8b650a762f8c1a9835504c20c445c68c691a02057c4f687a305fe27643f7856d03be34263ce87589a0f137c4dd4d05971a31a40af89e8937b2d9429d852317c60d341a98355062225ec4038973137a1c7c46287ff18d227b44ec856d19e1340e1e684d49a03098463482810f1200e43e680bc8967000400284b299e321ec3e88cf113b129465288c8699ff21ec3e687c70f421f3c2b68cf1954204a42c94cc5971e3314678897096cf098418886bd0d9208744c8898d05f6189c40a87fb100223845c688b50e8a05745b3898a99fb098446d88d510021f5c40882fd05f6054432881df002e058c05e8cfb80b20a1267cca8f19e7098418887a10f4e1f346798b650e8a14fc2a0879b144731a40f78a230ff933ce13088db11aa20044088cf305f9192e48682610622264c15a8cf7118a2994409874505f61d6c3258739131d33de25a8b9e99e30984188853716ca235440882fd05f61d6c3ae821d0ade33c467b84e31212137c46d8503062233e41568c3699f308744008261171a31a41408cf302be12dc3e687d70fda19440ef4cf78a6e2d9446a875d0ada15bc3ad831104c2204417d821d05fa236c40088590a06339c3d089d90f9a02f403082850992051c66d4cf580c20a12678c56d0ade242425a8503136e33c2679c26119720a0402c80bc99e314dc5b288db10022164130831113b21f2467380bd00c20a14264815f19b5339e256805909910ede29b8b6511b6216446f887d100209841888b8d197231a4140815f00b20eda662cb8f19ce25c44848cef056623bc1a68cc499df14dc5b288df10fa236c4008859069a0d4c1aa826106222e3465c8c690502057c02c805f076e33b626f8c3699cf24241a98355096a140c6738993056a2e7c675c2b504c20c4446288c314ca1ffc4098b650e8a321c5c68cb90502110c0af805909761e6c3cf87850faa1f1c3f385b9017a33a60ef82fe99cf335c66a411f8b1e1d642c6811f08ca0e541cc87a7040a1f3c1a380cf0251335629b8b6511be21f446d880110b20d4c1aa826106222e3465c8c690502057c02c8cd5076f0edc665c56d19950ede3d383b713b1339649686b512510ede3cd83b70f011e0e67187d50ba2099c3c14ce38b6216bc3c04ce1931a1afc4c748758f1621d42ba4cdf887e132a66ec9910d66263a66dc4ab095a1e0201fc03f010533661da85e282b305640f04c6789fe319a53ac2830b5a29d266bc2b512f5335625a89b68443085c11081b499a7138438f88c5147e1e9c3d589d90f3632241db878519a312b402c8a4e876f12ac1db84c6999f1c7c4bd4ccd876a1792665caa10b193326270871e998f185c4bc4cc589fe30da661c9790d6625da660c6b512a5284605e8a1103bd32fe4a88c810c661ad44ab4cbd93361acc4cc4cbb8b5a25da65cc261061e01841404cb782220e5a65ac28101a60bf2659c657086e1972636c5e30bbe05546364cb18f921fa40ef82ff007202f2657c7e913b132b63448ca899570f4c26d4ca98c3e1782653c679091a1bb2652c5ad0cde195a629c5ad0d8a314a651c1290b21201e0b38619100e2e32650c1670ba9327e4008a9305021c7c02784df09ad2e3e5c78c9d8e6a25f264dc9b10d6a269a64cc21d1519325e463894898af00e462b4c958ae615c463c8c918b761e0464889d8989f12a438f88c5147e20c4263850f0a1a1d743ac80b7086611a46274c938d9a17f2648c353191f1b143ad4c8d89be1e5a62ec98b18ba1d6431086331917263435a8990991314e429a89ec990f0ad4634c26118d1321614184bd8e2212f42e8485d87460efa42ac52509520984159805f1626215442e881714a6143c1798280990712ac256877c9903254431089529627138c5894c7f89621e1263ec73312a91a1e343801d114531ee291851082a723140a988ca98f316e463bc4af109531d6094859482a7225413085b3109612c42578c730be21b043d5878503b6) (ReplayFast.packedGroup 6 0x9845c7835506a6047c4bf899311e6310460e89610a5a12a45b288db11aa1f5c40b850d0a1e1d6423480b913b2338c62e411f81220acc15682b5055600fc5c7811f19fe335c048411f86a60d541a582ef0e8210c422f8b6511b6235446f881710fa1cb42b48759108e047c4a448478ad221641aa826109521f5c286850f08d2193c1d580b519da131c2c7858d0872211a396c94d183a047e676811e88bf14dc5ea443186a60d54130896b130e306c254856916ca236c46a88df0fae205c43e850d0a1e1d64234864f075602d43c587a110921f4c20c812908621642048c09112110c2625480590fae14340a58c9e812300fc5c78091061230f21e0c8c510260bf4283875c861325fc1a6894f047a0b441848c4312c10c2613083110a5a2d9446d8801050222d402f898b18ce23ca11ec97f06220bbc4c98807131608f41848a5311c2233c433871d0cca181c56143098622264c403898b12fe08f45c6815d0612236c549871d0c0e2ff2184c311171a057c0ae8261050231a44c98807131625fc1a9835505de219c5b28665088614cc4f687a313b21fbc450857107820c246828c7915021a121e0c8c50e3a181c2f0430990262d9a11ec9610a5a2d9446d8a93173d024601f8b8f012229844b74091998a0d3443587190122294c4708b650a4e0c244a64091998a21ac1a6835306aa09841888b8d18d20a040af80910a4e15a45b288db11aa237c40b887d078234340288d1d01261644550848b13b208f43c084af08bd0f065b288df10fa33b4665858f0f4e035c6164091869a25341e08c4105a223c439684df012121ae1a6835306aa0d2c662826106221d04177896f0a4e2d9446d88d511be2004549881710fa2e346348281116a057c0278cef133a21ac0478d0d00a222fc68ec569199616344ec89ed0f0210c4257850c90d725642b488fd059e21ac08f4d1b81de02ba677c71f09be18744b94cc584c20c446628a6112be14dc5b288d510220bec3ad875d151e08742b78cf2998b0d341db8cef12be2524293856916ca236c40088b50eb2258c51286210c6627264b286b512d10ede1db895f12d6149c5b288db152627221dbc35306aa09841888537076e2d9427088db11aa261c40088170ad212a45c682810eb214343eb815f00b2327e23483ab13b531162d5860d0ba130d60808d0096cf00e401e82ff1096086c2f5403f998a140c5c7803f121a25846228a8d056a0ab41598993186a253a546c2610622327c4c98a2311b62354400881105020bf43ad875d151e034c01c8b6702062a32511c26106222d943a284431446343c06a80df05fa0a044008814993f258413083110f86327c46a881105fa040c3ae4c9f84c20c445b287450a46110c5118c9f1a1e205406a82fc988b25841a6894f188a0ad41598993186b30d44794c45869a253c1aa89610f8631144c94d0f8a86341e3c4886c8f8725841308311100e262c3e188db10022a4c140871f009e21ae26f861c8f8725841888807131609845b287450a46327c40a87b301be0a0452988cf1a0e1c7a3d9c44304c20c442a1886b10de21b43e3801d18d207bc33a87fd14a60bfc46780bd0e3a000400180430c261ecc3ea403f998a2e3c01f890912ba343c15a82ad05661f0c4bd4d0f8a0609841888cb51a1d3466685875c9a2f204c17e4d0b9a1632d6130831119693456273877e9a27140c13083111a1f343c46d88d51002204414082fd0eba00e42b780bd0f961eec64c80649a1f342c3ae4cb597c6236c46a8801102232d2686cbe3157a016a64cc56d0ade09841888d0b11b62354400881105020bf417d875b00a23262685c56d0ade0c445b287450a76288c4f687a313b222843ad826106221b1410e86bd05f61a1440a88011169288e1308a22900b25ac15a89c904c20c444628a650ffe204c5b28be305fa1d7429d856f1a0100fe4848cc5171e00fc402895d056633fe1a687c299e327b42f689d8999f18cc5124be78c6a178a222c7a1088a1ef40008064912f095c3874805971e331466b803e8b7b058c1424489811200d20dcc2d10e5900fe1d4803f09be0d341a983550a060984188848910022e34634828102be013c0dc805b012601444ae84d70a462d9446e88d511be227c408887d081e16443ac8aa10916276411e86bf196106e626f81b88913140c40a88db07822d9440187fd0b021e442de41b9869a30da01fc503007e2014048c31104c22004140805100b62e340af88b518d21f8c38c835306aa2f9c46e88d511be227c408887d081e1d640488d010f360bfc3f384890f4d02463ac834d06a60d5413083110a76332c2c7858d005a2764048848b0fc21fe444b81b91961103e1a9835504c20c442b687570f5627643c289ed1962103c33985b90ca92f9e18882611002016c45a8c6906a60d545b287450a761e6c3d187a7114215b43ac879d0d761a12402c34d12ba1f0e61b87af89ee23ba2f6c56d19962a8429d8c330b2517ae32681de807f140c40a88db0782200c3fe88050f221f142f58b650a760c443a28be30a0600fc2dec7590a0616f454f86bb069a08f611e894a8b7b0d4c1aa87a113b21f342de403f86a60d54130856d0b0a1e844ec87cd0f8627b40f782ff017a00fc5f345eb8a060f0440187910ffa236c5b2853b06221d145f18815069a0d4c1aa8cff0f5e33c43ac85bd96ca))) (q (q (ReplayFast.packedGroup 6 0xd4c1aa896916661aec275401795f2237c43e88d50eb2204446d88010fc60d341a983550622098409480170036058c2de848b12ba01642f688650f161eac67f87c910a21e643ef8591017a004424882ff0d6a08fc37581d5032606da2f6c6bb12f1122e29b895c82532be446f887d11aa1d64130831111b62004408888b1842122c094801900c20a140af81670bda219466584df18ad17b642c883519b61f5c42e84cc82531d64130831110020d341a983550bda137c5468167050a016425b87d719c61f44432812908ca16422f6c5ed19fe163a546cc57151a30d2245c759069a0d4c1aa896911da2ccc35d88650f421fa441a87d309160064677859109fe1bac373887f12c6059c5d84c218a7a308262bc6bb186b21fc4cd4c218a7614dc62886bb12d12be61888b6517c62be25e2c35306aa0c4413082b31a1a308446d88d511be2004408881710fa22d4507828118d21d640af805f00a225a44b182d116661aec35a886518a2259465885310c422f1468e4c2184c20acc686831116ca2be63a2853b0a6e25a433f8a8195023142545ca0f186a33523f6c7c30622098425a87ed184215a42b78c1f15162be465a8d1911b6235440088110502315c17e4af9855a252a545c261056634342b48c9890c318fc39747ed847a1f0c01f8861183a1dbc3f68a8b12f215b42b7856906ce0c441308af916ca236c46a880110220bf417d875b0d7a1acc01687a10fde1f3464e80bd002e034c0ef815f0509327600080390b7a077a57cc7af0ada15bc291853b0a7a160426b804f0eb60c4435e89d915f21d1446d88df100221f42de8cf095f319fc4f64a8b8f5e0b444bc8a8b16ca236c4458af90cd2194a57cc7af110a21fc4ba8af912e53176303872e9517160c29e853b0eae15b44328c51151632723f6c56f0ad21dbc1888261056634344bc8c5d1a16236c46a880110220a045078c6905fa0bec028815f017a1f343f6875b0d7a1acc0ef4c5d85660984686831118ba2d9446d88dd11aa200444f88110502283c634805102be15a42074c5d8eae09841598d0d0ada14ec2c18c5990ca314462c8a8b847e19fc40188b10de1219e028815f081d218667b87590d6a1aec3ae835306aa2ccc11e87c318ba00fc43082d106ce12d4188871910ce236c46a88df1002204443e8a8b09d71e8443288630fd213ac6778cfe89d713ac2c74a8b8a4e2a2a433c2ef16ca2f8c433853b0cfe314267bc03f047a1dbc4bc4c5d847a00fc62e87c299df005c13080d701a20a1466ac2ff02be077a64ec5230a76135c02785bd13d93176168876f12f2140c3ae8b330eb21aec35a8a8b86a60d5425a831104c213cc44288650f4e21fc41a8a8b132e059c33b8c5d11b62354445880110222ec42e78285003600642d88cb098bb0c445b28be30e8a14ec341879a90c31dbc3ac875d04c20acc68682d109e6221443f8861117a1ad44cb4861862209844d1899b153e218443288558d021a0c4f647c3921208f401f87c310aa25f2508c2e916fd215613087650ec2284462e8855069a0c1c156824306da20ac414880110260a045c68c6905fa1d743ad8a8f01a6057c08185690d7a1acc65889d890ab25244a685690eba1d6442a86b511d6254c644c2d716ff13fc5bf4a8d93b21e8464487d309152846281826112f230842b7894b069a0c1c15682430eb60db435e86b3105620a4400881318d20a045c682fd05f600e4069815f14211f0e64e8a8d131215a43e18c7d918e256a3e1c23d193a2a3401f89890ede26c42b4875905a21f0a62cc2b3163a31a44f64c3d869a0c1c62c4a8d951a2fd61a68c3c951b00fc11e87650ec231745fa894d11d615a43ac86b5151931764c2882f12ad2fd601f8bf50479310e23984a697eb0acc3b08765188609843ae875b151e15a42b7894d130a0c1c5fa8c5d0d7a20ac3d088010f9a2c7414080510179310e3b08765069a25344ab8569166631f2546c2d7110a254a2dec261061a16f23e1c6b5110a269a325c4f313750ea634485de847b25ec62183a9121a0ad411e85030f86258467b864b06aa0d4c675423d847a30f23e1c4b5056a140c54683550f850ea61d48805856a24221d4c90918860edc67783a914c220121dbc5371992299c5b243a9876e33541d44cef988633bc2b4896f096a0ea465a84b50752344a677c4b50622201c130875d075225bc2938b6511b620045498281009e33ba68fc61f0d2e1782294c5291a3d2fd61a6830717e928b626a89bb076a28b44ce4d1f816a143a682c50f086a1452651c4190a29310e621897c985b1b0c616448b8916328a67fc12919db1e843e94cc58b2610ec2c74c4398821d7401f8c43193f2ccc63ac73312ed319e072804900f53176130830717ea0bf4409882898870d346214c538e6a3072621c9790ed2252a5edc26117b5310664e8c1c985b059c30c8c52984f2194613843b13d92f6e1878bda984f1d5c43286ed17fb110c4f64bd593b22e7e3f481de963b09841878b1c971f0ad438f89f71971294615a8a5096cf122c63a486b86261d140f782fa90cb0d541a989d8908f1a0c432411f869a047a396c4e70e3d00fe01f892088631d741a983550e8e1d0c2c68ccb062610f44f7440d91b6235440b850f0a1a02e417c8469184e1f5a08fc30b024e0dba048c40d0a1900fe484803f187a024415982b5007e) (ReplayFast.packedGroup 6 0x20e3df87d1010604b404a44c189ae11162ab85471311103601f8908847b0a04260871e83d7139402f877f03ab27dc14041b3828e07ac0ef40918c2a243a02ac14b02d900fe0d985eb03aa01544bc840d09f200fc156823c807f111418882610dca00fc22286e9104e1ff461580908dd32d942968cf28123111445e83110e8a19941308129141e05743ad809112a232fc2f046e5805200ac2b88cf8888b0c44130857f151e111401fc8db11aa20044088a0f18d20bec17e8cfd0eb6057c081803e888b3404511440d89f2346460f423d8566252c048c771186d015627c875d1a3a2a0402a87590d76098418888db1002222c1a9835513b21ba40b386170cee08f42e740558eb21aec35a8b3301220acc1a98355118e0c44372867711b6222c30b81670b9e16bc3888ca11002098414288d5102e20444ec80550f7221142068b09087e328a02ac88b0c2e059c2e785af19422004130828513b220d46718055088a006c1de4bd58b6a1f5a540c3110e8a19dc374c091118e2aac372c2b3055630dc3978771190102461a983550622098437288db11aa20044088817141e0a0463487591666057c35d89d90fd2077c17f80d3007227b465887810a6230e404846e586221d14334867d16ca1fb4540835306aa09845ed80d510061ff43c8881105fe1d6435d86e90dca2f540af814d036934763ae834d1a32255a613c20504b907560d981d5184d34062b9857116ca1fb4298853313da3472679c31104c2204417e8cfd151e040c6794ce98cee1bb20eac97912f60c4413082b51172231453287ff10262d943a287ed04fe33f45ed867d0cd2057c0ea82fd0782040c68041d597b60984188879b03aa1f9c2838ce88f6723145328b6506221d1422187ff056a2f6c409880706aa0d4c628857119d61eca66bc35306aa0ad45288c65171e33ac2968c4e984f06cc4bc875d19ae309c3ac897b0d7631a418888b9118a29945b2874517b619f46284d218a6214cc6284c3591aa205c28647fb8ff62382613c31114a62384467875d0eb22ccc5b287450fda22e435d89ab0cfa31442998b7b8e72261a584c0b9016a01920d9c1b3121120b609e85a283f70abc58441b3984e09842f581fb1a1a20b44d8895b069a0c1c15681b2905b13e44bc87630e6a2dec41687ff1052252c615c34d18692dee1568a1f856630da416c763185620b44a5888312e520b62b9857118d21d8c2b38261143e20b45bd84a912960d341838c35171a20ac414815f0fae204c17d8cfd0eb619445ea4b7b929225941a68a36905b1d8c50f85570b3e121c4a58975069a090c61a86110d6a2dec4164c2b929a30ac1a68a1f146e260a68ec9d910ca29f264fc54709ad2dc630b8b7098fb1afc3ad41fb984e17ac68e8c7d09f2327c46387630eb21ad40fd4d1d984e34342f54d198ee206e25b8c16716e1344e3ac8b330d6a2682686c77109f206e2613cc271211342e426848e836706cc61a4cfd86a629f2539c6a114e533ee4768cf5827a0b3c1ca4c9f918e255a613cc9f12f225ec613897c990f0ce45d14c27856a22e446287ff0bd633d465c8c8704c2232c458861b19ee12a461347a58952098402c80b90f49309e425857110621ccc4bb86b3192a1d6c05c8c2718a210442894cf78e6a25ba67ac2b5117223143ff826119ea059c141804f12ba13b42ab84d699eb25cc4ae8cef89da155c4dd4c9f92f2327c4be4ced891e335600e8850999b121c2d44cb584c20c3c67a4c9d8cce173264cc26109da155c4dd8c5902ce0a0c635c04f09ad3166399899898af0ad41568958836720ac4148801102631a45c682fd03660bea61ac30718d530ae4a68c2591062602610c73312cd2f162768b9f8a8e26ea5b3c1a307be003a57cc6270e5d2a363f688670f362a2e29d867d0e85219e29e885d862a1d1a3f6c3130fc719fc3a247d385721f0e09383708dd716dc0c585f08bdb20d44f68165176117ae00b89208b7b188c56144eb8506133c0ae8ccc896f12a42634081809e136a01bc0370101103e676812a82a305442f543ab8a0630721d1c8010501005e00b8970847b059c67d8ce2843b13fc43f41d58f461fbc1888261151506de33e86ec83672a3c3ad815f0206087401fc9d90d662e7a00bc9090f8608f401f87ed002e2984188875d0ade15b44ae853716ca1d6c13088d510220bec10e82fd11b6200401687a113b21fbc3e68cfd095a336c05e815f19e906be55e8b64802f0d3400b894a82530acc58440178ede005c09482d1091625742b4897904c20c445b288db1002235440888dd113e22c442c87570ada0d4c1aa88650f561f240db81af00b2018405e82ff036619fc11f81d50de2336c3c285870fae0e8c26341b384c22d9446a881106220d54030856d10ca1f242b48059017a0bfc1a987a10fa6236c46f887d11ba227c1a6840f16ce054425b87d6835f0a140d981af02be059c66d84c909be161c3798c34836f09841888569141e0a046348cb902be01642074163957a0a02094c261056634342b4831102522d9446d88dd11aa200444f8811141e0a046348866825309841598d0d0eae15b429d85370b0631644b4401786222f141688af9002e149c46a875904c2236c46f887d102e20441a6835306aa1c640948c2b0952137c294840d0fae14345468c570756193c00d8c2510c904a63ac8801069a)) (q (ReplayFast.packedGroup 6 0x31ac140415f881a17ac3b9834b02be156c67d48bd99ea23f2454c2ab056a0e5409e88fc8ab718d425287730f7e00542ad813d0e1e16a412b88278ab21554012415f8bd61034047801501020c440af8a53102323843facb650e8a148c332874e8f5b184c38e474f8ee6129431a84070b521c3c38284810dd304d42a5c2510069057e2f5840d011e0054159808106220984507828102ba057c028854a8ab71a9c2ac85108a971dcc1aa834b094a18d43df85e10cca1a2435385110a961d144b3854d0276148c46d88d512be169c3eb88170ace16e4286875908d232422a5c77306961a24353851112ce153409d895f0b4e12bc2b387810eb21b0c4324081881a17ac0418080898313bc0dc4153876a1352041c4f90eda2a62040c40d04c217ac0418081060a054c4d982b509da25b40f584fb11fd054e0a9897a897b0f545b54153860a0ad44038973060a0ad413084df18ca23143ff827f02ba054a179c5710eb1054e34b8d10810325f41a6834b04c202044ac84ed0e9e25aa040c081069a137c5288b8f056a098463288c50696054c29185990a963344179894d0952313c399884b192a2552179c76705e5054e3718353069a294425e8b8f04c231944628a3f0ece0d2c3aa87350e661a5c4c0899909d612a402f884b099222f42dd85710dd102063b3834d02a62524278855711d61ccc3aa86650d2e02020a9c7670696054c2cc82f3872e084612b8ba282a7054c26f8c65118a22243b3834d06961d5439986650102130427584f11892059c30c8b6c81030ad4040880712e5020615a84df18ca23143ff8b1d0f522224528826105e208444b981670c3217544548283076a0202108c2b509be319446287ff163a09844448a5106aa1d644b981670c32175414183b5009e30b426d896682a71d9c1a586970eaa155c0a987ac81070d341a5840d04c217ac1088083136625643b3874f1496156c251869d05e51d3e3b38cf511fa017c15987350e66261c4d584a9161226740b38a7481070d341a5826105de0ad4041830503d61d3c4ad88ff0ee61ee609e82cf073208141a380f5094a16a23a7c261056a0c140f58807069a1d3c3b3895111ea0ce4525813d17461e0e25185a88e9f1d3c1a6894b0ece1a5c52584a305e7167c2d4856707122d5a041c2b5069a0d2c1308083100e07ac413876705e613ae4a88cf511e90bce1a6834b1612252a041c2b5069a0d4c1aa834b0dc609842bf830f061a12f4179899f104e139402f8c65118a233451f87ff0f8a0a0c0af80830a4613aa374cc5110ca10fc66d84ca8107017c2728cd1149e336c04144eb86960d34413805f04c20a0c0af815d12b61dcc2888ca9134e13ac3ac8567102113ae13086c718a2219466d8cdf09d514463b985110d4d0bce3718353069a0c3425e82f28a2304ec28844bd856a09840b386190e3a231446588c311121ffc3c8828300b212f43c1884b0fba1fd42d885ab0dd10bce45e8973056a0d341a582f3118a1c743038a8112950bce3b386970eaa148c39982f3061a0c3c1a6834b04c220c45108a23095215c42898b9f0f7225525cfc34b161318d4540c7670d2e1d545d18257072e16743874a238a961d9c4a688f1174604f412b839694431ffc51f84e500be13aa45ec973069a0d2c34b87ad12951116254850e84230d341a5840d0bd608444d9896b12b21d9c2ab84d7088a292c19d84a30b520e1441ac13d05461b96023807a888b1d9c3aa86e5153508461a6840d0bd60ad42228567106a25b44a4876704222a6c45e880712c6054c3a78a4b0946167a45ec96d056a0c14187830d05e2054c4b186190e3a23143d488a98eae1cd4399895f12ce15c46528c5082a71d9c1a68949056a0d541a587330e6a259c4af87550ae22e8c12b83970b3a1c3c303861f0e3a054c4b248358ace25f43b38557102312942cf474d918a1c72222c2b5069a0d2c20685eb088a201c3a6896d1292258c3b386970e661eb419c8a4b1746128c2d4859f070a0e241508abf0e1617e411a84830dc11eb63b387551746095c1cb859d16ad1d3615a834d0696103413085eb05de1eb43a6895b0ee6204447f813d059e0e6410283470ab201d42d485a3193e02a424e80890af9204615a8807133e023c408474d8ece155c3a684d7009e03c43ac82810d5e294c467871d0c0e1c1c382820509460092413c95b11fe1dcc67a47ad856a201c3d64811802a1efa3fec2570e151efe2528a20888b0ad4182844515261c7430c87ad12b91ee62088c508f5b25f43b385570eaa1a5c4b946e581d614461cb87010b5113064b688ed12921d9c67a44458eb21abc44e886905e20bcc186830f060a0ad41a6835306aa1b8c260871d0c0e184c30c84450f5a1b94628878b1a0a22a438885108dcb1b0c2348c7b0dc91eb6371896d12ca258c3b38c628dcb1b944dd8c58888b257422287b889831d6444e886905e20bcc186830f06a60d543718261118a230c3ff84c10f7e2194628878b1152341438884b1095e1e040af87ad18e6144636584110cb6110c28847bf8eb221a417986c308d2144429187bf009e135c3fe47bf856a098414181670f7e1ff6610896c8f7f1b9415a8c9889832574260895d088a23143ff8305056a098414181670f731ee43b387550e6a1a5c4c047b993122e7c4cf44c1809e1302374c193049206d2372c9bb133d) (ReplayFast.packedGroup 6 0x1d1c33e83150f35360600a84029aff116407a802498ff12bc63f4d7d8a421cf408580e3019527862b48b5509c223144668b7d16f220c443e83bb088a1d74665858d0202088c4f04d7b894a13b42cf4a918c56066c2ff45898b121d1c2c2c5850b022a422c4c8db11c22a4c3ca871f0b120dba6bcc75b151e03f410b89d89aef12943b985a896cf17fc5b385fc9aeb007445186849ae717145284d71939627e44f94d6f824a14e42c74d6d848227ba6b5cccf0e35029e27a80a69ad311242144d6781ce032a0f0c1ff03c1359619b837d01d60a426b1c0eb072d358607781408f73118c3dc4d5f85220a54170818493cf0eec1dc89e69abb129431484029ab7063411085f09ab31b242f84d57859a0d645d74d5582c2098c1414d5389f21e5a570cae1099513063b884c0835f06bc5074d518d06353e18e87449a9b18643914d4b822602326a4c6f90b49351e3158aae9a8b0c5c0b482869a8714cc3a34d418ae61d7269fcc1d0eb134f608683989a7708e43844d3987b22e6a69bc49d0e0934d61a889ee81ff1d9439540fd81fa03fc3ae425f8452097a699c233034d34c6121831b176d34be1b687451a5b29944144d2b82122082694c63d0bcd349e0a7814504fd349629687469a4712a429684c8954f1db45534d1d8a6e2d92688c537161534163ec816c9a0311ac2f74cfb905233e65328b0a99eb0c6c1b64a918e3e2a441b74cf38c5e1cba675c77109f21cc266fccdb13b1294e3598a00948b1b0c3d347f18d0232843f1c43f0e851c5e01c80ba86430c843f145c98fe21c5c4258a4514a6231426582830b921c8240cc3270f122062574c76915d1335e29f874299a30e8420b47f589521fd2192c78910320c923fac05f0fe9333e3ea88c2997f0c145f54cb18c622aba5eec35517b9328e15b81ea969312a45a44a6f8d7629ba64cc19906be0a9a4ebc9d70e3d170e53285c30e85131626282828b8728fc42585c3098d172e14185cb099d325630c816719232cf438e4c7b8ee22a72635c5af0b621df2634c6b5176d318e31f8c588e4b169439285a0917722ec1404c5989f21ca262bc7710c8a289262ac0af015604340a14c43880a310c204485790ae163a627c3bb077227a2624c7d511a92fee1058bfa98730afc38f4b6d82d22db261bc6950d260092616c2e3185701dc14846ad8042007c3564c21867a0cfc0124c1f8a4a2c4a606c8db0e890f961d683e494631bb4518871c843308640a681dc973f05fc2f04b8f8486186c3794b0986360ab40b38a7495b3185c2d686b30b9a2a065d68889115917b624785ed109d29d644588010b9e2946389827e8223044409f4a4185960b2445f4a2d88660ef2511c6950d260a3c1498a2181e200924f3c16113cd283619089eb8d061d12454c5b104c6212a408c6770b56182435a8759102217bc56c8a0d1122224c21f888914ca22bc50587450dda03840fa801d1542160c428848e90231ad43ad88110eb218242d58677115222bc456888b14ca282c2e687430e8a10fc07081f5111d22f616582a091531ad43ac846b0eb6204408486090b5619dc37687a70f16213442088a90b9a223446e87430876160c24748a988d60e7c1ed488f93da1efa408c6b50c1219dc10f82151566223c37747f5862214b41408a4109911efe23587b9821227623d9c05104ca0a023a7c76f199d156e26b84d901ea29e2288cc1114110d062d989ea861317642ed845a847b186438e415f8ace167a040c081081a17ac0af823d061225ec26f857f18ca29443d98cd714421442184c2ef0e820d043b9830912f5144627d84ed11d90c2618884df18ca231453287450cca29442bf84a50c6a1c1435787b30eb108f611e840d0bd60bbc040874102be0d043b9831106960c243dc8a22861308f417780810e82057c1a085110ab508f611e808102be10342f582ef0e820d043b984a50c6a23bc09e85a90b4e03d42b383470eb21a6c62a423d85de02043a0815f06820c44130808f002a0c240948a5311c208f2275c571153d0c2620685eb011e00543df895c847b0c4420687f50bd5057e0408311081a09842f5815f047a13ac1a6834b0612137c1a9835518ca23145328b650a5a33aa275c2b303d625ea11ec15f01020c441a6834b081a17ac11e851109d6201c18444eb92a21dcc27545118622098415981eb0252294c4708b65181a14b45bd423d82be0d341a5840d0bd6204411e830992b21dcc45e423d869a252c15a808106220d4c1aa834b081a09842f5874f11b623544008a93102e283c140823d02ba1dcc31a84a50bc2144435380ef0a9a0e542d385670eb20b3c18488f08e9f17ac2068773094a0c445b287450a4619942d4813d002a1d3a408c15f01020c441a6840d04c217ac04782b303d604a44ac8a53002a20420afc5eb1152057a511c8fd11ea201e15a880694430c4415984ed144122a6276895c90071b342ff415f81020c441a6840d0bd6057c62b89591292201c4a8863507a626ec291855916ca1a9c46d85e710020574507415f881a17ac3b9808106220d341a5815f0ab613ac45488071179156e2f5840d01020c441598a210ab6200c29188db16c928864b5880712c5200e1598801116a25ca2adc4a505661dcc188859f0ace156c4018a53111a238446787590e8a1abc33287050c0e18a438e8a2d1349156e159831104c2)))) (q (q (q (ReplayFast.packedGroup 6 0x3b1e4db8ec69d9714dc4c54ec9851e0a5416f807c93e725ec4b9897913e625da271c97112ba138c4774ec792e225744bc89770a6e2c3a762c9dd0e862524761c537129d3b0621d8d0e9d7f151c6bd84ed094a1dcc64f8e3b9c76168275ec9a70a5a260a75dc02100460d1a71ac7731c693ae63058dd114661c72360c18d0d8217c23c1c7730f053ade22784550b513ad61af83989d6712a44b74eb18786100c22383b29cf300945048e789c4f05c47134aef894a2bba757c637173d3ab62768ea09d5709a43ea4ea982f60a5a753c6250bfd312e05a8c4a9d4b236c6a44ea38686100a750c62301652a065b8866715013a7e486861b13213a761888df90ff60bf274dc089054d3a6618d836e83cb094c0f24e9786c20d7c01a46d98db21b5c01a4e958da63a4e36a80349d231c34382820704b53a3e3ec879e9d1b1a9c3844e8b858e2eba744c2c71ced3a1e30d8910973b2e7403e801f030928ae51581b49d0b17fc0d28aea9d07080c12e4e8194ce1f92184c293052222941848a089cff06046c285e49cfb089c12e4a458d8a291273dc2cf156139e603982909cef06741524d7989ca1dfa5fec52d0a25282619a8a08905701d401241f3863620ac46d8cf506de277458581f31af2036c5fe4adf89fe2b7a551c36d154609fa73ac2d705aa0052739c64509e60b543974e7191f20af44aa41118b5204442cf4e6f832a003a07fc62d01fd39b60b985e29cd70b2c4424e6992f21ad44ba47d384861f4a6dfc171051d34864628a6519fa36fc6908e678d760bca690c3550fda34843d38d829b7f33f44628a650fda1d7454785730f4e27646df8d829ccb20444ba4e6386962982730ca6112e1333e2d98cce8e070d3449b45a38e06168a72fc6bf12e90cae196832b004939763118aea9cb70aec4844e5992120aec4a54e578eb62a3c5824da983f236a2368c6cf0da200d272ace55121e184c4cb4e558c1618644884e53933e186448c4e5183f20c92727c60b02d2282c0fc827e9c9b18a436983e10c01392e2d5860b0b9939262a9854f0049391e0768c2a9c8b0ac44e74ccf999e273a288c2c900ee14426d2c5ad1b49390e23f8483167539062af86aa973f05fc5cf85e308ae3612288cc2b0526144471fc20901ea0d12707c07305b60a426a4c53717153246316840307fe13fc00a4bfb8dee3522214c2a50c06383c2ff43b18c2a3242059c3d31376177c2f188c917f5015e23c83b1085101164f6878100ae02cc0224e3d801602324f0c60b16fa149425486b513c1384e0898e129c7703ac09f4e398c3e17fa71bc6230bfd382e3218e0a9c6b04f42d34e338fce1e6a38bc5130a1a040c38b4e318c861c3a4e9c5ad13a538be12b839a9c5b20444964e2b83fa096a714c19915f5010602080ba9c4f065c0e64e25834a17fa711c7711249388635f892a9c3f15dc01a4e1d902e1d743ac850d044611a45824c038b5a300a70dcc490e85386649e81671205385e00f85649c2b250c33b893c9c27012c0654b878b562e1a22fc45f12c214b44bf4e1188e2111c253485789c6049c42b8b129c1f045c5014e0d80260742705c013039d08d611a8034980b117c3a1408184da020201fc1a9007d2b663338ad8802f09b400b4b6d8c92301236ec67116d91b6e36d80330db902060d4808083d713940f5440d84da10323fac2610fe9325615a8c94897b1a6425e48478c1a211a548c6d5152132661668c98945b0e84516415183de05420acc22d02b107860ab81e09c131014239840895d72bac01a4d4b8096352a703c4e10a6e29a43914e05801205e45ce4e038ad2149c2c64e0184fe0a1c132806480f7002403d4dff8e221322566cb9d159a002469949d789c214dc4eb48bb862222ea6fec2d7043937ee2b38a829bf30c443a24df78c421cba6fac1570309303603b84da96130c6c5848c0c9be7139c5974df186de0dcc10a82469bdf00240aa8b9c9bdb16c40a285ce9b5718542d68daa9bd720e41de4de990460d5a6f3c6c90eb6087c6e849eb862627aa6f2c2db1855378e44485cc9bc3002c03d41b98eca06e26efc2d10c7e1caa6eec08d1a65376e0f981f906e53766221843d0b2907c60f882469baf15bc6eac3510eb9374e2d68ae69ba316ac2f84dcf8cda16b459085cf1b9b0c140ae828e9b970a846e4c1550309371e15d823c9b8b19ec3cd4dc381b60dba6e0c66d13b936fe2998dbd8a6227b26ddc31f1adb15043a3423b847635b26dcc6210e5536de1a58a569b6b0c7433f8bea9b67017c1434db18cfe1d140f886ee9b5f0b345d74aad869e2ab23c6c6770c2a1e3255dcabb1a4511be185874488c7118c23786ec939b18944e64dad8c362d0a6d5c66715cd2b361498047173907ae15b81eb00be2b326d4c1f306d9071615481c50545369e38d89f90ba1369633685ce9b471a043a14da18a621d0a5f2c7ff14ca0c8c5f2828699ab33542484b078cee2c1a587c669161d367e29687429b3b0ed42ef4d9b8cca1c226ccc07709ad365e2e8871305050f9620383e50811365601687e1032129b61ac82c5003e364c07280eb06060e4439d822514da0a3a6c9c2c50521364612c87069b1f190416a872a9a670a9469982a29b1b002c03e4d8585260a3c0788d849b170a3c6c4c32f066200926c3c293051e17842f180f108ae3616106802494fb085453e4d838e86) (ReplayFast.packedGroup 6 0xd94504837d05210d961b28031022e045436f8b3b07f7013400740a7841e0fdc1fd804b0c0e15442a38b471c92134c1a586290c862e4c76f882b014e248422a8edd9412364a053c34b06ca1de408b810f014e22fc74eca570e16080c1028255052a374e2f58941127a251c4a28f210cda374a5a3c04b041e151c1fb83eb0aa2148c1da8b470c7e18b47854b478c0e08a4119823706be1de43858ad90c0a2e4a56ccf1312e6173444688dd0e8625f252dc99d13662c1c4d7420f8e6a083a1bfc25706fd0dee44688cb0e3625ea107c34b14b60ed4025834307d60fdc57985230c0e083c56c863f0c5a0dec4be4ad98a4625f456c8f130e86236c44589f295b30d2c30386290c86295c0068485006a045c1a58edf045e0d841a58d3305561c744628a650e8e1d6c5cc866d1db5083e02583eb076a148c303823704661814107863f0c8a0dec4cf89ad1362246456c835f12b50dee789834b045f2e4c117420f92fa012c11b83eb046618145c983b50a460d2c303820f1e2608be3a188db1116173476e420f8096115411b83eb04661814114822f076a0fdc1a586070c861c2c107877306f63bb2107cedf0a463c443bc815d0a9a00941078b4711b6222c549871d1dd21d6c15d8edb16da244a6fdcd890529012e39c804a8703267478f89b286130f44012404b8e7a012a063c2611d39012e6fd804b018e0c242ed8d170c7a3bdc1fc83f707013b1e49f86b51285345e77a82c508920a4c77e85208e47308c38e447b926e1034490404b9bf6012a0f2c06d0099012e06383090e6a0f4c02540c780622e4423d404b861207941a58365006608dc1198b910a4202c477e8f230096031c15283eb0c0a18e415585db076a181c794829505920c1409f83f907ee18d42d089b712f63b1c3918715126e345c4624f299dbe1c744628a9310261d6c7748e211e4a07cc4a34f2584c20c1c17e4f23878e003a775c30719453ba64aa8c7d12a50c2639e830903ca3c8c7758dfb1dd13c8670c891a9dd33c841fc8ee91e022e4423883809e430d2c7348ee90c5a24dc79083b5075e003c318837d116617aa1bec2ab058a17ac1be4f019e4a1482710ce2112513bae1a58a5b06123c8c7808eea9e4f0b144524eeb861207941a58a5b1dd20d2c7758efd0a420ebc00780711dd93c9677e84d69e473ba41b28dfb1e453ba60188ee89e470c24019802f17223c862908efd1dd70fe426b4ee780960232468c8cb11ba1c6c23789588dfb26b428fc6bf134d0df64a0893d128a35c44a143098e7a1cd477383f707d60d0c0f28eeb022a147c1fc83fb006a1214184863f0c5a1b6a184c51f022a0d9477e83090db617e4318837d054a012c6be8f2086fb0aac1be82c512fa25ec2f588d1126a275c49d430986ca0d2c3218035090a1bf42cf8eed058a0c22776c6291dd90dfe3b4870a86fb0dfc1be4efd80923bf2790c04b011a3bf40574ee7846608dc1f5834b0e6a18147738f2086fb0df42d44f219dba25f4732ce6512f132764cf89ad193a26c278ec8d10e893b9e31f83eb1dce3c7278fc9a5102226ba78ec233046e18147854ee787d608cc11b860504520fdc1a58ee71e363c1c776c6431dd93c6e30383b50e6a190c78ccedf18461c7446288890ffe1d6c76d8ee5128e24c44ad888312310dee30383b506963b7c78c8b93045208dc1fb8f0706f626dc1478edd02ba369a78cc229046e28241bc844f0e153b9e11982370e6a08a4017834303ca0d2c1af8f190042008c1a28ee70196384c0248a47030a0a5278cc73506860f5c00583f907ee1c2c3bc8a5b1e2f35f42d043458042008c1a241e58e7a079278ac9510636249a721c175041d07960f28ee91c8600d2774c11b022a148439c8b909c871ce4774802f07f200240f28b911bf6390c2904f1391a23c4c4cf4ee98e7a3ba2789c9ad0cce26c2788cedf172625cc2e8888d11963c3e4848dc712953ba67748f0d8c4618d4785c34b1cd339a43ad4f09922e251401f892e9dd300341eb834308f6008400480cb1dd13c1e3b9870a88f7046c08a852083cb1cf423d83f907f60fac1e983cf0e7200c4019836506960792721cefd09ad20ae00b8947120624f4771894083cb00cc018800909ae3bf47218eff105615dc0f28eec9057135c77f873503ca20ac31f84c11e0b3bc4781c5eb127a24fc408894290573c0c32341e58012065416682a503ca05bc415808c9e07190c7768f018ee635ea77fcef500f205d40124e439676390c23e85209dfb03940654ef18bd6251a0f2c15b03ca0722776c5eb127e31f44a04acf84c22b3a23dc73d006600c477685db1de21074238847b07f218f41b28ef51dee0e062cf83810b412b86570871a9df716cc2f84ef992ce16cc4b24ef18e7a3bb4018803306ca176c1a58ef10aee18f41e88ef51def17ac49b4ef594123bce162828e9de30fac1fb8a5709093bbe38d89aa9d973b2c4b14eed8e7a00c4004800d07ae00840658eeb86863ba61a58ee794b61482772cb930ba22db4495816712250dee1bf837b0e153b8e3368c948f87233c3ca87c31dc331f44ba47c392aa263c3e188f89dbf26ac63e89a49dbb1d6c76dc9990d7e265a76cc9ab1786269276bc2e1051d3b564bc897d12ea20444b94ed393462f0c4d44b93972626642d989969da32f0c4d34ec79d8e25f2767c8c5111227ca766c8111319)) (q (ReplayFast.packedGroup 6 0x24a278dc48b12f93c5e4d88537132120d641a89a69d033a0472dce5b0e393c063a3836512362c2c4994c9d86ca327448d4cc1918e33043ac4ee7926e103459a891c86e7036c1b94e5f8eb2397c4bb4edd8eba3cdc35f85da9db319a43774ed392822c6c49f41a19722068453585209d9f250c206892c9d9b2504206892a9d4b251c49d85371269176e49f834d12a5044e08c81130a41013602686350bb539be4a58e43966a24da660ccc112ad381e163828e8bb701343118e070c7a0f442ed8ef508f5387e10283469c0f39a4381894a9ba70bec08080bc9b9725ec2a8895c83bf0bfc17e821b03bd358e49b848b16c9327618d8932981f0fe41fb85a0973303c46b1448b891625c20b5ce8f02d52b6657080df16f1013639a804c83ab075438e4a5b808e003a026c739009920d629b898c870b258c1c2896c8bf305bc0e445118cee37e204ccf130131068601a819905420aa41698ee6809b144402583b50c0e01340d085230c622e4c56c41c582f60a3a0d0c1a107f218c426b8e69126e0d3428c81c515f6011c737451992a63afc4ad838f9022255a1c3cdf91249068631883d700420d0c0d0438592d220444b241a18342159c145cd131da508064c58ecd132106862908e13038902664db897b15b21c6c4628889193a1734765404d8a22012c0d083f707d60fe4323804d05163bbc64f83850c0a080473882a90542011c04c8a3a870b191c1c383f707f23c642d0877702760e3c41a428b809a3bda100c47d172101360d083eb07f2191c026851709ae01c41c285f909060a8436f800f0516303a026c1a107d60fe432383b50c0e2e6429184d31c92146452d804d0bf2080445282ab1b9508060ba815b04020a52026c605070a22cc14e804c9b973b3c38e4b9989ae366403c8071070a17e41548e13011a381c29043859676003a0d0c647034217e435783d715e629ac01083430a42384c15441a187ae008457983eb0c8e18140d08ef7070e0d0c1fb83f91e3214842d087771c260e3c15141a187ae008c32383eb0c0a37241a18af307ee0fe45cc83850342012429083878af215dc0d280348343003c0d08f170af2387a1c2c293052a0d141c383850b512e661da86071e59144639c8510959b04d46bb494580f201c450480251c86003a468c5eb128a24f44818f21123624fc15a88d093f30c4417f48d18e3a27e462247c380de003a28fc08d0551067e150800f033e00d2288c7350096181c288851f07f20fdc31486430ace3b6477785790ace23441e787c30ee635dc09d802515a21ff23e1c3b50f860aac61188b31b32023415148d1876a3bbc2bc85770ace0f5c01188d1159a2d5e09e8d76959b008c1a287c30556308c1508dc9051d234646887730a962d5a468c7c30556308c6e58acc8f871d7438e8f371d7e23144448b6d1da11b5636a82511e0d147e288860707f218a43218b930a2e159c1da851f105636644db8ed90e362314444897312fa2db44bb451f8a2e159c1da851f079e135c45f8dd31e023b7c38d88c511121d743ac8f371d7e1afc5b689a68a3f2e4c2b383b5105622fc3ae851f133a26ac4d9899312d62e64752451f917e2e4c3ac8edb1b4e057456682ab058a234428f8f368a2314443e1845515e6134c77786430c522e4c76e882a8f87144402587c30ee63c661fc83f70b3d1f0e3e183f90c52190c1e784d717263c04415c9210bd620ac4a24f019dfe3a76038800e8f87181c1eb83430042190c2908e13136e297c6e945118096144477787c29ce314842d0810b1e011f0e30383b507f20fdc31486430b422e4c76f87c31d3a3c646118f370e3a23144448ebf0ba22db47388f209d7f24f41a689509d3b135c0388d991afa381c75f47c38c8618a430383d7068600842908e1302160aa4151813f03120aac164871d1e36232c79b88951636244449f80811251144632186070ef2012c1fc83f70c522e4c76f882b12421f0c291845515e6134c7248511117e1c6c74e88c514ca3cc479ac9471ce30d344ad47c39dbe1de479a84d71b3201e403888bf0e361f0c4a389a7135a256c35f8b348f87232c44a88c511120ed43e182ab1ce20a845b681891e711f0e1da8f3b172200c423e808d0e160aa411c81890f853cee2908f011c2600c401782a90dc2062438582390f853b7e4a28959069a3b7a3e1c8c511961f0c44488951e6e2db479ccb1b132d3cde4a0834d12a93cd61da83d7068600842908e1305520a8c0c482ab11a2267c4d389b3135a1afc75c4f3382ce24c2777c54715e5381e0188b909733222c5498b6d1ddd23464db8b9911a225ca5ccc9ab1732259c703898e91a319b45b6888d1196234438d89449e63083c3a38b8b17313cbe79786b50d662682797c9a30d7e26a2796c9b71e55296e4ce89ab0b5a296a795c37b13e53ca665d897280971cf40254f238d6234c278fc7e512913c4614a828f059201f2786c0f301ea0a52785c2c70525012e786804a9ddb24d4206891e8aa3139447744d185920a4a025c73900950d96188830b1239083e49e87e512a1029e50482908097012c1078e490aa21344269854708aa148c1a583b50c0e029c1e2863f0c8a18b41b2837d05ba28244598b47852e05d4007437d8ef62a921b2c5eb128224f44a3866d045d029e5a3804b08aa0fac10784d30a8e0d2c1da83c5014e39a449b86310bd6) (ReplayFast.packedGroup 6 0xe944fd4219908a1fa410c439f808a25ca09fc773027a2bba071c10b01c604fa135c02d197237a203fc73500fd08661358003082e195432e8671043101fe022860700fe0d9c1cf89a7133e26b448c86fd12620ad438e87591d72232c0c688950b0628e21cfc07f06ce0114303897717260e7c5c985d70cda242464a89208baf1afc4878927056a1c743ac88cb112a28e4360858398fa11ac084808110410e7e48889291dc6265a065c1671b4901fe0228b930c0e140c0658723118a232c44487a9112a01fc4d3899f135a3cd44ad89191da21bf44988b1b1472327c177834f0dba325423587bf0ba219bc3f48845073e086420b89fa80ff25dc30380450e462314532807f0d7e1cf4737407f9252254c6e089968097042443a404592f618f402587350e7a18d439c847b0bae0b144f18045178a1c94724877500e20fe41a58a5f0542023473e8d3c808b175c39a873d0c6a1ce423d8607009601144be871b0c8e1cf439c85d9126d01161628f2f119622541fc828b0696042452f82a100fe06247698353180601144d389a10cd2160a022c8cb06a6042444a88c514ca233c1a085f10bea26b44b387110e2616d42db87bf0fda160c33e80449807268c58d89a897ef3a5c1514a23857e23e24f1c0231cfd175e31a863d0c0e175a4e3c2bb057a23922ebc94b0e6a1cf439c85031cb63cbc4e388c5119629943d488951a260fe459a8f350bae240a4e3c943166a255a468c93f0d7e2502038c07109b522ce49a8b35129122be23588749057150429f879a8e4b13d44e346db810e003a2ecc97507f20a2c2ec89788c8f137c4db89c7117d17661aa83530a0615fc4bb86690aca21d22c1c8c514ca232c45887430dda118c21d858313c5175e49f86b51da625040c685b30cd228e45b486550f7e15941d28435108a105a2d1c5d914451596231846b115e224c51c438d80f20e3228dc31104c20bea28cc2b5057e239a025c5d700950fe6797875a87ef1ea432a435b86ba0d6c01a438d9c92136a1bdc7430cd225da1a4c59f071a16821a1c2db1cf108be0118e168197308c38e8a931dd21d6c71080cb18fa07cc4d340cb83e626b204cc2090691013639a804b0132148c39c8623076a181c3148f1312fa25dc3a188db11162fdc4b9404b8e6a22cc025863f1da9012e02688b301320fdc1a183eb0196148c02583b50c0e1ce439e837b0c8e1b6c789897d126e3cac242822f1b960d34392851886f7013404c84551166190c39c8b930e7a0ed4303837b0aca20ac28d815d1e190dee30383b51166013439c80990a4611541eb80cb0c86168c006800b07f20fdc2a68e351b9601f4793837a8b471cf439c85a31dbd0dee4be837b1dca25ca459c73d078e3cea392ce2916b200d22d1c97d126e3a044a5404d878a013228bc977166625e2089ca690e35032e28b809980960134005800d075e026439a81130a421cf431f8725078e19143168f05019600bc2d147259afa0fdc39240cb81963bf46b3801f1abd168e1e3897d001a18b40d388bd1e050686459898e82271ce404c81130341147e28f8bf71255147e5fb8ca1122506862b3862d0515044e31f8099809a0ed430381130e721cd40d0851f078e026228fc00b075e35f460741a1809a1cd439c83b50c0e068431a83c5136e25ec38d897d118a22244bb8c0312e5069612c8f168343013400583af022635f41fc85a30b41044e39a873d009a012c1da86070e72147c1e3811301330f1404c4113878e1ce42b383af001615dc2bc8035034218c40898eee83431ce43238f2f0341044e0d282a902260a8228fc7390e7a159c026851f0c523b7430383b50e720f1c314864311a20f141e18b930a36057477a451f809a1cf439c85670016012c2bb8579006a0fe41fb86291dba15e42bb877304a235dc385813d046a147a78bc2cd07213bbe7678b331d993b7676e87589ce3059c48b4e3b88ea120c3854d179786244a65dc9110d7e244a64fcf331231026604c897298f73c5c4b44b978f52195a5a3c31b17ad013639e804c928b0ca46f240a3852a028c14748b38a6e259a04cccbb01311c9e27085370f19146e4b989b706f61742089c2c9022501be4d589551b8e244a026c735009a18b4037411382260232037c04d0c7e01ba1bec033172d01be0378f3b009a1914782837d1a2e0f3c02686451e760b7450488b30a36134c5a38e488a370df468b83cf1412013416e83f909ae01e4012828f03fe080c4a2437d809a19140378f3b1e0a01bc02683f906f901be026862d00dd067e0d282a080df013431f804d1a2e130402683f71a2e13bc64f8f3b1dde012c28d806f01d616a42d087270aee15e40cf451b9e7601343228c7b07ee345c2778c9f1dde012c39c8f2d0a3638ec78c85a10e4e025c1514c7b9a2e01342778c7b009a345c2778c9f1e763bbc6cc83f70e723cbc71d8a6b1ce1345e79d804d0c7e19143168d171e0a01341fc8d191a2e013479d862d0c8a18fc1fc83d700420d0c1fb8af300963cb679687390546384c29085671d9a3ce43ae4d17809a3cec31686450c7e0fe41eb8af300963cfc011837d068629dc45e81131b92345c2b3873905153cfe0268f3b0c8a0fe402583d700460b2c45e8c7b1e7b37241a2828e9e7718e40264e3b9722146c01884711c753ce65e185da9e5b1c9c16b81109e43265c48889531106))) (q (q (ReplayFast.packedGroup 6 0x3db612a81d104161c227b5c2df173d387e1ca8e1f07313da623c8b910bbe3cc44f84387870e24ea5c1c13117053d9e4d5899d0cda26ca7b2c3df07fd3d8e0cd86009ec30ab44724a8991162a227afc617160d3d762798a3c9e433c8449f4a1d8c7228727adc19d05aa10a45d747298ec61ca25cecb9d11492dfe1718b7e9eb32bf401a4f5788fe120c2fe4f158e861d1c33b8f14845708ac11385fe846308b411885fe9eab1db43138c589ea71dc46a94f51846a2aa450185fe846f08dc36f4f4f87c232427a6c9690d66259a11ac603046a17f223cc47d08f217f2175c76d0c820baa7a5cf4511fd3d262d986569e8f18445a149f19e8227c42ef4f4591ee23ec40888f4871f0e3c4a94f4381fa0dba7a0c5e30416177a79fc05f0509385e70b8964977b0b9c3b78bbc9e7723e45e188f6849f093c79cc199039d3cd638787050456096a6b6c7470e8a35b43368eca91570b544554f3385aa2fe20b1c1630e8d0876174821c9daf05fc76b4f318042007c3554f2d803e06045024f2b8d322b2278fc069001d3c6631d82e1173d3c5e6c48d8b052206040398024809b179402685e09c5b24a44938e2d12613c1627f8edf8c8a3b7a03ec7190e7a01f2781c2d710c313fc4304efd89f221fa1c7c38f12a13bbe31e8b9e9dd30b8452a4ec388de3b0c3a14e4192a207ec47a4ddf8ede377a714cd8f0bd5279e67389e6894f114c2534e0f84a605f45034bed89f612945f6407d80fa25ea560c4a11581383603084c89c0f19ec0b48a0a8f3b1b143ce4d838fda360a6bfc57f002d35a619a8e0e97fb12a45fe4a6d866229b2584c6191611084e30482129a5b182c6f3403f84da00fa0c7c5b7031d1b062d986c09177098445d437f8d3e0dfa4fcc26113f133ae22c8e4096db1da45b64cdb86be38a203fc43300fd2c3e1628aec875f0ebc6b44add841a35fa50cc2610a6e31245b24a0785ca38320c7c6b9031e17c2432c03903bd1d463a88be9184117de16b8adc80fb1cd403e41459b1e3bda08fc7e51a5a047a03ece7f1432051416e8ceb12fa39fc03e8a19028a0b742fb895d1e3624dc39784df12ea25e435a89710b7e140c39c89770cd216cc5b488dd11be227c43e86550cae39a46658a0703b6219466d8b0e9ac705fc7034b1382f2361a2fbce7f1432286c0a2c97d143239fc03e8a2505a21cbc26f87710e9e25d478d893712f225c44908d6304c20c4435a88db11be2164400889310fa39a45ee875919fa332c43287ab107e37f44b8895d11de017c58982850e220e9c66d81450bed0bae27e82ea9dcb38d459a42eb85d61cc21d1c34d07453b8e101870e943328644ba4cd982ba3362724c77109f20b443984ca585961caa1d1c30b04c20e8a100c201132901f64ba807d19490e8e157805f068b0e8c0f9407d80fa25d2073c04905220a4c1a280e680fb01f450cc7391c9101f61688e7f1431012602480e500f93b7e175872e9da717ac49f4e7f8e6a39fc4ba4ed18d6a266a73fc01b0c7239fa755ca5b11493a061018205052939fe652863f0035396e0aa800e9c9325dc35f8e6e9c6b1afc4bb4e178d7e259a6fac3bd091a1bd26f4c17f1e15039e10480e70049191e21f8646980f16cc6034dd1821e045c0564dcf841e1d0c3a38e150cee0c2c4ab40a785b2029a6e1c2530721370629b89649b470ad445a4d4992ba25c46a4897c9adb06844d64d679e623a9476581a10cda11bc4a48d49129d357e09d85a486cb0d943a2438d803e0e3269ec97d1e36252c3f289368427225445886b91ba2084c3774d358212087c43a49e78b56282c4f385cc9933326401a4d13941625d2668c17b1de9006e39a801a99732aac4d84ca5994a25ca65bc2b111cd006e00d8974808b03ac0768290803701144b9801b194b25e4408897c994300f40324c85895a018a607c4f51b31300e6418eab0ef92f1608d8cb696db1a7c19c875493c722243ff8c8510952756004807c8037190c00d427984f22b8244cc30705620db2446c93704c22482443c93b04c2249206dc0db1be1217613c84ca865f0cbc0e24847941a1e6a3f4c2e5027a0e6a3f1c93f0fca254a3dfcf1f1269164607e85908f6b236c0f98219869e086200dc01b12f506ee42389d51aa1004600881ba8e4b1d5c737406b80d6003a230c4610bdd08862a0885c842b08843ad8215043e06d2391c56d0ade27644f6853d063e1d1a37ec1350069006e39c801a8c8f110c2e645d9919e1e544628a65063e370c3a344bf94ca222434087e31c950e961918d6c873f14ec6d141ff83fe37d210ccdbb1a69006e00d897683570eec34085cc8037006c4ba407f88ce334200dc07f008a181c1cf89091726086439a8bc305761afc5c985030036224451c8c7d0356221c44688990749006e1368b930a062224532801b0e3625f45b6884717162c8421f8581097e175e0708d0e874b11ac2eb821b13f632cc1d283db082e211441e45d788d6042401687ab104620fc1ab83a707b61ed41d282f70cb906ae58d81ab1b4a25f200dc8cb112a006c58d4583911229946e742198d7e09b4281871d1d721d6446288cb112a006e51c8c7d021211ac3d4818b031a1afc3df87ab04321fa441f8b35074e006c4254219821211ac3d4818d005a1eac411883f06ae0e9c2c1884a8037086400d81dd19490e9e23583a707b5160e13482f718e6) (ReplayFast.packedGroup 6 0x3acc4ae41e583ca189c1658b1283cb189c0f2800b16ce17ec0f286f70ea517ee3138ca4846b23bc4b88b4f129508ce4ad852d129107960078233046a022c0f242358c4e3cb450b42338c4e08d411985fa942f1a9c5d945fb8bfe2ea474942359f061b4c11a4233859617ec3138aeb0466067a501c3310605079605f81e48ea7189c5e041c5838a009230bc6791b8915ee0c0802488ff059c30b867714e9117e3b78a98868b117c4c489950a4a25b214bcc6b0b721a12126c8a904c61a142dd884a83830c6c1a241bd985a01dc3a98c21079e1372053c62f1eb5028e23c842a81432abc4e683611405026e1ef83c7080502160128a73159101a60428e89142e026c27a8085014e02841728aed00d20cdc78881c1148d02860538337142e026c27a808505ca004c0508253049a009423f8069052e003c51980a3037a0d84153447f85ca2bb2050c0a7161e285c503817b004a0b9400981cf014e0cdc04d80690142396c554857b1465029e17280a7009e11fc1484a33878600d41ee8f9a88ff029c027808505ca2f2423bc37714bd029e04d84ff09be0b9405383d908ee37a476a82591c1606244bd897512e6182c5978a33156911de04d80a707d20fcc27d84ff05ca004c03480a108ee270c23f8171051a003c1ee80350af6073c12c877506c20e522bdc1bd0af511fe23f8a06814f029c1c0c63d1ed5029e04d8af1014201a450b84f509f613fc26f82e500260e0423f81cf140e055414680a70eea2cb2578c08505ca2f2452f83770521285e04282e500e604dc5e4457b86c22e0a23fc2591da90e06321801b070111de042801305ca02941268aa9051a281a053c2e500263dbc0538024870311dc4dc847e814f004c25084030786003a04dc08515ca026c0988c98813715ec1c0801305ca0214055806900ee2b9404d80a700fa006c50b8253004a124c20e840908aa35f250bc57b010a004c17280ab00ee01f400d80690136073c5038155001e05ec1ee8eb1004915ee04d80130c620f842038493004a05ec1298a06814f2b1c053808500260b94055806900ee2bc42bd8c051ed6285a602c2e50026096424d81cf140e101c0aa83dd001d285e4dc8c048af7181c31e8643180911fe4bd871b118a28fc581895c8703029c042801305ca02ac03b804f15e215ec60c847f08ea181c31e86430c62191400d8401076a0e041c2820109c22b8425489891306260440889848af7004c0428ae502622bc42bd40a780260b9404280ab00d201dc04d8297001e2b9409880a707ba3262053c01305ca0214055806900ee026c14b800f15e2029c0cdccd10049029e1e184050802190c70883b281370b940398097826e226a042c01305ca026c0cd8087014e370c0398097142e190c31e80851da9285e19b82971e22296c0bd81c7004a0e441e18e9707ba285a713c3dd0801370e05380850336191400d86430c7a181c04d82e511362c3c09e8c04814f026c03b84d9014e11546074c05936e11dc4bd871b118a29944b9897912fa19dc6024b039d663e5c2644477932626444ca898b08be1e3214bc171066e3b220cdc08901360b94009819b1d520a5c01a83dd010e3e4214bc2e50026113a0cdc09b05ca004c0348073012e0a5c52d819b080a0f7401a844f849a3ce214bc00d1f21066e52d83c3141200941298f94810b026c17280130c62066c042803507c2101c23b8aae810b18c417280131c4e026c04281170262003c44d83df00e6101c202844f1412370c012409b85ca004c7c986311c4e026c0188fa11f46282204dc01305ca3e4c318819b013600d41f08f9914122c0c7cf82969f333e4c31880131f323e720cdc19b049a073a7d1c0851f1a003a7d0c09b1f2618c417280131c4e027c14b8aa9006a021408b800f07220f7c7cfc1bd0c053e761f08f9b8926100a7cccf930c620b940098e2707861b6a7c9c2e5013637a47c98f99052e0cdc76a4f9981363e4c0bf8b0f1da93e4e04f82e5002609643218a071f2a28240b8817f0136021c0078f9907863e4c76a4f9981362c3a7c9c0130c8612847c984029f2f117c29289889f2b073c14f8390955300cc017824d039e2aa41c84ea985ca004c44d8407080a04dc2278a091d5200927c9c2e500263e4c0e78b59010e066401a83dd1f213e4e12c82e515da3dac76a4f91801e3e3e0b8819503993e361ef8eb09b4b2ebc0ce842884eb22246d281610dba29942d68b8b1642191c13a832310961e7c63f8d0e9c8f11dc24185a6815f01e417184f71c8e02ba67dc31b048633ec1b6440f8ece35ea07dc1810bc1034607d80d1081d3e2e33986750f3d3e264e789749f0f241415f88ea99af19f466b4b3f8c5e2cfa7c2c69b0e113e0e30f85fc9b0702f40a382fe90571fb44158d829f0302f417f4f7982fe0b7c1474ea7833a3a9a7b8c0891ee119ae335823f0ddd234e04889af1ef2266a048c8d30122245a751c98d0c1e26421a3ce111d4500461218010846b188411a40ed87260e641958a09041a03b41a34f7f8a6e3c02403c307100d3d8e3188f629efb395438e4f7b80260f927bcc61912292ade4cf8ab7134d39b631e8e6c9e83188c7a04ae585ca2b927bbc1790bc92926524871c9eeb10fc21c858c9ee70f7c1d941e1844a0782546c7a715193dc616482a2905b13c44164f6f84aa05ec0e84b41890e2d020bbc1770bc1)) (q (ReplayFast.packedGroup 6 0x3394480891f1b3e1d6c30888dd069622c47a386ef0eb2247411c856905a2388c076423b80da1ce434886890cca37f431c872b0b4608ec206891511f6261449c805f056614b46cf8abb11b6137c42c880110fe133416883b512ae10e42f145a38ec2260c4888ebd11ee367c02f82b311b62aec42c880109be133460f83b51a32178c4a9843982ba290a11dc6391bfa1ce461b80cf0d221a2433286b5081a24e46c282ab05a208ec308890b0b462394482852d11b6017c18d885910020a1c66c84cc84771ad46fe8ddd13ba0c6c69888db176e2ed448588e510b214b402f84cd09d61d6c21c8351047524e6254873b1271377635a8d8505a2252a6c2cefd1a7d1cae03686890e763bb234ac4fd1a310ebe31c83ae8b4724644838d9f121501b63488695186e1a4c34482cb0b4636143958a0906860a440368ddc8e570b2c3958efd0ef53af675e89649d870e6c7a883949d4b3a942378ec312912a364e28aab118a15b45328cfd15193e7e58986a305213d961e38f649cf704f473d4aeb806a1b5c5754f9b89da13527ccc71509c2132225cc7110e8612e42e6445988b20e541c980ef040e00924e9c61913a53d461148e82958b01d42a984d6907301dc26840b7816e27ba365c02700521b2a2b5cac504fd14a619a83908237046c7a841e9906620e43f387a70efa00740f4856b096214a27cbc07718a93e562798ab89b1f1db46c74f939f2213cc6794f91814e01f27bfc62f05c236926b0c39b0726043c6b04cf385aa33ca7b0c2ad13be0c6c23f88da871f0e3c4ad4c3d905230f2634c67f063a31a215cc2b911d63d8447342b985720acc15789048573247415c8900983f23dc4c1898d183e24a2631c95b12923dfc4a741458c7e05123b0c983095225920a2c7610e560b2c3b08c630e6e05127bac031005e1b827b7c90304c2240211ac87d0469022e045800e95032a044904f6b827a1dcc1cd4f2b8c6a3caa1c5c70907161c127aac5eb120539ee27d85a0810f0e447aa801f03fa0c0c39e8b591cf6021c0664f559cfa0a82717c40d12050ce619c8ba296af13ec5ab4339867238ba75ac2511d6935a609e876905b60cdc1cd8d6904ae2a6c5d18f3c8be704f427d85a8829f16dc425814f0be52c9e2ab8b269e7b0cdc79cc76b0ea9346e0398d1a9e23080c12d4eb380e63aca764c76717463cd43aa84a318413ace16482908d4701b400740fb8d4603ea758c04905213aa62bd828e9d431dc45314e9b8c720212749c2d31d350ebe27980b283c31c14383849d075e07843314b679a8a0a0c6aa828704ca0c6462746df80122ce45b384810dbd39b6087810d055130d661a87429b6713e43bd44618c121adc23086ec94870c6c6d9445589ae115426c42e985d2290a4f3c889147e279a546c56f151932e665c89a69bbb0b2c589817f1cb6377255dcabb1b3d396e1658d33005e045c0d388bc808b01140a046c98d920d4c3ad4d5f8ee6357a708c73900ae198a63bc5b518ed37161e98e6c9b870f7c1e283fe9afb04342d04d599b96137c7504a798bc2177c0c08a789a9301e42ac84d69a7b23ec272896899cf082c0c24c998c4a2e7a616c98b0ad226020e3c52d12dd065e0e3839a80e30b640e28457089a11640388197066e326414746618eca298a0cbc1c508ae11640388b7305b230b40cb817102b6339c352866109aa18c40e683f50c01339e3158259039530b60e28457089a30b2668ce971d1532660b88c2d9ee6003a0e2c2d9182228240e2468d8d9a008c3468709088e1cec616866298e71a34251870486bb0cac1ae8396985b05644014ae5827a13ec5724c25833a18ac4014c0592d614b44c34bfd894a16925e4c3e1181509760fe825c9783135426b83cf176701e40124ba189da26ea5cec9530c26241250dc4fb0026286a5c1c07902212dfe34b8ad696bb12a470d42238eb2088c3ae4a7f85ca29fa5a7c63d15852cb64a68c2512152c8e22b84d496072fcc4bb4af985960a4257ac1ff051d2bc633b8bc695db14fc339874290330a0c13f80dd03f2206254ccf75098d29d654f86c708d617d2534c71304c609943c28c731ab21eaa301c6250c05297e28984370e85291e15881f2947718c400d4a1b894a190c20348e384b2190c5dd48a389e6117a412c49f11c5061e0c3882503910a5e16e88bd14be068c023427794d21c72126c2d9065d000e5328a3f095234943a184c703f20374220879b0f1200743de88391146000c0318277049a0a5c4254003800600ec2e183be849b28fc263844119ce09343be41e5800600e45fe8445023f119c20c40a385962dfc7aa8b2312fa189c50d80a303ca25c44a5893711de047c15c8f5b121107960f28f55142f1cf460e49898ad226220f2c88512ba2be457a862714363d545918885142e216446d8d3d03ca3d54591888510b2236c4b98d4914671cec4bb4a178c4e286c7aa80a315f22c8c442897d09be285c39e8b03009e0a445bf830516ba08d250bc94b0ea7231c49b437d9c9a00d2051c2cb110a028a073c97112fa149c4b740a396fe3d541658b23068a1cf431381e5143636941be86271eaa148c1658b23068a1cf450d80e71b4a0794290873908f21d4c15281a3173a002c05180231e791d4e16581e50c4e011c7ac81a3022e22f2023c8a5008e2e721bec2cb06fa2e8445e8a7703463aac0058a3a8bf7) (q (ReplayFast.packedGroup 6 0x262a27ec2ad06ce09b415c890f121a13f4509450794ca2c2c409834d159e03544ee84430a36098443587ff0622198401c87a30f3e1e6c3ed87ef0f761f1c4bc89df0a0e2e3415780651f7e12ec05e802702a2212a283c14702da2c2c06a826d05de06a47678b470366009c35e80bd0a0e1d7a330c281050a0ab40a389790f46277c33049898b562616284884a80ab171402a488f87a613b426c47638ec62c2a40dc53304ed1e6618582768037187c00d47658c56006a3b1c52309b90a5614a8c0c8d5716c4351c2670fa919863ed816c8a2f19dc58443278f121e7c3e6878507421c5a008c7a30f3e206c3cc8011064d12260cf8489054510e603584d886f319cc44742e984122882117c141045e18b46d9422f80da3b520a0cd0d00da08bc316807d02820e14100834505d20de4324843912f2145c55589968a2f01f440886770ec224444c18743186a235440b84ff8a1e19dc3a188db10b21d643ae82230d7604044ec884509fe10cc1dc841889ff3d7c266803919c50de6036822f0c5a01f40a0828b05d3080461689850ad22624408898282830b743b282e902820cdc647828f008a0d1e0178e82845f01b416e872f09fe08bc54e88bd1e9e29da117c22f05ba1cbc1a386af0bfa0fa41f68c90868f1d6414bc739183908be036866105ba1a8c5088a63002a1d8c28b85671f560a5c79380471d2e0de40248a1507c20a3c6e48347045e1482351c07d162501b631c81c700da1a8c3558a251d422c4a512c1c70d5601b462646ab8d46071c19f806d00fa18e416e8d87030234b45bb8c9108a61aaa351c1c70d4601b40e38a25189b3d4c3b14a25838e28943b8806d162526164c2856913212c4e60e828a944b316c0e346a380fa1cf466c893680db071c512863905ba2c4c626806d0bc2177c0c086a2989b18e416e8d8703023a846fb8d2d16ee32441f684a70dae3132696c63905ba2c4c351c3d1078e28243518024944b28940e34cd98bd634b46a94a258e7624dc31c8d2d1449071e6fe8fa3067e18e47e58ee70e7a25f449085fb12ba252c4b788ef0636349446d8801038e33643044ee799863b9a7e5cfa30e7611ea0e3c85900be071c2664fa3867e18e46d94e9b893e34fe1e88408867f1cdc19f4763998634fa19fc33f126e17ac31c87628477307411d433f8c7203ec74d833f166218e47d183c70bbe18e43a58ca49f4718e407d81791d360cfc351c6a315f12a265788a8911b53d3e6f78046953b0b741b08a9d1c7a3d3a54ec2dd054a34cc6f7815509e62cc41bc8a9c9e9f02347554d6584b6008c708429380ee0a4a696c7710bd511ce2068936873728741cd821d0ef50e6e50e88810ef60b9c00a847282831d9416e833707260e6c0878d65028132461688c911e9e0f7c74b819f05420a8c69680349b672b2c6d98ca49f2f0b74442412186a2048474c42d785ae3e8a057c2e309ee02bc7cb4fa787721742580c6311601323e19b8ec3051d156e1a78c8e85e737543d38a4505e50a4e14981810ab60a42432c06500022192239c3d30c7213cc204840508e63e9a715c2311c561c2214ac55f067a157c0c082950abe06042b08a7309a617927e4c73d126d3f1e132826313b53f164088f6112213f0e299879e93a319a44e84fc18cee11ba7dfc52d0fc91fee3fd8b649f1f20cc51640038a5a000a5f6c2df1f2d0eb60098f8f094a13ec5f68409075a3c7c36d80aa8dc312043704f4386a23d0a7dec2c9185538c603580aa94731dcc12c8e30911f19d45e18c7d111e28e2718c4a51c612f862998be09ec71dcc09e8567150629fa1f8c19d1c9a18a45d78e77022e00d474a8229049e3d8c1f887089f7701f4051873d1f223bda69bc7731d2a34dc74a803504a21c1a7dcc97d1f6f25dc33689729f6b1dcc5048395072604ec12b80249a0318a424d8704953f2a7c3638d009f6710a4150412d81fa04b27d8c71b14ce0e926eac5731ba93ebe09e877314fd3eb618d8d24898b171c2624aa789de2a9a7d5c2cb03460a8450a8fa9822e02323cbc4f30f2d31660aa81828ec71d8c62c4a138c66284a7d3c4a715853e961658f9485d313fc1744fa389ee1cba7d0c14515ef15a411d49e382c2278c45449fd827a0b3c1cc41e5833a0aa2014c4a90a1e14340f280bb00521062345c259094a190c471870f0d161a5c34f8a9b15ee357c09d8483178a27f41cb4f518a823c8e02e8a4e9a5b068c0454aed9b762bb43cd821913cb29143ad467b897e34b44f743178cf60c5c0b48a5113c93bbe35e8ec7869e1d6a752c2b11396299c4ef4e2395e2250a312c56f01fa163a050c625014236ba001ca3f0006348a703c26500b20a0a4f1c7110e2a278a6eec3c509a9361661b8a788ff71fec28d4d67878e3dca68cc18107a20d0a67dc2c71ddd32e604580bf07f532361668da4976f1d047524bb58e82359a230c5ab08c12b8e1568cfa94871c6404049d18c223c8a304c2af1485103e64689b6819b182470340c58aae103a007c0c5001d02fe05f800e81930324007406780ce003a005c00b0199002600480cc811b0024046493991da23c469288fe924708cc4a6487f939e1c7430989148ab301d42ac84f115c51cae00989d08b4725bc4778abb00be248221cc989197101b61d7806c84771d646608ec680db1a444be86910e7201b434986890cca08ec49689231252) (ReplayFast.packedGroup 6 0x141c0278b8d0e82014415a8b19056e242403287b70f8e02f42818a2f02e623b44a48faf068907863b989fc82e718dc17785e10bbe05cc1e683fb0db6022c47988f911d61b443b981e080a30134028896a83f7020416140518a0e29946fc866516ea001a01ec0070ffe0984188828514ca1d1c06f8df90cca141c5c6804d102612ec01e805103de21ac17f81010a1202f43e587bb00ca0adc159896b130e245c3b28ac280a300f425d80df0a46110c02787890f7a019415b8cab12d5001e3ff826106220a14532874701be2e340268007097600f40288065056e25ea0a8c50916f5014653283110e8e37e4221881304c21edc3de87c70f1207bc43582ff06aa142405e40078ffe0984188828514ca1d1c06f8df908862e34026884b000e0adc028899d18d6211a003c261109629946fc8fb70c921ffc18882850e8e037c2218507171a0154026881303f626746ba82b503de21ac4848c2505fe265c01c85b70b6a1e1c00387cd0f7a1fbc0a885119a4a01920fdca6506221d1c06f8df90886204c1308a0d11521e243d187cd0f7a1fbc43281df0a5a07ea283c97900ab013440987ff14ca0c441308df90e8e2f5c1908665088619dc28384b50b7614cc02a8b8d050a1e243d187bd0fde219415b82b3133a2d3c48b40558b76204c53283110dc62f5c19087471bf2110c29987a30fde144428487db04c2212c01f80548b77141c25a8a6506221d1c6fc844306421ffc13685bb0c4206a415a85eb17b619062bf8d0e8c4316ec3108a651bf219dc188874706422f5c40986608b770bbc1368a65009a1b8c6fc86650cee141c4ce8b4f1e11141e532804d0d1a1b8c4b5882b0fce1f1c1d2850706221d1c6fc88130ffe098401f86410b760a12346c50714ca1b8c6fc867706420c445eb87471026188401f86618c8203544fc8511028e34143f5464194ca37e433b83110e8e110c1908bd7102609843c487a303a61f343ed87ef109605b42888043028e374a0fdca65074a0c443a38df91026098425d8059109602f408081fa8c43299418887471bf2110c1908bd710261ffc1308b8d050a0adc06f87890f461f343de87ef10ca16ee25d8059109607ec0a8c35306aa05447c041fb8a362b3c0fd81508a0f2994188804d0dc61d1c6fc844306422f5c40987ff04c2140c6928533180a1e243d1879f0f7a1fbc01f82eb171a0a1415b886485d7299418887470a6637e4221881304c20bac28341b38366146a288c31104c20bf44fc821b0365141e0e9884a844f29941888df90e8e14cc7c5844310260c44130822705d6212a113c5bb0cea089a076c3931d7603b227ec5ab12e5076645b89a4816f204c28d8acf03b202d405b44478c6e26f2113c81318f2193411342eb8a1231fc0a389f8844f312c17f41d383ee3a3c02a411b9eae046a0e1c2e717f101360e9822705d601340e984ef038629944ab8df90cee2544799840c85d701340e981c305d6111c10e8950888f074c02681c305d61db427787ff1b1e241450f88b485d7074c113c4c1009908762778a1283f7009c05e41d3809a39cc00b404d8ffe2994188826104da074c0fd822705d6111c68e898b1bf21994026815d050a08744fa444783a629942df822706221d0422342eb844e07ec0e98a6506221d0417585bf088f1ce46b642eb94ca0c446fc866500fa1ffc13682ef12c618842f0815d171a0aac6dc876f014e3bb2113c1fb03a63d4c03e41fb83a601f40e187ff14ca0c443a0826104da0bbc631894903f614444ab86270eda13e439882ab0502017c64488ea83f701f42f487ff14ca0c444a88c811bf219942f0815d171a0aac77e41d3838629943a081d312462d920e9ca65044e3d4c0e187ff14ca0c4413081d303f6257c4c0894d044e1dc434a88f1025222ac48542278e820d145b241fb83a6070c532831104da0bbc0fd894912c61d3c3a087471dda315c1a241fb94ca0c4469241d394ca0c443a081d312ca260c75e87610e9219b4340868310261ffc1888261187e22a42d785c51896077c65a8e3283a709842d585fb1095070e4098a6504c227741a68b0b0cca146c56781d30a0e13f42df8fb703f6070c113896500fa16ac4c2895e844f09845328b0b13ba204c1a6850709fa16fc7db81fb0ffe220c56780d5088621ac13682ef044e140c1758d0f0afe3d52175ca6504c22c2c29185070ffe0c4432084f30e5e135c1558bca844f299458589dd0cca204c1a6851b03a6141c27e85bf1f6e070c5678367044e16fc3ff826104da0bbc59689891e41089e283864117ea1db451441c386ce1d0431386cd1006324c33187391c22008c3468447044e1c1412d876d038622141a241fb86ce1ffc532831104c212d468e81fb1a4a1ce43ff8a6506221d04596897f05d624e227ec5070dc629945858813069a2b3c06a89dd08861994130886b0ffe1d0427e8a0f0f46057445086850c923edc6548661096a01f463e8ebc8cc329944ee85070dc60984409834d10d62c2c2218acf01aa1ffc27e87a311421a14507851b0c9a1f6c0a3816d03520074437854394ca2c2c409834d159e03544ee844304c2005c425857f0a12150a27ec50706ce09b415582ad09fa198448382b9121e13dc5c246618a0e13f41578f0511da23d43d78f3289fb0abc1b387ff14ca0c441308d1d09fa198472088f30eda22aa330c2eb1bfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x67474582c7085107ee29f8c3083df0d2c74540178276005a0f5c8c514ca2c443a241df8aaa1e0a0ecc1330b51069e12c81a6836728e4345869d1495069e1728e0a831704f416684fb0c7a2b94009889b1c1e022474d802501e203cc55480350932306473d417382fe04a20b6c6a11e79054631b8abe828f094c0ca85f882530cdc77940e58ad20a2a06acb3115f222f453b8155034e396c52d822d06061cf4072800a819f0ad411e40578d120ea436687390cc6112402b8c92817b1b6430240b794fa0912058c6db07f5019600082b50e99016e375818b156a11b41ed405185b63daa021c2d90f6100fe01288271529009e051877b167d006e1da84dc802f13b46bb40018002009c532831100361d1c3ff826d1afe308c00b8065016100060138a650622006c3a387ff035200045ed80078562252a000ca651bf20c443a38443000e07dc40982610f12074c3e68000804f2994026801b1bf20c443a38443000e07dc02a881304c225641a6851b159e051c06a87a30f121e6c450886d007e212c2848c83004e06a42a1403f83ee171432686848037015401f801b000e204c53283111bf21d1c0fb84430086014428d814700b606a40b38d750c9a001c5328df906221d1c22181f70f3609841368227109617ac641864080b729946fc83110e8e110c00381f70f3e09840e982eb004e212a028c00714ca37e41888747088607dc00d803f00861e2440787bd009a023c1b387ff04c202040e982c30502212c25d8ca08087013402a89af10261ffc188874104c209b417780cf0a7a03545ed899305fa0aac3b9813d0696387a01fc01b000e0574026881314ca0c4413087470a0e00fc29e853301aa019417e8909069609640f0897f0eca281a01fca651bf20c443a38443000e07dc40982610f121f3401f80170352074c000c84b02e6009c000814705f60bfc1aa80bc804f001c5328df903ee0c443a384430f461fbc3cf87d90f121f34409826102da2c840ef8043017a009c08081b2807f001c5328df906221d1c22181f70f36141c00d881304c215fc3b9813d00ca074c425890914fe0d2c28d8acf028e14246418d0e8037001c02a804d10261ffc532831104c2006c4d788fb007e37e43a38173056e328c02d87b303ee110c3c4879f016e343a00dc0510036005c0d4812902e6299418887410e8e0d1425a8017035237e4221800703ee204c3ff826111e225fc15b805b0f661e243cf80b7816e1f343ec8b2103d504a6028804d0036005c53283110e8e37e4332800702ba28fc2818765025216fc2f383b503b2111c00b81a914ca37e418887470886001c0fb88130ffe09844b088ed02a22f8c15b87b31f161e243ec87cd03d705b45ee8d8283b314dc0f588f282a31ffc18888ed056e1ecc05b412994ca07646fc40b794ca37e418887470886001c0fb805510261ffc13082b700b61e243d18d0f1aea1f343f7816103be2f7405e401b94ca01343a080511bf20c443a38443000e07dc332815d1026098460d8993003634745f1896b0f461fbc05b81d3109626f44ce8f6702c22c840a881de816f09b40d485ea80a301340f788fd00a20134188800702ce26743ff8261025225ac1598281009e223a028c04d03de02dc3a0826d05de245c3b982cd00a107be05b857f0ffe2994188874105de1d1c03281ef01632f6c05841ef8ee609b41558051121102c6130800714ca0c443a38df90886074c42581f70afe1ffc14084bb02e6343a032c00714ca37e40fb83110e8e110c02a88130ffe09846d18a43056a2b3c1408bdb1aea019425d80b082e7001c5328df903ee0c443a3844305d63f0a00dc01b0eca39c44ce40b78ee612740b9857f03f6013422e8031000e015453283111bf21d1c332844303ee07bc4c3853318a202dc4d58d750da2059c3858259122d07ee303845d000e01540268a65062237e43a3844303ee07bc14284b503f623c411385331aea1e7c0b382ea83f7001c5328df903ee0c443a384430c0e1ffc13082b700b61c740fd8d0e850b001c5328df903ee0c443a384430ffe1d041308939056e328c02d871d12be07ee62883c083df006c0ecc7391f6d05ce24e8773000e057453283111bf21d1c332852317de1c1412b86cf09063edc6af83090bcd03b627d80a881631424687405184b23a5c0768a38807b12745f7870d17e22b745fd40078ffe09841888285171a01544098a651bf21d1c22180df000e16fc01e80510f1235d43e687bd01620adc425864d05f60bfc08080390a2202f2058c261009a00f402a8a6506221d1c6fc84430ffe0a1400385bf01be01446ba81d90cca05cc05888fd00be16f44b54173809a015453283110e8e37e422187ff04c20a1400385bf01be01446ba86650a0e2e34155834d055a31f448b83f1134902c60478a6506221d1c6fc84430ffe098414280df00a227b44058055000e16fc6ba803d171a0b0c032ca651bf20134409826110960204326851a80a31ffc1308311050a29943a380df1bf22e34026881303de21ac17f8101007201442968f3f017a1f2c4068065069a07ea032c7ff04c20c445328747102637e443580511e7e12d433a8507171a1d0415a8b191212019447c8739127101961a580651f5e252a032c4b5091501463ff826106220a144098a651bf207bc17f8039016221ac080834b0cea001c3a380df0cca) (ReplayFast.packedGroup 6 0x31ac2e841c3877a17420c3c6391c92117c0e1828882df309c1ca40f3804a2824079829082c305bc0c381610392248478c806c839305bc60e807d014e307439e8937030e10320b0c161030f05bc7dd8c1c82df025c4518741073605864b98c1d1f9225e44088975183a3e4c3a085eb045e3e5c04bc0971839051e02c806113d1025e329894b0e7a24dc1a68ee1028e1cf449b80970e821dec05185ea828f39cc7c84097983a3f240a38097194a38a20a3c1470c92330c50b8e6e828f0a5c4bb4097983a18b473f407580ea025a0a1c97b12f218544b940f592e611444bc4065856a019204bc2e5012d039e00982df1a362fb2065c7a30ff101ae1f0849b080d019630c81671491004638c89b7117e137c03580f512420044032863501650196484897100ca1cdc6bf893680cb25cc30c82b512fa019438e8937118a22240658a3280ab0c6c1438a51009e17441da8762802325e4035890901ce252c15d8719136e22fc07a8921117223143ff8a650612137c0b084d911921354008852312e6051c0a1805482c325e4035890901ce252c15d8719136e22fc07a8921117223143ff8889076a0f4c4f98973110602aa07ac4df1b32290414980771856134445284d901ea05d41e7802481cf1c644db88bf09be039c4908de500ee056e22a8a0881cf039c4b9871912f201ac18489b709be242415a823d118a22245b889770ffe059c136836702b60ed42e885d50e2619e433b85eb1031056e13684d9009e0a0c39d888c81cf1c6445f82cf12f201ac48489b709be0f4c4dd829309b223242918921009e0ad445c88c514ca1ffc0a380550bca1cdc0ae888d05050156532852312fa01545b480e6828f29cc61b837b12f9050e2f2815d163203be39b893681cf25dc055c73b126d00466e388cb0f2223143ff888905761c6445f808f136e013c03b89210a2e059c441831705060a1c3898319002219e464a406b8e3222fc4db84df05a6004c0e786430c6218f44bc897512e6039c07c8dd101123a4c05680ab03120654098807700d6252c490839d05623ae45cd86b70d721a641ed40e783921c644db84df09b207240e7863d12e625c432189790c6213f44ba860701de08a44b781a90e3226dc45f89b509be01dc490814306ce051c4be80e70cee2bc45448b63160e236c46e816902c209c43eb88b1042631fc25784b10fee1df412288331be9051e00982d309aa157c0ad81470871056e4bc896f073a05bc39b888d0e6625dc0ad88890f5222dc5c38a0b180e12c40b0851082b71ac444888ad16b61bb41ec848711b1050e03b804f12e625c44bc896f0026252c0a182b11c8a1cac46288cb111229943ff88310f5222c444a80cd15e235544be84d50abe056c36d839d02de2e1c109846118ea1ac46038f49194e1bbc0f48a2c82df25e43338c7482b70b4c0ca816f030e056a0e4c0ef0e3222fc00982d3136e137c1e783c5004a113c035819502de07240fe815a88a335c44bb444f85a602ac62a81470db5073e0778719136e22fc26f844f033103be38c88bf136e137c03a876d01de135a0ccc01305a6073c01a8199039a00941e7840908a21352227c719117e004c16989b709be374404481e51d2602b40558975016606240ca813100ee25cc035894b12420f141588d39080908a638c88bf00260b4c4db84df158a28ec11481cf089e00d43b7c0890e55073e00982d30ede009470483c5039a065436d8e30839b073410181ce8edf0f3c2498408845306640e782290541113e38c8a3b09be26dc45f8ac500260b4c3b78035089e050a3b7c4df0e3222fc1698013136e2b1439e8089026224dc055894b17da1cd41a6804f124222344be82b103811db6169889a8ecb0c746ed8bea875b190c1d647618cee090c697474f915a0b2c2c1474d8ef61e5a1d7c6bb13b1071e3b683af038d1d2630f805680f701ec26d473194963ce2375c10d07211b3e2b3852118391a6641f87aa8d0b13bc3b68aa48ac31a1420c41bd89e606f456f422d8c7a1584539822c8d2b3a7426b468d95361d542af82571ac11a2e66389088d0b21144ec45e787aa179a330c29d07f5193600f8f8504062812320c63717fd15ee2bd8ef48c432b7426d45878c6a26f22b2c4f509b9146e22b85dd1de90f0630783c10d6a15943ac43c18c1e1ad43108b330a36227444f87a915262374456871b0e861bb42c383c08a37183c28d8a3702121eac3ef89d90d6a301c7a4864111b623744498a9311622c6c38e86ef029a06b40c846418e8a1d0c07081ed086a27b2310c60f0a361ad442687590f4e042463e451b8b661ad45f98a7d0436146c76c45f98d5e3a9c797428182fe0b1c1408d8a8bcf1a642f3404382e2010a2e2ce550e3516f672a8b608b773edc3a145438cea19cc3cd451b972e22b2144c39b00d90746146828903a114463be8f8e8a132f344b244fd89fa25d2283c9111022243a27fc911121e204448a44bb976e1d0a236c4fb1b0111261528fa90541111e4138bb315a910ee41384ed17810fc66c68a5a879b184c4d1425d9e3e0a42112c22504b90f0621d848e8613242430d897885ff242445c897885fb241c30d896885f712a429284e1149d0bae29684a90cee30d43a188d5102e2ccc27f42c3978a169a159cb59055b3a54742428585b2297431b817f14120a0634c8be8845b26f40be855e844f)) (q (ReplayFast.packedGroup 6 0x32ac37281e4801f188c561807b0d4e03a41e98697097a37147a08231152208ac007811707be1f0c65585530e7d045e03d862307a6178c5618f830c061be45ef400f8e7a03c47b987c3001e0fec08b830284573a5472e40f188f210b2074c0f115ba32aa03dc623158601ec34486a70d2e0f4c7a08429045631bc03c838d09b61cfc074823114060a641b18e951c7108c611881e28457188c561807b0d4e02cc27a84f307a6178c0bc81a315fa0bb471c8e4d006a3a5c09786f70df62e64310839680f7188c05984f5002a13cc1e98f410bc62b0c238807b0d421a44539855f09b601e43e182e901d610a436f82ed0e9608ac1af839680f7188c05984f5002a11c41e985e3158601ec0bc849b1b0a197c03c84db15ba03a414883fb053a17fa238cead07a6188c561809b1ee611c4253449b8c460f4c2f181791e822b0c6758f3109b627c47b98e9c80f7188c05984f507a63d042f18ac318b231bc24d8ceb1e6201ea24dc6231586197c2ff44298c463ecc1e98f410c46178c561819d0346316405984f5002a10a403c8e9d1f1a0092214c62105210a7e14f842888ff0d2c1b0835f0eb61abc72e44658d9a1c22230c1191af9117e466887d0746332c410410f84b20e4c52c8d91021e3a5221cc531087106be3538b7480db2c2c55e831b0ad606bc143871504c6143c286875901a611a4036443190f6236c06c858d0e861d1c218843d1ca10a561ea829488ab1f2414444518d2e347c30f81811d91113e4e38f86887321a446d8a5e8867352c18143f38d1e1b4438287fd07e6009420f848480af015c3668e2a86e70c7c1b9440f8dce11943a287a7063a1e6a203c13d05920ca41ac83950ee6021a149c4f5052505f631a83d309da12941df840902fa00521dfc4ed104e26ea039c07314090ef6208852b0a190e8e466887d0c490e7616284a3093a3a5c7da439b89ca30e21bfc37f17450dee12c87e886d30e4437f8394843b345c488406d9616235440b875d06a2088c18d81cf0f561f2463f850f0512058c13280ba809b1d04036804d01060e3c0e3c4ef1e66071c50e404d81061d0476a806d09de3ccc036804d043a103449b873b043a25e448489d112ed0136036821d09de268c4888243009a24dc1b485230e762c2c66189a111ba19a44588d310de2181c62e848707a639d420443698c9601b2026c04d18790a5e6ea84eb0f4d01b6055874100da16fc041838480db02ac4b184f900d909060238bf683d324ac02f88f88307090463440ad8266022405640ab896a02ac27c818300db284c563806c830702ac0418741096a02ac27c8297124202ac27c818303d224dc2398edf06d233cc7a2436987461d041b441e98e8212d405584f9052e060c3b88c5708e607a20c1c0ab1a1a060a0f4cd531c59060e05584f9010607a40c1436999e60e3a0f4c74119e63b520c1c0ab0e8212d404184f9052e1cf44b7852d0afe07a4716838f030625e20f4c0ab0e8212d404184f9052e1cf44b7852d19120c5c15c892d03d2255a18bc92105bf25cc4848f6112950a5e51e822e83d32c2c18d88db100207a4304823592e6059c48441e992f2239423f88f483072c2c46e88b10a0e090c7e28ae3132e3b441a8834f0c223d1c27587a70de619f468540d59b3a131a055c0ab1bbe02ac3a08971129608d44b78569118e24dc0c182cb01aa07a413685690a6e1d741118dd505be21e42c78ccb06d21eac69287bb052d0b7e29b82d594ca1cec2dd40d5814618cc56584df04da14dc2b488c7126e1d741118dd5069603541828d2511be0a5c43e87b719961e9a06aced701a90a5e25488db11aa237c42c881710fa13242878b511ade00e4031418392e214dc4a5823512de15a446384a903060b542df82df1616236c46a875910b2205c1118dd50a1a143c23487ab0f4220dc3e68289052e133216fc569118e24dc3ac873b1c410b560c18971129608d44b78569015614dc16a892712520b7c6dd839f1aa227b42b48b7d0d8e073a16fc8df10fa2d4478188e685ab060c4b88537129608d44b78569118e24dc25480ab10ae1cec31f85f71e75060e4b88537129608d44b78569118e24dc25480ab0dc617a40c18b7d0446375416a8b0b11aa1cec40b8e1d1f6e1434327841508263f1c70d42d5830617a44b88537046a25bc2b484a901561b8c49382d516a221e443b8a651716387216acc8911cd060e055862712e208d44b785691eb62b440558627096a3e0c71c81a318da0f9c3268dfd0306138c65486650b4508d605584b51f7507a626f8ab8815725c40b082df03d20ad425a807d0bf60a2c3ac8ce5046a34740554235896a01f446d885912f21ad46fe8c1e83d318b425a89710a6e058416f82d50e8207a43bd8c3b081e01b44bc8f15046a237a0f4c741096a0b7c16a82d10e5e137c0368a1103d225e42d1867712e50b563a082d5033a29543bd8afb0c5e06745d48e9685bf0b7c7bf8741096a08ba16fc741096a08bc16582b50c762e7a15ac7411da90a5e1d08433077d0a2601c80d3017509c602f8002845329745b983d11411084e4be84f90e5219140a28a7b0452084c480422992fa05144bc81450e6613e453d87290c8a08a439b8ecc845313e40dc8a7b0e5218e411486b3124e2a0448e422989f21ca4322814504271cdc23941e98e7a3e44117847a839f375411189d88393) (ReplayFast.packedGroup 6 0x2482127c631039a093c1be41cd833a2c040e6825f175d0bb65ba83d309ea232435340e98c1e17c2013c02701d101ee013807a8287009c0a142e7804e234a171c0271ab10246013809085c3009c6e5406f804e01ba16fc02713e50206013808085bb009c45f42d7804e0bb2168c0270eed0b2e01389168477009c4c9422f804e1402109c027135d071e0138774837b009c3bc41b9804e26ca0c3c027136d05be013896a82c3009c4974145804e23f20a0c0271339040e01389b881ff009c4bd40418a1a144c0818040815f0c7c0928b5e8157009c4d98947133e201c48c40a7857a1cb2051c6431ef5025e321801309f60f92041c49d0b3e357c1f9407d876a378a02ec4e5098e132402e8c4e80db13d4059404d82de0e62013c04d00da009c31c8a270a2d01b602680a7015601b449b807d012e17aa03ec0a3015601b449b863f01061d0403e40ab804e029c6ef8140814f028c0138645177a289c04140a3804e0b4407f8516812f3924013408392fa02ac1c2407d842617aa026c02700da01342798027114601f401381871da901f60dc8026809b3d4c44282e705ba3bda013c097009a01b449b808300fa009c60e8cc08107029c04140979ce6020a013c06d126e009c02685eb028a25f40558e7312b9020e0268083004f0584171886102c2009c0de80ae804f009c05182d700fa25bc0e380ab0ad2025a0e3c02700fa25bc0518cc305ae01b449b89490ad21d7a0b0c027038e08bc165888100fa0cfc0b0422f838e18e401382e11eba3ba452e817f00fa1d440b041c7804e0b5c036822f12de071c0558fa112f908be013804d00fa1cd47d241c78a0608bc0e384f3159618fc01382d700da2bda0e3c0a305ae259c4a488ed12c6241c0b08145198625a43338bad1702071a117cf5d12b9028e0368027045e01f4051804d02c2051411d4161809a25f41a2804d015601b449b89490fca237c43e82d711da049c27181610b1d08be02682cb0e663e52051c04d0e723074399806d126e25f405780ab192d009e4a58027028a013403689370e6a30743af87331985009e73580a3009a009c11742d7809a01b449b894f069a1d740b08c40815f0b5c27b804d00da02bc03b883915f238fc56d41c780da24dc1a687d2810701b477b404d809a1444109404d810639cc0e382130e8201344428ed4809b0b2c0e3821300da24dc64e8ecf009a2214155847312022474493834d0ec101361098741009a38b20cbc1971d85077665781dc857300746f542b5929214944a7406d8e7a01b427e4097895e25f2036c507012e0b4444080970a0e228c03682b4812f0b7c036873b012d08d65328bc6812f025c72f406d8a0e003c2838c4712de0b7c2b5831709de235428384c10c4e0b5c739809712e2205c15c894b1242149c11a806c89df2f1c3a289250636253a260c5070e820b7c3a643179cd6141a16fc50709de130418b855f154e16147358cf3124e0b7c4cd4585801e141a04cc87301320c0a2afc5070982071c28384c1009a0c5c3a0855f124d0c5e04185070e76399426080a7154e1a2c4a58cc30b7e3edc4bc890912ee2eb43a783168ad71cec7db455f8d0a3b52283c50712b9145e4be851181562572283c0ab09fb1cdc4be44af828a0a2a06ec167192a019413f80dd0c2d0a961528def1a650ac618d82b1162a1c7c5f5853d0a762a4c33a81f313da375c1a784ae829b06440a68005163d03663b287a709fa0364662879a89fb1c8c6ec8bd089f30b246108eb31d5113461a68585118d12f618585890eb912c638885c715c1018e3cf8c4f0f76018a257c4a30ada2762253c56f0d961d62251c8c514ca1e743ac449b869636ba246c5f10bea16d41ed447f843e208222fc22308bd06de24681b688fb3cac079875488e305e45f342a1858a0a8221ac0fd06e110b66ee869488530b3c244415184b2054220bc4a50c6a1c121fdc8950793184c36085b3153e31f46958bc2872f353430c816716790e3632b86590b7210d42338c17082d0ba624f8a4a85cb0b1423f8f2b1f690a9e12c82d9072508a616c82288533339c6e482c5089105b60128ba302d904361ee8a86808b0b1474b8391008a04345fb408d838a15541ce81df0ee61e0c2cf813505320ddc14e8195011a0a9a14ec3c90d290a660e2825907263a5c5918e3a83bf04f427881df1412379211bccfd0f4e20aa0d2cbbf034906662d58a9f0cf5039e27a80e7181d01d627a8075033204c43b74231843e3652115c2591ed5079606e8324837f18f405940f18b6e1e12031c4cb15b2018a052c2e500ce0292074c97b12ba248449b894b1dd623ba03dc96d12d62c544a4400f801e01ec3118ac30cbe3a9a007c07b1b8a0f4c3118f411586003c6758cab01d2296c07881e4822f08c418140f18c4602cc1e9807b16e63d04561800f19d632ac6e280e90f8627c475684f518ce1b3c54140e981e2188c05984f507a601ec5b98ac31e82003c6758cab18ce37147b98de1037e03a45d2847d046e0c0a078c07b0c462b0c1e98f41001e33ac6558dc501e2045c311811b016613d41e9807b16e62b0c7a0800f19d632ac63389f1010a148439f41bf80f6188c1e985e307be11c40df8600822f01ec3118ac307a63d040078ceb1956371408b80f180423cc43e1873501e23dca08bc623016613d41e9807b16e62b0c7a0800f19d6))) (q (q (ReplayFast.packedGroup 6 0x2d44a58cf70e6e15fc31f84151846075c75f834d047a246a20ac57f082a1c0c0eb4415855602b431641d789522484794888d126e0c1c61f8ca30fae20a440a889906de2cd45478f25042e034205ac111129625cc39b8703018a1cdc67b863912ba12a44bb8f29121224dc07d8619118a232c46188891062212c0eb86ab164a09a459a8dd5151e1b1452287ab0f361e1405a852f082a189231cc62b044d08f64bb85ad121218640b3823d192a2314338866f11121ffc4f185d10772051c5b34633855618b46118e7701120cfa2fac42108b511465bf845083b31a5c3b384df05c2129420b85f51d2a2e8c0ec461792ce16b44b140fb89ee25ca042c2ab0c463694611844f01f613e4010808481d7127c1e880ea88ff37542758eef1b2910f6272863286e3042423f41f186e207c41b74423887a18e21ddc9d90f4e27b430b83bb170d03ae211845a81bb272c46287ff11121e9c06e8d951bda03ac693463f818a25721dfc3bf12f1045646288cb11121ea445488b10dba045231dc517006918e667686f28c6712a42b88c51082714bc791411596662fcc35984630212104a075c3190c2d0316062873719ee39841d5894b0eae1d4a062c11101d633dc27887670aae031425285a9027204cc54d8503164e00cc08a40eb81d60442317c9371dca25d2075c7670aae13b4075462d92960af465b41cd85a60732088c7330e6e111a075c4a5022216a407584d68827077450042f784d20bdc4fd84150826276a1d5c3ab0eb1189e76e87251cc1189638a85128c2315a476e4447929625dc4bc8b37126d0a7614e8024867b0cf4593869f0d3a111a14dcbaf1cee18c414d460d929617ce15e88ee8acb01dc1e785648893065422445ef8346112217cc71505f2143a19ccb57027a0b3c19c43c5878a3dca2f1cb0312f10026194830300120b620e5c643039515d66df8e9c85d314b45ae42538ed6094c64382e90be512b62788eb709a912ae63f8bd50f09121e0158574875f1af41d742538ed61fa43aa825317450f663ac8b410b19091635e824486d304f4352876b090e1aa422983d8865b12a45aa84e10a4a2c3209bc6a7026e0cb41b4448784a608343f44467802618f424c84fb113630645ec418f8d6a183c2708b53146a35ac55588cb095612b4235856f112a063a1ecc76b174616a2149c00f05560afc14988f68597184430782ca816709b40078367045a03fc40280b305ba17ac38f88cb112a25dc797875b051625d44bc81090b66183c1a08a9f08fd02ce0598cef07b5086e27e8ba0816708b407f801506ce003c1e9821b09da02cc303897712ea201438e88cb112a22c42d986bf0bde0f6420084870dda245420683c8843725dc4ba88050d7e21fc13685eb118a1ea42d98bc307f23d2432a81090436119c410422d81fe1894306822d19560f4c31e85e302ba270c027800f00da33bc16e89210e3e23143ff828304c20a2c50b89368c4b01b431e83d31386188630189208c1b003c07f897d0c1325d44bc83c112ed081638d824f0efe081447b460381fe0adc4774205856e271447d406d8c7a01b208ac483094a1c2c38282050c86096a061c54d0a2e0c5c0618e13022a0aa2300c61f0c0200bc6a3825b094a1c22300ce951a8e389401a849d1e221c222fdc61f05590cf619e843a8bef0b2478b457791b615da2fac61f1dc632a22f8c6a318051526011801f0a9117562808507004908463b984a50c6a3cac38782110e6105463b981508b8f1dcc28b813517f916e624e85110b4916d62528b6e8b4718dc3b98259026a2afc1ae44cd807213322c4c0c3062d161e1da8b6a8b0b3cac7968e78835b06b4379457d876a2dda052c3c7010a04dc052417787a20f1c5048f9f0af5055e654861f02ee055c7ac802501820c0a0eec21b03b915e62b4800f051515de10c8c7c852b0a5427c4491892216322b5c569086115662508d3e87b725e44bb866912f90efe4bb866712e5063e1ed883d10821e040c7878a82fb05f42ac81ae82fb05f41df869b0b0d158e18e89ec8abf0b3412c8cdb0dfa0e622a9c4a9189234922a7c6291f6513160d18fb2887b1bbc21e86f2849704e428385a0816f02dc125405b8c1a016a020c715008102be29e80ae80af187c02b410f8c56043a14fc7130989021e1ac808685370a6c14f43c18cd20f02281c5030af91536281873e8a93140c2b140098a060022005c50300151096212896e8a8f153c4b745218aa625ba28ec51d12dd030e061896e884310844b745178af225ba288c57712dd141e2a6896e8a0315244b744fd8a8e25ba20ec41d12dd108e211896e85b31cf44b742b38e7225ba014c52d0051016e002805a80af1a2402b410f85b2043a043c2cf010d009e4468026811b0b6404642af8c520aca090c2af024111b62728f50807f13b401f43bd89520ef2140c63505010ffe23683fe875b0b241d643398ed60ce227bcf0f01fd10a674b842880d718a403544f38c623232277c2c517ed13063698d0088b32b7422c44af8c463d920d9c76b036511ce3698bc887e70b1c5cf43e58c7a383a04dc62301350e16276882486130c2407f42139a7a084a11dcea304750df674f823a8373394c0dc4141918205021a2c9bf02dd093e4e08160815b004c27d80ad049d0cfe74a8d46849f0674009824e839b004c31881cc862f14844b7425f800e) (ReplayFast.packedGroup 6 0xb3412c876919ee03944c686431582292c7318ae881eb01bc077c62b1919039667b873312e238d45be40b3810a03fa052c13506c20e62042c0f500de05340598085052a2c3c09484f9009e05e43508f1f0796177c303873319ee25741d5832d19b9021667b814d01ea03bc4c88569010a029439b8ece814b17e43ac408581ea03bc4c880e512d21494270892d016605343248691010a3194052891481df03d40a3814d01ea03bc2fc83aa81df02cc0a68691014b01bc1f2863d00262e542ef80a5078e1b6a072c0f50e6605742bc814c816725e467b806f016603945878737029a013c0b980f50e6603bc5be86b31e9a244c30d832c81df138c4c788f319ba2584486837d127612a415f839b149e1d64465852b116219ac21e8bf281cb03d407285eb01dd051e2f587330e6e3b345e9893a81cb1ccc07a80b309c6053403781a90bf2039405087370416051c127891f125624a448d871b0b662aac465818f0ade15b444a82671df633f46ca4147926e09840a38153056e35e465183f9118a0c3418782f106aa0d4c3ff87a9169a29bc6698c510296063c65989a082a723e40ed88f6828f0984476815312ce25941a28d1507f2051c55588cb06aa0d4c2b688950f423bec2598d948417138c4c7823b131a24ec2d98aab146e0d541a988af1469076e2d9818e81cb053439981a901ea02cc271806f01421cdc11881db095203944c788f3124a263444382b7199d0436479892516922582059c14d01ea01bc059833702e62c3c09482c5182205e42bd8e9d001e34cc0868e3d068e0112059c733029a02cc037415d99ba0eaa059c0b3124105364bc897300de0534094873302ba03d40088dab12ed059674b8488829b25cc0b2873301ea01bc30a80ef0bd606a41058f2f1726004438d8b7d118a232c3d4889519fa2f7453787ab0f1625d43ef884912ee0534559420b8936178a102cd57126d05b6167829a82cb03d44b8415391da0adc48f411585e22fca07ac0f519de059408a80f519de01bc0c582e081eb1ccc07a815302cb0454037876b05c204f41678c8f0e6e11ea0a9c16d022903d608a84df00de1dac2ab8cf702a603d409e82cf105a16a423a8e970a0600bc02640f582ca155c07a81ef8a3224220a9c11509be07bc0b285570c4203d626f815301e907be2ab806f0ed604f41b484ad0e6105b626f806f04a60b8208ac11503de1cdc105816d08f605b4037873319ee1cdc0d4823112f2076c254820512ee223414142058e3e062c1024283918a22dc4ba41db9e5e0d144b389651df2247c38d8aab04c2231446585710ae635ac3d488950a160d0467e865d03b63652118c9431236250449f89350c1e16cc55584a9138a35ac2b885731196098c44a834104620fe20b6c16d02e601ba0f7c06f022a1cdc050847b02db01bc3b5833702520b140c08ec3027605b208ac73303de040c105828312f21c6c4908b93020625cc08a82b519ed04564628c3f022a1cdc4a0425386d2094a141c1ef020601bc094815d0e3623144448973077e344a0f7c73312f20a0c490806f09e61cdc0f741158cce045215ac4a912b90a0e105806f0ed60cdc5878129058a13cc761813b027a27546c6801519ce011c79e84ef0b32167457983e10801082e67787330aae082c27681030e362314444815305bd082e0b2806f0e661cdc4bc84f3124207be2068ecd127a38646d5416580de155c79e8129041610ea0a3c965199e259a078cc7701e2212a088c1470506170425840c5858e3262042c5690952231446188cd074628fc4188e1d10fa0214263850d044613ac1d0856080df1ccc03740b58b56182c38f88c514e2278c66f8d6a810b14d454c406f81fe02d406281870e6e33dc088806f0d2e02d406281650a5e14940f7871f010a18420f7c4a9118a28fc26385870c4d05964b08949105e24d2037c06f01fd029e2d6867102c901be05a80c519ee0ad40378949129e25444f084e11656254c38f890504be07bc530406f856a33dc31780b5018a01bc4c5896306d62662037c2b519ee18bc08880b5018a029c22a898f00de278466486331341115615a80b5018a04443178cf7014e14bc1b5c4e11992149425487590eba375446386c306d6073c2c787c910f621e442c883109920a2422240a79b8e258462f8907014e23b41dec2d30c010ad667b862f02221b8c05a80c5118a2334418887d044611544a4894f12aa0ad41de84e10b1a0e8c617445599ee02d43178759118a20c451f80c51baa231c248898b12c6266429284e109521b0c22a84c88923230c67b80b51baa18bc08886e3018a12444b3898f095214944f08e1c8923088c3ac88c51062044437182f30d86213431f83bd0a5e233443e852509c212420b2c1650b9d18ce15586008c5f02d46294601833a153a22ac44508aa073a297c971016b02d407f44519f4e29a210bc5db127e24a472b875b042e226205ac733016907661328c4f10ba17420ebc167095216b439089d3118a098c1328889147e1b742e881d7189d02d64a58111016a076439b862e860f0aec3d641d9818a07644a5861f0ece1a5c5b58cf7018a1cdc2288d1f02ba18cc18384a9076a1c7c4628a3f098e148c3aa82090c021abc7214307926a247c1a68261060e2a8c11c87070d5e22ca05ac94b0e6e02d4317441592e608f6305897483af12a42978e0c816b)) (q (ReplayFast.packedGroup 6 0x232c45888c51112185411f85ed0de904a625286291c55047607085cf0c8e07d468740f18c5213b45ab8acd002a3a54035854b1775019603280fe819f27641d78aa119d1033625480f08147087c2464065802e019476a895d12e60194066811d0146044412f40a3802e02cc03280cd023a033c0c380a30e3e18544628c7b19f2255a08ec01712622494393892c819b2574066897281bb08644f68a9f154229d43ee85b7171e0642066c065023a15fc0a38017020638b4003871d118a232c5498895019a0374752838e81bb29945068957134612fc2d58a9f0f69033600b81031c5a001c38e88c51112232c44a89e3193626c44d380cd0eb23ae43ad85ab155a2a7c1a8887501ba11fc0d48128828f019408e8147016625e4752894a828f04740a382ab0c5a02b46114147802e24c4032892d0cee04745b189cb0a5a2314532836505b2246a015c357005629f4211411d802e019408e8ed4825f005c76a40cd802e040c38e88c51112232c44a87ff193626c44d3875b156e1d640668de7021211ac13583ba823b248408880cf12e504462798804819f005c088892112fa0b84067816d1211044649080650e3e231405980a300020b9c30a8d571285019603280fe81471c7c4628a3f0ffe2994506811d0e260442032c95d12e601940c380b301460194490825f100a13cc4b8853712ea182c5978fb1118a232c1d189e7112a1a0c538867a816b14dc139826f0f263e62051c95d002e019449080a3133e3b2c4c583b7199224f416a88c4814701940c3801700ca028c38f88c514ca2484059894b1e362c2a051c0651242051c0c386e3002e0d9c38f88c5119a28fc53287ff10fa02d450683a50146044408e860b131a20d44eb839f0746332c2e58cd500be30cc2ca411d823a1c7a051c0170e3e231453283a5141a28fc389871504c609940518c4f0c1620d426340b5802e1c7c466887d1196225446287ff1112269c4ca860b0b56278c6f3812f016a212c727856f01fa0e8c6418cc50a721e6a097c60b025d051e032818700ca248438f88c5147e29943ff8147016628340a681118e2216c4088414d802e29944258f1b0952052e15985ba822316bc0fd8110828f019438f88c514ca28fc490871504c2098c1328147029628341d28c4f098e005c78d414b802e355c4a341479242304c097c0170e3e231438a8713014625f2032c06501fd028e4448a3f14ca278c4258a0d074a0762032c06512b90216191827701be0752032c973124202140978065016608f4051412f800e20147b1813e823b23144f1811c814713ec252871d118a232c5498a65112a283406789750b5612fc54f87b5129624243b9813d11c6391c0514129802e16ac48c8c9f08a10216490806505c202cc11e86030e3623145328a0d147e3ec44f1811d0e221c4c2d581fb0b86021447b411d8e3623145328a0d11123ec40d5879b190635ac1328c4f04f2369a07bc7731472096447186650d1e1abc368812f03d503d607b871a80cb03fc4ae8017124203d4032897d12e6033c6128908819f18640b380cf118a222453287ff13c628341d287f11c0e1e6c62781c880cb0194490801712ee25f44b98f290cda3254072890881ef000c46240f5800e01bc40240e585a613cc05640858f361c7c46287ff147e017c6aa8c8309960a7c042406580ca03fc072892105c218b438f88c5184a02cc00082d715261b343148c0b100638941ef81a315d6022c151834b06c6291c49940e592420b84316871f118a29940598fb7017f27744a540b3802e25f2032c06501fd01be3b98259059a029419f406585c2019461281ef002a1b343b98629094a11cc605880318e6389438687051d2e0f7c0c481a315d608e4332868f07ae02fc04581350812047415185970a2e0e0c07b804f00de039455d89630166241a072c017133e2464059c61902ce28ac6a6406f802e24c455d891e80cb005c17084f303de24840328963120e259c30b896d0cda0e5a032c01709e607bc170806f135a266448981e91f6e0e5c389806480df13cc037897305c216b41cb8908810b052c236826304ca313a037c017094a18a43b982e10cca3edc26086d50e1e267c0dc8919006a095c0eb8517026a17545fe4017816603d403780170d2e084200bc0ff01ea005c042833d028e01bc79e8b6d1ad2039414c8128828f15740378d6901ca054c58782c5073a3a5c4ea8d8d1d560dfc3698d32802f03fc0a3808500de03d42ab801700de155c5b6876b0eaa0cec01f4017802e2a6a0a3c0b30e6603fc0a38cf68297139402f85c8828f051c07a833900dd051e07281ef028e243c4898901120e23942d684a909ca017c2e487371edd051e07281ef0e6e051c4cc89671256250447c861909ca059c130872113ee2d320a3c73701ca07bc0a588ed11ce23d44748261028d052e39b897301ca07bc17089210c3235344628889014e1ffc2d6816703ae17442e789350cde098458e8c790571051e25481670c3216b426181d681eb03fc05980f500de0b1409483370ed2051c34b818108f9051e059806f01ea33dc1628147161e013c39980e5029a052a0a9c06f058a04a419b876901ca0a841c982571b91053603782c501ca18a41578473098a09020a5ce5512e22df41968e16828f01bc19b87691bca304434640f58e6e3bdc072c06f016606cc05980f500de) (ReplayFast.packedGroup 6 0x5c7b441ab802e3cc20cec0170401064e00b8c7a8323005c7784173802e1ab20b6c01705a105a600b89ac82cf005c0e3415d802e06f20a6c01712b504ae00b89308247005c47f4121802e25b2080c017136103f600b89a681b7005c35240d7802e2462065c017133e2f1c4c540938382024c74c40bf8e3a1d645b088c50a0a0fda02ac05512e5016e2b480d680ab006409780b300b6015449040b78d0214ec5b040558c161c7446285ab1112299407b88cb112a015425f8a9f12e22f8c0cc856f01fa233443e86e3002233542c94055803204bc0598055016e016c305871d118a1b8c0d480bf005a247400082d9126500b6305871d119622546f388c5097e16ac4448a6501ee233c3ca802d01fa0d442ec80cb03e100b630585ab153e379c0cc802d063e1fe406d8276817f182c38e88cb112a16ac6f388c5097e222453280f70122252a05bc05b0c1602dc02a80bf016503de341874503ea173a078c60b0e3a232c44a88c501a60c5440d40d394ca27ac30585ab153e12fc33d8c511a8102fe07b871c816f02cc2bf8065096a016c305871d118a182c490827512ed016e00c897480ab005c00c80b312423b5400c8f7d118a3954467879511962254032805b12ea2994506890902ce01542788be50332252c09088ee80ab1ffc532888902ce01544a540ab8ee61b443828707093a152a02dc9091efa231472a88cb015622544448167188a0ed425f8a65141a20c425a80b717c206643cd879f0ae620ec41b875d00b628b40808c7f0a2902de27e8f9a81570d9c3718001096a244449f82d90326034a048c2970f3600ee18f881a803713b431484a501e205b4413820d040e1c3474a8135058500664b98921003202cc01d8091139623144658a65116219dc3a283230642185475281a90c6225c41cf87a30ff202dc00d86ee812302ac1598065096a248400c80b3007615fc4b98ea50c2a272c462800104ea048c4aa403b92e602444908019016619dc03284b50075024605980ab003224842bf82b3002e024438e88c514ca0c8444486e300ca12d47898f1d0b760c8c2eb8ec1087e28c428f8cbc815700644908065096a02fc05980ab12e63a9433b8b631396149c462894f14ca355c1c340ab81221c744628a6517c20c84055871d119a21f446280e3131627b4293856916fa08d41d786e70b2102ae57880aa8247355c4a040e38cfa14c45b040bf80ca12d449080190afe02cc4b980ab8c2a1c744628a6506422f8446588b11112399c752867716c614c43d189ed0f3e1fe44278837091e2ec467486f502ce091200cc01912f1006e3578aae803302ac00d8019124202cc05f80110e3e231400082d9002224ec49982b1024502fe16c80bf00c9030e27e85a101c60c5c15984791722135205fc4fd002e067472684ed184a32c426a8e951722030a055c0170036006449080ab133e243c4a880bf13ba236c470880115261e5438e82d912a224f475f889903622c6205fc0170072267a055c01b003202ac01c82d9193a1d1446d8a9309ed02ae00b892112b60b64055401b89e625cc00d80191242019425a80b3007200ee60980110e3e231453287450e86038450688891212059c3f8803a80730acc7db401b80ca006427e80f100320b64767401992e602fc38f801112f215fc0a680bf0e3e137c05980390352248403284b512960c6c0ae89dd11b6222c400801b0032048e6128976803327746ea831b11b62004470879511ba227c2d681250f9e1fcc0918df10032104409589ff0cb6024c36286c31176355412381dd19e90576059815d007102fe0598039124223140a6897914ca02fc0aecc251f6d0536279803881af233443e88c514ca2f1c293866507b100e64b9892100ca00e40598c1301ad006e0f381691a8a209c528804f0036174a091c7f310be1e6c6f8812309d104966ea81aa81bf004438f40d78bd212d438e8b61118a148c2938a6513ba034c486890501e22452069cb610a661c7446288890a622994506879f106e1e8c3fc87e113ba232c3c8817280771e7c41b8bb08073248403284b5032200e460986810d0617a438e88c5152629943ff883100022f844f6879b0f8e00ec18d81f31baa0d3c4ec85710eb211a44848167168a09fc14487150a2900ee34186810e3a23145328be10f3e20dc3d187f90fc2232c3c8888902e6241201cc0170322248403284b50372246464f895b0e3a02ac46288cd05de22243ff883110fa375401c80d3036600ec09280df0ad2053201cc0190882110c21b85d11b2e1c442d885af0e2e144c3e580390f09034e00b86710e7626b201dc71d1baa233c3ca88c510621ffc444815d03660c646b98b4504fe174401d80d301ae1c54131862506de143c1d0834f0ae2276a0d9cdd50d0e1e6c0d5ca451d8e0bca0aec0df02b90646609819083271a0c38e88c514ca2f8434087a30ff21e7c41b87e111961e44444817283230d9c33289210bd2019425a871d118a232c4448a650f2202cc5f0866d0d061a0400087a30f3e1f843fc8823114e20dc0b98191121a15a453084a7150906460b6891482e7059c10a8249036a064c00285b1038505b63b9862901e2129444b882681bf037c070828682bb341c2a2415386962f3a0a6c2231a11051e5b1867713962314532874501c2399c6908af10a62051c192879b1dde37543d341479396)))) (q (q (q (ReplayFast.packedGroup 6 0x2660698081862a350a03dca6510ce2f740cc406f949a29946928096802701ec095801300cf0ad407f80b3124223bc4ae80598a5a2d2a009c08100de004c0e380590c3e03b4252847309f612bc156808906c62eac1548489019219840338099140903b655789cd05a62e9c5d7408180f604ac3718081025601bc02c801301ca071c25280570385025e0f3891e80df071c02c80130ee617ec09a806f012e06441b080310c3e3cac1ae832b04ae009406081170346055c37d8e36812f01640e38013012e01ec09586e301030b84059808101da24da040c081124103b60b081450fea05ba04bc773027a0b3c75a8097006210a204bc61f1d2a00d42ff8f83093a068c1f187050db61a9c03380ec810302ac38f80f91269004e00980fe806f16cc4628a650f521d0c32a85051785004e01b812b00b2071c49080b312ea05f44a5801312ba3eb453381ce802705f4040852d162a0b8431a84a509f6025c50d801305a6120474d8f6d004a04e423340f980b62312063c441063a35d2049c61311c9016e51f82711a4500de0598059038e00dc095805b12ea01640e385a30ee602040e788c514ca367c33284170e763dd2040c17d12b9016e4ba863500b60d9c177808103ee073a040c77302a228e412c88e306561a9c35781530eb500de07f80b3126e031c0958059193a00dc48e834d038e129431a817d123e349459a88e10d5e38843ca86891a760db201bc937018e020407c812b00b202ac64e857f038e1b8c0be8093006e00044148261193a25944a985db042e14b42a98b350ca21fea01bc0ab04c21b2427587a110c613a42968d2502c6236c01b88de818f24840408059038e24dc0be80b30156137c1888261026a1dcc2528acd0b4e148c170811902c6013c16780a8810303fc059892100b2071c0be8635094a04ac2bf808102d224dc04980c6810305f431a805b03b604fc2b3850312ee120c4718bc30eba0874040893e83d31c745b0827711960c5444a86c906f100de36480370f55024e04784e5012500de42987c10622098401b84e90f4a154c2db84aa818f071c0a68937193a252c41480c7069a33d434486d11a75076e1708937015602ca049c001105209844a488ed069a024a0eac71f01a3053446240c7926e0004414894b12ee0d3444c836f166a1b14547823901a21abc6cd80c6839f1c743098908812f129404b412b85b204aa0e4c90712ce184c0ed412b825603fa0b4c71f02d22312095c07b00b2071c2528635025602cc4908c9d038e24dc0008829118a1c7c26f82e112960d344638b3506da159c357823904963a32095c0b3038e04ac0b4c921029b000449b412b8ee61294462871f05c204fc5ab85670a0e17543ac86a70d5e1ff2090c933127e0c1c48140ab8002293203dc05902fa071a030c7730b723a5c1cc405b8d1202aa02cc0ff12e205a402d86e303aa01ec2b481c9025605340908cc909c20bec29288c5119a0e8c0308059106221f4222882f199602ec3e481ce839317a429380110e3e23140e48a65161624820eac07b02d202cc0c3871f118a0b645328f0103aa14dc0f3416982d225c20eec5431b421e6a0b4c0b306ce016c2f486e300f605a40c381c90e3d05a616c81691ded072629388cd10fa2a4c2b4875904460e8c6658b05094610c20c8c74910e632b20b4c05b0142071a03dc1c7001e016e07f89710dc6071c2df81c900b605a403d84e103d101ee48f812112c225944a4807b120e0c6c1838613118a233c13b8a650f2a14f429d85810b163b145e18ddb1ae905a61b3805b0bd605a44c6893b121a184c38e88cb112a1cec0ee41698392016c2f581f106ce138438f88cb112a07ac0c880fd01ae29c4309873b02d107ae0e4805b0bd607c4270871f06ce071c2df86e313ae07cc49088c514ca14dc3a381f909c228fc2df8be303d625d41b381f79196225448483c912ed07d61e488e483e7138438f88c514ca14dc3a389d703f2233443e8ccb074628fc46588950f2217ac4818ed31236184c1e48be31aea11046ec84c7099e1c4402f827d1ab633fa0f8c36712ca24d448386130e3a232c44a83c90e76259a02dc05b01fd07ae37186491aea110426384a905b1016e4b886e3038e072402d85bf030e01ec0f4c0b30e3e233443e88c514ca28fc0e385bf0dc614dc4eb83a30e8e332c0fc81e9125224746dd8aad15da1e9c6ba87b70882376426384cf024e32120f4c8c514ca34444a5407b8e3e233c3ca88c50ffe299448f812112ca252403d8ec517c629c418d82b1155a375c29d87a71aea1edc3b281f7024e38020f3c121000224d20ebcc5118f9072607f81c9038e004438f88c514ca25c40088c71129602cc1e9863503ae0ac449041d79256277433285de839302cc0e381d70bd60d9c008871f126e232c44a83d30c6a0ea40e481dd931a263c1e4890c83930d9c0ec82d882d307240b441db8e3a0fec46541d98ad2149c22f8a6083af2484008871f118a016c0e380b3129629944ee866516e9075648e89250256246c64e84d11e01016e490805b0165037e67083aa80b709640e3863701be1cec008871f142e318402d82d881bf24dc00088c501bd072663e8bc306e22c6a0e3c05501fd005e00b85488387005c2a641c1802e0f6a04cc017013101ee00b807a837b005c7dc41b9802e3d2a0dac017071d06ce00b82328363) (ReplayFast.packedGroup 6 0xff42fa8e9c81bb00e406e802180020e7416282850c6a03ac00a810700420cd47cf8fb5078e3a5c1ee8402820f000414280eb002a18d41ce87730d4e15ec20b85b507a2094420183a90dc103e60008773058a0e7460886a70af60f542aa8f7709b6116c74e841b0bca3a5c14683950dd20e4a06ec0dd00020a1406f40f180021dcc16280210276141c7da85b91d2d03b606e80df8c6a03ac11780150ab2000407580150c6a0b14504857b1f3e0f1c2048e0901be177a075c001058a18d42c240dd80020b1406e40e9879a245206fc70100890136003804c81bb30440d740d189ca23a2064ca370e3a1e6446288cf013e29943ca846f18fa02d66d484431ae9027e1a685d8807300e40594095800213b42164039807225ca046c4ed011900e64ba89370c161c74462888901e212fc2d58a6501ee232c44a807b0072025204ec0071a4a0794691405d89ca12a42968d230d56014c02e409780020e743b982c5014a19947db86d10e150256305871d118a22242d58a6501ee230c5b087451c960c542eb83b90f3612e42f840859d96083a037c98d1b821f8a033c00102f605c4413829c80ab001c4c58141009b149c2b5402b9276076427388e8804f00ac0008e5514ca0b141598fb7172616ec0138745132e262c4cc831506262a7c29d81d6805724fc48183c905662502013c00114ca22242c189a1131e03dc03d401392a62544499894f11d6182c6f988c51196299444a89eb00f5001e136800181fe24840598013004e01bc4bc8001000e0254303804d0612015401580ed00cd0136009802700de25e404a861b0002001c015804d039a021204ac09d06360004003871d04ee2314467853314ca1e541908f4300cb3bbc05a402785b2025403780010056004c032861b010a07340008026812b0b64000800701a21c72042c0131c5d01be000800700aa003c015c0ff0166000412f802b00ca3e2404b806500de15fc4ba88c514ca0c8446787951196225445887ff15261ad43078a370eb2027418d8b0b13ba2ab422180851b76037c3da87b901290276000894a812f004c000824f125224744968ce5123e1c740c18a37069e23144658a651162225466b8dbb01b9025654f8b8f03a62942015c0b3124212d4037857f0002001c04a802b00ca02ac46288cb119e299444a879506422c2c4ee844312ea021618d8f431dde1ad43078091010a343c12183728057004c0008095081a001c02a806f0afe254c4ab802b043502160488d0f010a1c4c13180e9153e365204ac06f0002001c051805480df03fc0598921002625e4000825f00221c7c4628a65064225c44a58be31dde375c07c405f8a021a4c0754059962e1162000c00101fd0136170871f00de2314188809700b223a2000c0b30002248201ec511093239ea000c04d000100661aa8d4080032484084803d00320004007806680030434084809f00ca00042bf836705c2004c17f88cd0f8a2314532840d11de0c244ae80df00be3ec43e8809d025a032404a875b020e0eba084c013021a0424000813d013e0bfc4628a650222021c1828d2512b90446009847a8213004c08682d908f5041608f8028813f00f40078018813b1f4438e88cd0f8a04b43ac875d012a04141d74001800202ca036cbc7021100064908001009b044401e4001924200f4009801900221c7c4628001040a027c1be804d001e01b404e409f80221c7c462800106ce076404ec2d901a10136009803d02ce0064008871f021a0b3c31180d106b22ac4214819f098a1b6c02683c7013e02747ce8c42821b00f405080188213367c4b040f994de276454589ec816b399c07189ee807b02cc49080b5007a004c09788050316180a05ac92112ea02d41778065007a15fc1b380f90057273c4628a6517c2183c0718321119622c401540f980ca02d402a803d139e28dc35a8759118a2994177857f06ce086c4ae80df01910166254805880571e6c40e802a81bf0c8466b83a513d90326084881f10e2121c1ab40b5924201944ba80d1139d00ae30786b5146e1d642b9802a815722e44e78910814713b40df407589be06fc109403d807a02ca036c9610a5a043201ec921007a180c0328971007a0b74009871f1cd22314532832106ce02ac5f189750e3e29bc46588951162183c35a8aab036e15bc4f68821107a028a01ec0b3007a30a44b8892100221c7c4628a6517c6023c1b3803d00ca0c844ba871f14de233443e88cb112a22c416586b5155606dc2b7890919e200740c6884109190196009897880b724f4711893a807b24844b880b300b600f4008806d12ba01944ba8011002627144bc4065816a14dc00988c5147e29944bc89750e8e063c13d8dfe80b7004c097403d802600f430480b2807b071c059873b0c7a01d40c381d48027004c01e825f01fd00f607f8013007a13cc15781ee807b03fc490805b00260adc402800711de1dcc12c8faf06f604f474b803d093a18dc03284f11c8e16a456e8f0680b703fc4908013056e23bc0598013100a097c0d380c902320624176863704b2004415586e302560d644ae813705b2016c43c80f901bd04ae4ba814d112225c453889370d922f743d5883f12ee25742d98a9717860e9c50c411981661cec34488050c6e09640088937000221e4159897101f315a429383d88193004c40282b704be0194477864300e9)) (q (ReplayFast.packedGroup 6 0x3c74068812b12f20c4c070871f118a1ea44bb813b8d662ccc5f982f10719034631880d0822b16ec78e89371d96064c0d0811514a5011606181c30002030c01b800f1f6e00f401782c50bde04ec1738f2701562d8474e83050a460f147798095084a011209dc00119a2071420e83cf0926151c22d4139926a38546cf41339526013449d8d211321030e0008037007a0b14279802b05c20acc06181218c4605dc5bb40c3805e1c7c17380c28057000401b84f3002a0b140178367001e0b9c38e82b30056037627680dd0bde025479388270aaa3a7426983331dea0f7c200859b0b3a065a06ec00109da003c16284c5012a3c9c74e84d307be1012015ca93002200ac690804d132100f6000802f006e0b6c0348b5902ca02ec06e812105ce3edc01e871d16c22314296812b025334844b441218002188c5bb8d190bc100f6000803705b6059401780bb00d20b9c7db8b610a4600f424540dd806600dc01786d915d60bfc72e86070566030e4bc80bd16c214b46908934817b348470a40bb80020b6c0b283e116b201a40078de510720b9c18283331b9202f405540898152022204dcf2d0001022638f88c5147e299426387be808f00044138565004900be00080470176129401b8629026e030c04482e1002a1c7c4628a3f14ca037402b8f2d1e56026c1568473004a10ac017825b02420ad405487430cca2dac38483b50d5e131c45941218baa145c2c440dd808e00dc05d80c301120b8438f88c514ca0374072cfb70e3e2314532812081bb030c09b84a50c521b346498e25056602a43a1866508ca04a46b240a98a5a2572044c001006e02ec31484fb05920ab426281331ee202241a580a91e3e0f7c52b85fc818704dc27680dd01ca005403581c30185046e27684a50c5202540d18f591cda11842d0811b1755030e27684a50c5213f406180950a2e3d6209bc6390001039600084a50c5213b46e18803055a068c04a8e9d1972209c3478e8108c90376000800f0c52039406e41358c523a5469b8bbb02e6094412b8025006a115c7ce401b8002006c0388a38808f02ec01b8047025b0b9400040478ee613cc00d82af05c203347db8beb060a000431482c5098a0abc023828f09de339c260412b80022504481893d0c32160a086ca6700d902ee00080bb02ba00dc314810d00221c7c4628a65097619940958bb5018a2dac7968f3507ce39bc3578f82825718a43668c2519263894383870504b612840fe8e10821b02ec0ae8037001e004438f88c514ca04347db8121926e11bc4a5410d800218a43668c251006324c71281a307be3a4474e83ed07ce136206ec0770592131445240bb806e02ec06a80a101bd035600082af045e18a416284c501a20054035824081a3089c00040cd800218a416284c5192611cc15683df0193022c27740bb806e00040078629002202e41828a0917d612843328fb70d9a0e2a05cc001055e18a416284c5001e089c7798473008b06141018044816b0004163844881571c745338f1c8147000403b84f50c39027e25480d480e703d44b4405b9b9e016c2938991129e3f044c5405f9d5e000201cc0f511d900de0598001006e032402f803900e624fc4d180dd1a421c7c0558381014604b2039c001006e032402f80390b7e01cc04f830b069a28dc0868c010c260d1448a852d0702084c3c7409f9286183c51b80e303060d3c04840739266255c69089ce806f25d4064805f007202d401b80b90176027c38e871f060e181c095800102fe37a403982e08177000401c805f019202d401b80b9126a02ec296817f1ac637a431b830500e603443c740b9800224cc4aa8949036607a430989051ac60e0418288eb09ca1e3a01bc001016a032401c8641017200dc417809f060e05f4486409f869a2314467809f14ca1e5423787e509d600643648da9088627ba01bc0c900be23444a081211206232c01b8613112a19d433986c1012102e601c80b50192017c4aa86bf16fa05f44a740b580021b8c064805f007216fc3248ad3026a02e405d81cf069a2314467809f14ca1e5423780b50fc902ee064805f126a0484481852d09522314549861304ee2d8451f831d063e13ac6ea8aad01221e8421c84410f9a133405d40b99266252448281b30952184c13b8b610e3a0c4c18a88c5152635d421c84eb00321b2405c82f5019a1eaa09acc71007104b64b284e511ed047e00086070c26183c1f98914819325d406486130c0e017c01c82b3025a0fcc00040c98566047c2bf80c8825b2414481812b99762cd2064c05f007216fc38e88cb112a3b7406485b3163631f454f8d3481933cdc4a080c912a9047e02f80dd1cde1afc08cc2b312ed04361a680c881bb24fc4a985db097a263202fc0b300be037449b810d0e3a25d43078978821b34844bc405f8002043406e803900be04ec19a8d630566000400f82c507f20d2c2948e7d0541017e000803901ba043402f857a82230704231405f8a02086c02f849f1e5e0444332844d14d6000418b8e7b00920b8465f8d928223000424f83d100be140410d8f7708b610840888001058a0a2c2b38e7b05c21c7c4628a650232364c18281c10e89046652d8d32822300040bf8d28821b03741b380110e3e2a4c08683ab009a322a086c0dd126e0acc084c01112ea25e41e08a8d131d041e00083d50a8e136c26a8ac31eee) (ReplayFast.packedGroup 6 0x20600081650dae2cec2428427083e282412e404b92f211742bf82b312ee2ccc0258bf280f7011401582ab02ca016c0288499126e004c4bc84df08ba00cc09e806100df020467e8019046e27644b1885500dd018603085a10a46052a02dc0b306ce0144009805f05ce004438d88c50f52299409982b302290146000805f00560aac03d8015182201442bd805b00021554276800f093e0e1404a8d03181205e41a48ef280b70004015801300be0144008800f00b61c6c60082931221016e0008051001e00ac009805f00f6004404f82ab182215ec02c836700b624dc0838c3702110146000805f005601ec00a80130556021406e82e700b2027c0088050810b01647a282bf09fd01ee000807709ea056c6f2406f93d61d0c0408dbc80c7235c38d405f89e6000467d8045802604ba018c6d3092e1c22009c02b0062004c09b8e588063004c022812d002600ac155804501de017c2f780150002033409a803106c213bc7da808b07860f7c6ae4045802603bc02280df008a0354009405f855e004a001c003009a2582022c01301de011202cc0d7057e048a028c0010e36231404183670556016c2c182b3002f288c4894013802e00ac0098e58807f0aec4834013802e004c306802a802700041d68012806b252427288ea804f23d415e895080430004276842d1a9206540b8803f04aa072a009c02b002e3964059802b05560044009802100be1052010c001002e1c6c4628a6500de39bc01086bf010a2b4c4bb40218e36231453284bb11962254341893700f625c2009c001002e00ac32080210be6004a010c0e70001005e059802b00b2005c00a8035004e1b8c15580211caa003417085c5118a232c532889500720afc488890f0132240a006c001073a13b400688270aaa0ccc7da8ef51b263a5c0ba84d31c4e3a72006c0010ee635ec04a800d18120e145048eff1b25005e01a802700b200040ef8b57002e148c075813d0ee62bbc2b3802b05560ad402880630e8630d449b88db11aa102c40b875d06960be41ca84590fae02245c940638002077c00b8773055604f433281bd00c6112c044839506c21b4457a8662811300041ba87590d5e198c0ac82a080c700040ef801701e5014654181e0806b00ac02c82ab004e0144010808905c200d40318083921e0afc47a403580020144078877304a2095c03085d5004a2ff42e38389006a1074758831680c7001c72a80890e36231444488c314ca28fc3b9857f00560aac04b80a50e861d1429180e1060a02ec1c984b90a7e0d2c1af8e970eb601840418b93025632ec07b884b0d560afc13480628113000427e84ed012a135426b83cf1dfd0146000839d0ee604f475a80610b4a14042ea8a0904ae0142030c5110c750166013805900d200041428259012e0e743b9802b0556018417080890c0e02f44ba8b2f12e50186046800080b3009c01582ab01521dcc4718a390d5e016400088e30d5e030c3b98061054e3a5c28880b880c3096403080c30ee60ddc3ac85670172157a05ec8c514ca1d1418280bc815300ac15580a88187000412c813d045601842808a08817b1c346db83928177142408e40b9800203c412c80610172107418b80491c2611dc6c940b983360002044c71b118a232c53288950e86367c29980bb1269009e1b38027017203b40088e550e3623144658a93112a0134532898b1276020404440b98002009c142806900220d9c05c89708177258c0698964817302e402dca930099009e02d80ed00b6004472a871b118a232c44a8367004d016e4b88001050a01a402d80b992ea25cc6f988ee80b70004142802b055602a449b82b3118a29947db805b165229c44b240a9800207142a382590c860f3c26d84d501520a340e881cb07ea065474e8421076502a600081c50a8e0f3c26d85750842336c1d983dd09de3a5c375803480d301a4000409f921a0afc479408981a6263202dcfb710ce16ec3a281a10a760c4c5ee805a805700ac059405b8f3631444f2401b8ee6006a022c0010c520b1415780b90bde005450482ad08e63e34064403d81c223143d4813a806f199404f402f802204ca015c02f0056111c01b803d001e00bc01582b3008a0bfc4628a650252252c7df8936808b00041598037007a003c15a802b16e60e041da82e3011100f6022803d005e00ac01b80d105ce1c744628a650152373a022c03d005e00ac01b82b301ca252c17089370616073417380aa807b00bc0158447000200dc017802b01a20b9c38e88c514ca373c291803d00b602540d184ed119622c40b680450e8a0c147de8979017617fc30283eb07de2e0c26e40bb8d5e1b643768e6d1999011601b803d005e0344173871d017a25e201ec02f00560acc223402b800200dc015800f008a00f4332802f0a36030c171871f118a299405d8742818700047a082c50452188c007816506860f8417f8aff118a0ffc532806c817714b4094402b806e00bc01e80db008a199427982e70e3a2d842968129017600aa022c03d005e00dc159800101b608a431181ab0cca0b1428d84c50af606c46b382ff118a29943a283051b26097452d80151f3a13ba01ec02f006e00f4061804505c21c7c4628a3f14ca048409484a90a5a16ec2be84c6825304a449a4121800200dc1628121000200dc01780c3008a00f4170871f118a29941628fb70b76))) (q (q (ReplayFast.packedGroup 6 0xf044cc40279726000c4cc8edb004e02fa023cb610e3a148c462807d09a900b615e802c8043209c010403f9f6e00ae39d8012800702cc023860700e600ac01f80030026016c04780a30212039405c800108a617741ff8e8500ba2e9c24440a3808e181c039802b007e000c009808f15920442047c05b015a0b9a023c073008e023c00080a30012000c06e895c800f001c483408f808e031402d80a300e600ac001895d015a023a051c013007e1cec0e0408f800625cc4a580fb1cb224245b18243118a232c467853f0a82299445887951aa236b45c48eef0d76103c10c843480e7011c4ae80b1011e01cc051800301bb14b472c8b6081a725941e08966816300ac00981210222140439d8003007e05b4797875909f6127c0af4073807e01cc08140a38146023c0908013022210bc05880c50cfe000c72c895d018a000c01f82ff1cce23145328e690432252a062c03f12f102c6009812102221994015803f000614040b684fb07a2127c08e845b0b3e108428e80d30161028e0518120811f043409040478056011c0094073821a018603080e880cb375403240338a8e148404f8077004900ae0158009002600cc05c805b1cc20eac1a586af033e3972015c073011e002401f801300220b9c015873b077d02e61b180b8811f00cc001803f039901ce0518013006601cc01f80dd0022024418282e70226148c08f407381ba0c0404c4033818a004401f808f0242043448480330e36233443e89710246002403983ab0dce380a091c003007e1c6c46288cb14ca22c4594894912d227245a14121807e04ba062c0dd060a00240518011007e040c0ce85270225001e003814680030314000411f8aca000208ecf770001046656b8000822b358c00041118bee0002087c2a5000104361c080008213361c0004107821e0002079c471000103c664c80008087010c00040ef9b260002075c2810001039e67d800081cb3c5c00040df9de6000206ecfbd0001036e5ff800081ab3a7400040d39e3e0002066ca79000101c603880008193071400040c3849a000205ec00702d502ee6f4800081733dc400040b7800e0c92057c32f000102a67868000814b3c2c000409f9bf6000204ece89000102667458000812f38140004095800e3942048cd890001023653680008117362c000408997720002043c2c5000101e603c800081070a4400040818662000203dc329000101de0c0800080df05e4000406982fe000202fc2c70001016e1648000808b241c3098964807f004c022803e80a32434309898c808b000479585f6807f02cc004803f008a004c02880470006006472a8e59129625d47be8b6104ee0c7c46288cb03f222546ea819912e5006672a852d036614c44838963003225940dd8aad0121011e00088391f7a0824198804680b325dc4ba8a9f0aed01460288000807f011400480010dc6004c02c803f00a318a4028403f8006023c72a801101ea00fa02cc0010592004c03b88391f7a22941828d89002205542b2854f0a4639540894051855a0d8c7b8403f8e362314465889514ca25244838963003225844b28dd7155a06ec05b803f0331011602280b2809704940ee4045808a0004004800301ce1b8c0478187077a257420a80f4808b0eb4000403f8e4602ba004c2d90025000e00080130652000c7bc8407001203ac001c00100d2004c2038003001301a4009816700020b6c194835914da021c1c98131044a0c0c00482d90522002c78f403d947e299404e40038166000400980690dc625141b3808f055e101c72a80110e362314549800305b100ce08f804b134500ae086871a802f00040318dcd15cd004e01580170026396200cc03f1291004e0008cfb0056005c00c801301a2007e0da82bd0371006600b8013039a00041c08044802f004c015805f0066006402d801f00a20b8c00b83090e35005e02c8d210566005c4628a650fda19a45eb803d16d10146015801300be006402d805100c3183c743405180320144170802b00be00bc00f801300b6016438d88c51196299445887ed0442335c69082b307f20a2c0888c50805f241c15f88ec803f00ac47482bf120500660598033003e017c01582ab00320594017805d892a188c1f083d107fd00be01582ab0032059422e8033003e017c009897906120044009842f00a20d9c38d88c5005e24dc53287ed056625741108c510bc50066009805f00660184025801f00ba01442bf842f005624dc4ba83c112ee0acc4ae89090d6a1b242758019046e1eac3c588db11ba20fc42888931162123424781ac80c3004c4bc401f800215ec00f834280bb00cc02f8013002225e4025871b126e042469082b28097047c743403380a2017c009802b05ce00cc02c808305c21c6c4628a65009601844f5805b0cee1e34031803d0231016e47d82bf1229012e009871b118a299451f88c3027204a46cf89eb0cee017407a40338166011401582ab02ca1174047801300be0b9c028804b0e3623145328033027204a403780f48067016c009805f05ce012c38d88c514ca011401582ab00660592030c02b05560acc0954033806604f427d849900c1012e003804500560aac0b2845d00b6023c009805106ce25e449b849907c201ec46e88d5113e33f402582b500321e9c40482c112ba25cc33b82eb0d56159c04089771e522fcc35982f705d1) (ReplayFast.packedGroup 6 0x2e00380050016003403083450022002400a88db1a4a0c1408a401590b2348c02780ba802300140308007000625d43078074801b003400580070b7e001400186e30022113c0228b9d001214b401580150e3e1e3c462831f147e299400f4015800a0114001897509ca024a008c00701d6004a006c007005e002e0038005001a002c11680608017002c00380050c0e000c0098019173a0f4c0be805100220054293856910b623ba008c0790d4e0332006c007000a181c06d8c7100c1002e00380050026022400b8060800f1054002c0b3000a000c00382ab00160034078802f089d00360058007000a000c006844f01ce0012006c2ab0006025c009807b0112020c0468d8d14b6043a005c007055600140018013001a002400880f1089e00ac00540118022003600380050006004c00c844f011a06ba003c00500060034171802b0012008c00d8027000d006e011801b001200ac001871d000a003417188c514ca28fc2df86e3003a00ec00fc01f0042259a00ec01d1291009e01d871d118a299401389a9003f04940ee85431a9d006e004802b06ce008c00f80078036038c38e88cb11622314532801305de001c5eb8b690d660384016401b803625a2003c71d118a2994001801305de26a447c896701c634940038d9e805f004c03d8003010e0234077809707e22ac200fc023001a0014015861f0136004c03d8003010e0d6407780970092045a005c0a100f6021c1ac808d01de037c00f8ab1033e01bc7418a5b03c60e44181810b001500b66d880b6800f001c04a40278076009a014c0010c3e1b3402b83a907ce17f2013cdb500c9008e006800f000900862968d251b3e031c25b401b8006084c00d400d801a00460158608801b00ac008800d000615444a5897712ea1c742ad88c514ca36ec46588950b6631f454f83510f4e27642a18b6117d614fc2b1401d896a000c01a801a80232574002800d02fa252c4ba871d0042233400888cf0f2a21f44628a65152600744b84021800623ba00fc02300ee022a00ecaad14e2049c6eb80d8803301a431b81190bce1a9c03c809e801b1c741b380050026022400c802b001a139437182d900371c744628a65147e004c177852d0952349407a8b61096e11b422080948033004c0028367011200ac016801781f203b200ac03309b5003646588950006004c17788f703ea23e2003c4a909ca104a002c0b30006003400a82e10e3623145328005002e16ec004852d000d005e002800d0006005417086490012005c003c02f12c6001c4b4400581a2001200ac01500360054004802b1f6e0034001801305de113c38e8b610156231429985311112006418e806512f1006e001801300f6021c06f8359156207fc219401580563edc00280030026017c04e8099016a0d8c71e80d5014a020c182808100c6137c0338010801b000c006802b1f6e0054170871b00c6231453285bb01c2002429881b30a5a0c744b381250f35006648289510032255200ac01d00563edc00680030036113c5b08523002a0014276806b023500760158fb7001a000c00d844f16c20024293871d118a29943a280e11112032c486898f129e029c025401b826e0012006c00d000600fa006c00500360014015800d1f6e0d9c001801305de004438d8063118a2a4c4448a650b7603840048bc70a62007402a898f0033029c05b400d802601ec001862b00860324061825900e200c4083835b0ee6069408b4005800a004c177802b1f6e2e4c006805b003202ac2de8f7d01c22314465888914ca1ea4458889501ee173432389ed016e1e6c4218f2f05160fe400f807f06a20d3c4ff80cf135100660018084801b00ac7db800500060024006802106ce271c00c85bc8043008401c8008804300a4006c00900563edc0028003001a00f4227802700421c842de8beb118a232c2988533063a22543cd801f803e04944d0403d801a00241b3803980562e4c7db801305de1c6c03188c5111229943d485bb0a6214cc01e400d801200ac5c98fb7000a000c006844f0072009a006c02b17263edc002801112e600e400180150556003201cc4df008d00b6001801305de00bc0e489648053000c1704021800a000c22789510e4223144448a6517263edc002801305de16f403180f70c8e038405b401f9baa066200ec04d1219005e254852d00260bbc38d802102262de4462831f063a28fc53288311a461d0c220801d0f1221243e6871707420412002c0170352000c02e80051f6e2e4c01486e301a6007c02d81b50e3a02ac5b083b1063e0c7446288c30a7e02f44448a65029212e43ea402980ba00147db8003002e0b8403181a90e3623140168073063a29942dd853f119622545498b9300b10016097805d002e19240d486e3005a002400182e10e36231446588951062299451f801305de252c15a852d1a4634944ba80391b760c74263874300a611041938d75003a1e24002814f0b8621243e6802908d60102016c00311da25244b1802d12c9010620c804080e72e4c7db801305de1c6c03188c5111229943d485bb0a8214fc01e405d8006005c01fc2e112ba0d9c00480218e362314532852d00421d0a01ec0b701ee07b44cb89991db63d22010c4a90a5a004c177871b02262de446281f9088200f200bc12f005600fc009805f015e00845c98011002e25ca02dc99b132e)) (q (ReplayFast.packedGroup 2 0x34017844f05c6004c014871f118a299416c80050c0e026c79582ad08e6024401283630182045c0378b3901e6055c5d580a907ce0fa4332846100d90036006800b8002305400240018002002a006c00f000d002e0058143000900060008006801704dc003c007000a004c00580fd0c1e184c08080eb01ad) (q (ReplayFast.packedGroup 1 0x1430380030002002c171800f001a113c38f88c5147e2994004852d006e1d0a006c00b001a00ba007c00f001a000417e8004801f0004001800b000e) (ReplayFast.packedGroup 0 0x7f80b3000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438192 : (runProg 6 (evenMask 217) (s2438192,get4 s2438192 0) p2438192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h43 h58 h59 h61 h63 h64 h91 h100 h107 h122 h125 h127 h191
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have good : Claims4 f s2438192 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1091 70),(R u100 Z1847 100),(R Z2643 u113 113)⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3767,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R Z1292 u58 58),(R u71 Z2003 71),Z2770⟩,⟨⟨(R u7 Z700 7),Z4032,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u125 Z1458 125),(R Z2272 u107 107),Z2901⟩,⟨⟨Z889,Z4133,Z889,Z889⟩,Z1623,Z2436,Z3319⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3610,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1129 7),Z1883,Z2675⟩,⟨⟨Z566,Z3816,Z566,Z566⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u100 Z2049 100),Z2796⟩,⟨⟨Z745,(R (R Z4053 u43 43) u107 107),Z745,Z745⟩,Z1499,(R Z2324 u105 105),(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z937,Z4153,Z937,Z937⟩,(R u1 Z1647 1),Z2483,Z3376⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3651,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1178,(R u6 Z1924 6),Z2691⟩,⟨⟨Z609,Z3854,Z609,Z609⟩,(R Z1396 u27 27),Z2130,Z2819⟩,⟨⟨(R Z787 u72 72),Z4085,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1529,Z2348,Z3158⟩,⟨Z981,(R (R Z1717 u2 2) u36 36),Z2545,Z3425⟩⟩,⟨⟨⟨Z440,Z3727,Z440,Z440⟩,(R u57 Z1223 57),(R u7 Z1965 7),Z2730⟩,⟨⟨(R u6 Z653 6),Z3879,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1416,Z2235,(R Z2858 u127 127)⟩,⟨⟨Z854,Z4115,Z854,Z854⟩,(R u91 Z1566 91),Z2374,Z3301⟩,⟨(R Z1051 u69 69),(R u100 Z1778 100),(R (R Z2589 u113 113) u122 122),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3581,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1100 70),(R u100 Z1851 100),Z2648⟩,⟨⟨(R u91 Z506 91),Z3776,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1307,Z2013,Z2780⟩,⟨⟨(R u7 Z706 7),(R (R Z4038 u43 43) u107 107),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1483,Z2283,Z2908⟩,⟨⟨Z898,Z4138,Z898,Z898⟩,Z1627,Z2442,Z3325⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3615,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1144 71),(R Z1900 u69 69),(R u100 Z2679 100)⟩,⟨⟨Z576,Z3825,Z576,Z576⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R u57 Z2070 57),Z2802⟩,⟨⟨(R Z760 u8 8),Z4057,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1508,Z2333,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z951,Z4158,Z951,Z951⟩,(R u1 Z1658 1),Z2487,Z3384⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3670,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1187 u8 8),(R u70 Z1938 70),Z2700⟩,⟨⟨Z618,Z3861,Z618,Z618⟩,(R u91 Z1404 91),(R Z2140 u58 58),(R u63 Z2824 63)⟩,⟨⟨(R u1 Z800 1),Z4091,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1533,Z2357,(R (R Z3183 u58 58) u61 61)⟩,⟨Z998,Z1724,Z2557,Z3443⟩⟩,⟨⟨⟨Z450,Z3737,Z450,Z450⟩,(R u57 Z1235 57),(R u7 Z1974 7),Z2755⟩,⟨⟨(R u70 Z668 70),Z4018,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1420,(R (R Z2245 u36 36) u43 43),Z2863⟩,⟨⟨Z863,Z4119,Z863,Z863⟩,Z1590,(R u63 Z2385 63),Z3305⟩,⟨(R u6 Z1060 6),(R u100 Z1827 100),Z2594,Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3589,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u7 Z1113 7),Z1860,Z2654⟩,⟨⟨Z538,Z3786,Z538,Z538⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2034 u8 8) u36 36),Z2784⟩,⟨⟨(R u71 Z721 71),Z4042,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1488,(R Z2300 u61 61),(R u57 Z2926 57)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4143,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1634,(R Z2459 u64 64),Z3335⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3620,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),(R u6 Z1909 6),(R u100 Z2683 100)⟩,⟨⟨Z580,Z3829,Z580,Z580⟩,Z1388,(R u57 Z2083 57),Z2807⟩,⟨⟨Z771,Z4061,Z771,Z771⟩,Z1513,Z2337,(R Z3104 u122 122)⟩,⟨⟨Z964,Z4163,Z964,Z964⟩,(R u65 Z1679 65),(R u57 Z2497 57),Z3390⟩⟩,⟨⟨⟨Z424,Z3696,Z424,Z424⟩,Z1198,(R u70 Z1946 70),Z2713⟩,⟨⟨(R u6 Z635 6),Z3866,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1408 91),Z2154,Z2836⟩,⟨⟨(R u1 Z811 1),Z4095,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u63 Z1544 63),Z2361,Z3199⟩,⟨Z1003,(R u100 Z1731 100),(R Z2565 u58 58),Z3470⟩⟩,⟨⟨⟨Z457,Z3752,Z457,Z457⟩,Z1271,(R u71 Z1988 71),Z2760⟩,⟨⟨(R u70 Z676 70),Z4023,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1430,Z2262,(R Z2883 u64 64)⟩,⟨⟨Z873,(R (R Z4124 u43 43) u107 107),Z873,Z873⟩,(R Z1612 u64 64),(R u63 Z2396 63),Z3309⟩,⟨(R u6 Z1071 6),(R u100 Z1832 100),(R Z2616 u59 59),Z3531⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3602,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1122 7),(R Z1875 u5 5),Z2662⟩,⟨⟨Z556,Z3801,Z556,Z556⟩,(R u91 Z1353 91),(R u100 Z2042 100),Z2791⟩,⟨⟨(R u71 Z730 71),Z4046,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1493,(R u125 Z2312 125),Z3052⟩,⟨⟨(R u91 Z929 91),Z4148,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1638,Z2474,Z3353⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3641,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1163,(R u6 Z1918 6),(R u100 Z2687 100)⟩,⟨⟨Z599,Z3837,Z599,Z599⟩,Z1392,Z2122,Z2813⟩,⟨⟨Z778,Z4081,Z778,Z778⟩,Z1522,Z2342,(R u125 (R u121 Z3148 121) 125)⟩,⟨Z976,Z1701,(R u57 Z2505 57),Z3413⟩⟩,⟨⟨⟨Z431,Z3710,Z431,Z431⟩,Z1207,(R u70 Z1951 70),(R Z2724 u61 61)⟩,⟨⟨(R u6 Z647 6),Z3875,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1412,(R (R Z2167 u105 105) u122 122),Z2845⟩,⟨⟨(R u65 Z830 65),Z4099,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u91 Z1561 91),Z2368,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z1019,Z1746,Z2580,Z3491⟩⟩,⟨⟨⟨Z466,Z3759,Z466,Z466⟩,Z1277,(R u71 Z1997 71),Z2765⟩,⟨⟨Z686,Z4027,Z686,Z686⟩,Z1440,(R u100 Z2266 100),Z2888⟩,⟨⟨Z880,(R (R Z4128 u43 43) u107 107),Z880,Z880⟩,Z1617,Z2412,(R Z3313 u127 127)⟩,⟨(R u6 Z1077 6),(R u100 Z1839 100),Z2627,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3568,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1095 70),(R u100 Z1848 100),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R (R (R Z500 u3 3) u27 27) u43 43),Z3771,(R (R (R Z500 u3 3) u27 27) u43 43),(R (R (R Z500 u3 3) u27 27) u43 43)⟩,(R Z1293 u58 58),(R u71 Z2004 71),Z2771⟩,⟨⟨(R u7 Z701 7),Z4034,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1475 u89 89),Z2276,Z2902⟩,⟨⟨(R Z892 u66 66),Z4134,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1624,Z2437,Z3320⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3611,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1130 7),Z1886,(R u100 Z2676 100)⟩,⟨⟨Z569,Z3817,Z569,Z569⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),Z2051,Z2797⟩,⟨⟨Z751,Z4054,Z751,Z751⟩,Z1500,Z2329,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u91 Z939 91),Z4154,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u1 Z1650 1),Z2484,Z3378⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3661,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1181,(R u6 Z1925 6),(R u100 Z2692 100)⟩,⟨⟨Z610,Z3858,Z610,Z610⟩,(R Z1400 u27 27),Z2132,(R u63 Z2820 63)⟩,⟨⟨(R Z789 u72 72),Z4086,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1530,Z2351,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z982,(R u100 Z1720 100),Z2547,Z3427⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3729,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 Z1225 57),(R u7 Z1967 7),(R Z2749 u113 113)⟩,⟨⟨(R u70 Z661 70),Z3881,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1417,Z2236,Z2859⟩,⟨⟨Z856,Z4116,Z856,Z856⟩,(R u91 Z1572 91),Z2380,Z3302⟩,⟨(R Z1053 u69 69),Z1784,(R (R Z2591 u113 113) u122 122),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3582,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1102 70),Z1852,Z2649⟩,⟨⟨(R u91 Z512 91),Z3778,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1309,Z2019,Z2781⟩,⟨⟨(R u71 Z714 71),Z4039,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1485,Z2287,Z2909⟩,⟨⟨Z902,Z4140,Z902,Z902⟩,Z1628,Z2448,Z3328⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3616,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1146 71),(R Z1901 u69 69),Z2680⟩,⟨⟨Z577,Z3826,Z577,Z577⟩,Z1375,(R u57 Z2072 57),Z2803⟩,⟨⟨(R Z761 u8 8),Z4058,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1509,Z2334,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z953,Z4159,Z953,Z953⟩,(R u1 Z1659 1),(R u57 Z2490 57),Z3385⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3675,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1189 u8 8),(R u70 Z1940 70),Z2704⟩,⟨⟨(R Z627 u69 69),Z3862,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1405 91),(R Z2141 u58 58),Z2829⟩,⟨⟨(R u1 Z802 1),(R (R Z4092 u43 43) u107 107),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1534,Z2358,(R u125 Z3186 125)⟩,⟨Z999,Z1725,Z2560,Z3445⟩⟩,⟨⟨⟨Z451,Z3742,Z451,Z451⟩,(R Z1237 u27 27),(R u7 Z1976 7),Z2757⟩,⟨⟨(R u70 Z670 70),Z4019,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1421,(R (R Z2247 u36 36) u43 43),Z2865⟩,⟨⟨(R Z866 u2 2),Z4120,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1593,Z2386,Z3306⟩,⟨(R u6 Z1063 6),(R u100 Z1828 100),Z2595,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3591,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u7 Z1116 7),Z1866,Z2656⟩,⟨⟨Z540,Z3787,Z540,Z540⟩,(R (R Z1319 u89 89) u122 122),(R u100 Z2038 100),Z2785⟩,⟨⟨(R u71 Z723 71),Z4043,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1490,(R Z2301 u61 61),(R u57 Z2927 57)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4144,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1635,(R Z2460 u64 64),Z3337⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3632,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),(R u6 Z1912 6),Z2684⟩,⟨⟨Z586,Z3830,Z586,Z586⟩,Z1389,(R Z2086 u43 43),(R u63 Z2808 63)⟩,⟨⟨Z772,Z4077,Z772,Z772⟩,Z1518,Z2339,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z966,Z4165,Z966,Z966⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2499 57),Z3408⟩⟩,⟨⟨⟨Z425,Z3703,Z425,Z425⟩,Z1200,(R u70 Z1947 70),Z2719⟩,⟨⟨(R u6 Z638 6),Z3868,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1409 91),Z2161,Z2838⟩,⟨⟨Z814,Z4096,Z814,Z814⟩,(R u63 Z1549 63),Z2362,Z3200⟩,⟨Z1004,(R u100 Z1733 100),(R Z2566 u58 58),Z3472⟩⟩,⟨⟨⟨Z459,Z3756,Z459,Z459⟩,Z1272,(R u71 Z1991 71),Z2761⟩,⟨⟨(R u70 Z677 70),Z4024,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1431,(R u100 Z2263 100),(R Z2884 u64 64)⟩,⟨⟨Z875,(R (R Z4125 u43 43) u107 107),Z875,Z875⟩,(R Z1613 u64 64),(R u63 Z2398 63),Z3310⟩,⟨(R u6 Z1073 6),(R u100 Z1833 100),(R Z2618 u59 59),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3603,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1124 7),Z1879,Z2665⟩,⟨⟨Z557,Z3803,Z557,Z557⟩,(R u91 Z1354 91),(R u100 Z2043 100),Z2792⟩,⟨⟨(R u71 Z732 71),Z4049,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1494,(R u125 Z2316 125),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨Z931,Z4149,Z931,Z931⟩,Z1639,Z2475,Z3372⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3642,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1172,(R u6 Z1920 6),Z2688⟩,⟨⟨(R Z601 u5 5),Z3839,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1393,Z2124,(R u63 Z2814 63)⟩,⟨⟨Z781,Z4082,Z781,Z781⟩,Z1523,Z2343,(R u125 (R u121 Z3149 121) 125)⟩,⟨Z977,Z1710,(R u57 Z2506 57),Z3415⟩⟩,⟨⟨⟨Z433,Z3713,Z433,Z433⟩,(R Z1210 u72 72),Z1952,(R Z2725 u61 61)⟩,⟨⟨(R u6 Z648 6),Z3876,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1413,(R (R Z2168 u105 105) u122 122),(R Z2853 u127 127)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4100,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1562,Z2369,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z1022,(R (R (R Z1768 u3 3) u36 36) u43 43),Z2583,Z3495⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3760,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1281,(R u71 Z1999 71),Z2766⟩,⟨⟨(R u7 Z688 7),Z4028,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1450 u61 61),(R u100 Z2267 100),Z2889⟩,⟨⟨Z882,(R (R Z4129 u43 43) u107 107),Z882,Z882⟩,Z1618,(R (R Z2433 u107 107) u127 127),(R Z3314 u127 127)⟩,⟨Z1079,(R u100 Z1841 100),Z2639,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3569,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1097 70),(R u100 Z1849 100),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z501,Z3773,Z501,Z501⟩,(R Z1294 u58 58),Z2005,Z2776⟩,⟨⟨(R u7 Z703 7),Z4035,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1481,Z2278,Z2906⟩,⟨⟨(R Z894 u66 66),Z4136,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1625,Z2439,Z3321⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3613,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1139 71),Z1889,Z2677⟩,⟨⟨Z574,Z3823,Z574,Z574⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u100 Z2054 100),Z2800⟩,⟨⟨Z755,Z4055,Z755,Z755⟩,Z1502,Z2330,Z3095⟩,⟨⟨(R u91 Z942 91),Z4155,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u1 Z1653 1),Z2485,Z3380⟩⟩,⟨⟨⟨Z391,Z3663,Z391,Z391⟩,(R Z1184 u8 8),Z1926,(R u100 Z2693 100)⟩,⟨⟨Z612,Z3859,Z612,Z612⟩,(R u91 Z1402 91),Z2135,(R u63 Z2821 63)⟩,⟨⟨(R u1 Z795 1),Z4087,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1531,Z2355,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z986,(R u100 Z1721 100),Z2548,Z3437⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3733,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1226 57),(R u7 Z1968 7),Z2753⟩,⟨⟨(R u70 Z664 70),Z4015,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1418,Z2239,Z2860⟩,⟨⟨Z858,Z4117,Z858,Z858⟩,(R Z1584 u127 127),Z2381,Z3303⟩,⟨(R Z1054 u69 69),(R (R Z1798 u67 67) u107 107),(R (R Z2592 u113 113) u122 122),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3583,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1103 70),Z1857,Z2651⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3780,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1312,Z2025,Z2782⟩,⟨⟨(R u71 Z717 71),Z4040,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1486,(R Z2297 u61 61),Z2910⟩,⟨⟨Z905,Z4141,Z905,Z905⟩,Z1629,(R Z2456 u64 64),Z3331⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3617,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1148 71),(R Z1902 u69 69),(R u100 Z2681 100)⟩,⟨⟨Z578,Z3827,Z578,Z578⟩,Z1386,(R u57 Z2074 57),Z2804⟩,⟨⟨(R Z763 u8 8),Z4059,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1510,Z2335,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z956,Z4160,Z956,Z956⟩,(R u65 Z1670 65),(R u57 Z2493 57),Z3386⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3689,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1194,(R u70 Z1941 70),Z2707⟩,⟨⟨(R Z628 u69 69),Z3863,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1406 91),(R Z2142 u58 58),Z2833⟩,⟨⟨(R u1 Z804 1),Z4093,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u63 Z1538 63),Z2359,(R u125 Z3193 125)⟩,⟨Z1001,Z1727,(R Z2562 u58 58),Z3446⟩⟩,⟨⟨⟨Z453,Z3746,Z453,Z453⟩,Z1269,(R u7 Z1977 7),Z2758⟩,⟨⟨(R u70 Z673 70),Z4021,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1427,(R u100 Z2260 100),(R Z2880 u64 64)⟩,⟨⟨(R Z868 u2 2),Z4121,(R Z868 u2 2),(R Z868 u2 2)⟩,(R Z1609 u64 64),(R u63 Z2390 63),Z3307⟩,⟨(R u6 Z1065 6),(R u100 Z1830 100),Z2607,Z3522⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3593,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1118 7),Z1869,Z2658⟩,⟨⟨Z550,Z3789,Z550,Z550⟩,(R (R Z1320 u89 89) u122 122),Z2039,Z2786⟩,⟨⟨(R u71 Z726 71),Z4044,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1491,(R Z2302 u61 61),(R u57 Z2928 57)⟩,⟨⟨(R u91 Z926 91),Z4145,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1636,(R Z2461 u64 64),Z3339⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3633,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1155 71),(R u6 Z1914 6),(R u100 Z2685 100)⟩,⟨⟨Z590,Z3833,Z590,Z590⟩,Z1390,Z2117,(R u63 Z2811 63)⟩,⟨⟨Z775,Z4079,Z775,Z775⟩,Z1519,Z2340,(R u125 (R u121 Z3137 121) 125)⟩,⟨Z973,Z1693,(R u57 Z2502 57),Z3410⟩⟩,⟨⟨⟨Z427,Z3707,Z427,Z427⟩,Z1202,(R u70 Z1949 70),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z642 6),Z3873,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1410 91),(R (R Z2164 u105 105) u122 122),Z2839⟩,⟨⟨(R u65 Z821 65),Z4097,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u63 Z1550 63),Z2366,(R Z3210 u122 122)⟩,⟨Z1009,Z1736,(R Z2567 u58 58),Z3477⟩⟩,⟨⟨⟨Z460,Z3757,Z460,Z460⟩,Z1274,(R u71 Z1993 71),Z2762⟩,⟨⟨(R u70 Z679 70),Z4025,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1434,(R u100 Z2264 100),(R Z2885 u64 64)⟩,⟨⟨Z876,(R (R Z4126 u43 43) u107 107),Z876,Z876⟩,Z1615,(R Z2404 u43 43),(R Z3311 u127 127)⟩,⟨(R u6 Z1074 6),(R u100 Z1834 100),(R Z2619 u59 59),Z3546⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3606,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1126 7),Z1880,(R Z2668 u36 36)⟩,⟨⟨Z558,Z3805,Z558,Z558⟩,(R u91 Z1356 91),Z2045,Z2793⟩,⟨⟨Z735,Z4050,Z735,Z735⟩,Z1496,Z2317,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u91 Z933 91),Z4150,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1640,Z2476,Z3373⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3644,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1174,(R u6 Z1921 6),(R u100 Z2689 100)⟩,⟨⟨(R Z602 u5 5),Z3840,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1394,Z2126,(R u63 Z2815 63)⟩,⟨⟨Z784,Z4083,Z784,Z784⟩,Z1525,Z2345,(R u125 (R u121 Z3150 121) 125)⟩,⟨Z978,(R (R Z1715 u2 2) u36 36),Z2511,Z3417⟩⟩,⟨⟨⟨Z434,Z3715,Z434,Z434⟩,(R Z1212 u72 72),Z1958,(R Z2726 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3877,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1414,(R Z2169 u122 122),(R Z2854 u127 127)⟩,⟨⟨Z845,(R (R Z4113 u43 43) u107 107),Z845,Z845⟩,Z1563,Z2371,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R Z1025 u5 5),(R u100 Z1773 100),Z2586,Z3500⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3762,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1286,(R u71 Z2000 71),Z2767⟩,⟨⟨(R u7 Z694 7),Z4029,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1451 u61 61),Z2268,Z2890⟩,⟨⟨Z884,(R (R Z4130 u43 43) u107 107),Z884,Z884⟩,Z1619,(R (R Z2434 u107 107) u127 127),Z3317⟩,⟨(R u70 Z1086 70),(R u100 Z1842 100),(R (R Z2641 u113 113) u123 123),Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3570,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1099 70),(R u100 Z1850 100),Z2647⟩,⟨⟨(R u91 Z503 91),Z3775,(R u91 Z503 91),(R u91 Z503 91)⟩,(R Z1295 u58 58),Z2011,Z2777⟩,⟨⟨(R u7 Z704 7),Z4037,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1482,Z2280,Z2907⟩,⟨⟨(R Z896 u66 66),Z4137,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1626,Z2440,Z3323⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3614,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1142 71),Z1890,Z2678⟩,⟨⟨Z575,Z3824,Z575,Z575⟩,(R (R u91 Z1373 91) u123 123),(R Z2061 u72 72),Z2801⟩,⟨⟨Z758,Z4056,Z758,Z758⟩,Z1505,Z2332,Z3096⟩,⟨⟨(R Z947 u67 67),Z4156,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u1 Z1655 1),Z2486,Z3382⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3666,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1186 u8 8),(R u70 Z1935 70),Z2695⟩,⟨⟨Z613,Z3860,Z613,Z613⟩,(R u91 Z1403 91),(R Z2138 u58 58),(R u63 Z2823 63)⟩,⟨⟨(R u1 Z798 1),Z4088,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1532,Z2356,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z990,(R u100 Z1722 100),Z2551,Z3441⟩⟩,⟨⟨⟨Z448,Z3735,Z448,Z448⟩,(R u57 Z1234 57),(R u7 Z1973 7),Z2754⟩,⟨⟨(R u70 Z667 70),Z4016,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1419,Z2242,Z2862⟩,⟨⟨Z860,Z4118,Z860,Z860⟩,Z1587,Z2382,Z3304⟩,⟨Z1057,(R u100 Z1826 100),(R Z2593 u122 122),Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3585,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1105,Z1858,Z2652⟩,⟨⟨Z527,Z3784,Z527,Z527⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2033 u8 8) u36 36),Z2783⟩,⟨⟨(R u71 Z720 71),Z4041,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1487,(R Z2299 u61 61),Z2911⟩,⟨⟨Z911,Z4142,Z911,Z911⟩,Z1632,(R Z2458 u64 64),Z3333⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3619,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1150 71),Z1905,Z2682⟩,⟨⟨Z579,Z3828,Z579,Z579⟩,Z1387,(R u57 Z2081 57),Z2806⟩,⟨⟨Z768,Z4060,Z768,Z768⟩,Z1512,Z2336,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z962,Z4162,Z962,Z962⟩,(R u65 Z1673 65),(R u57 Z2496 57),Z3388⟩⟩,⟨⟨⟨Z421,Z3690,Z421,Z421⟩,Z1196,(R u70 Z1944 70),Z2712⟩,⟨⟨Z633,Z3864,Z633,Z633⟩,(R u91 Z1407 91),(R Z2143 u58 58),Z2835⟩,⟨⟨(R u1 Z806 1),Z4094,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u63 Z1543 63),Z2360,(R u125 Z3194 125)⟩,⟨Z1002,(R u100 Z1730 100),(R Z2563 u58 58),Z3469⟩⟩,⟨⟨⟨Z454,Z3749,Z454,Z454⟩,Z1270,(R u7 Z1978 7),Z2759⟩,⟨⟨(R u70 Z674 70),(R (R Z4022 u43 43) u107 107),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1428,Z2261,(R Z2881 u64 64)⟩,⟨⟨Z872,(R (R Z4123 u43 43) u107 107),Z872,Z872⟩,(R Z1610 u64 64),(R u63 Z2392 63),Z3308⟩,⟨(R u6 Z1067 6),(R u100 Z1831 100),(R Z2615 u59 59),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3596,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1120 7),(R Z1874 u5 5),Z2660⟩,⟨⟨Z554,Z3799,Z554,Z554⟩,(R Z1321 u122 122),Z2040,Z2790⟩,⟨⟨(R u71 Z729 71),Z4045,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1492,(R u125 Z2305 125),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z928,Z4147,Z928,Z928⟩,Z1637,Z2462,Z3341⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3635,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1156 71),(R u6 Z1915 6),Z2686⟩,⟨⟨Z596,Z3835,Z596,Z596⟩,Z1391,Z2121,Z2812⟩,⟨⟨Z777,(R (R Z4080 u43 43) u107 107),Z777,Z777⟩,Z1520,Z2341,(R u125 (R u121 Z3138 121) 125)⟩,⟨Z974,Z1698,(R u57 Z2503 57),Z3412⟩⟩,⟨⟨⟨Z428,Z3708,Z428,Z428⟩,Z1204,(R u70 Z1950 70),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z644 6),Z3874,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1411 91),(R (R Z2166 u105 105) u122 122),Z2844⟩,⟨⟨(R u65 Z824 65),Z4098,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1555 u27 27),Z2367,(R u63 Z3231 63)⟩,⟨Z1013,(R Z1744 u66 66),Z2579,Z3483⟩⟩,⟨⟨⟨Z463,Z3758,Z463,Z463⟩,Z1275,(R u71 Z1994 71),Z2764⟩,⟨⟨Z682,Z4026,Z682,Z682⟩,Z1439,Z2265,Z2887⟩,⟨⟨Z878,(R (R Z4127 u43 43) u107 107),Z878,Z878⟩,Z1616,Z2410,(R Z3312 u127 127)⟩,⟨(R u6 Z1076 6),(R u100 Z1837 100),(R Z2620 u59 59),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3608,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1127 7),Z1881,Z2674⟩,⟨⟨Z560,Z3806,Z560,Z560⟩,(R u91 Z1365 91),(R u100 Z2048 100),Z2794⟩,⟨⟨Z739,Z4052,Z739,Z739⟩,Z1497,(R u125 Z2318 125),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u91 Z935 91),Z4151,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u1 Z1644 1),Z2482,Z3375⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3645,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1176,(R u6 Z1923 6),(R u100 Z2690 100)⟩,⟨⟨Z607,Z3841,Z607,Z607⟩,Z1395,Z2128,(R u63 Z2817 63)⟩,⟨⟨(R Z786 u72 72),Z4084,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1526,Z2346,(R (R u125 Z3155 125) u127 127)⟩,⟨Z980,(R (R Z1716 u2 2) u36 36),Z2541,Z3424⟩⟩,⟨⟨⟨Z437,Z3725,Z437,Z437⟩,(R Z1213 u72 72),(R u7 Z1962 7),(R u125 Z2728 125)⟩,⟨⟨(R u6 Z651 6),Z3878,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1415,Z2223,(R Z2856 u127 127)⟩,⟨⟨Z847,Z4114,Z847,Z847⟩,(R u91 Z1565 91),Z2372,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨(R Z1027 u5 5),(R u100 Z1775 100),(R (R Z2588 u113 113) u122 122),Z3501⟩⟩,⟨⟨⟨Z474,Z3763,Z474,Z474⟩,(R Z1291 u58 58),(R u71 Z2002 71),Z2768⟩,⟨⟨(R u7 Z695 7),Z4030,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1453 u61 61),(R u100 Z2269 100),Z2900⟩,⟨⟨Z886,Z4132,Z886,Z886⟩,Z1620,Z2435,Z3318⟩,⟨(R u70 Z1089 70),(R u100 Z1846 100),(R (R Z2642 u113 113) u123 123),Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438192 ok2438192)
