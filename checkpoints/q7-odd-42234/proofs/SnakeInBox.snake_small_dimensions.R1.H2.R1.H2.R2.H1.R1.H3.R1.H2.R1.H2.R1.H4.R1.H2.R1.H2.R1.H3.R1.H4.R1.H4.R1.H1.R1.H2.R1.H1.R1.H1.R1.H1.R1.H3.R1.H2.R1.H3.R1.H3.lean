import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2458390 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195149) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 138553901154406) (lf 55528894308389) (lf 55528894308389)) (lf 4026925088) (lf 139103053717661)) (node (node (lf 1302663) (lf 11274616837) (lf 1302663) (lf 1302663)) (lf 101716705222821) (lf 44535120437257) (lf 7181475939)) (node (node (lf 84022336846697872777953286) (lf 11275477032) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 26941189365801) (lf 14027448519) (lf 128108474212521)) (node (node (lf 10805813403) (lf 16644472884) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 123709622509769) (lf 17248919785))) (node (node (node (lf 1089541) (lf 3277079) (lf 1089541) (lf 1089541)) (lf 8412526040113556504708) (lf 55531042021443) (lf 52232909938767)) (node (node (lf 1204243) (lf 15033171973) (lf 1204243) (lf 1204243)) (lf 10994736874783114616866) (lf 119311039013061) (lf 468429893160960036)) (node (node (lf 7896026205551422750854) (lf 15033573472) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3959840787) (lf 15101206733) (lf 495454789460115498)) (node (node (lf 6375596059) (lf 119859250413626) (lf 6375596059) (lf 6375596059)) (lf 33539064504349) (lf 9150593986187843240136) (lf 679987))) (node (node (node (lf 1368199) (lf 3178801) (lf 1368199) (lf 1368199)) (lf 100617059377319) (lf 125908377247941) (lf 1004422578034032798)) (node (node (lf 46730922074131) (lf 10201653272) (lf 46730922074131) (lf 46730922074131)) (lf 7315365933) (lf 12175328513094859710530) (lf 495453140528185382)) (node (node (lf 6789122479188201341064) (lf 116558433779736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101167217803412) (lf 46734747664404) (lf 130307900350637)) (node (node (lf 53328528793625) (lf 117661971955796) (lf 53328528793625) (lf 53328528793625)) (lf 139100905971885) (lf 999920078253801626) (lf 1925307))) (node (node (node (lf 1417349) (lf 3277149) (lf 1417349) (lf 1417349)) (lf 26940786647049) (lf 98531217785703672605851654) (lf 141302345490641)) (node (node (lf 99516339658901) (lf 14630838362) (lf 99516339658901) (lf 99516339658901)) (lf 7449485359) (lf 13758980293) (lf 57731139051561)) (node (node (lf 120407060603027) (lf 123156577386536) (lf 120407060603027) (lf 120407060603027)) (lf 104465886920854) (lf 47834259308566) (lf 7449927727)) (node (node (lf 2885984291) (lf 125358956118106) (lf 2885984291) (lf 2885984291)) (lf 516127) (lf 68725718556749) (lf 141304224522429)))) (node (node (node (node (lf 548899) (lf 3326221) (lf 548899) (lf 548899)) (lf 95119098552483) (lf 6644342851) (lf 9298167940976811278492)) (node (node (lf 1695903) (lf 12214255621) (lf 1695903) (lf 1695903)) (lf 8560118009301034123428) (lf 360328107062231048) (lf 6913024067)) (node (node (lf 118207768879251) (lf 12215001142) (lf 118207768879251) (lf 118207768879251)) (lf 11879702701) (lf 14966972619) (lf 136904835670185)) (node (node (lf 10805813397) (lf 116560447045686) (lf 10805813397) (lf 10805813397)) (lf 279256166205636650) (lf 119311441666201) (lf 17248886993))) (node (node (node (lf 565253) (lf 3277083) (lf 565253) (lf 565253)) (lf 56627600613411) (lf 55531042086981) (lf 6376087583)) (node (node (lf 5570207763) (lf 15435874309) (lf 5570207763) (lf 5570207763)) (lf 837765199746654370) (lf 7969930299079227113608) (lf 128108474179749)) (node (node (lf 17593863946260) (lf 15436226662) (lf 17593863946260) (lf 17593863946260)) (lf 29140480991253) (lf 6107603027) (lf 59930565189709)) (node (node (lf 10805829783) (lf 128655343566906) (lf 10805829783) (lf 10805829783)) (lf 4094074925) (lf 9150593986187708924056) (lf 141303956054201))) (node (node (node (lf 110512261243017) (lf 3277107) (lf 110512261243017) (lf 110512261243017)) (lf 127005338427555) (lf 8412670172895966150788) (lf 53332555735073)) (node (node (lf 46732801155093) (lf 12080701492) (lf 46732801155093) (lf 46732801155093)) (lf 12684992683) (lf 1679437) (lf 128108608413863)) (node (node (lf 7969822190145161576584) (lf 125354526933016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34088551858214) (lf 121510599237781) (lf 16980484301)) (node (node (lf 6509830169) (lf 126458065109076) (lf 6509830169) (lf 6509830169)) (lf 1135011022429913244) (lf 68725987057755) (lf 68726792364093))) (node (node (node (lf 1679533) (lf 3342701) (lf 1679533) (lf 1679533)) (lf 468396903785332744) (lf 127008023060679) (lf 123709890961569)) (node (node (lf 6641530511650192507012) (lf 15301927012) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7449468967) (lf 15906513101) (lf 128108608659625)) (node (node (lf 981871590655615122) (lf 16644374568) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107875993) (lf 122610110881943) (lf 16040911055)) (node (node (lf 3422904355) (lf 138553095848026) (lf 3422904355) (lf 3422904355)) (lf 105015911309487) (lf 123709890977997) (lf 17249050849)))) (node (node (node (node (lf 1597573) (lf 3260687) (lf 1597573) (lf 1597573)) (lf 125905692565667) (lf 3615931174303144902723) (lf 53332690034775)) (node (node (lf 139273) (lf 13422362629) (lf 139273) (lf 139273)) (lf 8560118009301034107016) (lf 114912455614661) (lf 1876069)) (node (node (lf 100615985488019) (lf 13422960712) (lf 100615985488019) (lf 100615985488019)) (lf 3691421747) (lf 16040845519) (lf 61030211084331)) (node (node (lf 14832345237) (lf 125356540198966) (lf 14832345237) (lf 14832345237)) (lf 279255615845777434) (lf 123709622493337) (lf 1153052362330144976))) (node (node (node (lf 1613957) (lf 3309861) (lf 1613957) (lf 1613957)) (lf 56628003266595) (lf 117111478853827) (lf 123710025195727)) (node (node (lf 5570256915) (lf 2031621) (lf 5570256915) (lf 5570256915)) (lf 1417261) (lf 8560262142083443753096) (lf 127558718357668)) (node (node (lf 101715094462613) (lf 2031761) (lf 101715094462613) (lf 101715094462613)) (lf 270245118056103956) (lf 5839151171) (lf 68726792429645)) (node (node (lf 12819095707) (lf 117661166649416) (lf 12819095707) (lf 12819095707)) (lf 8389107741) (lf 51133398212635) (lf 140754200232120))) (node (node (node (lf 237585) (lf 3342661) (lf 237585) (lf 237585)) (lf 8486285992611741450374) (lf 47833655337027) (lf 53332622835744)) (node (node (lf 83418980840616371454885892) (lf 12483354682) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12684992677) (lf 7315497035) (lf 1071984270166769830)) (node (node (lf 50031738740763) (lf 138548666662936) (lf 50031738740763) (lf 50031738740763)) (lf 105015777091751) (lf 120960776315028) (lf 9298226494919463764140)) (node (node (lf 123705863954585) (lf 119861129461846) (lf 123705863954585) (lf 123705863954585)) (lf 4228341815) (lf 51133398294557) (lf 68726725247036))) (node (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (lf 92919941079177) (lf 127008023109831) (lf 123709622460577)) (node (node (lf 17044108140563) (lf 15704580202) (lf 17044108140563) (lf 17044108140563)) (lf 16040468655) (lf 8707854109071898132676) (lf 136904835915977)) (node (node (lf 6241361947) (lf 109963242962996) (lf 6241361947) (lf 6241361947)) (lf 136901614280873) (lf 122060287959190) (lf 16040960209)) (node (node (lf 11476983971) (lf 16644833376) (lf 11476983971) (lf 11476983971)) (lf 105015844126878) (lf 139103053766869) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 3277077) (lf 1335443) (lf 1335443)) (lf 125906229469349) (lf 111063963566275) (lf 6510338135)) (node (node (lf 1187977) (lf 14362001413) (lf 1187977) (lf 1187977)) (lf 58827831877675) (lf 119311039013063) (lf 57731139018789)) (node (node (lf 6715326495144419672198) (lf 14362484822) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959873587) (lf 12396576851988690042896) (lf 58830516477995)) (node (node (lf 2214846491) (lf 138550679928886) (lf 2214846491) (lf 2214846491)) (lf 4094124077) (lf 136904298930377) (lf 1153052362061512880))) (node (node (node (lf 319495) (lf 3162411) (lf 319495) (lf 319495)) (lf 88859811084653856798556166) (lf 125908377182403) (lf 122610245099727)) (node (node (lf 10403111059) (lf 1187847) (lf 10403111059) (lf 10403111059)) (lf 4094042157) (lf 50033081278531) (lf 495453140528414790)) (node (node (lf 101715094446217) (lf 98966247473176) (lf 101715094446217) (lf 101715094446217)) (lf 101716973625493) (lf 1744981) (lf 15906726117)) (node (node (lf 14966841503) (lf 126457259802696) (lf 14966841503) (lf 14966841503)) (lf 103916399665309) (lf 423388948615217178) (lf 2072811))) (node (node (node (lf 1286289) (lf 3244363) (lf 1286289) (lf 1286289)) (lf 26940786663461) (lf 56630687899719) (lf 141302345490653)) (node (node (lf 117108257235091) (lf 14228185172) (lf 117108257235091) (lf 117108257235091)) (lf 1433647) (lf 6241755205) (lf 1908841)) (node (node (lf 87421711769747) (lf 109962437656616) (lf 87421711769747) (lf 87421711769747)) (lf 104465954168998) (lf 1761367) (lf 61030076833839)) (node (node (lf 1008894837821472912) (lf 128657222615126) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4228309039) (lf 68725987057749) (lf 16980484317))) (node (node (node (lf 9961593105864873607174) (lf 1089553) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 128104984289447) (lf 1646665) (lf 9445746397716005126304)) (node (node (lf 47830836387863) (lf 16912539772) (lf 47830836387863) (lf 47830836387863)) (lf 12819226791) (lf 6376005711) (lf 15638241481)) (node (node (lf 4093878293) (lf 123157382692916) (lf 4093878293) (lf 4093878293)) (lf 1116994424628740264) (lf 123709622509781) (lf 16040927409)) (node (node (lf 55528088969251) (lf 16644866148) (lf 55528088969251) (lf 55528088969251)) (lf 4161241136) (lf 123709890928797) (lf 3260675))))) (node (node (node (node (node (lf 286725) (lf 3244301) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 16644915306) (lf 55528894341157) (lf 55528894341157)) (lf 1597507) (lf 9298167940976811344076)) (node (node (lf 1433735) (lf 11275378728) (lf 1433735) (lf 1433735)) (lf 101716705222793) (lf 57729259970569) (lf 6778806339)) (node (node (lf 84023517438318590189256710) (lf 12080021521) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3288719401) (lf 14966989007) (lf 16712016073)) (node (node (lf 10537361557) (lf 138550545711156) (lf 10537361557) (lf 10537361557)) (lf 33539064487963) (lf 136904298930391) (lf 15906709713))) (node (node (node (lf 73733) (lf 3162395) (lf 73733) (lf 73733)) (lf 8412526040113757855876) (lf 46734412161093) (lf 6376087639)) (node (node (lf 1543675923) (lf 15033475168) (lf 1543675923) (lf 1543675923)) (lf 102815948431523) (lf 128107132035269) (lf 486444291670442020)) (node (node (lf 1253401) (lf 15301640209) (lf 1253401) (lf 1253401)) (lf 92484965266054652776169490) (lf 15101206729) (lf 1071986469458493610)) (node (node (lf 6375858207) (lf 123157785346106) (lf 6375858207) (lf 6375858207)) (lf 68723570860085) (lf 8265118743802991411352) (lf 6577340466))) (node (node (node (lf 1630343) (lf 3211569) (lf 1630343) (lf 1630343)) (lf 127005338443943) (lf 7822338331541218279556) (lf 1843297)) (node (node (lf 46732801122323) (lf 11274616839) (lf 46732801122323) (lf 46732801122323)) (lf 3984766962290204688420) (lf 981897982156300482) (lf 495452590436827174)) (node (node (lf 7969714099905612644488) (lf 117657945423896) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366241058964) (lf 414377900465750036) (lf 16980484325)) (node (node (lf 6509830175) (lf 119860995244116) (lf 6509830175) (lf 6509830175)) (lf 139100905971869) (lf 1810525) (lf 1794235))) (node (node (node (lf 1679493) (lf 3342685) (lf 1679493) (lf 1679493)) (lf 57727649128485) (lf 127007083520195) (lf 123710025113761)) (node (node (lf 117108525703317) (lf 15033171975) (lf 117108525703317) (lf 117108525703317)) (lf 3154468903) (lf 14832738507) (lf 15638257893)) (node (node (lf 102815008776339) (lf 125355600674856) (lf 102815008776339) (lf 102815008776339)) (lf 101717107974313) (lf 51682885550102) (lf 16040943847)) (node (node (lf 6644080675) (lf 126458467762266) (lf 6644080675) (lf 6644080675)) (lf 4228341815) (lf 68725718556701) (lf 1153060608667254972)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517145063587) (lf 5033746499) (lf 9298154428528259072156)) (node (node (lf 1695919) (lf 12214902838) (lf 1695919) (lf 1695919)) (lf 8560081976655523119240) (lf 468414498119122952) (lf 6913024035)) (node (node (lf 100615985504407) (lf 12482723857) (lf 100615985504407) (lf 100615985504407)) (lf 11879702697) (lf 16040714443) (lf 9150634525732254580904)) (node (node (lf 12684894365) (lf 117659958689846) (lf 12684894365) (lf 12684894365)) (lf 279256166205636634) (lf 136903762043033) (lf 17248886961))) (node (node (node (lf 1122437) (lf 3277089) (lf 1122437) (lf 1122437)) (lf 30239724216359) (lf 97926090784102505085681668) (lf 6376054863)) (node (node (lf 1812127763) (lf 15436128358) (lf 1812127763) (lf 1812127763)) (lf 1053937981860438178) (lf 8560226109437932765320) (lf 130307497435301)) (node (node (lf 13745371906056) (lf 15704342545) (lf 13745371906056) (lf 13745371906056)) (lf 32988906012708) (lf 5704933443) (lf 59930565189677)) (node (node (lf 12819112095) (lf 16644522042) (lf 12819112095) (lf 12819112095)) (lf 4094074909) (lf 1794139) (lf 136904835801273))) (node (node (node (lf 6198790635083801870468) (lf 3350935) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005875298467) (lf 8412670172896167501956) (lf 53332622934096)) (node (node (lf 46732801187861) (lf 12214255623) (lf 46732801187861) (lf 46732801187861)) (lf 11879686309) (lf 5436448843) (lf 131407143297191)) (node (node (lf 7969822190145161560200) (lf 126454038577176) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34088551858198) (lf 119311307415701) (lf 16980484269)) (node (node (lf 87046200935750735069642768) (lf 128657088397396) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1135011022429847708) (lf 53332555816989) (lf 8389492828))) (node (node (node (lf 918828892453732484) (lf 3285391) (lf 918828892453732484) (lf 918828892453732484)) (lf 468400752277356552) (lf 118211393151171) (lf 141302345474257)) (node (node (lf 7822122132367603810436) (lf 15435874311) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879702699) (lf 14832738501) (lf 16712016103)) (node (node (lf 1286173) (lf 138549740404776) (lf 1286173) (lf 1286173)) (lf 136901614297257) (lf 119311441649815) (lf 16040911023)) (node (node (lf 6644129827) (lf 125359358771296) (lf 6644129827) (lf 6644129827)) (lf 105015911309471) (lf 139103322218715) (lf 17249018081)))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 1204359) (lf 1204359)) (lf 125906229436579) (lf 13356277955) (lf 6510338139)) (node (node (lf 270353) (lf 13422862408) (lf 270353) (lf 270353)) (lf 1400875) (lf 119310502125765) (lf 59930162520133)) (node (node (lf 118208171532435) (lf 14227767313) (lf 118208171532435) (lf 118208171532435)) (lf 3959857203) (lf 1712209) (lf 59930565173323)) (node (node (lf 14832607389) (lf 126456051843126) (lf 14832607389) (lf 14832607389)) (lf 855787295844155546) (lf 136903762026697) (lf 1153052362330144944))) (node (node (node (lf 1105927) (lf 3162407) (lf 1105927) (lf 1105927)) (lf 56628540137507) (lf 125907571876035) (lf 123710025195679)) (node (node (lf 3025491222364862709779) (lf 2031749) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3020251173) (lf 1663051) (lf 129757741613220)) (node (node (lf 119307280507029) (lf 16912449553) (lf 119307280507029) (lf 119307280507029)) (lf 32988905898004) (lf 5839151123) (lf 68726792429613)) (node (node (lf 14966579355) (lf 119860189937736) (lf 14966579355) (lf 14966579355)) (lf 68723570810925) (lf 50033349713947) (lf 136904768684216))) (node (node (node (lf 368657) (lf 3162439) (lf 368657) (lf 368657)) (lf 8486322024707362447494) (lf 56629748359235) (lf 53332488618016)) (node (node (lf 83418980840616371656237060) (lf 13422362631) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 15906218149) (lf 5436448837) (lf 127558852591782)) (node (node (lf 50031738707987) (lf 98967321215016) (lf 50031738707987) (lf 50031738707987)) (lf 105015777091735) (lf 118761551593620) (lf 1957999)) (node (node (lf 123705863938201) (lf 123159664394326) (lf 123705863938201) (lf 123705863938201)) (lf 4228341807) (lf 68725718605901) (lf 68726725247036))) (node (node (node (lf 385055) (lf 1105925) (lf 385055) (lf 385055)) (lf 128104447402149) (lf 7896134315035445444742) (lf 9445746397716005191888)) (node (node (lf 30238247673875) (lf 2031623) (lf 30238247673875) (lf 30238247673875)) (lf 11745452199) (lf 1695823) (lf 136904835915945)) (node (node (lf 2214830101) (lf 116560312827956) (lf 2214830101) (lf 2214830101)) (lf 136901614280857) (lf 118761685827734) (lf 16040960177)) (node (node (lf 93469629776035) (lf 138553498501216) (lf 93469629776035) (lf 93469629776035)) (lf 105015575691422) (lf 121510733455517) (lf 3195139)))) (node (node (node (node (lf 1597587) (lf 3293461) (lf 1597587) (lf 1597587)) (lf 125906229502117) (lf 1613893) (lf 53332690001951)) (node (node (lf 1319057) (lf 14362386518) (lf 1319057) (lf 1319057)) (lf 58827831894059) (lf 114912455614601) (lf 59930162274341)) (node (node (lf 7895918115861830975622) (lf 14630469649) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3691405347) (lf 12396644407632502292496) (lf 495455339820105802)) (node (node (lf 2214846487) (lf 109963645616186) (lf 2214846487) (lf 2214846487)) (lf 4094124061) (lf 123709622395033) (lf 1153051262549885104))) (node (node (node (lf 581639) (lf 3244331) (lf 581639) (lf 581639)) (lf 96218610196643) (lf 117111747322053) (lf 122610245099679)) (node (node (lf 84672462880915) (lf 1105937) (lf 84672462880915) (lf 84672462880915)) (lf 7315267629) (lf 58829979639883) (lf 495453140528414758)) (node (node (lf 119309428007061) (lf 100065759117336) (lf 119309428007061) (lf 119309428007061)) (lf 103915996881045) (lf 51132995624981) (lf 16980484331)) (node (node (lf 8191210140627843104918) (lf 128656283091016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021045) (lf 414381199000682522) (lf 2072795))) (node (node (node (lf 1417361) (lf 3178833) (lf 1417361) (lf 1417361)) (lf 57727112241189) (lf 56630151012419) (lf 123710025179345)) (node (node (lf 99516339626131) (lf 14362001415) (lf 99516339626131) (lf 99516339626131)) (lf 3288719403) (lf 7315497029) (lf 57731273498697)) (node (node (lf 102815008792731) (lf 116559507521576) (lf 102815008792731) (lf 102815008792731)) (lf 104465954168982) (lf 51682885648454) (lf 7449960527)) (node (node (lf 1008894837687255184) (lf 16644751446) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4228309023) (lf 53332555767837) (lf 16980484285))) (node (node (node (lf 1302673) (lf 1187973) (lf 1302673) (lf 1302673)) (lf 101716168335497) (lf 44535120453701) (lf 9445746397715736690848)) (node (node (lf 47832447000599) (lf 10200743953) (lf 47832447000599) (lf 47832447000599)) (lf 16040452263) (lf 5302214727) (lf 15638241449)) (node (node (lf 6241361941) (lf 125356405981236) (lf 6241361941) (lf 6241361941)) (lf 9150418326558640242840) (lf 119311441764553) (lf 17248936145)) (node (node (lf 55528894275619) (lf 138553766936676) (lf 55528894275619) (lf 55528894275619)) (lf 4161241120) (lf 139103322218701) (lf 3326211))))) (node (node (node (node (node (lf 286739) (lf 3260685) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 138554169589866) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4765294659) (lf 8265136760400524181660)) (node (node (lf 1695879) (lf 12080021509) (lf 1695879) (lf 1695879)) (lf 128105521225897) (lf 57729796874249) (lf 6778806307)) (node (node (lf 87421443301523) (lf 12080783412) (lf 87421443301523) (lf 87421443301523)) (lf 3288703017) (lf 16040730831) (lf 16712016041)) (node (node (lf 12684861595) (lf 102266795671606) (lf 12684861595) (lf 12684861595)) (lf 33539064422427) (lf 123709622509721) (lf 17248919761))) (node (node (node (lf 172037) (lf 3195163) (lf 172037) (lf 172037)) (lf 1368103) (lf 55530505183301) (lf 52232909938719)) (node (node (lf 1812111379) (lf 15301640197) (lf 1812111379) (lf 1812111379)) (lf 102816082649251) (lf 128107668906181) (lf 486445941139210276)) (node (node (lf 18143619768341) (lf 15302008932) (lf 18143619768341) (lf 18143619768341)) (lf 1482805) (lf 8265082710607389065360) (lf 1941613)) (node (node (lf 3468267126628559306774) (lf 125356808634426) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 68723570860077) (lf 9150562459341049888920) (lf 141303956185305))) (node (node (node (lf 40134926082057) (lf 3309873) (lf 40134926082057) (lf 40134926082057)) (lf 127005875314855) (lf 8412634141899923931268) (lf 53332690051105)) (node (node (lf 29139004497941) (lf 11275395112) (lf 29139004497941) (lf 29139004497941)) (lf 11879686315) (lf 1053955576194228418) (lf 131407277777095)) (node (node (lf 7969822190145161576596) (lf 119856968712216) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163456660) (lf 50583239688212) (lf 15906676941)) (node (node (lf 2214830105) (lf 123159530176596) (lf 2214830105) (lf 2214830105)) (lf 851282596235411612) (lf 53332555817045) (lf 138554170359994))) (node (node (node (lf 1417373) (lf 3318163) (lf 1417373) (lf 1417373)) (lf 57727649128457) (lf 118211393167559) (lf 123709890961617)) (node (node (lf 117110136316053) (lf 15033491552) (lf 117110136316053) (lf 117110136316053)) (lf 4228243499) (lf 14027432133) (lf 136904835916005)) (node (node (lf 120407194820755) (lf 126455112319016) (lf 120407194820755) (lf 120407194820755)) (lf 101717107974297) (lf 423386199232135190) (lf 16040943823)) (node (node (lf 2886000675) (lf 128657491050586) (lf 2886000675) (lf 2886000675)) (lf 4228341791) (lf 105180088500219139439820828) (lf 17249050873)))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 1204357) (lf 1204357)) (lf 125905424130211) (lf 6644359235) (lf 9298167940976408625308)) (node (node (lf 927837191354318982) (lf 12482723845) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560118005452542083208) (lf 468418346611163144) (lf 7181459523)) (node (node (lf 118208171548823) (lf 12483436602) (lf 118208171548823) (lf 118208171548823)) (lf 11879686313) (lf 14966972615) (lf 1925227)) (node (node (lf 14832378013) (lf 119858981978166) (lf 14832378013) (lf 14832378013)) (lf 279256166205571098) (lf 123709622493385) (lf 15638077617))) (node (node (node (lf 1220741) (lf 3178789) (lf 1220741) (lf 1220741)) (lf 56628003282983) (lf 97926681079912863791333380) (lf 6376054815)) (node (node (lf 5570224147) (lf 15704342533) (lf 5570224147) (lf 5570224147)) (lf 1053944579064430763) (lf 8560262138234951729288) (lf 129757943210180)) (node (node (lf 17593863946248) (lf 15704662122) (lf 17593863946248) (lf 17593863946248)) (lf 32988906012692) (lf 5704933395) (lf 68726792478797)) (node (node (lf 14966595743) (lf 138550948364346) (lf 14966595743) (lf 14966595743)) (lf 8389107765) (lf 51133398278219) (lf 140754200363224))) (node (node (node (lf 7379382255801213173892) (lf 3178821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 127005875364007) (lf 1630279) (lf 53332622934048)) (node (node (lf 83417800140907063963435012) (lf 12214919222) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12685025453) (lf 5167996997) (lf 130857454854342)) (node (node (lf 1269787) (lf 128653061865496) (lf 1269787) (lf 1269787)) (lf 30239925518358) (lf 121510330671253) (lf 139104127590605)) (node (node (lf 88521357631641) (lf 16644735060) (lf 88521357631641) (lf 88521357631641)) (lf 1135011022027194524) (lf 51133398294605) (lf 8389492796))) (node (node (node (lf 253969) (lf 3252619) (lf 253969) (lf 253969)) (lf 97318121824421) (lf 127007486173379) (lf 141302345474209)) (node (node (lf 7822230220957683957892) (lf 15436144742) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879702695) (lf 15906480325) (lf 15638257865)) (node (node (lf 2214830107) (lf 100067638165556) (lf 2214830107) (lf 2214830107)) (lf 136901614297241) (lf 122609976533143) (lf 1076488969238724782)) (node (node (lf 11208532131) (lf 126458870415456) (lf 11208532131) (lf 11208532131)) (lf 105015844192430) (lf 123709890977949) (lf 141304157634784)))) (node (node (node (node (lf 1335431) (lf 3195157) (lf 1335431) (lf 1335431)) (lf 99517413531813) (lf 13624713411) (lf 53332690034719)) (node (node (lf 401425) (lf 14227767301) (lf 401425) (lf 401425)) (lf 32438747504683) (lf 128106595147973) (lf 59930162520101)) (node (node (lf 118209782145171) (lf 14228267092) (lf 118209782145171) (lf 118209782145171)) (lf 3557187619) (lf 53331750412361) (lf 59930565173291)) (node (node (lf 8117414157133615939732) (lf 128655075131446) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1548349) (lf 119311307448473) (lf 1071986469257216176))) (node (node (node (lf 73735) (lf 3211559) (lf 73735) (lf 73735)) (lf 56628540203047) (lf 117111747289283) (lf 123710025162959)) (node (node (lf 10134659219) (lf 16912449541) (lf 10134659219) (lf 10134659219)) (lf 7315234859) (lf 50033081294923) (lf 1062977070777794724)) (node (node (lf 119307817394327) (lf 16912621692) (lf 119307817394327) (lf 119307817394327)) (lf 103916265447589) (lf 6107586627) (lf 13429720636300764741676)) (node (node (lf 12819095703) (lf 123158724870216) (lf 12819095703) (lf 12819095703)) (lf 68723570810909) (lf 423388948615282762) (lf 1153058409375531192))) (node (node (node (lf 630801) (lf 3342663) (lf 630801) (lf 630801)) (lf 8486322024707295297670) (lf 47834058006599) (lf 123710025212121)) (node (node (lf 86321931657363) (lf 13422878792) (lf 86321931657363) (lf 86321931657363)) (lf 15906349229) (lf 6241787981) (lf 1071984270166769830)) (node (node (lf 10404224882845128286226) (lf 100066832859176) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107859607) (lf 120960574849172) (lf 7449960551)) (node (node (lf 725166411895472272) (lf 125358687682646) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228341791) (lf 68725718605853) (lf 17249050845))) (node (node (node (lf 647199) (lf 1089543) (lf 647199) (lf 647199)) (lf 101716705222823) (lf 8486430125394151096454) (lf 8302034753247350751392)) (node (node (lf 47830433718291) (lf 2031751) (lf 47830433718291) (lf 47830433718291)) (lf 12819226795) (lf 5436465227) (lf 128108608430249)) (node (node (lf 4093911069) (lf 117659824472116) (lf 4093911069) (lf 4093911069)) (lf 136901614182553) (lf 999917878962077846) (lf 17248936169)) (node (node (lf 1351717) (lf 126459138850916) (lf 1351717) (lf 1351717)) (lf 4094042145) (lf 123709890928845) (lf 3219847)))) (node (node (node (node (lf 1597603) (lf 3326229) (lf 1597603) (lf 1597603)) (lf 6641602578041397330052) (lf 46734143692867) (lf 6510338127)) (node (node (lf 1450129) (lf 14630469637) (lf 1450129) (lf 1450129)) (lf 58827831861283) (lf 119310502125705) (lf 486445941139456068)) (node (node (lf 7896026202252887867526) (lf 14630920282) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3691405331) (lf 14027448521) (lf 495455339820105770)) (node (node (lf 2080595991) (lf 116560715481146) (lf 2080595991) (lf 2080595991)) (lf 8389107771) (lf 136904298930329) (lf 811091))) (node (node (node (lf 1122439) (lf 3260715) (lf 1122439) (lf 1122439)) (lf 100616656707747) (lf 125907840344261) (lf 1008928926708908190)) (node (node (lf 1220629) (lf 1187975) (lf 1220629) (lf 1220629)) (lf 4094009381) (lf 58829979607107) (lf 4058752127208773959718)) (node (node (lf 101715631349897) (lf 102264782405656) (lf 101715631349897) (lf 101715631349897)) (lf 103366442524836) (lf 50583239802948) (lf 15906726093)) (node (node (lf 1318945) (lf 16644636744) (lf 1318945) (lf 1318945)) (lf 139100906021037) (lf 423388398255423514) (lf 2072763))) (node (node (node (lf 1679505) (lf 3211601) (lf 1679505) (lf 1679505)) (lf 26940786663433) (lf 56630687883331) (lf 141302345490649)) (node (node (lf 117108525670547) (lf 14362402902) (lf 117108525670547) (lf 117108525670547)) (lf 3288719399) (lf 7315628109) (lf 57731273498665)) (node (node (lf 120407194837147) (lf 117659019165736) (lf 120407194837147) (lf 120407194837147)) (lf 101167352037526) (lf 423386199232135190) (lf 7449960495)) (node (node (lf 1335331) (lf 138552827412566) (lf 1335331) (lf 1335331)) (lf 516151) (lf 68725987057741) (lf 16980353213))) (node (node (node (lf 1433745) (lf 10200743941) (lf 1433745) (lf 1433745)) (lf 128105521160359) (lf 57729259987013) (lf 9445746396616225063072)) (node (node (lf 47832446984211) (lf 10201735192) (lf 47832446984211) (lf 47832446984211)) (lf 16040583343) (lf 6375989323) (lf 136904835899593)) (node (node (lf 6241624093) (lf 126455917625396) (lf 6241624093) (lf 6241624093)) (lf 1116994424628641944) (lf 136903762043093) (lf 17248936113)) (node (node (lf 29140078370853) (lf 128658296356966) (lf 29140078370853) (lf 29140078370853)) (lf 34088887386144) (lf 139103322218653) (lf 3211529))))) (node (node (node (node (node (lf 548883) (lf 3293453) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 16913465468) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5033730115) (lf 9298167940976811344028)) (node (node (lf 1433759) (lf 12080685108) (lf 1433759) (lf 1433759)) (lf 6789194545579406164104) (lf 468418346611163204) (lf 7181492323)) (node (node (lf 100615582834835) (lf 12214255633) (lf 100615582834835) (lf 100615582834835)) (lf 11215841098488869093392) (lf 13893198023) (lf 15638012073)) (node (node (lf 14832345243) (lf 109963377180726) (lf 14832345243) (lf 14832345243)) (lf 32439015923739) (lf 136903762043081) (lf 15906513073))) (node (node (node (lf 303109) (lf 3244315) (lf 303109) (lf 303109)) (lf 30239321546787) (lf 55531042054213) (lf 6376087631)) (node (node (lf 3422724115) (lf 15301910628) (lf 3422724115) (lf 3422724115)) (lf 129204361715875) (lf 8560262142083443769540) (lf 130307766132933)) (node (node (lf 144128933447761928) (lf 15435874321) (lf 144128933447761928) (lf 144128933447761928)) (lf 33538661834773) (lf 5839167571) (lf 68726792478821)) (node (node (lf 10805829787) (lf 126456320278586) (lf 10805829787) (lf 10805829787)) (lf 68723570860061) (lf 9150593986187843141784) (lf 141303956185273))) (node (node (node (lf 79791760605864921497911300) (lf 3162419) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 100617059360931) (lf 8412670170696942895236) (lf 53332689952801)) (node (node (lf 46731190542357) (lf 12080021511) (lf 46731190542357) (lf 46731190542357)) (lf 11611234469) (lf 1053962173398221003) (lf 131407277777063)) (node (node (lf 7969822186296669536392) (lf 123155503644696) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1499191) (lf 121510599237829) (lf 15906676909)) (node (node (lf 6509830173) (lf 125358553464916) (lf 6509830173) (lf 6509830173)) (lf 1135011022429913260) (lf 53332555817037) (lf 2072701))) (node (node (node (lf 1679517) (lf 3309933) (lf 1679517) (lf 1679517)) (lf 468400752277372964) (lf 127007486189767) (lf 141302345474265)) (node (node (lf 117110136348821) (lf 15301640199) (lf 117110136348821) (lf 117110136348821)) (lf 4228243495) (lf 14832771277) (lf 128108608659657)) (node (node (lf 837756402579759250) (lf 128654135607336) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614297269) (lf 122610110881991) (lf 16040943791)) (node (node (lf 3422871587) (lf 16644784218) (lf 3422871587) (lf 3422871587)) (lf 4228309023) (lf 123709890978005) (lf 141304224751841)))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 1335429) (lf 1335429)) (lf 99517413499043) (lf 6644392003) (lf 1826911)) (node (node (lf 1187857) (lf 12483338298) (lf 1187857) (lf 1187857)) (lf 8560118009301034123400) (lf 468418346611146760) (lf 7181459491)) (node (node (lf 118209782161559) (lf 13422362641) (lf 118209782161559) (lf 118209782161559)) (lf 797232803100295312) (lf 16040714439) (lf 61030211084363)) (node (node (lf 12684861589) (lf 123157516910646) (lf 12684861589) (lf 12684861589)) (lf 270248416591036442) (lf 136904298930389) (lf 17248690353))) (node (node (node (lf 1351813) (lf 3227941) (lf 1351813) (lf 1351813)) (lf 56628540153895) (lf 112713432342723) (lf 123710025195735)) (node (node (lf 3422773267) (lf 15704563818) (lf 3422773267) (lf 3422773267)) (lf 1053944579064422562) (lf 8560262142083443769480) (lf 129757943210148)) (node (node (lf 17593863929864) (lf 2031633) (lf 17593863929864) (lf 17593863929864)) (lf 29140413874196) (lf 6107619411) (lf 68726792478765)) (node (node (lf 10671579287) (lf 116561655005256) (lf 10671579287) (lf 10671579287)) (lf 8389107757) (lf 51133398278171) (lf 140754200363192))) (node (node (node (lf 7379454313395251101828) (lf 3227973) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 6715398561535624495238) (lf 43435608825923) (lf 436900847076114464)) (node (node (lf 83418980732527781374738436) (lf 12482723847) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 15906250925) (lf 6241755211) (lf 130857454854310)) (node (node (lf 50031738724379) (lf 16644243480) (lf 50031738724379) (lf 50031738724379)) (lf 34088551759894) (lf 120960776315076) (lf 139104127590573)) (node (node (lf 123705863954589) (lf 138552693194836) (lf 123705863954589) (lf 123705863954589)) (lf 1564735) (lf 68725718605909) (lf 8389361724))) (node (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (lf 101716168335525) (lf 127008023044291) (lf 141302345441489)) (node (node (lf 1237015) (lf 15704342535) (lf 1237015) (lf 1237015)) (lf 12819243183) (lf 15906611405) (lf 15638257833)) (node (node (lf 1946378261) (lf 102266661453876) (lf 1946378261) (lf 1946378261)) (lf 101716973658265) (lf 122060287959238) (lf 17248936173)) (node (node (lf 11476967587) (lf 128657893703776) (lf 11476967587) (lf 11476967587)) (lf 105015844192414) (lf 121510733455565) (lf 3162371)))) (node (node (node (node (lf 1597575) (lf 3227925) (lf 1597575) (lf 1597575)) (lf 125905692598437) (lf 13624729795) (lf 53332690001999)) (node (node (lf 663569) (lf 14228168788) (lf 663569) (lf 663569)) (lf 58827026571307) (lf 110514274869385) (lf 55531981545509)) (node (node (lf 118209782210711) (lf 14362001425) (lf 118209782210711) (lf 118209782210711)) (lf 3557187603) (lf 53331750395977) (lf 59930564976683)) (node (node (lf 1302559) (lf 16644489270) (lf 1302559) (lf 1302559)) (lf 4094124085) (lf 136903762026649) (lf 1153052362329948336))) (node (node (node (lf 188423) (lf 3227943) (lf 188423) (lf 188423)) (lf 88858040197222780681601030) (lf 125907840311491) (lf 123710025162911)) (node (node (lf 10403094675) (lf 16912523388) (lf 10403094675) (lf 10403094675)) (lf 3288703013) (lf 58829979623499) (lf 1892455)) (node (node (lf 101715631349909) (lf 92369177608216) (lf 101715631349909) (lf 101715631349909)) (lf 103916265447573) (lf 6107586579) (lf 13429788191944442740780)) (node (node (lf 14966579351) (lf 125357748158536) (lf 14966579351) (lf 14966579351)) (lf 103916399665325) (lf 423388948615282714) (lf 1153058409375531192))) (node (node (node (lf 9887797121271134814212) (lf 3162443) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1384489) (lf 56630151028807) (lf 123710025212113)) (node (node (lf 99516071190675) (lf 14227767303) (lf 99516071190675) (lf 99516071190675)) (lf 8707709976289488486564) (lf 7315529805) (lf 130857387475110)) (node (node (lf 10404368998033204142098) (lf 102265856147496) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015642742935) (lf 990910679573102740) (lf 61030076833871)) (node (node (lf 1008894837821505680) (lf 126458199326806) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 516155) (lf 53332555767885) (lf 17249050813))) (node (node (node (lf 647215) (lf 1187845) (lf 647215) (lf 647215)) (lf 97318121824393) (lf 8486466157489704943750) (lf 9445746397716005191840)) (node (node (lf 30238650343447) (lf 16912449543) (lf 30238650343447) (lf 30238650343447)) (lf 16040452267) (lf 5436465223) (lf 16712016101)) (node (node (lf 6241394717) (lf 119858847760436) (lf 6241394717) (lf 6241394717)) (lf 833265998702641304) (lf 122060220711062) (lf 16040927441)) (node (node (lf 29139809902627) (lf 128658162139236) (lf 29139809902627) (lf 29139809902627)) (lf 34088887386144) (lf 139103322218709) (lf 3227907)))) (node (node (node (node (lf 873787397950718084) (lf 3211543) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412490009117514285188) (lf 55530236715075) (lf 6510338079)) (node (node (lf 1712273) (lf 14630821978) (lf 1712273) (lf 1712273)) (lf 10994520702001000833058) (lf 128106595147913) (lf 486445941139456036)) (node (node (lf 7896026205551489900678) (lf 15033171985) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3959840803) (lf 15101206735) (lf 486447590205374506)) (node (node (lf 4228112411) (lf 117660227125306) (lf 4228112411) (lf 4228112411)) (lf 33539064504365) (lf 136903761928345) (lf 811059))) (node (node (node (lf 1237127) (lf 3309867) (lf 1237127) (lf 1237127)) (lf 127004935774371) (lf 125908377215173) (lf 1008928926440472734)) (node (node (lf 29138736029715) (lf 10200743943) (lf 29138736029715) (lf 29138736029715)) (lf 7315234853) (lf 12175256455500821782594) (lf 468430992672604198)) (node (node (lf 119309428072601) (lf 109961363914776) (lf 119309428072601) (lf 119309428072601)) (lf 103366442524820) (lf 50583239802900) (lf 15906726061)) (node (node (lf 2214846489) (lf 138551887888456) (lf 2214846489) (lf 2214846489)) (lf 139100906021021) (lf 14967087323) (lf 1925339))) (node (node (node (lf 1286277) (lf 3342673) (lf 1286277) (lf 1286277)) (lf 57727649128487) (lf 56630687948871) (lf 123710025179297)) (node (node (lf 117110136283283) (lf 14630469639) (lf 117110136283283) (lf 117110136283283)) (lf 4228259887) (lf 14027432139) (lf 57731273269289)) (node (node (lf 102814874558611) (lf 119858042454056) (lf 102814874558611) (lf 102814874558611)) (lf 855785096552431766) (lf 51682885648406) (lf 7449927759)) (node (node (lf 2617548835) (lf 123159932829786) (lf 2617548835) (lf 2617548835)) (lf 516143) (lf 68725987057693) (lf 141304224653533))) (node (node (node (lf 1695889) (lf 10201636888) (lf 1695889) (lf 1695889)) (lf 128104447402121) (lf 57729796874309) (lf 6913040483)) (node (node (lf 47832447049751) (lf 11274616849) (lf 47832447049751) (lf 47832447049751)) (lf 1450033) (lf 4058707078566841499718) (lf 136904835899561)) (node (node (lf 3394471143134332141588) (lf 128654940913716) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 1116994424494424216) (lf 119311441764505) (lf 16040730801)) (node (node (lf 55528357437477) (lf 16644882534) (lf 55528357437477) (lf 55528357437477)) (lf 4161142816) (lf 139103053717709) (lf 3178765))))))
set_option maxRecDepth 524288 in
private def p2458390 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b8448885930b0e245448c85270fe11ffe04f809d16511fc649686810d2202742a080bd06862d3c48683bb16091fbe34c8901040224140fc81ff03ea24b434088b910ee023c02c887b169624645aa89110b2616642cf8915124223f421484210a4e2d6c29f85db00ae1ffc3f887ef00160284075834106ce242418e87a296b722e443b808f0182031c50e4b559696246434d86991202080448281f5084e24542c78597124223f40228b5506ce242407d8b3a96b30f741a54b558d22017402d8b550ea21f6c19e4b5796a624d25aac33d072a2d4c3e6893496a7027c04e807f00fa1f943cd8b518f2e1bac3b64b4f86321e8a34cc1f5013a026434c892912621bcc1458291044a09141b88909120a2d361888b489697161c2be8911084e24525a4c3dd06911fce43887f2968f07242004801900201e25a2c44d0ac12d0e07d856096831d443ca4b3f81f60d3259cc31106951a660fa869916721ea44984b39813a026414887a512612cde3aa86ba8d7b0dc414846998d6e027c04e807f00fa1a6435e8725166d1a660fa809d01321b6436d8699052224c448883710b26161c2cf8905122a246447e8a8b81922a2a35ec92d0d021a74496868103ea106c59c8911084e245435e8930967b0e5c1fd4b3b839204b235ec09f013a02642be870512321e6414584590ea6089435e4b39813e027404c87070f320a2c2558753044a113435e4b378eda1e5a59ac24506c12cce3ff80569663149c597c0c90a7d2cb62ad8541089a106c2554a1f8fe2287a595c4590ab52ca6392879a964f0eb43e74b2581920cb2591c4270d392c8614c829d0b6e16d40a78153097a12dc50e480d821e203242bc86f10ad0f2620a84e108910f1e1e48065078d2c7e33f868113fe1d8c5014b1d848a0a3a58dc4e909ca1ab258cc76b04921b3a573c47115cd2c5e0ae85c0962b13ac2214b1388de2c4436685770ed61da408b808c9623007423786cd0da61dac1274b0f93d6160c4ea4b0d961a26d42c189b0961b161c2cc89d2961713ac2244b098ed61e62583c09b013e246449085830cf52c1602d805d013e1d443cd4b038db200bc01888930dc21ac44534b01808a04ba57fcafd13721b844b24afd8db61b744ac4afb8f762be630989e695ef166c33d4af588ce1b32579c57f0ae52bc60d5835a95df11a42b94aed8a4612ba575c79b05e21e42574c24506b92b9e3b486cc95cb1c943564ae3844a1b5a570c6110c992b7e22686d695bb22b439388a495b708943674ad9887e154a56ac3730f612b4e1b987ae95a308941ae4aab8b161eca54ac8b115a20fd443e8a95110a2b5444c8ad315552b561fa887d0b162b543d84ad191622a54568888495af1c0c3d94ad5952a22141fa887d15a7009c012836d11120c441974ad18fca22d41d68027004a0cca567c6190ab52aae55587b0952b2a5456583f510fa0dcc3d98aab8b2e2aaa54ac89907ea21f41b9858b0f6603bc54a8889149a089436c802700461c14134888095971b6437586f7159622a254ac705152a2202566c1bd02912a5636c802700462a541344acb94c22292564c219158f1bec3574ac588b21ae21fac3f511612b0610c86fb0e721aba552c39d07152a0e0148025150529b61d1838a87eb2b0407d8a6d07ea2a940e488a10b1e2aaa1fac889154a2a84442802700461ec43d6836b0db222041358027004a0fd41994ac191322b142c18ac111412b16077889914da1eb436c8573089a00a4011848b15362242561c41308e92b060128023157f07240974abd86ce1eca536c025004629b40974abb8e8a01aa55cc7390f292ade0dc82f907e12ad61b58ab38e0a1eca530c029004e2982558c43f0d59286e3a48a1a955f19fc35c4aad8cfe1afa555ca9111292aa612286ce954f11a43664aa5804a008c0974aa385f20232550c3670f612a7e3178570953b1c143d74a9b8e061eb254cc7550d852a5e21d854e904721bc4114a958dd61c14454822f11012a4e3848a70904b21c44124a91805200945454a8f8dee1eb2546c44100d52a2e293854095130d9c1ad4a87873a1f3a542c4350a9d1d3e3a7806a950717642a24a818afa1eca53fc57d0f6129f61b387eb0f6129ee37587ac94db1fac5364a798b0e1eb253bc70514e129d631d857694e70d8c1ae4a7186e21eca537c583149129b60e488a094d71d0c3574a698d0e299e3aa86b894cb17243e74a6388ae1ae2530c67f0d4120de436883694bf1bdc3d74a5d804e00941974a5188d2294252dc43f0961296637287ac94af164c3d64a5588d21b4a529c6870f4529462bd8572949f1d0c3f14a4d86ce0d72525c6eb14931fac3d64a4788d21bc43694a45905220f6435883c94870c4c1d1832a9483109c3504a3f8cfe1a7a51ec5290f4528ee2be857094730c4419683fb024a0d2a51bc6b10d5e13b43a3806a946b1ac435784ed088528c62878a3094671a04393871a94630bf40464a2f81fe03f45154a2d928e03244bc4a2b846608d4508ca11001528a605e853e944f02f41974a2581f60d2a511c4270a7928861178348901b16242b94801901a1fd602b87f51001287e3f7800a943b002c02b87ef10de1ffa50cca191015286e3a5806a943321bc42d4a17875a1f3250ac4690add284e21389b4942301e43f988711019283e4068078941b043c2b94a0b848a1b4a504c0e50aa5) (ReplayFast.packedGroup 6 0x6d40dc8a3a87db0fbc04383ec983f04ac09481c912c201144da4c1d88e61404287879498370fac5184c198c0217fc0354c178bf617f40354c158c2e194427b855a9827019c03483c4982306e41f84c0f86820cf40c780ea981b0e744d44a35946a00c435844e989d21492605c67f1645302618c8c0787a20d22602c7051695300e23d864a980308343574aa380822a8a5ffc5290a792ff601680310aa52fee4ce899b13422fe62948a2297ef161c54d4bf5859a0f125f9c313062226125f8c57d0aa12fbe33f868113f9202e437880a97db10542624beb93ce164c4d94be9805a00c42aa4be786260caa5c7c703171d2f9639387ca972b027c04c844d08b22e525f1c7630d992ae604f809d0ec62ae252dc59314b52f6630287bb0c0a170c5ec893497c31f0c1f84bd98f862a1c4864bd78af628525e7c09f013a1c943cb879b0ec61b8c496872712492ed63438755172d1f7e3aa87bf12591f663e1890c8c0b2e1404f809b00b201743ec87df0c0a2f3c30547df8fbe24c25c7c09f013222f403f84af096210c423b473b813e02743a987550f2e1cec49647df97ae17dc490891d0c262f845ec89250fb2170c5f18a7b125219fc3ef8b8b12122ed43d847df813e027403e807f0fbe2e3c3cd4b8b8db21c145c54bb586da2ed25f1c09f013a1d4c3cb8ba50e7624a43aa892c97c31f945ebcb85013e1f6404d805900ba2f5a5efc09f013a1c9439387950ec624b25eec23f0d9d2f6e37286ce97b32e1404f87d90136016402e8bd317af18245ea867a94b71bf452d4bd58fd624c252dc09f0132296a5c5cb8b0d752f4e5bf893097a31be45584bcf8fd219ea5bfc743013e02743f286f70f352c1e226856e8fb32e143ec86430cce2dfc5838930979b086437486b096ff24c402e80590fb2163c305859d11fa245448e852f0b86188c598890516fe2d4c4844b7f91fa170c1b38b830fba2dfa5e5c6810d3d2f261a58a2f0691203e4078078978f1b8c35647d9923a016402e86050c12248404f809d1262164c2be8911123214bc30887e5178e1bac3ec879a978f2cac4944bbf8a5e2ef63088b5297771d4c3cb4bb5973623f25d8c07b117a039406f8118972b12a448846c588721ab436284189727026c04c83730b2e2f0a5c2cb8517762efc5da89351726170c49889090afa1eb45d88573089a2e5436c87050dd6240449487f18cfe1fc25d8c57d0f5a1bdc3818bb115aa2ef25e2c07b117a04c405a8118977701fc03d865917752f0e072814a977f2efc4984bc18e4a1f2a5dfcb930c1e170c2be8bb911fa2efc3d88659173624825dfcbb5126a170c1b38bbd964e24125ddc5bf0c792ee604d8099021e2ede1b68148976b2e4c03f807b0be217dc31e4bb38d0e1ae25d8c07b117a017443d8119003602d42228552975f0c441954bad817a2eb2579c10f15e50de61bc80e506f92eb620d85529757080451f4b9380ba01645c985bf0c092ea610086a0974f162c56a47df813e02743cc87df0f292e9604f809d0fca1bac3cc4ba38ad20d825d0c09f01322e7e23486f10b0e12ba5cec5870f652e6e0e4864c973303241974b97845e1aea5c9cb85122a170c32a86590c5e247449887ad17262e5637b8924972714a43818a2312212e46100832a971f1cec3b64b8d821e05225c5c22f12012e262938b2a970f027c04c807f117a017443d8477089212aa5c2c07f00f616fc3204b81872a1f3a5bfc0bd01920cfc4824b5381f6157a596c5270a791ffe3ff870316592d4604e809906d62c72596c7ff0b2624542cc89210c32149c04f809916591ffe1fb8699125a1a044888b7f122a163c4908b510db21ffc30c86a3083611fc2aa85c30c952d4649686990d021a7c496809f013a01fc03e87250ffe1e945a847ff8e4e1ffc49a43f7817a0fdc47e8b53122a24c42c5859f123224445bfc527084e15023ffc7e50ffd2d4e2cb8930890717645c143f796a6120c49a893107ee2dfa5a5c3710f5d0fde49686810d322d2c48c83f7124207245c04b838a4e14fa5a5cb4b0d452e0649686990d02186432686510d46176423f89150b2624425bfc92d0d021a6434f4b7983821942241c92d0d3202f45a9868116f21eec241891c957f092c3694483925a1a644908b7f122a1a0434f86a3124224c42c9891109062afa5bfc52916f7171429f4b7987ee24c25a9c92d0e4e24d45a987e512612d4e5a98725125a1c9c49a8123013e027403f807d00ba016443d87ff0f2e1f8c3b687bb0a921bb437586c50c0a03ac2d28655016a15da5a9c931072a2de45bd872516a52dee1ca8b790fca1a64496868116f61a7c36c87ae96fb11645334b7b872a02f419b833312092de64968b2912690fde2cc858f1222245421386a284c304bc13083f696ef07245804b7586ce0cf25b9c09d01320dac1484b718b86155234cc69912612dbe1a48b6d84b20fe25b5c0e506852da6212869c96cf107c228848a96cb14c450f4b638f7a24d25b0c0fb16bf0f441a54b5d8f7619025abc5d90f952d563f487e296531c9c3e647f1845e1afa3f7c6810e5210a434e46998d322404100890503ea24b434087ef0fe22ca448c858712221b845aa4b29965224542c989110dc22d5a5adc6eb0fca1eba5abc92d0d022d5634e87250e4e2d5a594c5270a822c1605e83408fe324b434087a90f560d9c48487ff0d3a)) (q (ReplayFast.packedGroup 6 0x24c3284cb58dd61b32657c961194a25e2656c9eb13aa18444f0491d923a005c0098015108d2fee2ad84618c96103427b853f0a7a030c23d84d308c12a4618987a2899b2a4429384cc90ab257c6528976899b17142da84fb10a9102665184091346267444688cf134a25bc4d0899f0b8a14a45fd853d170616dc2da84790842032c061855b0abe13340ce87a302aa0c54429c7f7104d213639582c28d2f0db43d74409994610244b9895312f225ec44288c7120625dc4ba85c50a5214f42db85b5084e10a4210814f02a6156c27d84cd0f460c7c3fb8cb110b2200c36e84c10e562302266c67f0d0a32c2204c409138e32944ad44098626328c34b88a511ce27ac4ea89e10b8a14bc3d1853d170616d420480c3099a156c65684fb08c310b44268853143e1a2c2304cad9806156a34bc313195e14a4652896111fe220446185c50f4614f434b8cac99671ee44f748558d0a1a0c33f803b0a7a2e0c21380c310a932c601d84fb10ab11840058854995f32944af4cad86261e8c1978be70d061a1406580c3073e287c5998cab8bae10a429e4ca989821fdc42c4ca7904a283a652c39711b1328e65189df0c46274a651c6130c32274257dcafb13e1328618c8348993f154c2098572993b140c28684ae993725845a38936993303ec2b14c97932a1c9c4c84c95957601ac22086b299270bdc17d81f29923092436b4c8f8dda1b32031c06300be18245f44c8d808600fc2b94c8b8392193a644c50d08ed2cde3438b36990f27bc2e489e4990b27bc62f894c99072fbc640c7270d3931fe1ce8b2898fb1a0434e4c7b810e18fa63cc02f005a0d0263bc085010218fa63ac1b70235013e04c804e98e727ac2e489e098e32644478896c98d3251407d898c918b231463487ca98df31b4304854e98db154c0c8854e98d704541ad4c698f9a0e8c4bc85c912ed23a600c88e898cf019c0b348f98086010436b48cd83de233247ac93906da25b2478c201148523b64c8836d129123a606f88e586820cfc168821e918b23143e548e18b26237637887b291b30c4c5c848d58b26234637e87b2919b0b1c10e48c986320f4451048c5934617244d048c183fe28fa00fc89b003d22f644b88cc9177222c46448b7916e231244fc8a3118121ee45988bc90e722bc45d4871912621ca437c88710e121b643f886e90d722ac4364865914e21aa425c88310c92126447884a908f227c424483990f6211a419c879107100f6015803c806721d4019408d804220ca027c02b009d012e015804a809b00ac0264047812200d40234017802e023200ac0150119004e009808c803f237400f48cd91b2007a464c8cd003d231647c801e9183239400f48bd91ea007a45dc8f1003d21ce46a801e90e3232400f486f9182007a436c8ed003d21ae474801e90cb231400f484b91a2007a424c8e1003d211e45e801e907322ec00f40838106007a040c081003d010e021801e8083010400f403d807a007a019c033003d20ce439801e810b021400f403f807e007a02bc84b00ad002e425800a903b212c40e481b90ca206a03cc86b00f11fee43587fa8ff321ac3fc47f790da1fda417c86d105d205e4368816902b21c440a480590de2012408c86f107120264378832864721241914805908e0c8a03cc81100f1015e40480569007200c02b47fb900a015a005c7fb00151fe63fc800a8fef1fdc0054c658d0228f2605c6db18152c4e00b8b129623005c5884a2f806e28ba515c039145530760218c1c971f164c5c74a998d0e2a62621c3751885306e0218c1a987f0dd461f4bab8dba2eaa081c03702050c1e04a83068397024c0e540cf804a033a068c02501a108160138204840f009c1034101806e040211cc039047108de01c823688c300ec230442d805210b2215c0290855034e01280d28a37025c28d4519812e1462023c023008d033601280cc98c71bf45ce44e9813e13a25dcc58b17712ae63718ab89587010c5614b1580622c525a8c6f316a12c2e0188b0a88ef010c23b4473808611ca23ac04308e9111e0188446809f00f40274525813e1492074c02d01d103ae01680ea81db00b4076430f813a0c3a0eac09b03a9076604d81d8809700f402541db8136076a026c03d009928c60218a30823300fc08c411b807e046a08fc03f023d047601f811c84a70104129424f8082093a090c03f0241110e0188442844700bc11141d78136075a12ac04104a909460208250889300c4224444580621112225c031089508860178220843f00bc10f421d805e08725f6c4e117d90f2601883c898c31bfc3d946d5869e0d2c11287a1168a1b5262fc1c907f5317603483cc98b71e4c282879a98b3104c3694c5784e212aa62ac6231385314e21e86b498a31cf439f806a9017202c03c4bb388b22eca627c5df076b0ed43e7480780ae21944034c4d8c46312e297855a989317244e147f38fe6002a427c86d109d311e16f82dd069131163d08b5298871c242cf87b69883144c22684ae987f01242cf8148987b17243e54c3b8b86193261cc0fb128130de00c80b907261f041554c358b3e1eca619c2330d161aea3dac7090b0e1ed250cca1900f130c638487b2985f0bfc112828e985b1bfc3d74c2b8a5e270a614c43d0d592aee3a38aba90a721bc4294c27848a0d62612c31907c60e2a611c24b06c1308623386d287df) (q (ReplayFast.packedGroup 6 0x26cc064832f065a2c040fb81fd074219145978545198e108c599481b9036270c65289e110761ee44f2483b9236237c44e8313151e162c2c3894513660324197832d03ea07dc0fe83a110762ccc6638a530a82278c20d86e50d61331e295852d143d20ee2eb851690373294663831307ae0e5c62f838b17ce0cb41fd838907f229740a7815303ee07f40498303054220fc41d881b100e033c2e385290b6a1e8c20787f70f7223ba663c31307ae0e5c62f838907f22f9c52e809504b20d24663858b128222fc29485c51641331e3d687b10dee23b2659c529152b1714511488192d2257c4ad85c50a52184c4618881062615641eb83970f460e2c1c485b518be054c0a881eb081e24dc3f9858b103e1ec4081836d069625521f2c1e3152a0f944f989eb12f227c46868cb30db215f4189896104021a046834a6781de28ea1f2ca9503c60f944bd898312ee331c4a98a671301332e29b87f694cf184c2be87b11a1a332c68686d90afa1a04350841b0dd62fdc2a7897d12e2170c6018a669997184c42683d70db2343c18c88f503920ffc12c8b371995343e0fc86811206231c44287a31a0214dc3fb8d0f07f20fec12c81c9069223d2687c6810736200c39485c7096e1c7c1c285b887cb2a540f183e5194a27e42be87b107ae0e5c62f83f917ce23b412c8ca0993715f453d43e587ca0c4c54a853903c6258c4af83d7072e0e2c1c48c5f029e054c49b857f12d224dc1cb83130f620db41fc8be7065a255415b8c4703f6033c41ac2a1107a20621f2ca9503c60f944b1895f106a1b646868968906b25a42be87b1106a29ec4b248358afa1a04461888106261d5452985370a6a341c59b86b903f611343f98573106a03bc5af8955046e0db416e839719350f9654a81e306260f9430989e113ce1a04100857d1a1a1b646834d0d8afa1eb21f2cca507c9342e49388eb10010f964f089f90afa1eb41f28703136d0f961f28a7b13e90f9649188e7114a0c4c1f28a529a13011459d4d078d422eb41974d058afe340e08785709a031a3467ec5350f4533ce116822914212fee0e3864c952b2fec503898119e625a41eb839719fa0fe41318be687cb14d429b86870eaa0c4c36f8b370d7208b411484570fee2a5450f880f07ca0e2c1d0839f166633fe2e3851699fb0e5c1eb89690f72280c1fc8be704b22cda28bc5170c9533ce67983970e862f9c0fa86ae99f71ac43568cf985a6087267bc7430f2133d658d852499e71b8c4ff4cf1821e0d6a66ac39f190b07f41954bfb83c615f45474a958a6e14d40a88a108813215c59941e3994610243488cd503c6273c4f489f3130623dc45a89dd0b8a0c4c230c52717f61e8a0f1c1e313b6078c4c08ca303c6279c4f883130d2214bc3d1855b0abe00ec54a89cd0b8a11825b7cc8517cd078e65181e31382257444c891711b627444ba89d30a520c4c2e286f70f7227643d1853f0a7a1a343478b210b6a032c061841b143e12dc38986b1166607d41cf83050585078e3488ca30dee1ee40f1897f12e625e44bb85270b8a14fc29e855b0abe16d42db864b0c9a028c20284b7029e11ec092842d019a207442841e386261ee46518b6f0a5e078c4e288e31142247c4f78a5313da1ebc3d1855b0abe1a34347844d0da608946788947019203d45c1832d143e17442e6839f166533c61b68ce79812263a5b7c3131386257c29387af16de25140648541065e321620d81f50d612dbe189836d131a0f5c1cb8b6f17cd078e18987b9194614bc0f18a53198226ec3d6859f07ae0e5c6424cc18a5e2caa0f1cca30d22339c29783130ab6157c01d844d152a337436982fb0f461034678824f068e0f5c1cb83fb17ce0cb462f81c303c6028c6604cf183da29aa673c52f1152339c2ad4cef849e33b600e81ed1469339e01d8313139217146734b7b81922dea673c4610f4533562048cd519ce27cc4c186f70f5a165c1eb8ceb872e317c4a84ce9845e3282673cca319ce254c4bc897712ea14bc1eb855b0abe33a448188c7110a1eb42cb8593127225c40e480f908aa19341ff83fb0b96171c15c8303100133a637286fd12fa11644b84ce7872e2f9c0fa874319cb1bdc3574ce3865a0e2c62f83fb02da02940cc8157019e205c4134ce18a1e11ca66ec6e50d9933564c089db12d233544f88cdd13cd337e3a186ac99bb0c4c29c88b111e60f5c1cb8c5f065a0e2c1c48be707f2053c0a981e103fa0c0c067881319b7204450f868d0541336621c841899af1b8c3664cd586261e8c29789e690b3140429244098702102442c896313d625ec18989f907ae0e5c62f8be707f2252412c8597069223b43d848598702102442c8cd3930232944b44cd1994a258242ccca310b233264ae8ca512e9216642c8854995f033c3fc881890b332bc42c8cc3930632944b548598a5e330c4a98885118e240c66487a30ab60c7c1908cd10fee216466985b50c9616dc27d84cb029e200c42684c099a722144638cd10fee240c2e585c7100621346634cd188ba11444be8cbb12e121360ff8399060a0a644264ccf8b2e33361b687b099971bac4be4cc98d02331e3dc897e998b054c50e4cc38a5e0c4c65287a31186220418985390d061a141eb83970716317c0a78153143e204c067832c99831fcc40f8100997f205c4014cbd8dd61eba65dc59319731bc43d64cb7812e) (ReplayFast.packedGroup 6 0x366e088835a91bb167c46e4bb7821e162c5db483d8b0e2852409c3130a72366c41e88f7116a27a41eb839717ce0cb42078389071634d41fc81f7029e054c181881295f319fc3d14813819e204c4088a1f1a020a8241ec0770fca078a41ac5931a9d0c062be8bf10a9e364c07484130b82019c3df8507098901de0f180770f8e1fb2161c7390d5901de4f88077139a24bc47988b1140e25a418983a106022be44f385290b8a1e8c2da82c30b6d0c0603b89cd12d216ac41e42639ae20e2a03bcd9b12d2281c4f38d351b3e27fc49788f30a720c4c20783d7072e33e4180838b07120fe45f3832d00ee053c0a981f704c609640678b371069367e4b48397194a2f9c4fc81f514d71b8c5354d998b9636626ceca030d0227e26cdc5ab0a720f926ccc14f0b6d2b7e1128ade9b2f0114245482b836602ea03cc0791055135632884d50c99365612686d69b27060c05b80e89b231b9c5534d8d8d0a1a0c26e8a1c9b170e5c1c54d7b87c634a21cfc0970126194a0f1c1e3073e25e46bd89771b0717245434d7b873e078c6bd89790b56360c5438d8b12da0c641f18d8d1b1f0e943e682b5071136361f185df0bba240c4428b3310460c641a58d711549362e4b98ccf1b0a24e2246c51508aa12326c4c7331181361e18c8b5e9b0b0f5c6bf4d83873e26026c0c5951a9d35fe1ce8c5e9afb24140098017002a21ba6bdcd6112f135e63df897e9ac317645434c498bb231221cfc39f03c635844b08d7312bd35861cf81e31ac20f5c4f88d79138a0c4c1d18be7081e0cb447881f503ee02f44f588c593be247c45088e306260e8c1c088c5164e1c9426e85c30baa200c5f889d30a5e1e8c1c586af02a61b943fb868913d935e64ef8d778b9e2c9a6bac43f0d6135861cf81e307ae35cc4f38d731aea14e46b04d759ae635144e14d738b922c9a6b8c19d0156055a0d1c1a30c2e283a406c67f0dba1a821cfc39f0b56078c406896107ae247c4508d6f86260e8c59387cd09ba103c6b6cd6b02e20e2a6b5c5e50ff62182406c39f101935a62cb87b09acf00544254d63802a21ea6b0cc4f06260e8c59385dd081e358452e832d0716029465b87f51ac6200a6b0cb270b860c4c1d1861914ba358448b8bf1017a0cb26b2c0ef025935866278d609ac7350442e881700ea06740cc80cf0ca204b402285189ac3187c18983a3164e17746a0838a997f32fc06745178bba145a6afc75513fd357628a86509ab714545074d59817a2fc26abc57d0b2e250a6aac7150541008e012802307ea04aa6a9c43f0d69354608781469a9f10fc2a74d4d83ee28726a5c5330156157a6a4c4390a9d3506189840f065a1fec052882902ad0e7e0f183d71a8a25844f88d4106260e8c6a4832d11e22c9c1c580c90a7627ac0ce89470abe0e7c4e94d4986260e8c0d0838a9a83258448f88a10b560c4c1d183a1081e2c9c1c585e11a82208c5994d478f7e27ba6a2c5d9164d350e2c58d029a830c4c1d0832d0186055a69fc52d018614fa40dc62b0ab5078e0f1881b1a7b1eec4c14d3b8d0225fa69cc0c7025d34de3768aa69a571864687481b83c6206c3dd89f294bf1d544f7481b83c6206c6958a5e9a6b0f5c69446458c8a2cbc699c52b0a5a1fca698ccdd08de28d2697c1f1055134b63fb819d104e055a52fc96b0b56281c1eb8cf914bd34ae3dd81e29a530e5c62f4d178b3e345a693c58b19993496691824b0aee18e45474aef8b122bba691c24b08e22a3a170c2e105d2099a41ec40f07420c4c52e83d7072e33e41fc838b07122f9c196830303c2030c0ab88f3104e20a43fb883d1a220a82690c90911fa2ee448c4d1f96fe249223dc47b0ca134762c38cb8948b055c52282a09a371a044ec4d19884e151268bc6fd0f59336e2eb853b1666336c3d14d158b3e32e2689c5870961297e1d0831314ba0f5c1cb8ca518be0fe45f3832d07160e24181830504b207dc06181571942209c414883d054234443fb88cb117e239c1b68a5e9a2314ac34687a29a1f149c2af4cf9872e070c1fd4ce381f624da66ac5db17f5334629387a287430c4c1d080cb0659329e18983d7072e0e2c1c4832d07f202940ab82db194d32a63dd8a06951f005c009804089a31c742688720949f1ac435681ed19f11d063a086b291030114247485b8dc61aba180c31307ae0e5c180483b84021a9240dc1e3101b16ac1f2c31307ae0e5c6714301865a0e2c1fc8c5f07f602940b68303019e205c40741e387ca078c4c18301130113d6234880c860325cc4bc89770b8a14a4180897b0a7a106c37b8cde8603184c463888506020c8418f85c50a5214f42da864b084210a421384f5143e216c28c43018c26231c44285c50a521e8c29e86830d0a1a042db85b50c9610a40a984f51951078e18089f107ca0c044e289df0a52078c4f98961062633444f5883b128e032429f85c3103520ee2c587ad0f621b941b689ed1192263a40dc32d072a293a180c3e503c60c0444046458bb6175c3fa440f86263352180c301139e27a450385c50a522cbc4a8858b194a2a3c4fd439f8b162a3a180c3130c8a273445888f3125e279c29485c50c261e8c2db85b5029e0b0e0a9815105861ee450142c3881e2c8434784b709761c4c3f98a1f1666283c1cf81fd06020b0a322c81b0c26270c65289e10dee246c46f889d06261eb42c58587128a)))) (q (q (ReplayFast.packedGroup 6 0x28562bf8552915f068c457888b07ba0acc02f81d7034621fc188802d0056050c077834a915f21fc008800f001a1c662c5887a856700340078011056622dc1d681a310fe391400f858511160c44016802b07ba0d2c0778143037a0fea159c00d0022003c722801f1ca218bc42381a310fe36a4294860f11160f74188887910ea00843de87b9111e22bc1cb8d010f462f9c1c4868f05661c6450a4e519116068c43f800d0022003c722801f0b0a0c443de8571111e03bc5af4e458022003c00681a310fe39342ac859d1c8a0dd4425888b1ca222dc729c3ad07ba0c44195834904b23532728c88b07ba0044007800d034621fc72685590b3a39141ba884b06221f9c53d8a2110d535361d683f883fb07f46a64e4f8c5636c2726c011001e003443d4e4b87a22cf26c6c87910ea008459686a51b1a1a82722c02d005600340a3814b1c8306a40904e258de61eca6eac4210fed068e008800f001a068c43d4c998bce15520d1c88b06220044007800d1c8a22dc1ed81a311790f6e1d68b248347222c72583db07b2003400780111c8a22dc1d68e4111462ff471985931136068c44947f39c4a228a30bc6171ab9068e07d831110f221d40108dd106560d346ea81df0fe6068c50784551931392e006800f0022391445b83ad1c82391e62f88a29c8b0034008800f1c8a39044518e3f9a5238fa722c88b0022003c00683d11c7d390e0e480c90251390644583111c8638b40648e409c87222c1888011001e003445b83ad1c86163c7224e43801a003c00888b71c86226c018802d1c8e170c5988553117939263d887ad0e0a0dda723c3ad11160c44018802d0aae391659288969c87160c5fe88970192222c1888e41865a0044007800d075a0e5c45b8e3f8f7a212271ec0c91c2138ee1558e398ed60bcc3674e378eb6202a71ac0a502a90f9e1f380f70695388e018802d1c4536a60068011001e22f42c88da89c6715f45fe4e318022003c00685830b3a166444d886d112638be2138a8a9c5b0044007800d117a163c6d444bf880e12fa715c0ff0abd2fa62e18be89c5303246ec4cf987aa33e2713c3ff02ea0fe20bbce2707f605dc0b98b829c4f05f40bc8b829c4b0044007800d0b8617645f488bc9c4717c42aa4e1f9c3e1f2a710c7631a6d387e3d186930a7938763b486ce9c37331c41682049c331b3470bc6d30ed6093a70ac14b028e04340eb4e138d061a1450f4e1184020cba707c3750f613546016802b1aa138362c78bfc9c17149c5a94e098b322a6a703c14b028e06a40eb4e058852108450e44cd8c32149c43a80210b8a11843d184cd0ab5380e08581409c031eec4234dff835a075a3e9c733075e1f4a6fec5790aa137ee1b98df981ca0cfa6fbc06700ca1d426fac459168537ce38184b09be3117422f8a109bdf0f041e1806a96f714a45bd4ded819215026f5c41308ed0b8e1d6832c83cb0b8c0f2829e9bd308643574de7875a080434f8de58f3e0caa6f1c1ad03a937861b38a4d06b202d41f5811a9bbf248400a8013113d0ece1d987330f99377634283150f45376e1b383589bb30e8c1964dd7835e04626eac53108a215826e9c24506d60a326e8c0bf062e0cb26e7c3ad06660cac06280bf0f3e0c5434f86a10e621ccc20f8a1c951b15442a981931519373600a8017007d372e3b186ce9b9300b401885569b8f15cc6e2c50d1585370e37b86ac9b831e0c33e4dbf88822f1a6dec41b074136ee31189d49b73104c2214db78a5216da6dac0b501d136ce0f082b3054136c622a855a9b5f149c4ad4d79892a104c222474f8bce15423a6c74d0e9d2e165c28d789b5300b401888970bee155a5c2c09b013e2e1433e4da38bee15426bcc09b013e19ea5b6c05710bd28562de85b502a6053c2e68a1c90b3144c33e46498b0228520f1c07703c6368c1eb839d12f2254c54387cd0b8617642e4872512e625dc6d489711b0a24e42cb854f0aa2106c06c80e310b235e43248dab12fa1ecc37b8b6d12f536b622c86b90f3a156a6bcc905110e1b64370897b0d5e10e4220886f042201aa42cc9390b86165c2a7841b12e20f5c4bc89530ea621643248dab12fa1d546bc4dab8dd61eca324c8f507f60fe4650864904ba123a42cc97112a61b6437086df12f625f43568cdd0d9e1abc22081ed043a0b2c42c87949b532a1c2e489770bb225cc2e1839d106a25ec5948d7896db19fc4068b6d0d750e9e2ef83a70f9d049668781251705078e03b81e313061f946d14da786420e2a6d2c1c907fd368e03b89809aeb1a2c11486ba9adf153c6a0c41509c21112513c3d718bd231637e8d74881f114465343e5838e05ec32643a1817a15520fbc1f5144d072e2bf855080ef078c03b83e51142247c4b087e513e60f5c0fb83a1138901e603c81ca87430e8c18983a1164e0e2c1fd85cf0bc206646a041f78a720f5c1d1891f11420c4c65289eb065a290c2078d6f017a07d40fb85ab118935560f58d549027167c46843e5902635141f24cdb8ebe298a1f2cd7307c9329e298855a860328ec5f880b50601204e40981e300ee1f944b5481380ee078c40987e511ee24cc4e78cdb0c26187c30e83a1194d336e1eb8d2912a20e5c45a893311ee0c4c65289fb0dee103c1d08be7065a0e2c1c483f903ee0294181825919b63284230899913ba0db45554da18a4e156a6cfc6f1154d) (q (ReplayFast.packedGroup 6 0x38b445181c91c96229c008800f001a00bc42582011c66226c43c887500421bac26685931cae224c58180f9008a2c0441d848d04d209ac062842505ba20023f9c1af023500c6016805f11560c940188011001e003443d8e4b114e0044007800d005e212c6f38b030b262ff2018ce4b114e018c008800f001a1c9439388730ec600c4030c6ef155100c63b1806300c200441bf8e330dd62f8c367824d061e1e5460e849917f900ae0648883006200ac2a047198dc23842018ce4b114e08043d0832e8057392c4538883005a0c94091825706fe017c4558011001e003421388711cda226c598802b0b32228c3f985c51c0222da015ce4b114e220c02f88ab005a0c94091825706fe0044006800f084e21c43788031005612c429188a31c7e1c62736c6f1006200ac2348587095939362cc87ac910700b40318011001e0034726888280bf00b40318011001e003402f8e4d86d621ea711c3a904060cca706c4591cb9225e31d8570910f14bc437c6231655017e008800f001a21ec02f8011001e0034425802d00c60d9c1b6886f112e21b202fc05f1146221c44d8e4b114e0044007800d10961b740168063117a39341b3886f17fa08042c9889308b2383445b8e23108e397629786110ab53836008800d001e018c016836d10da0d9c4378e4b114e21e443a80211b9d017e008800f001a017c45e8e0d10f5017e72588a70022003c006884b005a018c02f82011cdd017e008800d001e397472588a7110e212c36e867f0d6e00b4520887111661664291805e9cd303e473441a582a20f540d24e698c4a343a72ec011001e0034016806319130db443d4c79860a07fc13348978192225a254c6dd08b2109c6cb405f80be00c40158011096212a43d384771912022472e4bab8a4637ca44bce4b114e08045d5880d06660cbc16083ab1cd1221e008800f001a212c44b8886911f011463c4887911e39c473688869ce3392c65288a69cdb018c0168011001e00347364897801a0044007802d00c6225c737c8871cdb0d9c43d48978022003c006884b005a392c4538063040239341b68e3310da225c0648333075a1ef445b4e699c96229c43c802109b610847348b329cd7045c1b04e318a5e38c2708c2011c221e7c520483b9c96229c1008011001e003441d86a1101a1c9434088ab10e61d8c5f186cf089a089424382670a260bfc3ca4e6990ea008418b8315143d2b460778ad09ccf08941464e318c46157a016c011001e0034016887a98f3114c2454be9857609aa016c02d11461fac5f48897005a228c007800d002231e44378e4b114e38c43d84e3f8bb23722016c00f001a004463c886f00c62fa444b8e67116e00b44368d5106b60f3c0068011001e38fa6a8c1c901922bc60778128805b39a43d8864317d2225c016802b1aa22bc444d814101de34aa734c00d001e004473387e5116d399e007800d002231e44378be91a8a225a6e4c3db0f422cba5f4c011001e00347268e331b92226c4368be90fd6228c0e486190fca22dc3f9864c97d30044006800f1b9221b43d8858f1c66226c451861903922fa43264e658c261932578c06300be04d457881d69b93018c02f802d0056333c2cb814b028e37240d4866d03ad3546031858b1aa1398e2ec8b2c805f018c015802f1ba71bcc6e94e618a4e158272fc10f0b0a2a7a72ec1d50cf5396e12880870235396617c82509caf0044007800d1cae011443885990b26228c72188969caf04ac09680c9039238b44514e4b9c9622ca728c36306810b9e1738e509cab079c0ef832a9ca30b741fc40638022003c006806310f5391e18e852d0f45146e27b851a89f3194c27c85189117028c50e41a3883a2872031c88b07ba0044006800f00c6221c016802f06820dcc4368343072a068c728801f0b06391a728ce5111160f74008800d001e018c443802d005e0d041b9886d06e2212c0d187ab10f221d4018802101f61864315862d114616644498b03008a1ac4453834f0696089c115831d101e2d9c3fb4e5191160f74008800d001e018c443802d005e0d041b9886d06860e540d183fb0392228c2c1858f1136382c44b41a380c6221c016802f06860e54445800d001e00440d183191092395445b87cf00c6221c445800d001e00440d183191092395445b85c31b92225c2e7884700220034007888b0632394272ac02d005e0eec1a141a383460f744454e4b806200bc37b86b09b1b173c3e74719916e13363f28a7a8347222c1a48063110e00b4008800f001a00bc45981a306820d0c4518373072a317c43642b38a52173c29f41a380c6221c445802d0022003c006802f06820dc4425822f149622aa031c88b005a00ac008800f001a0c440d1887f05660f74266834b01de050c0de8e4b00c62122266c00d0022003c44583110e32226c15988a3034621fc6c688b30b2e225c266884707ba00b4015834b01de05040de8e4b1ca31f0c4244d8d8022003c006887b0e32226c44583dd034621fc18880310022003c006802f0b2e167c1ba87ab112e224c4258b03069603f435888a7084e08040bb8c851b1939161ee8dff862236a611283489a0308ac40040638022003c00687bd0f8622dc03188471aee225a642c3a9190922be1d4832b056f0adc1fc47198022003c00681a310fe1c640d1887f056622bc086805f005a00ac0a18dff0ae1) (ReplayFast.packedGroup 6 0x18144908699125219fc4988de1123218646d686b90d76117c22e8225122224644948047171e2452023c9110c0a248430c81f71172023c03e807b10ee01fc29c85271a5603bc66a8b95149a167c6be88fd16623a7407a85d703fe011a6f0c9310d3224a433f81f7068e156469086bb044a37843de8ead12693786302892100fa01ec48683f11a6a376c482469983ee1a644808b5112611a660fb860512421a4402d825712621a6449a8bdf0f96285c3e685d9120a0e541ce891506ce36ac19e833f121a2e4c2be821f03da37825efc6eb17bd3abe393868116521a7c1ca81f506793ab6302892100fa01ec03f87c10f8624b448e8bcb8b922f925d8c07d00f6016c02c83cb07e20cf41ac8b8b83da087a34cc69912610fde30281e283ef24240fb89011716299c494893107ee24240fb89011762181449086e112222e8426689190b3e164c30c88fd1c1624525d8c3f70d33027c04e8ba50dd61f9426687630f361a64496872517952e2e1fb875312621cec5d289288e771f9439d43f7921207dc4808605013e027449a83f71d461c9c4968bb10f2a1e5c36c87ed0f4a1bac3d387031252244433f822f17161d7c3b083dd1172026c04c808f10ee2d241a786bf06360c74077845302921fdc47e80f7101d2e2e3758b8b12513a8e49a875180fa01ec302892100fe30f4751891c87ef24d4348805b00ba0fdc3a84bc58606202a1fbc7250c0a248403d807d00fe0fda5d8c7530ec624a4533c67f0dba2e5a1fbcc3d0f7e2472148c09d01320a440f6828e84ab105c23a41f792621c1448483dd013a026403e8a6703ee24141b88291051e082c12a8bb112323ab41fb891483ef2f6404e809906222d1c5e28eaf044a245448c828b03ee2fc2533c70507ba1814490807d00f601fc30786190c26246448e8eb11afa0c445e2834b14ce2452758c7050c0a24846028a710fca15f43e18935122a35844864eaf813a02641888b47144a089447e8375051d3ab65c988fd188a28921fbc705013602642938bc516a6156c2af890511fa11340778a7106e22f8c1fb814097631c1448486910c0a24845d08bb1122a2f144828c0514e21f942c58eab926a23f4754c5d917352f1604e809906222d1c112828b051e07d41ba8b9911f92ec65ec809d013201f402d805d1c0215f45f88445003a104c2b98bc517621ecc11086f304aa0a1a302c9310fd61812753cb9311f93a961d68b8586220cb2302c605122a2e142c789309d0f0ec42f187ce88471784211853c97ab0db43d94bcf9c3e10b2302ce870ab201fc03d809f01362f545ec86790c82183c3028935170a149c498859912222cac4948bcf1d471f341ce87d89d430c447494e9f81920cca74ec0f90c5a157a74dc21306853a1e48c89310fd63a1a74ccae50a793a5e1ce87cc9d2b0ebc1fc46058fd21812749c3dd1449282e3748a0a8c0b027c04d86050cf22e1403d807f1262160c5ae46058bd61812748c341016a21e20e0c1c10c993a3e15d83f884fb0d8413e835a9d1b06fc1fd4e8b8e4e1a7a5b6cb6d0a31217642e85189d13173c3e54b41813e027402d805d174a2d02743c58317093a162138e838b9e14f2740c52f0f450c8e3fc83229cff11cc3664e7d88361ab2572c41b15ca1f2a5cac07d00f601fc48a85270ab62e5420d853d1cf717642e289350f76247273cc0e50aa139de2578deb096139d61ce89849ce726145da89a89ce30d7472c835a9cdf064458a801b01d538ce1a0833d031e38ca736c33d1caf0edc1dc806a9c970d0419e86af0d62063c2768e3385aa01aa716c6f314e138461b88373009538062be854e9bdf13bc0c9806a999714d46654de58b821f0c0d3818102cd37363f185550d560d0a692cde50d41348e291858d0ce532f62bc856e99731bbc12186ce96d31cc45b44ca7997a264a0bac5170c96193428a81751001325648480150026005c45d4c8d97ae29440db81189913179c6fe4c07935a301c4cc4c778052009c3524c518d9e1b34231824b00853066723831b0fed305e02b88690e69303e34a8de495c71d4c571486d91fa005400b801310d92ff61888af8968f0c441a44b03836a046a55dc18f01d12a3e5468349069608bc07d894a951b275c674899e947f1014653400d801a37ba51bc00d1b991d36006874c9437003454648f9801a348a460c00d151d22ce0068d249157003464a4083801a020a453c00d18ed02060068080807f003401f4085801a0212020c00d0081228e0068c8c80870034021489b801a23e2449c00d1831220e0068aba90ff003460b487b801a314243cc00d181d1ff60068a1a8c8b003451b406b801a01aa023c8b9011e21dc06481c900be388c09786450ffa011a43ac4ed088920ee2ca8142891b06140b342a9858e0aa2170c33f06860dc410f42dd8c32192a0ffc67f018a018c0ff82dc80c728fc460806285bb33cc507826705761fd20ffc22d05c21aea062c1ff00c707e450e405f83f60c54197403181f604a2017c599197100b61b58a9c8043032438c401186d6003e38287b6801b018c008800f001a00b40108c8910fd0086008800f001a00b403180211cdd00ae39983af0f990086010800d0022003c01588bd0246017c4558031075222dc459802f1c5a212c4518305168d00860068011001e00ac45e812300be22ac01888b710f60034008800f117a))) (q (ReplayFast.packedGroup 6 0x266498887712521f64484809912023aa4023892511fa181243bcea900ba24445d0891910ee241648289348c0b011c492805d1222296c48a8605124208bc5bf89350bb214f43d08b4890ef1d44392805d1222011c49286ad10ee10fc48a4905808e347a47ec41b1d551f66023892500ba2444302892114b60d9c48a8c631026246447e81c90fb121de02389250c0a24843a885d90e4a39f459648398032084c43c47d98c0a248403e807b00fe1f6473d864c8fb3181430c892080bb011c49286051242378449886f70d5e07d441c805d12121f64482809906ce240443b8ab9839224b6022890d825a2b441344877808e2494498805d0dee1f644828bd3126a181449088fd1a422e4c48a85d90fbf149c74c47d997a624d41d689311bc2011c49286f7013f1abc0fa8605124201f403d807f17ce1f64593405d9262378402389250dee1abc0fa8bd3126a01f403d807f00ba35f404ec3ad175d01763ef891510ee24c404c89011bc220e404e809f008e249437b87950ea63ab420d853d00ba1e745cb89288fbf24c404c89010c0a24845c988fd039201143ef487792620f74302892117a624d43a887c90bb20fec48a81c91d4d20e66f08047124a24c437b86af03ea2f4c49a87510c0a248443b87c90bb224544868909175e20e4482490d808e24945e989350c0a248443b85d9122a01ec03e807f0b9224744988de1013a027c37b87950f7e1f0c3b6890d10722d440f1487792622f4c49a8b27120a026448086df00ba24a241cc931008e24946f086f70d5e084c5e9893517b23ab421c883901be2dcc2a8405d97a624d43028921164e1f3c1ca83b110ee23f40e4805c90ef24c45e98935164e24143e783951d5a106c5c98373122a023e19f80bd0a890176047887717a624d43a88047124a2ae4496872f0e5a1fec40c8931120a02644808de10dee1abc1098ead08f201f402e8045025e04b405e80a3067e03441b38539049e316662c844297a7011c5e989249d6b184c2e4864a9d670cac1998317019d3ac60f686d29d5b3aa402389251d5737843564ea9808e249437b89309d47043c1b2835c9bd700640744de1808e249439287431d4536f643c8e91003239c26cfc6ff171d2f7e1d686bd87ba28e204cc047124a1bfc04e80990d792ee60728bb186de0d0235ec2190d792e961d187cc971f165c5c3c3750f652dce302892100fa01ec03f85970afa23f448c81c90c3219346c287d896c702f409747d98b921f625a0c6e30d9d2a7637287b28fb31f6448e47df97b204bc09680bd01f62fc448c473b86ea2a7234cc1ef043d175e072855487ef006407642df87f6100416f8306869b00640f6887883ef0c441a6409b8622289202cc01b01d1011e04f809d03ee011c3a98931013624642eb805916a224a433f8b4080b324c40fb809b12322ee45ec80470d22016448083f717e215f434c80e906ce1cec6d589288e770d9c3aa873b125a1f045d8469997b23804302807b00fe017400d8115088a28ec5d0863d0fbe24a21fbc09b123224c4348809f0132017448a83f71222161c3818df3095e104c22443f79262011c1fb89290eaa24b433f81f7068e026c69089190bae1d4c04f809d008a109c591872509161e5c3ca844d0f4a181403d807f0ade1efc31e43f783ee0d1c498809b1a4224642eb80470ea6367c4888045084e122c2268cb48137011c49887530c0a248404f809d013623f41fb891116c6240434c8915095224a43758ba50f2a24d43928b5696c70fdc4888931008e1d4c0fb809f013a2d44494867f0db62d063828b730f2a07d4392869e8d3324c41fb89110c0a248404d88fd039215640fb804717b21d4c3488901008a1b8434c892908b204bc6de848a8d332f6404f809d00fa01ec03f86eb0f322d0436684730826006c3e0811b0a9e0fc43d4835a87ef156449880470ea607dc34c8b8f16a21a4447086f106ce0fdc48687c116811a663028921013623f40e4861903ee011c498807d00f601fc48a8699170e0d9c6be81e3166224342ec8b628d3318144908b5112521cec34c8934970f245404d855903ee011c49887530d222f7c03d8703170e006c00e8d5d823639c25efc5270c0a248430c86f10d9a11342ad409b83ee011c498875306da026c49486051242027c04e86eb174a1e5449a872516ae24545cac5971b55026e0fb893106da181449086190ab2027c04c807f0d6e026c48a8b891222167c38188b99be637ac257409b8d6e156404d80990b2e2e3c0a4891101de11642b147ff85760b04200429189ba135c329405b8c3a3572023c93103ee011c2eb89190db201f403d807f00b62d4448086e112220a446be87ff122a164c266893517be285a3ffc1f7008e1b642eb891900b62d4448086e1122201fc03e807b052235f445c836d11fa18144908b310192176449a8ba5099a1d8c3ff48b98c0a248447089150f5e23743f288fd126a176459842918c0a248430c83670f5e237447087e511fa22e448a405b83ee181449080470bae246430c86d90d22016c49486dd0db62404488836b16e62e3c148891504422a4c602859f0fca3aaa45ccea912691a662ec864c8baf1b64348805b0bae24c434c89290dba24041b58b730522088234cc93116a22e8448086e11221175e49886d906ce1ecc2c389110db61b844948b51120107fe33f86ba808f) (q (ReplayFast.packedGroup 6 0x170464884730c5e1bac3dd8f9b85de0bf47b34f99854a07ca7cbc96313ea27dc5da89909f2b3e047ca86f91f023e5424a841b07923e4c7c887bf002a0bf464881f50e061b647b44f95803a111c22186a909c23e467c88f93837206c42e04f91802a01f417a81f29f1f060c0b3430186023bd27c6ca05166e2802536c31314d903b60a38149031203b235dc6870d753e2e4f689a712fa34a44a54f8993961a1c4e44ee39dc625827c3c99f0a4e26727c2c01d003217040b380670886129424a856e9f071be42214f559eaa271a7c0c7c31eff022c7bec08907e13dee7ad86a11ee93de67ba8f779eb63dc27bac9f713aa27d44db8f7388b229a27b8c6a1154625fc10089669edf280c4fc8d55140d3db650189f91546281a7b4cf5b1ed1357e6af8a029ed727dc3aa89f49ed31a844fc4f678fda1e5a7b2c37106793d8e4fd8a0112d63b4c4c14f6193ba18644f94f579eae27527afc9ed0c32275a7aec6c1137611644ec4f5b97de27dc34389f49eb3276c30c89f09eaf18644f54f558bb227aa7a9c4a11ea313942214f4f9402173c4f1448788b2121a3acc22d0eb21aea7a6c4e509d619f27a5c7970f220bac16286fb061d3d26596853d0a522742217c42f0956137c20c4af78a462bda7a3c6fb1c653d162c68f3a9e63106c7984f43817a052a7a0c1130aed3cfe2bf8e78868b08541a24a1581ca285279ec6e90d9d33160a78cc49e771b9c7664f39821e16142b84f378ede1aba79ac57b1d793cce2a98c6d01d13cc62e1854e9e5f15b41b04f2d82160d7a795c46f00853ca61d683fa983711c460d83e907d6027a793cb510da53c9636b87690ed60052791c46f0dad0ade177879684d70adc182826a9a73071469c4f21822a15da78fc0c101890b3e3cc8791059e0c3a78ec8830f293c6e1b18c269e3311bc238801300853c5e0c581d4803f005c0098015003d3c561b18ae89e2717243264f11832203aa28dc48b0a36123a787c36318313c360358f0b8882153a784c87901d6019410f4f078d9e093443b4f058a0211ca781c30f18393c062c88ecf0aa13bfe23285749c6f1d7471b4efd8b9e16ea77dc78b0f020b5a404cbf11c02063c276806a84730eb417383f9065622bc12c82391012081a0bdc3dd0d1205ea77cc7a30d122f2277bc36d06d6012a77ac57d0add378e384859306d61eca445c67d1bc619ca0bdc3ad06220d241a58b27142e22bc1968e5502f6137444542ad85920ab2779c24d06b13bc610686b099c31b3c67086d2854f0a9c00a47898f1219da777c6e710ed0efe1df83bd00d53a3e25b880086f30cf41bc83429bdf0b0474742b7857a0ada113c31b044e2d22023c0471bdd38460238e109cdb011c7364e4b808e392a006c04700191d36023874c9437011c50d48f9808e23e2459c047116522ae02388aa802b011c00a4013808e004a00bc047002d224e02388929107011c4414c1b808e306a43fc04710fd21ee023887a9627011c58947fd808e1ff2322c0470c89012e023804a809b011c0264a31808e28c2035c04700d530863768c20971b0da45c64eed8e721c8a2f7c0470be617bc0354eeb831637e2745c6811d153ba61b48cf09dcf0b4c1a14d63808e005c6b14ee58e4e302a719c047043237a435884ed1c653b8e4c7822f13d93b863f58bf69caf011c72b4edf85a23b760c983ca9db70b54169834496db192c1f28b6c9db317645f24d67808e005c6b34ed7808e00343a18c2896ff011c1ae86d316fe1b3a76ac0b502313b4e36e867f17513b462a885550b1a1112767c0470bea17e4035481f808e005400980171091205640a881e9d9b011c21f8d4f0d5a1ac463684ef05a601aa765c22f0dbe1afa764c507082e130a763c6f30d9d295637a8a549d8b04541b04c93841a324a761c01b0235342e0d78d0a9d8306240ea4ebf8dce1b3a75ec4650add3aee186828e9d731d544bf4809901220b271ac5bb0b6a068471a4eb78e0e1e6a756c11301013aae39285130f213aa62ec86191712149c5968b830ab61f2c3e782dd085205e422f873316d922e645c8283808e0a0c0254ea783c625ba74fc1b703720d6a73dc0af02a938a62c1856e9be309343674de18a1a01f26ebc4591b7f1d545574d898eaa299a6aac681190134c64b7831912d934be308864a9a432694100895698e331c44aa4d1f80ca1832685c0b902cd33ce4b6893912de32e61e88d7e946f011c0098a36996331244e285cf13bd320e0868570983309041ac4bd983ae07640c48049028d2f4e49a855a9743011c00a8017002622da5c9c4ad095e13942244b7f836a28c25b9c049051d2d4617d807a95eb045c2b8407b808e01ea03bc32500ed2496372892495471c346414607808e060c03546038c06019c3034a5b8f3e3062062c027018924d601d8df0926300e46794929862638a2492cd911a6124864548d0a92331d146df440b881632c248ac6dd1b1124463b58cb8921315e46d14905856a3552480c2f31a5d09562838254855307bc15448fd8172375a460c047002a004c00b886a90ef2bd404f47f388ce323a3a8c0b90fe5027e0238013002e005444d4099836e0d8203fc969048a27fa03ec047154501ee00a88c080bb273c69589dc808f01744888047124a1be4498890500fe01f403d80991afa011c4928751075a1c9404f47d986da204a302c3ad1d3d) (ReplayFast.packedGroup 6 0x40761b1833ca0373c041be501993da2b144da438f93ae2d4c4a542e593b22d4c4a642a1871e0e2c17282a0a02f11647655015933e262c1e8865ca027261c5958992a02327244e08b2b135d403e4e985d91381324618c89969137027c648889a9f833f044c2500d816a00fa805c5d913d908ee11d81f2a01327744e7898315162542803c20903e540160b28080a007085419e50018a162fb27fbc7bf1fed3ffe1ee89849ffb15cc05a88a29ff73e041a14ff993ba280459589be9a632fcc6984ff78f7639027fac3e313113fce4df8a01158a27727b7c6d91ed9390636c8f6e98e3052c4748e41028d128e25284a30ce52ea61be833f1fe231c44fc8a0512d6260c3408ba89fe326944d48fbb0d021a82638cc71073a30927f7c3d713493fb61eb89a69fd73d6c34e8c97181a2a8c3e48c2513513fa61eb89ac9fcf0f5c4d44fe586fa0cfa7f1c20113053f862f38b0a981b35743e78be5181933ae67589829fbf33cc4bc4fdd8e06112a7e8c6f71fa13f6e4ec861913dd346e68d89d49fb327744c1899901362542111c7c304453f5e0da8a3684471efc11143538bda01aa111c2230b7e0d4a7eac9cf0a4e277258fc343067a0d940754353963e088c3dd8353087210cc20986a909d61b6437d86e30dee3f5c7ea86650cce3f1c15b8577036a0fc27ebc60d1f5a3f3e0c8819306852c7e1118fcf06a61b6437186f70bce17c421f8547163e3f562b78fc6963f11d40448501163d3f4e4cf80fb12793f3e1a982231f371be458a4f6786ca0d021a9c7bf06a538fe0da81b1017602026aeca8713490d4e1a985bf04452c7e7cd83f0856f0bf415b4353963e1c0c58f8353044613ac7e785f10bce170c222801d0e0a1bac72c83f107da06d45268c8183c626a44d28be513592c7e1118fcf083617c42f383530bde153458f8f7d1c7d2c7e36c87ed163e1e5c16582cd061a0d0c7d64b1f93f2280c5038b1f19010d4e11184eb1af23f3c2f985470ade17c42a685e70116021c17e82f905de38fc7e9801b003a10c436b8f6707da075c3828797009e1e9c1a98d5c9fa7088c7e785e7011638fc27585f1088a1c0c7cd4fd18e0611127e7c7bb0836088c275844b0e061b643768f6c84471efc1114e559cae0d0a111c7c3044508e672a82389f9b2fc42be80b50ae53ebe4dd896713fa27647d7894c9f9728144cc8a01176a25aa739c9a71ce6255a7c7c4e1082a110a7c1cd0b0b812a3656185768cbb262c546895c84471eec11143c993562604189838a84470f2437b82231f060fc417782fd01160f247c78f8307e20bf417c808b0cba1b5c36c86f91f8d3f2606d80ba9f5f11646cb4f8f8c5e38fc7b342239f060fc40458bed05de0be417e83ed07921b642e087bb1f02088c2a8843f1f5e3e3c32e86d71f8f280c4de89db1ee627fa011c02310f93e3e6448f8e9f8b3e1c4cf89851336269c6fa893c9f833e1c4cf8b5312793e0e0448bed1f25088e1e4822307e2022c17e82f917da17047c08fc1003602e47e2865d0dae1bdc3548fc306863e547c14d8b8626362a7e2c577092a1b8c23a4fc187e2022c5f685c11f020be417e86a90106059c20981850dae0d0c7e086f71f8727344d58a0313b627fc4c083130a4e294a1a9c14306a6052a7e0c3ed0aee043c37b8fbf940e27344d5894f125226021e4c7c307913dbe20d8f6e9f7b2fb420a808487931eec1e44fbb9a4225ba235c57908d53ee67dc85c09d733ae44be4dd793f2280c4de89db1bae27fa7dccf810aa13ece3aa8dac9f5718e400b8013114511ae2b8856f146e045423580428cbb12547d843c987923da41f88fab05de0bf404583ed079e106c36c8fb70c5e19747d987030e0a1bac3f58aa11ef2330e4d68cc313f53ece1e48f6907e20bf41778fab079e0fb40458fb70c5e0be47d9465d8cb619743cb4fb38116106c36c8f6d0dda3eca7dbc41b0db238fc31f8f8f0f2e1fb45f887030e0a1bac05e8ac30ae603bc08782611f6b307c4a842619f522a8c6068fa11546259c4f7894d039209827b4c0891ed13eae0458bed1f5617027d9c6d71f63104c2394faf97e2165c3d5835d0172046a7d6c1e313553eae1e480871f02154425282ef05f20bf4045841b0db23e3c2c785791f5a104c7d54fad811611cc7d5c6d71ed93e8e502875514013e3e71f87970f4a1fb271fc4a309ca14921e4c7c31c7e0f240d883f0879338fc1e48c110b813e0605b8f8e9c7f3e043dd82f905fa0bbc043808b1f3e0f2411187030e0a1e5c2258c670fd61e9c0348f950b820fb41ae821f0c7e0cf408781e3133a26b44d1896f1c7e24f2633c4470896006c6334f9f894613942254f8185f20bf47c086d71f3b106c36c87bb1ed93e56033806907953e0624a8413088d088e3e1822285eb0eb44bd42239f023da400a82f500fa088c7c8c6a903e53dee2b384729ed306e40d885c10f7e2fb2111c7bf04461c0c17c82f503e63e7420d86d903ea3da2111cf9d1f022fb40438f95003a006420d844508ea019c03484e502ce17047c88f9f03ea021c36c8f7b003218bc2be8bf10ae61c140fa87bb0db2088c072833902323e8c7d08fa9934a3e9e4f58fa59b0a25227d1c9bf12d627cc55c89509f433d6c3504f9f83ea1eec17782fd0db21e5c7bd862f0fd93e7617e8f9d092a32427cecf8117da0bf4043801d0032111403384e502ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2ea253ac6ed0895111e37182238f76111c09b84eb14ea088c20d86d90f7e3db277dc3ad1301088e111813709d6111c53a42238f761efc22387c3201e10cc3548223026e1b647e38413003615bc50385c3206a2e047e7834320a603aa6ebc95d13ae27644c5822f0d7532064ad822f1311319e593897e888f111c09b85e70be2153427585c308361b6437b87051fa200743df87c3190223941b98367209116a64b29055151d151e33f8ac4888f04dc2a3822309d616a42238d790add16a636c84470f7e1f0c2d484311bad111e21c844694eb1bdc7ee478b933625644dc88c9130d12964f98415950e268a111c5bf026f088c22384a50f7e1eec09b841482cf059c7c0848d00ca0b8220ac415003a1f0c2e0801b0826106c36c86f70e061c14375878b18ce112c043815d204201a41288a75043e0d847ca8f9b209539064d689dd1332273c6f2c31919a132263f5901e8f171bac38287030dee105400e87c300363794209841b0db23bd43c58c89010e408412883612092412c669c5971cf1322637587050dee170436c81671f0212347dc806505c241323c5c58f0f111dd63188633002d198e4c785d91311197e82889ee84c326ec4b3897f139600844a641378f76111c3df87c3026e129438187050dee007400d841b0db20984225806700d23e5410f8f9b03c63fc2130c223088e006c25287bf026e1f0c37587050e061bdc307841b0db209842cb857d18ea4124544866284c312941118447003a10543df81370f861bac38287030dee183c209841b0db2154405e865f19122a8473c8ddb15121dd43c582512042022c7db82611fd1322633185730f56043c13047ab83c626b2130cfe704c1198e7bc85a48cbf3d6c7cb8fcb209239e47b841378f76111c3df8223094a1f0c09b45a5940a26fc5008fb313b904de375862f0fd618cc38287030dee007400d841b0db21694331865f026e112c03387b103aa410c1b9904a826f15443d88189026e07522d2c6eb0c5e1fac38287030dee106c36c8c891f3e112c33e80690f56167410f8c7510f20d6c7e58d310b4932263f58643083616ac29c858f0db21c0c37586f71eea3d6c3828acb0d3a1a8415f8c8915423f2c7f58aa3181a1cc40b8892b1ad532267ba8f791fc516967ad8f71138e33444ea44a5888e390411184a50f761efc3e185a5175326ac5038a0318fe27e23c6c363067d169620a801d0f7e1f0c2e0801b0db21aa437186fb1f5a3bec2468ffa894b111c00d84151c8237943c484a51c82111c00d84151bca1e243dd8fbf0b8200743df87c30826088c5d4808702ba40841578a751f3a1bbc3c6844b0b4a01a47ca821f20a627e466989aa8f1b10d4035878d072a281c5018b2913f11e3636c878d03ea281c5018e8b13f11e263c48674975317040a687bb0f86106c36c848d1f02059c6338c8900ca3c043d38f6f0dde087c5d4834306fe0d6a7dfc447082a39043dd87c30b82006c20986a908723fbc2bb856f204216142468f8106863efa7f7c4470f7e10cc37190289df7021c810825106c23e123c6c2d71df61e3433c4e418f76111c3e187bf20c239027f3cfef1fd235547f350618db210cc21c86e320c226ac50389cd1ac227c2830c62f1f8d2cfe4c48b3f1281417e4b9820112b541761d68b908a07140c2888796914f228c453505b87ba265282ccf990492005282bc2a303e53f8e7f1896aa0ab0f744c944478f86111a829c34302760cf2828c5d91395413e4eb895d13b236244c550479392256c4e58d8913113f361ee89969f333e6400a44478f7616a437584468f4f408408d4447a08e16a4223900f0446106c36c87030e0a3f446a0806709d61e9c7e6904d8b2e1eac3df904903c60d644d389a92057089459b4fcd8aa21efc8158f830c7211d42b98fcd01d2043c0f18e72a0571efc815904b9ef23f2a815c7bf209640ec11281e32055412e0748d93003202d42e0836104a231ee0458c7a8f4f3f44382806908363e543d3854b0f560cfa3d3c7bf1bf61b643d38aa120911e9e3df8dfb0db21e9c19e8b8b1bb641267e58b1f15463e5a823c5a9088e163c3a7900f1fc23f443f5806709ca19f43d88137111541165c58f950679410e3d3836d11153e0e7c18570a08327d44b28ca512f9111e2d4900f0e06111a807c6f70b51402e80789dc9fef402c5004f9b86860cf41b980ea8b533fdc2d490410be23e6a820c5a90b8640fe4d58a87140d40f62268a68a06b1f3c1ce8b2712dd40be1ce83ad12dd16a63dd85a8a04f03ec6c345a98db21efc7fb86e30df616a47c2ca0312d227fc5da89968b533fdc37186fb0df2409c3df86a9044640d42d4902f1f5a3fdc3df9027206a088c35486f90dc61bec2d4902f0db226ac5018a0713fe27c459b8d85044a3a8c4a74b1f935228144f78d85129916a62218f850c5e18e423a8fad00ce40f41b285a91f2a15cc08a8b1ea07b33c46de4f858886019c7c78f850b82342c2bb836108ea022c128503b86b204c41b0503987ae266a81bc5911cf140d67fb86f90dc61efc81450338ae240c62868474a05f18bc2bc8fb917da141c2b7502d817a0d0a05cc0b9007d409e7fb86e30f7e1be436c9026a05726a459b89a6a0531b647e3502781122fb4810847514ea3f1a812c9ad134617644ce5021836e4082811c619131540860d785c0a03f18cc2e081a70cf1) (ReplayFast.packedGroup 6 0x433e3df89a8a167129485990cf06e233ae1eb903519d543466948982a19f2a1c84c50b386ce0dac8598fc6a197430486790c52195433e34b836706d6078c753899f133a4336598893ca1972234485899f133a26b44d28ea913454326543899913ba3d84863ce0b12a143168608a8713f619fc72050c3950e273a85fc88d121642fc4cf4d8993d625844f78d89131d43064d38a87140142fe4d68ea9134942f64e790bb9b0a250285cc6df12c542de08a8e70a16b26944bd89eb1a6a2522859c1e31d4e26744ab899b127a109c71e87a10a7942c63dd8174833b0f440ce50af935a27cc4a8898321573fa46945097a12e375a846c5e70b1e153a7bbc3671eed41d680688e4a0e70b2c16683429fe7004c8394b0583ea2c120bac7bf02e93ebe82089a698e303941b9859718e123664ae88d912e93de62ce8ccc9db3256c6dfcca512e536be25488c91275330e1008a4098ff0cf40fa8a40954707b402047a588b22b3a3c0c99f133a266c66189a2844736bc4ae417584461bdc551822302ea1e9437b8f5b0e061b643c08a05137e3e8c5348ac5089a15bc4ee478182ea1e0409b82230fd61e9437b8dbf0a9e170c606417584461bdc0ba8aa3934e27d44fe8c7f140110966c2894a82eb3b6411186f71eb61c0c36c8175140a3e8c7f9903d1de905d636c82230e061bdc3828aa31db23de47ad85ab20ea066c84689a9115a23bc49589d913de186466d817503c6334c4ec861908b2259c49588ef115a25347d78425122a0e9c59985630d3203e4405508d8b561b64111870315461bdc3828ed91ef23d6c83a819b0e4e1d5474b8ac5133d41d62be8ef5089a29a44d481e3154242327bcc9a51f2e078c550857d1ee93b6655182230dee3de44fa89ed13fa272476c8a009ef3088c37b8aa31eb61c1438186d9214636fc50289bf13f63e8c7e587ab06ce29042a3907503ea3dde6a18dbc9b7f088c37b865e998718645c44aa384462a8c2f3858f0ce6153c3c181369547088c37b87030db2330c4fa89fd139226e45518a009987088c37b87050e061b646df8f790b0638a4550844d2146330c8578f77215542be53489f69ef33de44ee89bf13f611647d18aae9ef33de44dd899b18fe26da7bccf752146109c5518f79154216747d750ad9d2e267a551c4271545428e4e7899d139631fc4e34dbf84461bdc38287030db2428c714844d1b7d42ae4dd8c7f133536fe7cb8dbf211b42344d450a9a12a2672851d0a321513dde2138f76a15342846eb50a780360462852cff51339428e7ad90a3158a25644dd8bb5130d428e84f875508b2259c7658994a1431d544ec509f8eaa26ea84ec7551395426e4d6909992d623244cc5097958a1e2a84ac9891192256a517ca2f1559334666889daa127086c35950918a161312847c9fd211b26544648966a1172764512894ca11327bc0e4894ca10f08647285085933a3e1c29f50838466386a522c2d1030a01aa16dc3f907f60b6c0cc8a44a10325ec33f897ca0ff085480e507d835606d40a45077a0ee27fa7fbc9c91fee3fea83dc99d190232844c450799afa0e8c40f50779192265a83ac9c113a63b644ee5073802a005c4325071a0d226da837c45d0fed41b62aa88e50682083c2f7506b93e626644ee803112a1419683289d8a0d327d44e38b8913a9419e4d3899f13363e1c595465f981a40947aa8c7f0cbd41964f7894d132a00c60e48030a0c728045c489cea0c327ec52089ce9cbf019472f4ff1937e3ecc7f850558c9a1052829c9dd20164146543899ea09b042401f504b8a4e2a42824cd031d4633c431c863b00f93b6e76d85eea08706240c5833ea05324f45438950815302a406750218b2a39e280fc5271311377e00b8dde84471eec111500f902207927f5c9a3062625e215ec9b10c3226d20cdc891121e26ec3aa82bd14d105d622c85c30bde0ac46d685630f9e19343b0819b02e9088e11189f90f7e3faa801c3b720050e9639983a50f993fee54389a69fe32a1c4cd489f917a176444f4fef9736253a7f5ca0714061c9c74b87c313552de602b87f510be2de27f3c75f08be1ae25bcca0f0a322de27eec3eb07d2358a7e8c093012a0ffa7e3c1e31349359e0098d669f0b0b341874e958c3a187c50787f50bbe32661d887ce8d3308b43b081fe89f700ec01c86be860b0c1474a44bf858e1a62214c4290e621a72204c7bb14010af65f28e8b15462ca451984d9057a05f427d8409097d069e3de89568303069c0c081d4888f148c2c0867284d7214421542238f8626ac3dd87bf04461b6437d86f912d23e1464c89bd13fe1efc50187550d0e1f0c4d587bb140e24bc47988b11f8e0e741eb8759088e1aec22b82251d46253c022826b07f606fc0e28a0f0fea1cb43e64c99940e26040f183a3062632647e34fbf934e1d544d4419d8632362c5af819d015628aa083c107007d3dc634486b89cbf039c7b84c999cbe253c592832d139a02f464c4fb787460c4c1c446a7838a2002111c6a704453ece4df89af0bb226d27d6c31112e2405c4a94f9f937e11644ee4f9d87d60fa400a4f818b861f2a7b8c5ef0aa9358e0098d6286a717a41a94f6f8a9e155407285a69edb086c72a4d1f80d2347a5d4c96113de2ed44c74a7585a20f32223c9ff14d2280a09bc2230dd604dc5d485f1044613ac2238a749753088c3df87c30dc6)) (q (ReplayFast.packedGroup 6 0x2db408089a3133e18648334101a16204f45b690a30f7e16ac552834706ce1ecc2d1812304c63584450891f13a626d44f7852708b2421474b8a8706421cb439785e3171215843fd862d10420402131c9c5138226bc1ce83d70c321e943d090c3074e145c6c78262954b1efc5528d6113a6263c29383192109428e7df90b10b56078c76c83750f66420c27389d31fd6149c3df908594a627ba841c39d138a25cc86183d70bbe17741318e97056a3eda552c9c52186170c5528e97029a1c94837c5c11f1e1ab25d8c21917613ece3d18687211d2db609e90b11f66428c83790251f0e3a62269c99f0c323e1c485888d210a2cb42ad87cf05ba134c22f83af16d941be8588fb3210642c409e8fb3214642cc1b388390f7e38cc6b089ef1ce22284471891f13a61a1c07785271d2e2a1c3d1872f0e5a178c18f8321100641bc2b050b3a1623ecc8518d6113a6263c2938b4f0d0e351a851cff72107167c1b987b29fef271485e899c9fc30d9c7194fb39f663efe81290349f6742c40f18ed90b3e2e1a76ccdaf1db2139c790cfeb073a2c944bc4ed99ac2251a6d7c9c512e634d44a04bab86e6204a254c37510250d4e7fa8255938a35fc4a0413d84aa04f42c19082827b12a44e78255216227744fd8a010fd604f424389be827b1fac2cc87b7027a0d4a57bc3670f5d23662268513094d1cfe4be8965129600844dc44a984aa1fac85884a90b061eb2254c2551f7e3b643f590b10e7e0d9c1b5836d095226944b78957127a0084726899a89533efc39f8ef706da0dac1b382551db212a44fa89d712fa25944a58021151626e420d8599175512a67df873f06ce0e741a382551db212a4476897b11730c4c59244a984aa1fac85887ad1f7e1cfc1b3839d06d623647df873f06d609542cc836706da3b643f590b11f6624e44b884a912a51cfe12a8fbf0e7e26947c3898511720dcc1ba896f1a6241744ab48b9933e269c858893d1bea266c2cc83528e7f3efc39f899313ae0f4418c8a2512960dcc1ba8fae8e7f3efc39f899107a20c6445c83751192258a45cc9d5144a252239fc2551f7e3b64790873f073a22e41b9837511b122e64c58319073a250c59288c912ea0dc44ae473f8cfe3b64293873f06e634c43d1413d8fd6148c57b8673027a37cc25784131fc11cfe8588daf06a71fac291867b0ce606341a981d50112021c45c879b0f321cfc3b64f2184aa3efc76c87eb216216642ce8f212146262c1ce83191fee2c941b88974a14716642ce8dafa14634c418c8371130e36bc4aa50a38a4e2be276cc99d1db2420e3f590b10f593b664e385830b3a3a441b3836b1db13fde4c588c912b93ece1898fb29ccf373c55681f51ccd3efe12a90b11dc93ece1ce8b251e4324fc24389429dcb1fac3d74e9192823fd44c489c1063228926b6cd8f1ad918364d389c912fa24a44a54295a096277212ac25504e20a544f989c513460e7430689791fd6078c5928375128d18361b383710f7e362214ac255052a26b44fd8fe90c1a260c3d587819a520dd44a8460d86ce0dc44b586dd21890a5612a860d06ce0dc48548d61134a26144ab8a670f7e3efa12ac25521ba27ca12ac29504aa42c43c089ad1fd2260c6948aab12a11e0612a860da17e139e2ec9034852b09c412a8295135a273c4fd89dd130619fc825429584aa42c42d587b3052a17643c0859f09ce183214ac99d138e430c1ce85df0bba3a5c399826284ab0954138cff71401095613890b1052a1ecc2c3858b0f7e3d6c52285c104aa15dc74881f52146197c4fd89bf1d571b6c5204a4599d60cfc1a08f9514891fe6168806a852b16ac75589ad116a23dc49989cf13f627747b08fe90cfe149c3d18cab00ba156c18c831f06423354077845d08be26645448a4d0ff21fdc17c882910060fc46b88399032e0e3414a880e9d57347c2ec90be84c722544898b331046402c30c83d704c6167c85e4263a0163ecc80884590f42098c2b14d1f8f7e30323c0d0d30f012a962ec86631fea0c6455244878cfe109c36d8547090e1a743a98eaa99d702dc0c180ea84e3170c6758271094933ae2e190c08fe3162c5c3427184e2170c8588ceb0ade1ecc2268d1f134a436c1b8836712ae261436e87f09a3f42c467587b30b8643648588ceb0f66170c1b883670f7e30344fd896b0dba3f2a675c2710b0e3b94138858b0b8633ac2e18d1f1aba27ea68fd0b31a3e3b7413887a90b0e162c79090bf064a170c33f8f7d116a23dc4df8999084e1b6c18c853d218a095c34e8a4116920afc84150c58f7e3f2a7bec5c3150d28a63d08a289e430cfc0c880eb00363c8408a8c6b08ea293417c8f7ca17f1efc851460da17e430a138d0b304e2170c86190b10c1a43143d9836706d6078c75390cd133d431686190bf2192430a306d0b304e2170c86190bf0c1a0dcc1ba81e28c1b42c43d942718b86430c85887a921be42fc2d185c32186431413884e788ee40d486a4477950e260a138cd1f1dba0cfc19e819101d6183400c801b016a13ac273821f149a2a2413882f909560fc40448476a1bf167c3c0859f0b86434a514ca29067d43763df865ea1b7435c86cc1e306ea33aa861d0c31339435e81a89aca1ab27745988950a1a7430c54390cb93ba3d845c489bea167170c85890c10b861ebc8658bf70f5a162c8598ee5933a26b44d2899b1dca) (q (ReplayFast.packedGroup 6 0x24148654927920a27748638998920b402c2938b4f1027198c543447792f2260c2ec8476881b0cc44b987bb04c702ac2d5840d138e1bdc4e789c5120a0d9c3d98263102642f2482c9cf06a626241b988c912b630fc1318c60881b1a4485f43319f8607ae837860f03d618cc3188331081a269c40f867f0d0e26944d4899d1ada425a206c7bb081922a63dc8f5a881b1e7c31886330c8616ac2068daf1152249c4608a0105b23fb45438e970bc2178c6c78fb7100e20fc4824daf8b56183c321840d0d0e36bc84bc7bf13b22e244dd4ed993aa2e244db4daf8b56190c20686310c66166434383250fd61c0c3db8daf1db2412e39287391d2e281276cc5990fd61c0c3db852315d61e6c357801505960a0410e4daf8cfe1e7c4fd8923114a24a4476817b82f62d226b6c73915d50cc684b906f03d618c4319860f0662267c40f899d0f7635b46b8cb89133535b64d68aeb0a5b1c9450b43318f7607ac18986430b56103482589171132236c4ee8a8707ae0e5c2f085e30f4614b4295853b1b1e0e24198880303c21fda575c7eb0e06148c5754853964a2522206c313122622544e78397150e0f5c74b84dd1ad907ae837860f0b563b643ce879f1b5e23ac4f689c91152275c4d383971fda3354695855b07160e242068d4b1ae207ac4294daf8d0e1e743dd83251b5e1efc5028d4513dd36be4ce89c1138a078c6d78c3f0f4a26ba3ccc79909d21e4a76cced9212f275c4e485271522269a657c013002e32ba61fc59f00921c2464e863f036e06b461f50958026005c00a88709f7f0dd46164caf802a22f25d7cbaf065a07ec6574ed99db23efc3dd89ac9f7f3efc76c87bb0529420e1cb8313164a329449b4fbf9db21eec4e7473b8fca1cea76cc7c7064a3efc3df8ed8a0171f1c8058a869db31f1c192905303c63b641ba904b0f8e197c19281e30b56420c630506f81563f0e19287bf1f85412606585db0a7d018e36e80629f5b006485b4fab8c763eaa77ec64300ed3b5e37c8ed68a8f1b6c2a34c778a523bf2404c04710112de665b8b788387024c0e1406398ee018a0bdc03902f53dee3cf8fac9037117c40d4e1b804e386a447c6df111d1a6636e86988eb31a1c3ac4d2f8b8a34ba459c24d116539be1b2904890130b5440448f9849a23e25e9c50d1ef5191e2a68e6e808f0b5402344018126025420041c38386191c5e94ff7838619327e5d039136a25c4694893e9f8b26d44b88d35127d3ece1eb8d8a871f0e3c4c940ab8f7602aa790c79b18b6149261cc427133524b64b6898f1a5224ea3c0c82302ad04f661c89c0815742c40558a6f125a1e041b3813d21623c8483789ac9e4342c409e80ab125a3c843d4857101de1e041b8836704e242a47d9898512ae0f74117834e9f67358484a4f21815642c43d68587125a1e041b883670f7e3c8450089bf1f961b7c4b54f21a16204f43c0892d06ce02ac3d685870f7e3ecc1b88f2104e13ece7fb899a9e4342546b090a88f0324b479087a90f013c8685880ab0f5a162c6a1d0af09cf139c7d947819a8626b44f989830f563fa43c04d43925a02ac2b880ef1e42350c1b58f779d4e01dc273899c9e433c841ba8ea703c640945934f2189ce26746c38988925b3c84055813d21621ecc2c58c631f8a26b450089f312a226fc0e4906f1c663ddc496896aa0df280484290989f8b42c409e80ab18c63c843d9858b1f8a268c5438e970b861c94522906ea12b27b4842908f931e23244b04fc5a16204f405587b30b16318c79087bf1f8a269c49e899b03923fdc7198f77125a255a7fbc9a7210a255c36f8e729f8b42c405587b30b1635847d9492d83ea1b7c4964f21815642c43d9858b1f8a42bc273c4e713463c844a34fc5815642c43d9858b1fed3ece4ce90bb13892d962998b649cb3084c725460d89d61ab2055d0b1015618344e789dd0a4e39644ee8a010fd6208457b8839137e26646fa89509cb318344d68983072e0c4c4e780ab2162396432e8b2512a1396605587eb0c1a260c4e78a01216226b41cb88b912a2426c5b7c59d1cb11836055813d0c1a42c43f5882115ee1efc41c8fc50b532bdc842901516de149c7d98993063216a2842c21906e2392a7d9d0851f66409c847878b0f3e25543aa86df212d421649d88c9126d2dbe4e48c05212920e62ce83730f6d19762ce8bd48c1b02ac09e90b10fd6208432e8697005a1efc5b788390c192dbe4e0899f12ea24a44a148399072266c4d4895708b21b7c5344839873a20e4293839d16de22e44b8897f12a63ae436f8bb296df24e41898aa4907326bc4b9894112b6116436f804516de122a32ed0b10fd634c432e8839134e27244be839d164a252c2ce87ac8cbb34c44e0899f131625d41ce83d1164a250c2ce865d1cb30dd43db4e4d8e8e1ab241cc7eb0f5a16743df8d31107234b64b78bc9930a2db6750893c90730e7441c8b6d12da2c9449d4b6d8a4e409c552ca53129920e64c49027128120863f58e4c82030b2c3cd40ab820226b450089cf13ba149c7b08fe90ab6117422f80ab10422662055c10113e628044ee805d01de273c29387a5137e02ac09e90b106ce1f645448a4d107238cc72c4821926623dc45a8319179102ae08089cf13ba149c50089f311ee22d44d6813d0d2216ac4c183131ec23fa423087a30bb60174344868b1b1602ac696410184e2) (ReplayFast.packedGroup 6 0x26621a9c99d06a6273a898c93716a6255256fc34915be3682673cce71345445e37a9116a25f27b44e289b51712274a778c9c51706274a773c0471dcd2abe4fd8aaf14011c063808ef09c9b1b9c726512d940a1a044fd512b88c61062255c04b095544a64e9854713d5449e5b287a2a24b1e841c5512399ea1e52890c2eb0f29447e0278140a237446c4c1511d84221aba868c9f321a226b288dcd8b1359446650189f90e4e281a88bc2430da1445620b86cc9b37366c040511383ae06240c68550a22319fc80b4edb81b2154a504c5971cf203941b98edb0b2e0dcc50481370f65443e4e9910d931e268c8138946a217164c549510985c63f7a883c5971c1d44164a48991134a409c4ea4a578dfa295a881d01708b21e745a1510188e6426287fca3519f608740348442a1fb09141b590fb96fe309a87cc7e70f5943de283841721313c2678488e4a1b7436c4bd50f586e62372879d04303ad43c623686cca1df2c6400a50ed8e4a216a875c3dd133143a64c58ea70ab5439e5a68982a1cb143428886cca1c70bc417686cea1c3196c33087aca1bf11c47144b3f967e2702194c6a306521e8a86dc9c7213e214a86cc6650f5931760338c5ca1ab263c5a38978a17b266433190bca17f426403e8a310d9d42e67b0855b13b9428e02080430da53b6676c89c6a13f25ec188899084c7098c4b9489b9e4e226a84ec36b184d42663698b510d99141e28585070d992dce384837516e5425e84f89b896df1fac3828b6e83370dac60c40ab80ba066c31787c30155423e2cc87eb153507ae343871c833701743e181eb0335418657f9061136d098613089f6a0c342e44fa505587ba325a814c2cd0f35407e16982209fe3007467d4f71861a316a7a1ccaf003e42545c488c08e7f1cfc4fa4ea7a03e262a45dc21b068521ce1ba8c6090e342744e4486b90e2212c439886b11761b7c5da4e1b915a23bc49588009a87229447389231001139e087836d1ee233c2138c30b04820a3a02ec7c30156183c02e84e70f76350c70d82710dee3fc2138cff10e06013c3c582711d4e162c1b9909b1d5642a42ec8d5d20aa109c0de8f430a893fc685b82711d4f42a484d8eab0bb23a9c8144eaba11e268a753c1c920a9386e6a184e70f760c9402e87c304ae1c145388f7706e2161c71987bf1eb6197c7f889cf140226b447b8fa3133227ec8628ea7169e1b6c1cc8c331c353a9e50089fb0cfe3aaa6a1c4e70f7601743e180ab0c7618e41b38d430f7e3a9c7ad90971b7a07d483785690f661b64381865f20c23fc284bc58b1cdd3a9e1b386f71cb21ecc2b48e709a871c145388569212d139e02e87c309ce1eec6a18f770f56078c75389571ca626127bbc7050fe1350e85790bf206a1764851481f83c6207a273c7c300ba139c3df87bb1a86197c3d54d438e0a350a273c05d0f861bdc3dd8d430f56139c3ec8f7689cf1f0c3d5805d009e139c2c590989a871fc46a150d3a08e271a867c79b0f220bc418750cba19626da5d4c9ed12c21b7c5d450cd940225ac4df8fa313321b7c5cb50cb9372427c4ac8a67130d4326393897ea18f045c51b50c593e625444cc81c907ba0fea860c5d918cf1f2c5938c670e4e25ea85fc9c513e6263c4a3897906220f6a85ec99921772c9c4b650b786e62aaa859c9a3138a251c4bc90a5872e2c92851d0a5128225cc694899c9f973f2c4cd506fa0de293284cce6f021e0db47d680eca12f29cc837c07d1511412e1b58c2c9f5718e431d80151f5530661f48c18a01703240954fed842e1aba7e1c3e907d601ec1ae4f7180fa0d7277cc03f00820d7263fc67f0db631fa6eac7a30a7a0c7418d8dd49a7b3e8c69e4ed993223d5c70589489b5f1b747574d71863a1fda6b6c3eb02222a2269eca0113f625ac5338998820b035c08280ba98531d146144d0f80ca086c3224ca986e623425c3c6ff2109234672b8e6d067e086c070806a80bb1f0c02e44d1853e13422d4c45d1ee1169637b82c282f70c440bd840c89a7167c23bc709170d103618887a28387070c326440986da30d2131cb27139d066e0cd896f01562674318860f134e267c6b887030811066e131819b015618c43f586f7107210243df85a888131fac2cc85230f6e384473b43318b3223420cdc19b081227d474b87270f7e27f20cdc2630f76066c4ee89d51d2e1c9c3df89d883370cc40cd879f0cfe1a1c4fd8923114a2a1c74b83d70bc2178c6c78c1683370cc405586310c66183c2d587eb081a0d9c57b8f79005a1b6438187bf1b7a07d476c85a51482066a206c527169e32544cc8e9717121c94575898686631eec85f426392ea02ac4b986330c6235f44be860f1a7a3a5c3928aeb171225c202ec05d135627344f88d6119510176206805d0d0e433c02e83310cfe02ac63d8c1108ee1eec13184d30dee35b468783671bb6396471982509adb402c4ee4d0f8cfe134c37b86870f3e1e748258de9211e0f5c6b088b5126623dc4cc881b1df1134e4fd8d6113d511de4b987bb08ed017602e840d934e27244f687bb1ac2280202ec05d133e26744d18f870f7626b481287a509a50176198805d081928a64a48b53132124163d18b811451017605587bb18f630443078477120a2a240778d0f00ba27ca687ca8901de343c80549278a4e03bc2af49058c1e249c4828c3f86e630d63818c34920b)))) (q (q (ReplayFast.packedGroup 6 0x44c4d14b09a1c62c2247ece1719ad159e4a88a27135913661b990f521e6447a089c99d16ae26b2082c7eb0fca027c37590a3170e343c0898089010e159c03381591f92041407781b5036e044412786cf0da61d8c3b7909108e60aac3568ab11e82124c1a987c509b22c5c2e1919d1b0e34ac4cf45678226021c04487e5013e1bac8518b871a1e220c03586ad087a13842398be30da6093c6b691990f89044e04f86eb21462e1c687811f0ace044c441806b0d5a10f47d88c1d0ad7022c18745678d9e38743b58012823f335c3b4913282271bac85180db00ce1f9404f8b870d96044c1b38373049e047c0458e390176057c0b084c31dda1f12089c6cb01b6019c3f28b870dd6343c54e833f1cae061476e80bb02262eac43b811f05f23bca089c47317a6022c28385c1061e1f1439c8c1c813f1bac8518ae70ace044c84c8013217e2d4423490e31c723c643a188830e721d1406d915d14de1e6404f87a90ad60cfc0c280ba813f1bac53780db16a223e411290b71e3a03bc47e856d1e821f1404f85c3233a0f741a7519d9332466e54389849e830ee41c94f1d817615c40b0863c9e331e543c987eb19e9044e3758ae7170e343c0438113061e3d044158fc91b2233d478e45678dd6428c36786d30ed63c640898a4d10563f2444186ad0ace106c8cd4fc982b23f22415c6370b0615c22b3c6eb0d5a11a457390b7170e343c67a90cf0fca159c4158daa8acf044c2be87a90ace110c03381db0376058c522519b822642dc1f683ef037206c43de87c30ae202ec2c1916d233627144f989df0a523a628cdc0bd0a8a270c4a09043839239927a0c1130d96093c8cf8f40a0031d8c37586ad20021dac3b48de91a1e104c2198437002e1b4c027806b049e2af41b39043233a466c5898117233f06e4544519d8216467a8cbccd70ed21bac3698b51168a2f8c68789d309b2465c4c7836715ee092c5ad876f0d5a40048ce8433086e466c027806b039b042c0e6919f81c205028cec41b13e60d9c4e98ef902222a2471f89c5165a170c7c98cb09c7f152c71f519b8d8a10cc2d151998222059454480bb1f26036c275806aa32f335c3758b450da608943b5834707ba093c72c8373128e32a607d834e968b30143b78de8943b08944e983470dd6104c356874507ba0d3c67380fb1952251a26cc7ad0fd62af44c787b306e6251c4e980fb07ba28941a787a1044a2d14369425b8f5a1fac26689f3157a263c3d98373128e274c07d83dd14e2258448f88e3114227ac8cb87530ec6096c4f787270d021f2c38d8227144a00ac594817d09b2101c18e8a1ca32f1eb43f587b3157a0dcc8cac98f128e274c07d83dd0d9e08941a751238f86443a12dc76313de1c9c3408c7d0d46096c1a7482b90b62b9c1098339214620ac84c801308d21dac87191229057044c4158570a2131b3c3ca90e3049d427e6e38ac301123b5264fc98f0c262632101c57d221202f42a880f38b8640d2074c57d01d215442a984eb088a006c2098c9f023206dc2b740e98afa03cc3078ef5147602d479980e90826019c22240f3a30202f4079804d04ae080c1d689f312a226640e4831107ba0cbc1ff81f505fe0a2c242c2251691080e200832d06660c4484f82031196261c49d898f0392317c16f83e107be04a6420805b101503ce4638885120625ec4b88983127225e44b681c907ba0fec1d783b1025e04a4328864d09aa120407984850f922ccc709869ca21342bc6989108a30715cc2b781b72305464e8c38ed496b334c45ac518f836e3b525acd18f16b225b449d91919a6a26128c4c57d22fe46246e3518f92f2263c8c6c3dd1671462e2e18e009b8f15f46e38a3aa31315f48c19187811206dc8c2cac31de9460e76a81190aa2006c2ff8444a3031c143f28d0ca2ff154c79980b5003645f651d90310ae53b6e2cb8edaa2f706a40ec51798b1e29228bbc21b00d545d63f282f11e421ebc1658281061d45ce00e917183da3382713c74317a131e6229845714210f6630d80fd0fee203c1ec822b060631e47138802a2df271c4f085c513d545b665889e913e617144e7516b92f627845bd89ea893f127c0274eff8c6a3bfa8b4ce130d1a1cd28b3cddd062a1cd48b2c68f0f45458e37987aea2c31bcc87e4b05960a15028afc493088611cc2a58dfc813f170458b8161013e0924851515d8a0e1312353c3f907f60c0c353515b836e18fa570c9cf13ba27a42e28ae0a2b314a429389d0a2af082c11e828c885f118c2175153984e09145bf43d386060f4c6d24eeb814e05e450e414b81ce0dcc2cb8eeb02950bc68aa86ad01160bc48a98790a2ab1ab462d879b22a7128467a5151930a2e944b64d238fd2348a14fc29f0e3d44de89b89cca29f086c35741998dd237a203cc19902da01e28a5c7252296325a8a6c72d0e5e200a8a5c2130d5d2b6e56d8348a293106c36c86b4a28f005c88051458de62d2a8a1ce91133945063a38794a237197c88d4eab9d5627b289fc9c512e634a44a04a5b80263be20bbc1770a4e32ac3e984210ff6200c40c8a5b0696289407e80cc858f0b1c155513d84320dbc19e46c38d860d2422e8a5aa277091479e4e61807600dc73088daa27300c44a05137937a109c4fc4a13938a284c4f54e1f8632387a715c645042e01aa30dc61b1c5544d634087a2a2671b9484c48139026) (q (ReplayFast.packedGroup 6 0x284c4c789a30632247c47188a10f46150467382271b0e393c34180a304561fdc07f880e823b18642ad844d17c6073432f912d169e26b2089c0eb013e1bac2d184cd04b6414c76c8113089a2f8c0e686191f820b943408b4e82270d4c082c6191b4103ae04f86eb0fd620e45378af716961eb43d785990b1e03ac00d801d020a044c3de87bb0f7206448a18725146a07c470c844d023907c64ea895d1362346c249411d8c463682089c6eb14de1fac57b8b4b01d6007470c844d0f5a163c41c811d0ec61b3c112824f21c61e4c39287bf0f822c5c71c81130931047604f86eb0fd62bdc20187c3023a07366fb81cc823b1bac3f587ad0b1e2bdc5a580eb003a386420187c3107229bc04f83ed020a11b420b801b023a13643b580170cd205340ae81f1072a3e6a26cce19089a1b3c112811288071bac53787eb15ee027c41c84d9013e1fac375883914de2bdc5a587ad0b32163c075801d1c321134201864319d626244c88955130e2cfc2494ceb962e38e46158ceb1cea2c3a675cceb136626ec2e78be49ceb2d0c6d08623128933ae2138e4708463d242f185cf11be246c4af8cdf018a1a8a082c0eb0dd61fac57b8b4b003a3864236844d107229bc00d811d0f5e1eb42c785990c86027c19a8339043e41cc16987930f361dac3b190e10cca19c400b87e3020a1f0c58b8ceb1c7325444cc8b4313b933ae58b8ceb185638e45878b43129138e671c89d118d2158271cc5cf1ada2f944dd4d6d884e3d22675c9891322261c742898c89b313644c886811329136668d879f07ba422c7498681129104161f681bb029a13648968ceb1bee0e7408244d989b233ac6b68df79cea26626b6c105073a37944ee4ceb83e2073226cc9cf131226741ce81f081d71bac3f587ad0b322d2c53784d901d63ac437587eb15ee2d2c53787ad0b32386426cc4731e0a022c26c40eb8dd61fac5a58af701d63862654ccdf146930ae4c489c1027a38c44e14b17985645644e041f1984a325a0e6c991132a2ca44cc40eb8dd62f8c3f587af0f5a163c5a58af714de20e404f80190d9a1b4c3b48b51044a07c40e6819101d61f0c58b8b4587ae3ffa58bcb45124a2c5a64bc9a5135a2ca44d44b45924a2cfa334c6330b8219a40dd4b3f992e2662492cca11fa60d3a075c09f0dd61fac3d6858f10722d2c3d78019032229bc57b85990f8a249405e8ceb01d63d041e78b3f19522d1266fc9e113d21c9c4f24ca9a2b2150429f8b572296173c1a78c6913a12cfe51a8b3f168a31461598bcd8a822d5e4df842713f52d164c4813d069d2cfe3d09159167d28d64f089c3143b257c4f28567136524961a18e55076e23f20c8c19106860f0400688fd8a42433a0c8c33701d606443f141cd8dd61fac3d6858f0b322d2c57b8a6f1072027c3928771039a1ef43dd87fd0bfa073c33c860f11fa26244e0894118562d4a47ec8fd181226444ca89550ace261a47ec9a51336255c4d485678d02124e21386e10d39073639280191bee3e6c1ca87cd12a226641ee8ca913b9056e1ee898c813f1bac04f801d0426216c0ad8cd70ede1eb40e685990b1e28d20e6c15b19ae1bac04f8e5906ce0074109885b0ede124c3d687430e8a1c941b986b1232e07342b380bd20d62d5c4c491391381159e1a18e55072a0d4c5ab8566892734345fb8a34839b152c1a18e55072a07320adc44d09261fac0ad44938dd6027c10986b1170e2c6400e87ad092628d46868f0508e613663b482ce82b7027c109885b0e8a1d0c39286eb1cb20dcc1b386451f9e1ea43b7815b124a039c5f8415b9f9e056c0738550839b1f342b3415b8d62106c8ca8bcd0f8639548b68ca3017a15148749139186d027e375809f0036056c3f58e3909b22af41b390fd11fa33745a08c5108de104c236824d0b46013c3569147039a220a47ec15b0fd6027c3b7900089b3027c47e846f013e23f4209815b0dd61ab439287e5089a38e43f584d91b560dcc5a287c3143a2f365e68cde943b056c375809f11fa104c356876f16821fac50e898e99bf266466f89dc979b2d5c1a94b459ada27744e98c3d13a123f63758cd7168a23f226cc15b0fd61bac04f8edd1c72168c00d8bcd0d5a220c3b780e11682093c043812109b130ae8ac8c2a9dbb10cc2318bcd11f938e60ad809f0dd6343c48c843900d61ab463680e70f5232262aa8047067d056e04f86eb15ee2d2c3d687af15a62c4447e844d08261ac435683391106056c2c785551cbe170c6518c370ab6158c2978c68986f250c5cd89d282b7027c3758b4b15ee23f43d784130d621ab444187430e4a0cd419c85a508da105c231844d0f5a2c4456985a3186e1b3c3b58771228e073c6448e3902b532262f68c8882b71f144f4815b1f02065271cc5ab0f8a056c0ca85c3189a27744e091591d3130de04f86eb16962bdc47e8ad31622104c35687430e4a11341128c370f8635b44ee89c113a245642e78e989adb31344c689c3128a45645a14cdf92a2273c2938b42986f044c58bc99909333a5c4c241139812041649e899f1f0e2d0a04fc6eb170e027c0828af70f5a23f424c85930b32124c66f811289333c142398b09049e3872089c6eb21462e1c0828af711fa1ebc3d68ad3013e343c2d18c2900d6036c249846709321ac435683350e4a2c2400981591f9203bc0da81a9186e06542e1919d1b0e) (ReplayFast.packedGroup 6 0x44e018837116b61bac53880eb013e044c2cb916d0f86409426688131faa42e42268402902700c41b88b5b0dd629c4089859701d645b43e1809f21b913363318998822700c41b88b5b01d6027c5098113133217244c687c3130a3a5c3df8b3e822703ac018837116b6284c08984cd04ba25442e487c3128913364ee85c90f86274212dcf611449044e075803114260dc45ad809f04b625244a8893d0b923a5c4a287270225096e12d899f04bb1864512425ba04e36144ee41138f7e2532069c95113e626644f48bbf13b900c62e18113099a034c6d5837304b600c44a8896b1332072412e8bf1017a037c182cc8d160226fa12ec1c907ba277407d83ff025a09741a740318b86044c069825b1b560dcc07585c9060a00c4651898d13a228944a240318b86044c069825b060a36ac1b980eb099a027c2a880bd0f7e1f0c8828875102600c41ce893c90eb276439390ac8063204c0188df68ca73ef445380810f863ee2182c5c30226034c12d85c91b560dcc37580eb099a027c5888bf11c02037c073841b1146323458c88751a821114573806909ca43bc18787950ec60c144f0895f1366337c64386e118f90c163e1863b1f05096e6d583730dd603ac266809f12c227ac4f9825b16222fc470080df0836228c6468b19136a21d422286e100d2139418787950ec635544f740d381d6170c08984cd0b2e15f42c9865311022874069857d0b2e284a069c5c90b2e034c49d898d1b0a1f0c4c240d38bba177c2c9857d0b2e14e4192802312ba355c4d88045039240b4097402387ba18640118cb7144a24dc45f893f044e0c1420788031666205c3fb8b6501a60c7407e8d4b016528966228e92943b25444b589f3133227744df81c9008a03ec0964881822615f42c985970dd603ac2e184cd013e220400e8e19043e1134236806905a614948848763142628744a8899913ba2b3c1ee87a1144928762cb857d1426172427485970afa284c3e19105163e1c9c59490ad1bee18642b1839d1fa522066708b8b03da0b2c1698c1d1c31194e08985930afa027c37586530f52220419d82d111ca2e2c50cc01d19c1220607585c3022613342cb857d0ca61ea404f8341017a41ac1ca88811427263c4a389d3224603ec71889de910317242be859709d21f0c3df910510271f343938b1e8ca7044c2c980eb013e1bac3d783371026194c43a8839803a104c70c46538ca601a48398f2090272dc40894653a19e139479090e3061d133604f86eb16b613343f2859305c20f0419b87db001a433c272855485c31f943f1874b0ffa1d24073855505c2007422244e997d627444a2895f18d23422089c5c301d6027c375865302260d4c85b87bb099a1f943de87b922de161c57384e90fc60e5433485c5128a289c4d046699282289c4ce44e9968a1c943fe84e902d62c2416787530cd2225448988d71312256c4ce89c3139632bc18c85c70d02065c38d8349109a12ec68046698b8a2872329c0eb013e27ac4e2898f06a61eec3de87b913be268c4f7831918c9146e395805710be146a249c11306a613342c3809f0f7a1eec37590b701d6124c4e289df0a5207c2249c493128225244a28bf9127d124e0e4866904572d1482188df113a26344f0891b1342257c4d983190dc2109c29e8ca1044e0f9c4408d330456356a1a9c6eb022642dc0758353092645b426c80eb22da027c37590b70ca625244a28c3d150e1c9c49e87c11299194e075916d0392194c64f864c8ca7072432986699cca270a329c3dd0a2b072427bca831d0e1f2c3268653073e0ffc26b87ff0c26187430f8b3311be2f144af44d992a2126682189e889270d4c37580eb013e044c85b87c30f7e197c49988b511ee25444b58999139e27ec4d6912d044e0c643d18c0907ce34cc112822b148e283c4df8b570a2a0114370848e88072f8c8968b4e86a71bac075809f022642dc4b089c513d627cc1a987c302ee17844c789a30632251c4f5891f11c6339c1f382250456291c4da8a13008a1b84245848f0a3613dc50c435381d627cc04f89eb22da05da0f8c9c5142614f208ecbe5023905de54387cb13461c9c08ec7c113dd044e075809f02261f0c3de916d023a05dc4e98947138a43d45098b2c82ef047408987c3013e1ef4075916d162e05dc4ea89c1128643d451189b082ef044c3e180eb19461ef408e817703e224ea0bbc0eb22da027c58b832507ba07c445f88fb10fa25044a48951165a05dc29f41f181d645b404f8b170dd60dcc87a804f0abe156c32680ef089a06f45f18141017a32a462889cf039b271c5f289ca823b044c3e187bd01d645b46518b9b01d6044c3e18b1719460d4a089c0eb013e1bac08e811321ea07343dd8ca303e20b6c1a9c9d305cb2d4c4c742db83e2328c5a282db133e2d4c4c242db99460b6c5a9822313110b6e4c58319169e346c3b18ada844707245a9898d0b8a19320f8cca3168a24ec49e89411292250c4a283191d021a0456f87631299073604f80eb023a044c87a835303e2073449e8d6112a107c604f80eb023a044c87a910e839b414c30c8fc116a6204a08ecb4504462c5c3dd811d0323274c29389c4823b3f5458b85ab1f0e3a9c3d0811d1382271c1ce85331d2e2a1c1c487270e66177c11382db071504762939052822703ac04f86eb02260dcc5ad9053023a25844da89c513d6))) (q (ReplayFast.packedGroup 6 0xc1223bc59708ed1e6632181138226277208ec799023a0b3a084c10d021243bc01f47a78ada06dc84c474f818e14fa36ac02300820d9c249467b8afa0dcc0a580e51c2918fe1b98bb719e206ac879461d9c2e33722b4ca0b08de09143748e1d22763b148518c231926431a2a4ce77011232740c6c6730cf606340ea44fd8a1e12ba265c5f712122aec3f144bf86d63182252c4bb0eae1c6a20ec5291b1a1f2c29e82c102f2136c59987fb00ae20644288869083a12fc0668327094a45a43d144bf800e029c5e7441d8a5214f426d8427083a1cd425280cd014e02943d1871318ed129629e84db1a7e459c50f448d800e029463b8db709fa1302241cbf10aa6110430444038b2e052c5048a151cf205de275860882cf163c3a7411d8a4a01a418740d3808203ac04f80d302ee27aa069c09f0082008c04787c306e603ac3e080d30f8e047466f87ca823b184c5f290890c99034e4a4904313c1023e0478041013e347a047c02306e601040758415011e2a1c49e408f9736184c54389a0804701040758b5b01a6047425280230742184c20189a08047059c3df86eb00822d6c011809f023a03ac6d580d3094a42dc2c390c30c3e187424189fb137e2d5c502808f135a3fa447b89331a3214f424687a1141e0a6c1c4408f872a023a246c82512a226b47f488f7116a16ac06080c702ae14f43d08d33053a0e42241c09f0082047468f440380822a1a0b3cb5b01d6034c020811d094a18640758b5b01a63d840209051023b034c5ad804101d6027c3e187c102ce04744f9416782ce1f2c1d0c61313d1059e3098cde81a7008c375804101d6034c0b389c5138242dc0e6cb9b1281059e0698b5b0dd6010407581cd02ce1bac04f80eb00822d6c06981cd0742275482887c31e92109c4d890f5186d0e86375809f01d601046d58b5b01a6073485b85870806151405e83a08807100c2138b9b1291100e5cd893e87432e0419f41cd93e6277485b8b9b12a104ce3e189e881a7027c5ad80230082034c87a8133139e2d5c59641338dd6027c0208023026630345f1844d150e15647c3855a8267010404f80230f9e0e5419f80bd0f822e0c0e640d396b60104075813301a6059e54389a3023b03ac04f89eb00820472069c09f01d601045ad802301a6059c0cdcb9b1275059e375809f01d601045ad8dab004604cc2ac85a30c9a07244a08a87127a06440b38f1b048a2ba40cd83eb04b7308451b4191849605b65bf835882cf239405e8482826725445cd89f281a715641a38ed901a6096c4a840d381a628943e589411cc6149c349890481a715644a3819116a5008e3758dab16b60104075809f172a15f401180d3131e27ac4a389f313a60f7407d87cb0e4e27bc3b186d481a736ac2be8b5b008203ac0698ca31ec2186454387c3133d034e0118dab0afa2e545ad804101d630dc069811388062542069c0eb00822e5404f864d150e072449e894917ca1f048444023a2c236ac2be88e1172a1bac5ad804101d6027c19281131946008c06989f313a6277c54389a30a5e23a4718855b01de11345448abf07d63be447290f70a961062069c0eb008236ac5ca857d0226328c61b86eb013e03ac0208dab16b62e54470857d0226328c32681c91292254449f8945126e1b84297864d0ab611346018be31aaa4222011c02313d605dc4f94023994614e42748c37194614bc06985b50b6e193432584cb02da0724011893a822736ac5ca86eb16b60104075809f022604cc3b4876b0ec6059c00e83a1002d100e12d8998874323a42be88e111ca02f42a487c30f4e441443a8be5163d059e470857d11d2428c670824b22e628745c0833c826723a42be88e102661b3c3668aa317a611cc19e808906821f0c24685490b8104ce2be801d0d9a1b3c209846d026618fc474906d0a921f0c0b385c0826723a42be8087049e1e9c2a4906c822736ac2be88e10dd6044c88a85071cfd044e04f8b9516b603ac3b1875311c23504259906d017a1f0c440404181d6027c37585c302262af41b38b5b02662e54470857d080623a42b48089097e1f0c3df87a7096601043a9888117da0e82020c6cf0d9a092c20b804091032c7c43a8a331f5121d64a8896b13e62ddc4df47a78f4e3e4c54444bf82260d9c04f8133080623a42b486eb11c22e545ad80eb10ea2dfc1f5824b0082239407387c517c61d8c43d84170e4612fc48082c9067921d61b38ddb1512092c07788e5017a21d444085c91f69220660f894690eb307c4a2481393a627742e489d08ad3044c1b3809f0266100c47486eb157a15f45ca811b20de0d743b4824b21e20102201d161022504ce089836716b61bac075809f080643f455e8813026615a2409d0f5157a162c1b3834122e623922b4cabd0b1643d48b687c306ce0d7412588e5017a1efc32f89cf1faa2f32201c0eb02260d9c5ad916d0f861bac55e809f22a6204c20185690c7622cc1ae48138dd603ac2e1811306ce2d6c8b687c3148a454c04f85c10f7e141c409835d04963c2400d915d00d24112409c367013e1bac26690ef049606d46ed44cd91ca02d4784440386ce31ec6088ddb1512092c83a801b18e9044e075809f0dd600c41b88a7116b6044c2be916d0f864374075803106e22d6c3758a71022615f4266916d0f86409418c8b450fe2161c026895113e607246038c2f07fd) (q (ReplayFast.packedGroup 6 0x25543c787030ca626242c785f71b461ec4170c33705c1194e4c387771322264c36e867f0f32262c2c1865314d11e66294886e8f1f1eb453785990b1e262c753857508b2261a3bbc7e70dee1d0c68786af0f5e21fc19a87e28ca71f9c3d686530dee2642329c993130e114c22687e70f5a1ef4382898512aa194c3f387b9132a1eb438289550db2241c4658ba7127601142b785730c6e04640508a410fde34e40624653994a25b22bac6230ab513b62c190f889a30c941cb832b09a2420c82f44d992be32944f044d190a6271a1a9c7e70eee4362162ca2913a907660ec819484ff13b42a7408f81160fca03dc427127d010e1b3833e807b252c4eb89c91326121c4f64033a16e162c31f8ea3021e09fc24f8574803f1ba436940178026358a00ac2c50515004e00b80150026007c26c8798803f005400b8013008600f40479095060e377c3818033192a007c1a98593095a01ec423911309a21efc32944d1802e0054009803d146e153441d825d10d901ee00b801500260d4c04790950e0600f40218593095a10fc1838ddf095e144c00f807b006632545df8eb510da22dc63887bd103d0d4e0198c95003e005400b8013008600f40479095060e377c45e83530b3e121c4364353802a005c00988bd008600f40479095060e377c3818b93095e047c28980ab1a5e247203dc08f212a1c0c00a80170026010c01e807b06a61e6400f84d110da167c6218b730f1e12ba3ccc08f212a005400b8013008600f41838a3700f6291c2c380ab0c7a15d2268c015002e004c1a988bd008600f40479095060e377c0198c95090f03ec6954353802a005c0098043007a023c84a83071bbe1c0c2c984d9095e007c289861909a621b40e48650811f005c00a8013011e0d4c7f9848710da13446cf884a89a3023c0098015002e136400f804306a63fcc08f88c108b200cc64a8ecb045e1e7c5a44487802a005c009804306a63fcc08f88c1011e136400f8033192a121c8818d6686a700cc64a8013002a005c04784d9003e0d4c43684871ace444426888c08e3314bc272c62316a5121e382808f0066325412e8ddf0fd6163c3db83711d4235f21a9c691011e165c1a987e5174222cc0098015002e023c2cb88a30066325401e8d6718e2394c6be4353811e165c53d88c10cfe004c00a8017011e165c451801f14f6230422c8033192a441c7658d66811f005400b8013117a023c37580ab123a0d4c43288c1006632543828d67090e22dc3de88c91091121e2948e84811f005400b8013117a0d4c4328427090e1f943f58ba1113e2ffc42380ab0f86023c83c87ce890f139448e8017002a004c1a98865117a109c38c88c10a5214f424385c5003e29bc6ef4719802a005c009804300f61b4a272c015002e004c021807b0da602aa1f8c5c50a790d4e00a8017002611e4021811f0dee0d4c6be908507e216940198017002a004c43543f1802a005c00988bd0086047c055891d06a635f437b908507e22e842e78529096b106c29e43f18dee1f943a186ad0886139403490ce86a7005400b80130086047c055891d0dee22f419283530b86173c45b87e50e861ef43f18c130753110c3564353802a005c00988bd0086047c055891d0a521bdc59388b70e8639f429e408d8dd62f8a019ca3700f629346be8015002e004c0218833007a023401983a910da0d4c25a87eb060e163c01690950f5a359c36c86f710ca08041f887bd1b9e2e821f8ca3700f60fc41b044b5875221b46ef81c90026005400b8a3700f629346be84b5116e0d843de83f089b315f445144b586c20f3c7944353946e01ec5268d7d002e005400988bd06a61f943f58ba11a8a377a1a9c015002e004c45e835306d628dc03d8a4d1afa0ea443680c9096a007c5fb8015002e004c45e8d67146e01ec5268d7d212a1c647f986f721fd1346021807b0dd61b4a25ac015002e004c1d4886d146e01ec5268d7d008612d4375889a896b156400a8017002622f4055891d0c462cc4055891d002a005c00988bd008600f42e28ddf1e860c1e2cc830687530db41a9c017002a296a183c70315d90c161b88022825304a411a80ab0f8642bc7168129046a1f0c8578353015508d64f9916d09b104a611a88a70dd636ac09483050aa108d653b84b513e61e644a881c913320f7449988b5130642bc1c086f70f660ddc12b88251402439c59c8233046a03bc50e8a051f46431434383a907560ffc18388411086204426887f4943b1bdc2d28ecd1b8d284e3e08a04896b12d45008e2506ea209225ac4b511670dd455944b593f619fc4cc898313e625448578381116608cc11a87c306220f7449988f7116a27a41d087a3231a28e40568ccb01ee0ea41d58827101e200c0aa85c7096a16e2459d0e71331229e50089f30f3222cc4538a010afa281434386f71d9a4332459ca011a7a229e3e0909a9103154c2758bf0825327cc3cc857d0f6625442e188250252012c1bb8b110aa6027c275844517ae2e7c307851319152096375895106e220942be8a6f025227cc2a890af0392170c3e183a10c99209641288758b1e044a094c9990dd60c141b889830622244412b8951126623dc5378ae713e62e840e4819707ba46340778a5118be0ffc4df82b9188e04a4183482594f61e643f589f2860b0c1406f8376860b25ac4a880bd06ee03ac4f987990392) (ReplayFast.packedGroup 6 0x88e4ea82c50a5e27820bfc7e50f5a00f42cb858f0b2615f401787b90f7a1eec651822302fe3f1a111c1e3133e14bc4d0417f83c6322c4b78d21133e268c49e899b18ca0724350847b0ab500f63f287ad0f5e1ee43de87bb005e00f42ce83730b160db439d8fc7162e078c4b78223130900f63f287ad0f5e1ee43de87bb005e00f40bf858304c20d9c60286d521a608ae36a851b04562694425899084571b5428d8853045624ea429c84b1872214a115c98f0b8a08aa429c84b07e2268a425c5290632311228dc95f1342263446489e284c31f943d6817f0b0600f43dc87bd0f7600bc130851b0f42128442589e112be251471e89c2909714a4334c669138d146e51b86690a3626cc4af8977128a311c71e466992e6256c652899c8a37146c4b089b5128e00844bc451b952a3f2a130c02d146e09844a08945128e01ec1f8c52907e109865a2892d04c2128428d852913be34a44d0451b938a26741cb8668894325dc294897284c328dc130896f18a22d3a130cd3104460e5c63087a2844726a4340840c82ff088c3dd8b170fca1ef4017817f005a34c425082610a362704852899e8a372c5c28d862316a6212a28dc98d16c22682130c7bd0f7625044a48943128a188c429417f844600f43dc802f04c205fc49c8941129224dc49f86810dc2330a0bfc02f0f7a00f4111884702fe26dc4b89083135d05fe01787bd007a088c423817f12f6071618984d082ff088c6438223005e00f43de88471b7e00bc3de87e50f5a00f43dd8b170446211c37080450f7209842d18021084e240c44289770a36053c1cd80c70ba207140bf451b8d02190c3d18b230e52146a423c96f133a0b6e4d289570042266a111c7bb162e00f43f287ad0b461ebc3dc87bd005e0d9c0758c050ca63d6c5a7899f134a255c4cd9111134d00f63f287ad0f5e1ee43de87bb005e161c7048b1719460b6c1b38c050daa211c869803d221e088c49e893b06322a92111cb170446413a16dc7e51c121eb42c387bd0f7600bc6498e090f5a161c01682da9927078c4b7899d133e268c4d0893d0b8a2cc2646c089010e1db2645cc510d0201dc4d44b238d02322c3708c47164625ca645c9570626254a643c93712b62574717895298ef0f5c4d04c6592ae1b844cd40bb81760202630cc5121b61a044a68b25139524b6496898498a334ec4bd42db962e0b6c2504a37946e271a623c313133a008449e403f822200fa622cf5b0f45310e4eb862313c513966dd89e0805f1bdc3f287ad09ca00bc37b87430d5e1f943d7886985020bc2272c02f0dee1d0c35782cb0d5a1f942c788690f5e0a0410e90cf003a3d4a017c7430dee1f943cd8793005e021c17e82fb0f761ab435781f50f7a21a43d6915514de163c2ce8665162e3d4c3f1801b072a046c1b08d310656128649c897712ea13944b6402f8e861f9437b8c5b0f261e6c3dc86ad10d21eb43b684a122aa163c332802e85e3455417886ae985f2e6c4bc4c298b0e1bc4234883d0a2222f260fc6f9185130363e785b7072a05341c94c0792ce1c9c4b14c0388721aca03dc07b12812fce72d8e709607376c5818a4c96ab17dc5aa4bd987ae36925e9c61912e92f3e21b806a979b257c308913084df1bfc5a5402f8fca1bdc3d787ad0e861ab435787bd0fc6304c8ba8443005e104c137801e85e30bc45e2c2cb061d02d6788801b016a40cc7fe4869903e1d0c3f286f70f5a343c5ad915505e20c3a070c0e110d12d6e3f4887f219e1f8c290800c90d30d9419f473790d21cda06dc0db01012c6e58d90ce86a712447a8402f8dd61d0c35786ad10da1f940178a6f01d62d6c1bb8767049643fc10e841305a20b2c66b87e306a61e6a5d0ccfb0f5e0ddc68a861d21fe11b47d84b9f81de38c25ccc98919022d225c6d17706792e0630c80ef0ac52dce39c8ce496e30dd45ca4b098a9e2fb42e04aed8a1a06dc00b4adf848a1bbc87d4adb8dde0d8c8a94acf86d23cb255bc6db1ccd0346096812f014603423b3ce1d0da633847d88ff08ecb1d943b3801680670db46788ea3156e00ca55dc1ab03520d82047c089011d2a8e07181930aa12a0e2cb837301ca051a52dc47121ca3bd2523c529165d28de8b58948946b03242a24a3392ee2cbc4a24a318e1229e2514c18700d5037606e8080923b0d9c7388087036a09446ed41a38a520acc29e8423018e03040d147018f7e3b2439146898d1233f2104c43f0e0100561048015200d24062318431094d2306237856f0c6a22f62b987a70add22de7678f0c916706a433a48a78d5e1ab410d844100d5228e07385f90aa1021630989c48107184c4da40818102021404180168e7b1d8c034873d0f2a137c3e087231202372a44fc2450dde372a44dc20106222e62436c59d149521963b5886490d7188c4f448658ed2005a429c84b10a62c5c5f987a290a71a0442987b91299214e70587b91a35212e5f98989127642944c242db962e328c1628bf3064a1e8c859867f007a1bac16d48498f9e281a423c3670589210e1b28cf09083153c2a8843b1077039c035483388ea2b0c412c01b1e65207e3a18ac8859f2c2416741fb81ca017e2c88da2800b07ec002805f065605e465f47e78092340c0878b8d035a2f622b4d13b0ad209145058a31036a0d723c7c0370eef00e40fb88ca8ca71f9c4c987770f7626343dc8c05132a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26bc667803d06ce23a43dc8b03205626ea0bfc1c500621c140178703009e214c0bf41c5838a08ac274817e8457020c01886eb139205fc3818705009e00bc425417f85ca1eec01886eb0456264c4a5817f13ae310c5a9417f845600c437587e502fe020c4e487b913fa264c3de89a706321eec4f1870512ca252c38189b9005e27d4172857d0f620b844f68613039221341e983e71b321cea115c17f0f7a0b943dd80310e061bac38286d9005e07143dc822b130e194c4ca8c9f165629a480a844d0afa0f62115c0310dd61ef438187050f161ef401886eb005e1ee4172870504563d6c130822f06be1164604899e86bf3d6c7654261969e255a115c0310dd600bc0e287b91eb61c0c38286d90afa0f642268ecb08f507163de808300621c1485441c386b60d6463a801904a1069e09a835e81071eec0188703034e26cc0e1893f038a26d404185c51735071601887050e06069c4ac81c3127e1eec4d986eb137200bc4db890f1122234c17287e50c861ef44cd9039007a07145868aa119d2261a0e2c67f0aea1e8c22f845d06420c7c3fb8e9d0d32203a0e1c0310e06069c382802f03861ef43f7803c838700c438187bb034e26cc375802f0e0a0b943f289b5010617143de89b5137226dc33f89591122266c01e8ba713621e8c325869906420c7c0e141a78a720b943dd80310dd61f940d381c50456278c1308ba70fde27443d289de84c31eec3de80310dd6278c382895f084e14e428d83671b7a07d4406422b8a72069c0e2842700621bac38286d9005e098411583671b7a07d43dc8fa08457069c3de82e500621bac38286d9005e22a411586530f72211c5a789a6908f211c4ab83191479211e4648e728457069c3de87bb0a72098401887030e0a00bc3dc822a84c314e40d381c505ca00c437587e5174e09843f7c7e50e7f167456a4261996627b443789d2838b1ef417280310dd61c1401787e513ea09840e28f791a4e27ac3d289d4838b1f9401787bb00621c144b186eb0db2252402281c509ca41a20e2c55912c625241b38aa11b7a2c3c0fa8a40834f14e401887030e0a00bc3f2817f034e349c39f897b12921ef40e288468e7f1f940bf81a71a4e00c437587050e7e25f44b2802112951cfe01882e50e0a1f940bf81a71a4e109c39f89531bda24da39fc7e502fe069c693873f127200c436c82e5125a231c48187b912fe1fbc02284270a8234e44478f1e925b109c406473f804232943de893c834f1eec01886eb0e0a00bc0d389e112be278c4bb84271da5069e3de80310dd605fc17287030e0a00bc3f282230c461cfc7bc8fc7165625f40d389648e7f2cac39f479d862213461178b4885cb0b9429484d100621eec37587050f7a146a172c4d100621bac3dd82e516b21c143d08b9889a300c437587bb05ca1c0c591802f154a1c1454a8b170db21f94693892d008a13442508367154236f42c181f50f3a2714520c1c912191e763ce8a4089a31eec17280310e062c8c0178aa50e0a2a543ce86d90402290401887050f760b943f28b171a4e00bc3d087bd09a22672042c08513852d664f1852913912c8e4d98529135d2a964f08529138d2a564af852912b524b64a0852912890b963f282e5199e00c438186eb125a15f4550917f1b8e045408b8a95099717dc48484cb1d82370254ac2e5125a15f43f2802f00621c1455087bd0db21e843ce81e312de26946908d06925b1f941728ccf0f7a1eec01886eb0e0a1b64017892d06ce2a8447487b90b1e2c0c1128bf303da2dd41ca8a370a5e25144d08a2713bd28de4eb8b3713b124b63de87bb00621c1401782230a5e27844af8977194a268243ec0f912610b9601887030e0a013c01782e510a713a4425cc7102fd13a63f28ba702fd0b963f280310e061bac01786d90e0a1ef43dd82e5202a46243dc857d0f620f6422682e109d2264c534899489d32d143d084e913ea278c4dc8965134e27b44a589fd0c2607245ec83fb109a0c0c1cd83e70e7733fc02d892085c300c4381802f0bee0b8448444e9968a1e84510847b94d2259a1ecc56f0ae6460c0db8ed50aa50b963ce852f1366257c4c6901713c50b164c5852f131905fe01886eb0e0a1b64017817f12c626444fa8bb50f7227da0bfc0310e0a1bac0bf897d12ca1ef40d3cca5134d05fe17280310e0a05fc3de82c482ff05fc18880310e0a1b641ee8b39144203bc0d385830f72259c81e8572834f00c438281e3034d0b96018870512a625b446487bd12dd05fe01887030dd61c143de878b0f7a00c43758705005e05fc130c963134a264446489f482ff1ef4018870502fe1ef401886eb0e0a00bc7d787bd00621c1413082c592da2554652898484c300c438287bb08b219fc765895f12a614bc5fe422393aa05fe664899e807b26dc4b8899b194a2562018c02f0fca1eec3de87b90f5a00f42be858f0b2e328c018802d180a088c698817f058a2654130898c858b328c0bf8b45044634c45ac908b18d209863408e8082ff2d144cf89d3128634a44ba40318f761f943d6803d0afa163c65185970b261ebc3dc87bd005e05fc1b3822304c20b148278031186d0b1629782c505ca251a162c52f179a14bc5a282c51276261c0e487a5132600c432642c5858a2efc49e42c58a5e0c645a9887d117e23ec49f86e10696089c727840f19fe0f62130c4e913bd) (ReplayFast.packedGroup 6 0x188c4cf41c18c3e070220ec41d05651f9e1b485890fcd2246071874d0d5a110421c806b223a036243cc03f10ab056405d40ed8b7e03b21c7c559071d214e0128eea909b18642b14493860a124a36acfeb2165129634384a482d317dc69140df860a1b52040c0df0101057e0af808082b30564040416382c6020208ac1150101035606a808081b3036404040d781ae020205bc0b70101028605080808037006c0b44019803205a208cc0190231046e00c811a909725044a28d8d12a1211e2e28ff6904b038c2fc843f0aad1fe64f489f30c2227723f8c3dd12d91fbe4f981c912a10e3e1c790130abe2cac07d893e8fcb084c0f94255939e09544ce478b9e9e27220b0c16101011dd672c80db067d08ee106823a8cd3160477f40ed821e0db40278fad0c7e03b2090c0e506e6013c0a581210cd231c42208df90ff20d02334c669174d048654183730b2e2f0c0d48edb142a048239dc0e51ecd127e188905c83af043c1b68a0d03ae127c55541d786b605240a3907d01c6075a378c6e50d2e29647df86e51a2e165c5698ba119da1d9a33dc59f0de21eda336c6f108bd19a61b9858b1cf219ec3368bc28cbf0eb41954653964e3a942e18d588c3b0074237861c8bdf1bc42348da90da516fe1b6858b1a0628342f78c6b0b7d17be2c58a0d08e2340c0dc84e68b7f3cac2b68c228aeb06e485f450183ea374a248c0e51c0d0fb62c98ad687671adc7b580ab076615f42c990a1212e1b6c08843b3805e2acc1ba837106d604a435b8eb90eaa422482d8f288653297c4f6429584c60a062c7827b8e0a2922088c0f3212e00bc7b58fa30e0a3d6c13187550ebe1d840888eb904f62e3c4a6411181e6425c22c87550e0a3d6c1318371141201344a6825d132a09c435f8225160629346ed811117c109ee22c8619189e0ecc5b4856301f2386a121c9fd13762b144ec41db8afa29da0b3c5e70b1e18bc3f88a71060103ce182826316e203cc2c9804d0b1e15f4379802f02ce286412181db0f5209ec026828b061a044c14a828085c7219436842958bde338436984130aaa1f0c05e9035220a41943e48b2885031f0c74b8a1712dd09ee140901f044201a479041db8de6076a121c6f306d60ca20b3c0f304c62dc4112824502cd076e147828d14320c341104167805e059c4cc8b3f142e25b20b3c57d0b1e0f741a48311127225d412e897882cb408c4c740f382ca098c3798e2506d638b45b8802f02ce04a43b480f3052a076c36982e319c1076e11287c3168a34c41a48b3f22a103ce0b286f30f5a38943bd80f304f61b2c25740f38de6098c0b287ad005e38940b3877d06d62dc40948e2d0da61f0c079854f0aa2125c05e87c3051607d4698832f1fbd059e3798a4882cb098c712836b1c5a1bcc5b881670486140400b845f0d9e1b34112823f04ea118c040816503b6179c3198b0883b700bc09481db09221e5439287c3168a24948a841db810205942a7855318da40340ed87c30b7e0fb40dd450188ce1b4413d84cb8a3a12ba0b3c263052a090c0b342959c4a0dac7168b710de603a431785e70601059e13186f31c4a0dac0178e2d16e2059c09486cd052a022423982e39f62209214ac01721ca141c3e180f31f71059e0b3908d0bce364c6a085c10eea4394319910084c702ac379829504862aa4131424384863b1a131c50101561bcc00b90e501561bcc17187c30a02005c2ba8305005e2d1414a8ae71c3a1b3428384cb044a1134131457586ea1674712450185c62dbc05582e308f61f0c01783050cbe42f489689ad1faa2d3a131c14d0b82170c13190d5020a414a265cb4522350a5617180ab0f8600bc5b7830510ca0a5423dc58b021a225a14ac65f0529117e6148aa685c71f0c055845f05c61bcc0178a6f09950ca66e9832916390b8e22f80ab0de61f0c0178501009a0b8c1edc36b048a374c58e8a1906530b2c11042e39a620ca4171896f18a225d46f2896c85c734c423d82e3065327044a08e9313110b8e69883db129a24fc4a4894305c61a0439384270a4e0ca2280c02f08be02ac3e184cb09d3166452544cb8cbe42ba23dd12d1c810a5689689cf135a0a544c1445f860a02aa1afc36b1c490b9623786cc85c3063c168833b0789094e17c825285b732c45934261a2da24e44bb89790c2630ba12cc99d05b624f2115c951139e26fc4c1896b004227ea111c4750a0202240c641c592a22cbc4e7417f92a226644c189f31af626b2041c23f14a900f637587eb0b0603ac1bb87b6806312ec747402f82fe020c01887030dd61c1436c87e5007a349c017836715423eb42be858310f226bc4ad8941138a07d455c402f80621bac382802f0f7a3ebc3de87e502fe00f4693808300621c0c37587050db200bc334857d22fe106c6e38115022e1ee426590b51eb607140f18956838b1a847dd8201127225fc4bc8b3704b22f6201ec7bd05ca1eec01886eb007a07144d089a710de267a0e2c03d01060b943dd80310dd607144e189c910de27020e2c03d0f7600c4382802f038a088c42a89e0844700f40e280310dd61c140179041005e00c438282e5007a07144378222838b1f940bf8ccf05ca1eec01886eb0e0a1b640178367154223a42c787b91606328c1128bf303da2dd41ca81c5165628da0e2c94b144e27b201ec17f010600c438186eb0e0a1b6401787e51372)) (q (ReplayFast.packedGroup 6 0x267c4c2896f0b2e2db2180c9a3005e26b42e489a1006601043758167133a170c260857d0b7e0c0431d8fab10ca37c2260c167133a00cc37589a30b8643f44ab84c10aaa153c05e85970b2624f45bb899a898300cc3758167133a170c02089a3005e26b42e489a121fa1efc1e384c1106a1d9c12584ed0872165c2a5850102c206548bd80ba8a0310e422088350dd643f4441864500d60bc416587a9183a047c7b48d9a89db00cc0b3899d0dd6170c4d1883521fa266c4ab85510f6602f41b68b77127913064d6902f192d12b60f6821c82cf14e40b38643005e40920b3c033134603ac01986eb12de268c0198167133e160c27688c1135a173c4d0862f153e437c07784ad130a2d1459c44ad806611de08a811721dd059e524859d08ee23a449e804d1a5a25bc01981670a02181223bc4e90065059e4b78a8b0c0a106c0fa86b11f7501d6510879f172d00ce0b380ab13422674446890b119e00bc4d685cf0066048c20e403382ce02ac4d0899d005e26b42e78033112e14a449e847713462cbc03a896e88ef423c01940ed8b1603b2019c47702ce02ac4d0899d006600bc37b89ad0b9e12b44d187eb14de197457b899f127a2cc44b744ad82ce02ac4d0899d095a059c4ce80ab134200bc4dc89ac88ef059c4ce80ab134211dc4d185c5098200bc86b45dd8e4a0bc2260c4771346059c4ce80ab134212b630984c088ef11dc2ce81c3006511de0198477091b160c0e14477930a266c0b3899d134e02ac4d08529133e3f4c22c856082cf00cc0b384098b1e070e37b8a4882cf11dc019848d02ce0d9c37b81c31579059e4b7848d1336268c01789ad205e10242cb857d127a059c4cf4409805e26b4817896f00661bdc2048957091a266c4d184770f660db449e80450392059c4cf917f1aca371a0b3c1c9111a242c46786190c9a177c2ee861707f60f840b3448d88ee102401987d90b26295c21f86fd009612c43c28ab088ef10244ab898508ee25bc01986f7134e08bc246859311aa10fc70885a5095a26a442bc44d153112362048957130a11dc4b78b45134e08bc019899b02421b7c492857d1ce628dc50e4477934e10244ab8985045e26145a28b468813102423b899f2302080c4d64477881211dc1b8896f06ea2f2223bc409130a00cc37f89a711aa266c23b8a81133e1fac4d1825d0f4a24f42978857134111de6168032881300cc25f836b1bc6070e2c789a30afa267c30c89a7133611640ba89a90f7e38344d041758ac62b4454c4167942e3ca43ff83df100103fe6e385528067059c4c28033133e102407f89a30b1e1fac0ba870516de1edc49e83711d4225ba0bac0ff13461fac204858f02ce2614019802f135a269c4ab822f02ea1c0c3db8b451ca625bc1b9892482eb269c4d28167130a00cc4cf867f202e266a07fc1670066269420481751336070c4ab89a7130a08bc36e899f111a242c34c8a19044e03fc07e89351559070e4c2899f08ee097449e41758066267c30c8167130a269c4d2867f111a242c36d845919b6158c2078a2e815b156c2b18aad015a21f20b3c033133e00bc4d689a70812269433f888d1216233c0b3858f0b2e164c4d1893d1336013430c86db08b2336c2ad8563081e2ab405680ef01f208944988a4d12ae25bc382836b156d059e2468033133e269c20481670fd6268c0178175134214bc52f836707da1e944cd417584ae269c204803302ce1fac01789ad14aa28241b38abd02ea31ec60881c294ab269436e825712de3eec8178d25175a0cca0b3c02f135a2694446890b119e2a84667802d0f5a25bc7dd893d0db21c0c6e7899a806700bc4d68409134a223448588cf0afa059c4d08a5500661fac7708aa1199e00b44cd906112de3eec6e7893c891b2ad44ab4033935a268c2e4861314be00cc2464a5f935a268c2e4903494ab269401789ad0812269c10189570dba2952101c57d005e3ddc53b870514de080a52ac9a7130a08bc204857d134a28640778573089a2ab250cc9a7130a08bc5a2834e82cf10244d289a7143226140b389570dba08bc2be8b45155a29062268573146f03bc1a741678afa00bc4d6885714ee1c140b38202943310242be8ab50812269401789ad134e19fc4ab86dd0f7e26a439389631c02106c34e49638e4e3e02204c99d01562684204893d12c6268c2e2904292c7258c4c280ab134e26844ce8a3713361e644cf8583143128de2cc8a19805e1fac4d68aa11373173c81a4963934e02ac4d089a5133a14a433f888d1216233c01789ad0b9e1f2c743802b0e6237544014409815626744d08529134e269433f84090b16258c4dc89a30b8a10344b790b717f21c0c4cd49b9934e19fc3f58ad5081a25ba4b1c4090b1626141b68ccd186a3ddc3f580ec8813269c055899d1342267c3cc899b12c610244c24963934e26944ce80ab13421e644cd859f0a5219fc206896f06e623a44d2888d12163aa438189a3125b1fac3db48e9805e26b2454c5970f65215e1ba80ab0fa7165c55940758a7200bc4d680d3015601d44d044c18a7214a42e2853d005e26b406980751336109c4d286f720ce42dc246cb9b127901d6321802f0e0601d44d289ad0a52268c2e48e9880eb00bc4d685291346172429e82b3111a242c655842117ca3a1c3e98b331046215c29485b70b6a12340aa80750981225e30989a31dc2) (q (ReplayFast.packedGroup 6 0x383408e40ad823a11643e3822d134602b472e8cde815b08b44d18619022224f41b3811d08b2026c7ad8add0156282449a8175125627dc36d8ac519b60ecc60380ad008a2d9a116c111127a047422c847901363d6c08387c70fd61cfc0168aa1126a301c830858f008a267c0558cdf1a72090c3108625134e08b435f424397120472088c449022211dc4d14111823a044436d89f708920dac22c861902e90446224811d08b2156423c809b1eb61f1c2ae87270936268c12189a50222312c66f449b889211de3f5802c8893047423c809b180e418423b8039089224d424d8f7313ed157608e809b1eb63dac562449b95ba1c9c100892b1b9d1126603811d01360eb42ac82f50402126c6678449065614c63d08b2a8937026c3e3899f01562c5c51185cf19bd11de04d847920c2047422c8f5b0d7d11263f589a4876b1fac7bc42e58a463ada09cc5d507690476298809b8f8e446417280f3180e026c59f813902390b963e38cdf0f8e026c59f911907ba04e449e83ad1ca6363451c8c07133e2dc449a41398f8e034c88c411d9ca624f204dc7c701364462083c7310e5a27da04dc10702721c9430b86eb127a026c01983d703c61fac3c982ff1a99026e375813901362684366844d0f8e1f0c6268cde820f04e4030409b85ca112423b811706c20914364835b010e11c409c810708f21f1c2ae85bf0c2e20ac49a893d1346047404d81c90f5200cc3e1857119be183c789447788920b943e388f906c2126c23b44498f8e126c17287c708e219ec00b83eb0272041c23c87f3048a23b44d1811d08921fb2476c1170f8e20ac88c47f382721b3a33dc139049a1b3c3e3849b8dd64462224c6170066026c49e42ef8c6a18dc00b42e582721f1c65a911884b303bc0878d09126904e609c855d0c2e24f43e389a3013600cc63385c9093504e62ae8617127a219408387eb09820eb409c836b22c504e623c804f0272042c2ce836d03a2052209cc99f08f21f1c49a892904b21f0c6c68cde820f267408387690fe5041e4ce810705ca268417786ed0272118c84c855d0c2e11244d189a503c600cc1f5835b06da24d486081c9133e19442c9851312011126183867b009504e64ce844905de04e402587c711da24f44cd9119060e00cc04d89a293371f1c3e18cdf22320c1c6b989a291db1f1c30b911882731bb455f82ef0272035c1b288e48273041c09c82ef0f8e23b481781e3192d04e609c88ad9f860d6a09cc6ed157e22b41b0824d002e058c05d813b027203645c948ad86a20fac1714449933a22b4224496f82c60e4a476c7c7223219ee3f5836d0cf522b6446855d8f8e4462224c44d133a1f1c224911905ca26844d187c70c2e24f404d8033134a312c24dc7c319bd1126177804b0e4a1f1c291849b22322bac2cc87eb0982005c6f981ad1e9a112224dc2ef00961f1c88c85230b321fac26088ac820f0b943e382ef0dda1c9424d844d08ce118c083804b2232185c49e855d15d6166429187eb09822bb4456cdf3161619ca2aec0ef13421f1c4d1809b00661f0c66f86110a5e1572083c10b21de041a24dc2e505de1bb424d810b00961b4c1aa87c701de26844568307223122b63e38e3119be44641f689d88937219464742e58dda11a455f849b022e0b9224dc7c708d215cc2c3911885df1f1c39282ef06d64462177c24518421bb46138ae9036a005c43282ef04e2445c24d8794914b1e4c62d876c8a6327d439389fc81373bf404d88a51341026e1d183130c861f1c54385c90bb2177c66f80f31eb625bc59f83e3169e14cc298809b11da1c9c47788ad175d25be54385d9133e1c141b588a91a6a24d2452c70507023ddc49a8929133e1b0e2be87b306d6080a20ec7a30636068a17ac1231246229447387c705ea1b0c5b783751432267c0558f55083a337a17ac99b0f8e0db450c899f0156337c2e787cf05ea29dc5508c35009e41844b7899c8d87301c3e3911913ea2cfc361822f06e624f43e38b3f20aa2d1a50ec5cf0839266e2ce858b0b2e167c055899a8d873dac4fa8c070f8e2cfc11791191432267c0558cdf0b9e3d6c49188a511ce27dc82a8f970f9e1b641d88aab229a1b0c4d04a19972a27d47ad85971ad222a461a87eb0db21c144ce8f6b1f2e2b140eb89d493b302ac06f87c304c626ee0f1803291db24d439285c31eaa165c2a785511cf204dc05e893d1d4a23b43d942e590ca0b9408a447788de11c423b49b9863645924d4c369135104262378471021126a60878ae89347268c4f549a7934e27dc3998e1a934f1cbc3938d42934b156430c8f5713471c9c4f749a193b21c9c4ea499f93961c9c4e3499d93761c9c4db499b995a41c24b7c9f51eb61fac7b5863f158a27524abc0e50b2e333c0a587eb1c0d24f6864897a926b253439389488a3b1bb428e8790924b24940d78018924b02e40d7801a91d315e4238856e91bb0c3475b48c589d6111244bc585141922361b688dc8ad30dac2b4487d86ea38923c2c36d1729059e0fa88c4806700cc4b78167005e2c9c4d64033806600bc06989ac8c2f0d9c011460586ce0d6452681b51d8514060da811a860323e41b041678066059c4ce83010983163c525412b808a154405e812a8603059c4ce803300820c04280857d098114061808985005e26b40b3899d006601044b785c309db154405e8ea48983) (ReplayFast.packedGroup 6 0x1aca086caef0b1211a46c886e7021a15bc2888f26807b2604130830712ea112c4bb803d0485112e1bb8261060e25d43f889390b5600bc6d5803d130615f44bc8cb10a2a25ca183c93912da03ec71889770f86361c019426186ee24e44b6844b015625dc2508261060e25c4631897506622ef44bc430784c225f449c895312da440c4ba8307091a25e2183c939089625cc05589770392171401789830fe213da130c44b015625dc4b9895312da25f41bb893912f60c1c4b89103084e25d4130858307e225e2130c0ab0f621fac0178260860f0ddc18389750937161c56b4307889602ac250897712e625b4025893901f61584226830712f21844705444b86ee0fb44b6895312fa08bc49c8971220625d42be917f1b8e03bc3f8834e883b01646f58ffc87b7160c71485730c6e3b5485384450aa50ece881894c85fb0bf47eb42f5a14e11d2124c76705ea022c0438249220244cc2098cfa85eb33bc3b341a38b9e068a141c9450192270a0ebc61707b5018e4c889950d0202b404d81d705ea0a0c1bb89550766034c4c98063130e164c20e4063931e1a044658907090e1a745b487cb1316059420f85df00c614cc59543b38096130434083b30e06261c22584878d3a1f2c20d918a8897264c7b9898a883b1a7479887ca876713044c987eb1a1a262c3aa8a6917661134183898685070a0c17ac1d713222654340809b07661c1420e87b30afa164c17a898a88931fac2c787b6883b026c4c881d70766130401180f3131e25b46b9898c876725544ca8de71d5e25b217ac98713262df44ca41d79322075c17a89550dc21b744c388e113250bd60eb86d905ea164c3d942f583ae26544c889870db6329c4c987eb01e6263c5e5898c83af02b44c881d705070dc412c896c83af0ddc4aa86dd01a6264a056c09b024602b44c881d705060bd41b98a1711e90bd65ca899309a61b744aa4283986a048c1ba837312aa379c47a41d7815a2644091809b130e075c1ba837312aa23d43708de683af02b44c38991132a1a0404d8b9513261b6c3aa8ac513163ddc09089551bce25b2056c59701360db46678b950f6630d43f58f5b0db21c140278957015a09642cb836d0f661b6475c897d158a075c4ba42598136285a056c9b712b2379c4b8409b8f8e02b44ce911904b224d414187c72232026c12c893505ea02b44ce83b3127a127c2698c0687671f1c88c8259126a02b461f899c8507167c3818bd5167d0966056899d0f8e44643818283133e164c1d987eb1346072420e861319be09643e391190506267c1d987eb1346072420e861319be2cfc3e18cb900651076056899d0f8e446438189a30c9a1f242e48cdf083a41541fd441d8b2609666f1825887671f1c88c80ad133a164c54d4283824602b44ce87c722321c0c04d87250766161c20e87eb0a462bac3db879b0f220a0c27e876c883b1f1c88c809b0a7202ac66f85cf2086268a1d9c7c72232026c29c80ab19be173c4d0862307661fac5cd89a2876726843e39119013614e40558123015a2674381872505d2268c16d8487127a2bdc59f42e98e06148c2cc879b0f6e0a0c2a442958c6a3cd2093c63715e9044635f82e90d7102b63e380ad2231041e1b28df8815b11e43e380ad1342044466f8127052a041c49e83ad076614a44cf841d0f9d0ece3e38b3f127a0c4404d8c44820f02b44d081070afa0eca083ca7708f202b44d087c70222337c09382950766107464c8106883b026c2e185c917e238044d1909f1b8e463c71441078f8e049c59f811d180e08bc14a8935020e10744fb873314ce41543b0875f1c3603dc1a7441d813611e483081270e4e3e5a1d9c7c70222337c4cf85cf024e2cfc56e8529052a24d4511892301363d6c47389f70e5e107214ac7c7024e044466f80ad134211e404d82f50b160a5449e8a7715aa04843f5899f1966268a14ac09b05ea1f1c0938b3f052a1a6c04e4295823a026c17a86db015a26847ad86a104023ddc6034127815a268423c809b08920ecc0938d031b8a2832093c449052a24f41d680ad134211e41d9811d01363d6c08389350936268c3f5855d088a112c6e38d0d09ce00b407781170db218d46038017008a336c16c862102d617e44d38bf1037e02f4093462180b22fc42e187ce8abb019c29084eb1115139e77a84130445126e2248295127a1f1c0888d7319bd11263e3811119be02b44d0857d0b16160c49a89a31962410a1d9c0ad134211e41d98f771a060db40878a0d009e052428681ad09cd0ece14a893d0f8e044466f80ad134211e404d917f1aee267a14ac7c70222337c05689a108f22a8453b87eb009e268c31f86130b922e6c49a422d8afa1ecc55e836d22fd044639280ad1342026c055822d0221096655e824383c61f0c019422d94de04de09b908c8223044405689a1013602ac2be847913462ad4603822d04b2371a116c0ad1342026c055857d02222ad460389a31c02154c2e180bd164e24f47378b771269044604d80ab015a268423c8111052a03a2088c7c720aa2cfc08e80ad1342026c055857d1eb6301c1178a411d9503a638281db1eee03a2056c11d01363d6c3e38459015a2cfc0888cdf1d96301c14a89a304ba0ecc49a854705e904463e380ad167e047422c809b1eb604447658c06822304444d1852f0f8e02b459f811d08b22dbc5a189348223)))) (q (q (ReplayFast.packedGroup 6 0x9be47985050912236c27d826f11ce1b6c36e88d31462230a137c48911b623cc28284fb0db2343446b8035006e1d7c3d688d30b161b7c45f88c304de402c46344fb8912236c4798505007200ec27d86870cfe23bc47387390d821d4c37b8b7314de1e4c3d788690f591dde31a8f388e131d1462945638af62b62282c8f30ac61414473803900762ab424488db006e1b6436d86dd11a6230c5ce836b0eed158e28288e70912236c01c803b118e2ab436d86dd11a6230c2c38a928a0b158c282848911b600e401d86f714de078c0198a990f8223ba2b1c5630d2b1fac47145638dee122446d8035006e42dc59d88be8a0b14145c388c68a0b122446d802f11ee1adc28288d70156237c2e7802f164e23da282c57d097e1e3a244c48911be14bc01b803b0c461592244c8f309121adc2709179015513864718619006e00ec2b14489807200ec36c8489155a239a244c6f711e510062ac8e60812f1b9c2348aa7094e141445e4093863635c2048ca33138501c65e9897880df00bc4f3406d90d6277202acfd52171014e4ee87f91b42273a028c30512ed003e20088ff125e1384049891b01561a542c7800f121e1c243da400f8126246c49784e101561a54846841b001e245c036806f00a601c402880551242024404b845909111a56007886081271a54499800f122e024c04b878b123e18642e4864e8f1701b4037805300e2014402a84e11242003c48b892f0c461e2c2c7859912262e2448747b5949224ba3c5c78b125e100438288fe8f1724bc20088ff0f16241c1b5892c8f171e2c0078719122d1e2e497840111fe23ec3c58b6f123d1e2e0078917125e138447d878b0156246c48980971a5d1e2e497840111fe1cf61ba87d2801f24bc3c5840111fe24bc00783710e79003e497840111fe003c1cfc7051501003e007891f09c224bc48980ab123617141cf400f801e1fac497400f925e01b4037805300e2014402a84e1080223fc3da8c2d14fe243c6a189130156246c659891f0b06003a430c917123e024c04b86190ca1212e1308555088200341a1473586c6091478d86f516fd17960728bb9042a3c02200c92f0f161cd448184e104ae10047e88395073a0f3c48585e516ea010c6ed8a8903da094448e900d05e60e4c3e18183003520a61b38e4a902710e42eb48018862153a270c92f09c21e2e017893289c3138439ec9030e6b0eb42004695805e24ba270c92f005e13822f2c3dd120d1386069893285871ce416187630f7e1c8c2708ec917c516be1128dca89f318ac31389d087473e8c55741e189f219320cfc19f0baa174c403419f8f9e1f2c1d88731100d05de0358ecf152d055e34f87cd03ea0e547b2414586ea03946fc8e791412154c55181768163106c2ab4095882e2e941d187cf09ba290c15f8027012a0c4c47983d71f6e29b40f08171100e1fec599886710c205143d185af198e02c412b85e4828b0afc34a87150e6902c65218ba5057e0e8c3e784dd012a009c403883f100620bc3fd88290626081c59482a10162055c039819f0e7905060a081450b36013a39ecdb31f6d1b0e4e385cf13c115d647988b1142114ee21f855489bf43942ba44d988b205d220bc313142e0f5c59387251f6e29b4149853b0d22026c3c5841709b22724055867f11b2270a26cca170a761a4404d87bf164e285c39283d71f6e0a4c29d86910136105c53684df0d220c4c192838109b223b47d744df87021c14361917909bd1b0e38286c289bf1c141898b27142e1c941eb8fb7052614ec348809b082e29b40b884dd1b1e02543e383250702328c40984df0b12378c7c58fc508b21b6c443867f0222158c66d8a6111be251407c880089bf14ec59383d714da05c450b84dd1f6e0c4c6c78095074629745218c0f0f1e2ccc0f09126882f1f1c1c086eb0ec6372c5f187230f7e105c380850700d21cf426f82ed0f220c3c3f5889f04ea45b410188e108e51e2e1d183130a7235145928d8d0f7e0e8c3e384d913be2dbc425453b964e0f5c5368171142e137439283131b1e02541d187c714ba290c196880703ea219c39a870d0136216c43185390a7602ac529878a90c7285c18983d71b1e2c9c26e809514da05c452e880710ce1cd45218fb70e2a20c40f0820704ae015c43185e5964e0f5c5368171142e137418980770f46190c2d785e4812b025404983a307ae0ff2476c67f11b316bc3d148558f7e03ca423c5931565175e13085d68e9b1f8c6e680e70e99185630a8846880f1fec40188290fee101c71a482b85a2063c03544e589ca25244c88e0b13a91fce2e78a868fe331544e047a9965a106c32588d91b411d7e37e8a788dab3ab442a46d18dee220c45346c981ca128235fc0bd035a050a098c1311b8d1a766ec80328d37037c055467b817a010a331c7c1006518fe29085f5111518862cc81c28817102c2da461d81f203d450846118b263cea2c4c36d1151158658286a08923165c88980d90285069607c81a482970dcc2cb814b092115261b38dae89fb1b9430e43e38dca1ab2121c57d0b0632c402e80410b16090c65887c3006601748b0866307c613f436a85d9227d13f6182805c89cf0c0c1ef8d4c89430d0410d8a1b067d127e5288469095e0d543bd86d088971c0c55e430799f61ac435681ed0ede2f6a130c8930782224c10d83431126086c300874d0a9a) (q (ReplayFast.packedGroup 6 0x3bc59d415b931a056c1a7c22f168d04b64f186f713be07240b3812d131a056c47689d10afa059c4af822f11920d3c01980ef0f8215cc42b89e4825b257c1b38abd1cb239c45f580ef008a04b226cc06f0dee25144ef81c902ce27a44e1916d1a8a25dc06f84f70a2a084c26c8367173a39c44e88ca3124d14560b3895f128a277c03781c9138645b44f48d4512ee037c4f184f703ea26cc02286df09b20d9c48644d980de27a40b381c909b113de37b816700de27a441484d982b613da0b3c51502ce270c03789e909f235143f589de82cf059c4d986ff00de27a46cf89450bba0dac25f891b1502163c4bb89d113be328c1d68c5f079e31dc3e089e5184e13644f145dd9b3e01bc4f482830a2b2e1c4bb4283928a2634750865313a1059e03789e909a614544bb85dd131a0c44752865f02ce0a0a2eec51512ee01bc4f4836b1bc60cc44e18d4513bd145626989450dfe01bc1b8910b06622e744ef916d19462e6a27cc06f0de2278c2ee894509f227a437b87af143e25dc1b8895f0a2a27444769103211e26ca28ac6f70f5e13e42ee89e9143e25dc1b887ad128a0f7468685830486270c28a89de943f25147508ea513a2343414146f18bba251427c86f113a201bc4f480d30d851bc60378a590b06277c3728d0d138627a46a280d312ed17762ee86f113c517767df895f09f20f741178b4712ee1bdc56944f99006263482586f70d2e2bdc4a289770bba277c847840914de26cc4e18b1713a23a74494803313a22c5c4e1897712be227450b8e87143a139c47a883709f21fea50ec7c113c920de27388f51b621fea2eec6f70f5a190c2ee8a168de329642c586f0900701bc4f44237900620dc11b4a1b8d763d7250cd1710d5d0b0e37182c28f4f34dc5eb8a510dda1da43d34a118e921f8a507c29b053200c24fac5930dfa3b324eccec1035606a41ad4425940210944f64301a326371a152c01707d2364c18080dd031e0a941c94301883a36d41808474936f015c42849b18ae229345448573037237824d3c58f14f92696040891d1d85112e2c9844a9347461c6e349a197e2380405e8af11b8d267e2cb83730d91267661a804f02951f8631e9184868b039444987e106de0d124cdc0810aa1256604580872201255e4778948927b1a744bc493586ee2a02171c47105c50cee19d855492670a74434469d92da1a744ba493188de33622b5c0e5176114968678f210ad61492481c441120524be4a589e3177e264a495c92b136924b64d886df13ad24ae36f89ec924724ec4c38d0912a924863d687eb02510d561aa80ba923f01948a082cb0c89128607283650afe128248dc3631c65245e1b18f469227039c849806a921f2b9c4328df1002d242e37c8d528c3b0a6c14e861c85a70b4c00e821e920f16542ab470984320d8c3848e6c92071d1435a48ff81361f2a47dc35d044a07fa47bc87911f123d6397872d0f1d23ce2de85b910aa172c3e947818f021e3a477c25d13d523b612e89de91d7278c59589b291cf1a544d848e392ea14bc4bb48df90161e3a09ec13d1c611b0e07d8ea11c6225da280c7fb0f1d11263618500833f25d44bb888712e1024e3828371089100d601a8092801f003c0cf4575801e15d246dc00f182d101e01a800f080d235e01a800f1439187601a800f0c3900c6007803500610016007800483fb003c01a81fc91a700d40078c78834700d400781a290a700d40078852919f00d40078e048d4f00d400786a680f300d400780789197003c8a648c7806a2d92461c0351ba905ee007817a833b003c0ce48bf806a2de2435c00f006a3a52434c035001e3312433c0351c25218e01a800f1c6d21860078ea890ab00d466540c5806a003c062483b806a003c6e7480f801e35aa005c03500151fde01a87f6901700d450f4807806a003c5074803806a003c40747fb801e00d440547f9801e1fea3fac00f100d015e00780568fa7003c40147b5801e1fd23c7c00f1665118601a84608f17003c498475f806a003c59046c1801e28aa34ec25d12711a5612e893e8abb1b7c5624505882e254a280c97b164e27ea191c035064513ee74584e393f613864e7912d16ae1a82255c72309c61c02245c59b095512261ae850106b11116767883b1da107de0fb854e88033b3c2c6884084df3b3c6fe41f78aba11120caca4d1bb63de42804159805e266208ecc91135500ee4d589ff13f2265c33f8b4e807306e4641403781ba05640ca403591e600d446d803704de23ac26084e0806f00d446d840111ad00d613788eb006a00ec24488e7023a3474469803711861b8401c88d7084e122a01cc26f11d6047464d4037807222fc13788eb023a00d401b91450de6231c686900b11ad00e613788eb023a00e401b85bf174e232c0fb88c6823b00bc24488f704de23ac06988c709f6237c08e88551185047624488e704de23ac08e86e10cda234a08ec48911ce09bc47580d3118e13ec46f8de70f7e047227dc7eb1ae6238a244c4890d2a13ec13788eb0b7e22fc01a80371675122624484fb06ce231c13788eb0b7e22fc372803714b234342c188d71c86238a27dc26f11d6027c3c788c6891309bc475848904de23ac3728a8109f6237c3e188cf155622fc46b80c9062600bc34e88f689f709bc4758a9d0b06238c3728aab117e2a0446b826f11d62dec244c09f118d) (ReplayFast.packedGroup 6 0x260c1b6879d1331117e3df89e8845b254437b8a6f0fde0f1c116805d0afa2af44c187c300663fa459e422d8dee29bc4f98097137e0a0c4b5845f045a371c0778d0888bf1bdc537845f13e50a0e37b8a6f13e63ddc4a88283078e0dac54080ab08bf45b424c43c794de24842be8331815608d2141c6f714de3ddc04f8569124215f40bf87c30469025e14186fd173a29bc19887d906ce25444c189f5139e025c20d83c722da28d21e3c6fd08be017204bc9f50506161c37e8a6f06621f643f78b9d1dee27cc04b8d130156144c8b683a10c9d0cc614186fd0b0e266487589211756260c18884d312d60a0c26885ef14010a0e3108283013e119c198869109263d844f9899913060c444e789dd116a078c1e3846089270cc4254811288cf1844141433185061844198836713060dac3ec895113ba273c8478b3103c60f1e8b687c313590cc614187d912a227744708331139e27cc04f835f93062cc48b682bd8f8642ac01942838dfa208415e87d913e61fbc141859301562b82141c2bd0fb225444ee86fd157a260c76680ab139e0a0c59842bd9402266415e84d3175625ac180c79d13050ba64418bd0857b188408942838b8620d48b6426b8b3e2f52128c1ed04a1076e3a2860c81971bdc67d407180e2328a061c0c30196237a038c7c30066076c20b807083b7076c3e18033170e090e3df81ff81363a5a0edc7c3006607fc0b281db03c6034c4648f5e83ff07fc3df8fda83ff07fc0ed87c300660e743078243216202ac7af85890d0e1d5404a8b2900e23d5c1b388d51cb20af4738891d0dbe15747618a691aea1d6444c89d30142187c469424383fe1f0c019861700ee01c20ffc7c300660e743df87051fb6025459480711fc23d5a0edc9610c3225720ebceab06ea4432096c9b5225227b2058c0e30ff9024605e80b080171e7c18a83170d42002c135406f88ce132a028c091006601444af812d13c201bc4f481d711e225da0ebc15b13be0144048803312be03ac4f181d71386269c464898c83af056c4ef80eb13c6014484789b303ae024409689e10a360d9c63f41d780de01444af81d7131a0244019831918ee056c4ef83c701d628844f141d780de02440ad89df00a204b41e3836703ae0b8416888e517161fac55085830329075e0ad89df00a207061b387eb01d6269c39f8dbc82cf1fac39f415b8c860144048803303c6016c4e1864300a2056c4a283731339056e03789e90122024e6c28032812301bc4f4812d13c202444bb83ad0f822ca44f2409180de27a406989e3143a01444af812d13c21d542a48a671319016e03789e90a72190c8b6805b131a04b44f0805112be2c9c4bb849313c6299c3aa87cf13ca0e74331405b8c8614e402d806f13d202444a2916d1b922a1c4bb803306ce008c1b3805112be04b44f089e30dba3abc50e409180a20db4555870301d9016e4e8805b136601bc09689e1084e398c4f4405b93a204b44f0889d00b6278c037886113d1016e44686430a7201bc58b916d01be0242028c06f0126278c379805100b645b44f4812d060a2dbc4bb894502b6090c2cc89d1009a075c750898c82b7024c4f1830512ee014402d916d16de1fac37989e906be287c4c6409380a2016c8b689e913861c143f58b6f169625144bb80c90126274412187b706d6059a049c05100b645b44f487eb0e0a2d2c4bb8b6f0d6e156404989b30a5a0ba2049c0511386016c8b6812d13c22dbc4a287eb0e0a2d2c717897680a3014439e894480a307044bb830500a207044bb83710126016c2e1812d13c2278c33f86db02b639440fa855508361a820adc9e3038225dc091910b009a0dc4049805103b6274422c812d13c21b6c3829157010207fc3024051838225dc885812300b6170c028815b13a208c6700830117e1056e4c6815b0c8623b2028c0510383056c32181c113a208c44f1916111da2632118c1c113a204b44f0815b005e27a475083ad131a317c1b583cf01260d6436d845903ff089455641c180b6170c8c0857d17e227a405e8ab502cf3a944c6415b8502277a02dc05b12ee00bc59389e8812726cc5f58c3080b7016c4e181db00b6270c1b88705012622a44ef8ca31736251202dc06f13d2016c4f18305164e25da02dc70500de27a40ad805b128a059c4d98b2712ee42dc4e88ca31711059e02d84d31289056e02d8b6f1289016e401815b12ee016c18289e280b7056c4bb805b13662a4c2c38539162e0dc409689e10cfe241202dc15b12ee04b44f0889d180a0c143f589e313be302c39986db0cfe10a40e484270382016c2a2853d0182031c295878f10161fec3b0823103fd056e6e48802825b13e403789e902ce257c09686f70fd6277c0ad809f12ee0c1c20d8e53131a16242df89c31cc627420adc6f7025a059c4af89e309b20a0c85b8aab12ee0db40ad44d98dee04b40b3895f133e16240ad8976850713e403789e9025a1fac4e88ca322da2c5c59388eb175625da096c4f90fd6059c03789e909f21bdc26c812d013e25dc1838283087214b408fc6f70c22027c42d88cd05861f1408f8a190496296c4878f9d1cd5047e04f885b119a087416882cb023e0fac4b7411f8dee047c4878c1c825b13644a2806f025a27a44bb852d13c6277c096816712be078c01987c113ca1a1c3aa86f717a21ab44d980450dbe2b144e88dc709ef))) (q (ReplayFast.packedGroup 6 0x2d5c379800b1faa025c5f1844d00a9025e00589cf008203cc8b6853c8123024404b80bf10fa25aa05fc0971332010400589bf13f61b8405f820109c61bac7228dca817f025c00580be812f024404b896b0016273c05580510a5201044fd89bf14462dbc8b640978016273c020809116ae095c7b1800b0156014402089cf16ae2b543f583f113e502464cc80410016273c5ab89bf13f6254404b8a01015601442948091063a0424022880d111e34e406285cd0a7904264cc80970212260c53b896a82130c4404840f580a21c644a840978016025c05fc0df1305025e4cc89510016273c02089fb113625ac37989208123002c4e7804113f62804055867f147a0142005c00b0122025c2c987031241002e0488097137e02fc2be89210e0a01044df80bf012e15f4048800b046204a42fa83db089a28044fd89990cfe3b2c4b540bf8122266402089fb0016280433f89dd017e405c4b540bf8122025c38288751241024602089fb0016280404889f30fd6269c704802d1fc626fc4b580bf13ba203420d908d00a201b466040bf812227cc3f5802d12d601044fd800b1c12269c7f1858f012e28048bf841b1019024604889dd017e002c500804113f615f43218ab512d61b7404b804b0fde1c0c5fb8abd045a03d43e083a31882194207ac57d156a1c0c55e8bf7045a1f0c1d040bf812227742be8ab512d6025c4a889bf008a02fc30784f7147502fe04b89510122277432187ef001630ec4d040918016280402089fb0122164c4df86db0cfe336c2ac8f9f012e01344a888b5017e25ac3828109044a03d2084c36b0ab2122475d828d04422e0452640f58016280402089fb0122164c4df86db0c323e34595852f08bd02fe0e486db0c32011426a8d09025e2d9c07a80f907ca1e2c06282688123025c4a88643156a25ac0058a01008227ec36e87ef0c32156432686510b86144c05f89bf1f3e011409780911b2d02fe04b804b12d6002c500804113f61c0c6f98abd08363f8c406400b812e02fc025804113f625ac00586e1137e1bac2c989211976254426089f30fde238424f836713063f8c7b08109017a30ec2a841098dc204bc13284d513ba22d419783331c4636943d083ab07be305445f40bfa2c20422005c4c10dd6025c4a8804113f6095c02581331332185c3f789831fc632944d6800b0afa34345408301093e26fc350841b0aa602f4580400b916a01044fd809712a213044f98257009604cc4cc87ef0c2e260c7f18f6113ba0a0c2c985390016194426a8c8506560cbc28983ab017e37cc3c7841b10ce1a82005c4790f3e1a8434f84db147e002a141c1331332185c4c1804113f632944d68283060301043e0912c8507025c4a884c113e604cc4cc87ef0082185c12b89fb1fc63d844df86a108362c0405e8c3b0aa904ce1a3810989821bac04b89210afa044a04bc73d012e333c099822d0f860422116c7eb0f5504260848097199e0db42c48597045a340c506810f19e201f6286835d037201f2116c051140227742978703137e1fac3d289f282670424500809706da010450480e50e76014447281ed1d4629344ee806d01de14bc2b283ed1f3d04263c280978212025c099815b8e060482099c96b13320c0450041098dd6025e4cc896b0b2e01044fd88a921d60dcc4c18fe30622025c4ee834f140219b44df86e11a0e329489687c11359025e45483730b2e266402087ad0fd6078c4d6896b13060c4409984d11d022d2450085af225901060208409012e04240ad86e5008203ac4368283079e43ac84e822c850701040ad886d01d61fac04b81090dca3f64825822d8ece293c20d900882b72804020810913ba025c4df84091faa02ac0368b2a808304244ee8097137e3d840ad8113008228047cf822d0f8228147d1817506d625ac36f8dac845b025c084804114023e7c0ad811312a227744f986f71fd2213407790d112360d9c72c8e70808308b40ad87ef021225444f98f610f863fa4326804121a108b60ad87ef021227cc7b0864d00a2056c084811313ba1bdc2e1822d12360d9c72c8041173e39c2116c051045a056c084811312a2277404b89f30dee260c69a89ad05060c1c87e87670496293c2a584391c62047c077888302be02ea183c0510212277429780971ec23fe2141c051021227740ad852f045a044c04b89bf0dee0a0c4378a008507352425f8767023e154412580dd110508b6084815b0226254437b89f313ba025c4e785a3157a0d7a0adc10913ba1bdc0ad89990d2e16244e7822d01be43f418381e3083626b43e1916d165908b608489dd012e26fc7b0906282b71bdc08489f313ba025c4df83dd045a260c0ad896b171e3f5402a87a5089a28046ff86d2845b27cc08489dd012e26fc4cf8fd5013e1e94500415b84ae1bdc084809713060c441808a01090a1d9a084c22d013e04244a889830dee29bc4f982bd0dee29bc0848951045a027c4c189f302b60a0c4e78467a2da291a141c22d02121bdc57382830afa248445e890f08de045c1f7811f18460d8444180dd11ed0426116809f1306025c141804f0dee29bc4f9858b0b7e29ec4cc83070622106c084815b1692463411280ef168221943b7885b07e207d44e7832f0d7e28ea084c5bf09fa162c37b8ae7013e013c537847b117a43bc084849121fd08b6141896b0dee280411690b71556) (q (ReplayFast.packedGroup 6 0x133203dc05b005a14e407580ab00a23a2402d802d01d61fac29c80ab0e7e01442e78529025e14e4565853f0a7a139403d8693084e1ccc06080c70f46261c18d88ce821714e4016805b01d602ac02885cf0fd630140978af7012f025c83090cb1ada3e5a05fc1d102160522016c02d026602fa016c13300a2173c294802d025e25ec5118970826700b43e18243006504a602d81290fd604cc02d81470a7221b405580be828f016c4b681290fd6051c2ce886d1c1e25f44a988c90cc5051e02d87eb025204ce724858302661efc0284129805a016c0a3859d025225ec4b687eb10da383c4be8eb914ce254a094c05b028e1674016809b025e1f1c29c87eb10da383c0558f5b20c211240288de7025228f20a3c02d0a72016c0a3813300a202ac13183770dd63b920a3c05b0b061fac724402d8dee016c537802d00a2173c05f87df12e900b6097853900b602ac3e187bf0dca00cc016902f028e19740b78505082e22144b8897f12ea24e41eb8a871d2e149c74e85e10e5e393c353416f80b614e405586e514dd051e02d812f0a7202ac01686e514de1b94124402d80b614e43e1803301561b943f5886d14de00b420b89751272409c4b641338b5635dc4ba89390d8625b2097d08f00b504a61888954824b26dc216410990d20c8a04fc6f71d3101b6543803280b714e4036809f00b61f0c05585d901be40d204fc529013e01b42ec853d0dee176457240a5814a05bc0aa409f80da1764543809f006503d63e7838107063fec57c8d5c818b1f0404d409f8bb202363e088fe80db01b429c808d013e19b4055409f80da0234381809f173a0d9c4bc80bf9aee014204fc98f017e0c64019806d0e0602345ce809f12f20dc429c80df13da03143e08d88818b263c05f831900661f1c29c806d0e06023404f897901be02ac3018cb11a1e307c72b806b178242dc5ce86ad0d5e10cc109833902be1b540ec40bf8a7201b4381808d013e25e406f8b9d06e23b8c5a4898e813f01b4046898f07ba0c947528311168e28b426985ef1dc5025e5438662811b023429c80ab00da025c4a38539196201444e982db0f9e38c44bc839501f6263c33d8ef0812f1c0c1358c3509a6263c1b989611ca625e2046c0970a72037c0468978812f14e43e180df0066105c4bc406d80da25e404687c30123105c019408d8a720b6a036c08d013e023429c80ab00a21bdc2948cb113da26d4450806d128e02441b3890508460acc29e87cb1d0e1f3c543868b01820b0420340918dee27b40368539128e02ac0288cb10d2226d4450898f170e25840228d390a52108c159853d0f961f3c54380c10582101c46d831b14a501b629c90b700d9023629c808d0156014465885290a7207c2046c53901bd01b6038912e80a700bc0054041897a12dc14c88de8017014c03684e900a602344a8800b0122134c020409180da014c307883d1ec1002e0368053001619b47ea404180a602344a8859f13e6002c03680df13061c0c4e7804113ba01dc4d687c322da1ea2020c08d12a2002c03680df1306014c0208e210b7e44b42068998811b27cc005806d01be260c4e782bd08ce0142036c053211e002c04689dd015627cc1d0916d00a61c0c036408d801602ac8b689cf00a214a40298091011a2cbc2698950811b0244192800b0156273c028852914021eac0468a5314250236048800b015645b44e780510a520232048c0530b0e1c0c4c18abd216e0f1a046c0530e06002c0e2831104d62662036c0530016273c3d4864d0b3e04944a840558ba214fc0b785b680a7014c04b836d017e013c02a858b021e33c45068d0306ba41f46f040558122015400589cf137e27740368b891b422804226808c817f014c8b08a01012e01544df800b139e2dbc4f983a117123ddc4ee40978016273c02a80510a5201045ab8951012e37b44c1409780a6185c0298367137e002c4e7805500a214a40208b5713f6280433f80be8123002c4e7805500a214a4029804116ae26fc4fd912d018a25ac370809104560d9c2b040918016273c02a8051137e03140488a010f3227740278053012e26b41b6858b021e33c45db8e7106ba051c1f480ed031209440e083f6812302444df800b008227ec062896b0dc228147f184fa818b014c8b0805306d6010402a8051137e002c4e789fb14023e8c36d879913ba031408788fa818b010406289830016273c02a80510a522d5c6f68950818b014c1b58041225a002c4e7805500a214a45ab89bf13f6024450080bf8db6158204bc05507021f1202ac053137e002c02089fb00aa025c4b58fe30dc21efc27040978156227c13140918c2e014a02ac0530016185c05540538016014c05580df00a61f0c0198091012e167402a81e280a7024404b859d0b163d8400589dd008227ec4df805512d61b844e780531712113450080df0dd63f8c5f184e2812f01044fd89bf00aa25ac04889990016273c4a8889b1306025c2c189dd1faa37d406f8a00812f01044fd800b139e266402a896b12a2226c4c1869b001608d202ac00b00aa02fc11a800b00aa02fc04b87c301be05fa05fc055012201040058583017e27a43df8262817f25444cc871913b9025e02a80911332002c05580970b0603d44ee409780160cc202ac091137e002c4e7859d0b1627747b080551712280202ac0910b3a162c0058041139e) (ReplayFast.packedGroup 6 0x1f341d6897885531bac0758a8107d60fa41a882e3002503b607584c101d90a3e4668a75072503b6075858f038603ac08580ed134e25ea076c0eb0b1e09ec34887c101d601442608f5b0216026c4d3908f12fa2bfc4b8848712ea238c43740eb8f820a3c017800b0f8603ac0768583039b00b43f58a4b1542042c4b940ed801600b48b68085005a03b42c38703157a0b0a076c02d138a03b40e640eb8f860a3c01782a9001600b44e082c501d625ca162c7c3051e00bc0058b17005a1fc415482c51382272c3e18051005e002c01687eb1c123de44d789411c621f0c028800b0baa0a3c016895b112a03e416bc837142d0b1601689c101d60b0e593897281d71fac70489af139603ac57b89c910e20af636c8bb28553002c01687f1162e272c8b68b2712e60d9c0698be50f9e271c1ca86f71cb2010c808891d1ce2403461a8ec2851f00bc1b58adf001600b423b89c50f8645b41b580850c9a07244a08f77186a2c5c808428d805a014a141c033135509ae25e84b711bd09a618682d684cb0ae4124426386ba0d3473842498f6a217209dc10f1a0615dc2378c1b19e20d84611813b06aa058c47c424389aa1e3a03dc0a700f503861b2800d01c22e32028c05113cd08e6463882c846f234c35c42358e721d8c5a082c305e61f04154885a845b148c2c0818c84570d0c19f82192035082606c808106fd07c6400899a83db1e4c330879483b30eb45a383110471071629186f90f2105b6542899a807b1b9c55887390079011e71d8392807b1b9c558803d1106011c21f8743123208247268e3b122205b40e281d908c6037429d85f30f89076601e86e7087e1ac45588cd7003e1dc462b41c58f86044c89580dd02be02ec0da839282db219477741138a0e131a023c18f008e14ea01ec6e71d9a16542c9843f0d62044c0b6821303da0dec01e416d82261b9c55888831d9a16542c9843f19f6039c2aa80471fc9044e3738ab10e72220c3a1843f1c9a05b40898cfb01ce397c2aa87c5030e38ec7a0835107d621945a041138dce3b342ca8593087e1ac4109837e807b1b9c75f86d308c611a421f8ab10e4a3d147668595093a1d0c3b9828f038a044c50b803c838b39640408c8882db1b9c0b6843f1c9a1b9c3588ab1048a092c2568ecd0b2a012c64480e7010210bc035419b86ae2dfa0b2c7630f29056e0db88b282b3212c2a586b28223018c4cb40ad8cfe2ab4088823680c705640cd81f100c61efc0e281651326066c3f58e09015a24ec0f881d90b8608c44c5815b12aa264434c89151112263416285d30baa206c74e850083b3066c0f880630f82466a0e2c19b03e2018c056893b131e3614331419b83e205944c9815b12aa02b449d89f5130e1b7c0cd898b08b2365c20d85a51ee626520cdc6f703e202b40ad8a8106ee07c40b280ad13ea05bc6e380ef0462191c0cd8ee7229d066e056815b03e227d47678923131d05be540857d22fe154c19c86b082cb05bc4c7815b005e266406981e300661f0c4c6802f1332172406990ba82b702b449d815b0336263c0e28165005e0c144cc896d039219342e480510f8646420e2c19b131e02b449d802f133200b40e4898904061f0c4c68c9f1e25066e0ad816f80a600b4260898882b707c40ad8281131d056e017815b03e226642e480510e0a05bc1b88e33038905be4cc80ad127625b41d68c5f0f862d120adc02f1332190c0f880ad02b601c42be812f15660dc44b6415b833602b60ad80ad12d9056e0b781f102b61c140b740ad82de1c140b786f712aa0c940b786d9015a264401789991bce2cfc3f5822a82df07c42cb81d90f6502b60ac81f10b2e1eb437b81f10b2e2b5488380ad02de08ae0f1866282df07c42cb8ad512da1eb4375816e83e32624016815883b3165c3d681d90fd607c2100c8910aa107c61ba83730f86078c4c241d9805e266401689890b2e263445487ad06e61fac4c785c9217507163df8062838311042eb41958e8629ac371821b16b504964e680078a52294a000c007000204920bfc58108d21bb455f88c1022a15ca0b7c10b00a5052637c843f0b1a148c0a384b1042e012a0a3c58d1d9e353a099c4b70b9a16d2097c10b075a00b455a809f025e04cc03882310b862c9a099c02d075a027c59385c30462154405e8ea5065a264c4c385311315027e04f8940825f0eb420b803313ea046e3e0809b0f99042e08587c10121042e12c8409002103060df83e107f5004601680ab1392004437b802d138629bc84780979382221c4d74011805a272405583ad012e2dbc4a08011013f1af44c440118fd600442cc8583135e270458b87f11655025e01689c70156270c59385d30baa27241d68895064a256c82f908f15fe24544d787f9103220ec759407b81460d2a016c02d0a72016c07580ab00a214a42e7809f00f6016c01687eb0e7e301407585390182160c04b81c106ce094452681950999025e02d802d01d6160c29c80ab00a2173c3f58c05025e025a07ac06911f9030602d8539005a03ac05580510fd62a84744802d00b603ac29c80ab00a2173c29487c701361f040198d8d1aba387c6fb407b810e022c016805b01d61fac39f812f00f6160c55080c10c1e38a417a8570818314e405580510b9e14a447f85b70f8203d4019407b810e022c02d802d0fd61cfc6028539021601ec1b3906f0236))))) (q (q (q (ReplayFast.packedGroup 6 0x18c00880130f8622544e48b170fe205ec4b990110f8600440238bab185500660238063005a004c00887c1003202e403a87c3138622544e589c913823e243e587cd1d0230cc38d85d5075e0c7413540758f82011c50b80190022004c03a8f9712f6442c7ba40758812285c05c8019010a011c03183dd0022004c4be897900ea1a746cf8952810b004c02380110f82018c4cf8b8713ea375c062825d0d2a02145d9894a817300b400987c110e23dac204808f065102164fb899f12990066016804700c6004c00887c10f961f340be83af00321f0c43889c3112a272c4e08f890e36174c25e8e81006a1f4a00cc7cd075e1f2c0be83950b86285c0238063002202146fd80190b1e164c03880b9067e016c4ab89d481730044009804700c60dc405c80c1925a257205cc3dd071e28943d089371442252a00cc6d900321eb2042c5c3002600443e083811d7225f44bf897b12ea221434381eb106a1c6c4b884cf08b21e3c8078a98803337ec00c8d4913363a6c02dc0e70da10066008804700c627544a487eb11dd004600987c1008e0064008802f0016026c02d8f970db21f2c53787c318e5016e02d87c1003200bc005809b0022004c04286d914de047c047cc3d041902163e08013005e0064005805b01363d6c243405b8f820064017800b005a004c02390d300230064008805b0f824604005809b0afa29dc162820c80b715f413d401180260a3402d80530b06004453b897280b70a343e18051138a00643e0802f025a002a00cc48d011e021400c80130f82011c017800b00b6272c4e4895b135e320404fc6df166d023e0478019008e00bc5c3800b005a25cc1d6809e810b023c00c80130b0e02140178b87001600b40978972810b00643e1805100261f0402380630f7a3b84005916d005a22544e589c912b6271461e808509a21cbc3e787a106360c741d880b784d616d2047c0b7011e014a05bc019016e1f0c0238bab005e002c8b68129058502de2c581c2811f162c439802d008e006400989c91902256c4d78013005a272436f87c1166e272a00cc019003a10e4047899f1b3e032a047c57d003210e42a98c6d0da2016200cc013008e02dc4fa8019170e04840478119011206dc23a8ef4811f15f48be4019816e27d42be8013008e00648bf8dc71346046200cc0b7011e084482b82a30032004c0238d9f04a60e4c16a8ce4811f023c2be806b088205bc6e1408f816e1f0c02887bd0016004c02389f5003215f40328c6d1b8e268c08c8aa301c609bc3f0808f072607bc162872519c902de00c857d00261f0402380b7201a3ab42b185530aa202e403285f3032617e43f0808b05560fcc1c940b9816e4034076806b1eda02dc80687c3209a011c05c86f7126902e62be91810dfe29bc24140b78afa004c51d85730a1a27d423a40198afa004c00c80b70172158c07f401981821f0c4928019036628ea009c04701be004c08981830e4a03ac11b803d0dca0f8c35784410872233412c857d05520e4c0af911d0c0e28a42a8415f81d6004c08981830e4a08dc06f86e50d5e2334023803d07c610e412c82a907261ef468687c302be09fa154ca5b07de42fa13fc57d124a02dc51d84830cb2154212cca190ece093e4ac824e846f060c3e0823681d71f040c180eb046f026c02940eb83061c94089801301be00f437283e30d5e110421c882b05a208741df8a1901d62fc20c1c7c302260144017800b03060b12106c7c300a1060e26080de82271ef4079c0d3001503a649b8bbf12b9004e182802f01e619b406f84c101be1bcc686857d008e03a448c8ae70f8624446378013087238ac06e823f041a3cdc79e40dd81ba1b52079c7c1046e03cc06f86f302261eb42c78182846f037c5b8804700c600bc00586f302261eb42c7819b127a011c03183111692089400f844d033f1f0c6268050833725d45ef89428227037c26087c30226060e017800b0f82014404d82c48227014406f8b71008e018c37987c11232044c0c182250336274c38c894683372d3434e4183807a2d04670876f0d89037e14680530f8e1f0c0c1916d01be0b0a0c1c04700c61f043e18051027a037c0e1825912e504f6029802d0b06167409e89c082072054081416f89de09fa076c57d1101011e3e1804681d7064c1e64047808e014a062c9ef13da274c34390188183060c0c38bf0808f0304076804701d61f04062857d156a047c028812d813630f208fcf5b013627ac4f689610dba121a062c09b00a230f4194812d08960b12060c7c101da011c02880eb0dee16244fa80c5065227bc4da89ed018215f444389d2818327b43438947136a228455e8ab512f225841d684e7125603046e88d75046d031602885c90dee011c075811f122e0dac54080c4823f01442e480eb0dee1624023811f0afa05bc55e8dc701de2c9c4a989391a1225c208fc0eb0dee1624023811f06ce396473889a5067e0ee4368411f808e01442e480c5964e067c4be404781da1f1c02880eb018a00f437290fd0f82185c15487670496293c21c811f0e4a1d1c44180dd02be0b5c1aa80bb0b92066c02383950fa10b5e16b89ee855303ac37287c11232044c87e82a9121e24c4735811f04961d1c4048163008d0b5e4bc83ad0dca16244a3803d136a2584450807113a614bc3e78e9d0baa0b5a062c05101da031430b82c5987a) (q (ReplayFast.packedGroup 6 0x66130874c802321a404b400b802200cc021801903c600bc005802d002200cc0218023012a25ca011c02322c2008c5b88011005e002c101805c80470044017800b0086008c02380530e7a016c02e857d025e33ca02ec0430046004401980950d39016e00c80430022002c817803300462ad46f1857d00e20244442897d127225c44ba83d70f4a116470687a10a66213407c83a71b1e0e2c28b878080a70064042804380320044019809300860dcc0178c35001602e402180190296165c02780c50289010e02180f3002200cc017800b170e07fa021c02f00160064049805300da01c40798023002200cc04e80d3084a2c7c02180c102ea116406f4043812603cc029802f001601b400c80d3013a004458f80ab006610943aa80e900ba286c75782251eea29346ed860500b620a43a88f7f0086456c76f8f95098a1702055c6d90dee3abc7ba4053812603fc029836711aa011a029c0ff005e27d402940478156011a07fc0f3002200cc01781ff0015011e0178019001645b402340f3805e0044019800b073a008c076ca6501d71efc02840e98016008c0288093002200cc00c8071084a172461b8e0d01bf361449f409d80220272069c01101260dc41b3806d013b2d1404e40c5a20e0d1466940b9815645b4543409791e6171c2dc40638e3a283c38d4053801600b400c801100663fd412a4023804600640298961002200cc04b89ed03c60d9c4648062812f00440198019005e002c0628093805e03ca011c0530126048c00c80110066008c04b89d3005e002c0f1802d00e2034c4e2842507da2cac4da409780a6025c24d806c812f006401786eb00162a0401689c480470064017800b005a271401189ed00a625841f689b5125601b44e9852f08b201445348d468047014c00c80110066008c0f14053805e014c00c8097001600b41cf89c480a7014c00c836b012e004401682031389025e00c8011006600bc005809701722e1c062c09512f1025e04b801913a600441b581d6817300644f5802f001600b44e28071002200cc1ce89d3012e27b44508847136a11641eb87cd150e31343988733101e05c48928b2a812f00644e9809302460044019802f00160254886861712f1024e01780930032251c005802d0e7a2712049c00b0032251c01689c50b2e0044019809512f20dcc0a587b30e06013a036c02f0016024c03686f7002200cc54080190172078a049c02d00320044049803280db00bc005802d00320044019806d012727140558c49150d01b6017800b009e006404b840300da27b44a58011012501b6017809700da004401983d7009e0064201857d20c20044019800b018a1c343df89b100a2045c7d38d83002200cc33f84870e620e9453080510032258420a8699073a003c2e185d5107e38043c7841b0fc21a842798db30ff6032e0a8838c818b00440198019023e026c7ad84871f4901b600c806c81730d9c036c06d00c5025e00c8085802226ea00cc053005a006404280b912e6034c029802d01562724028827b0b06166404b40b980a602460088090810b014c0168019002200cc042841712e5021600c8053005a02142c1801100660f5c06981cd20f62722042c05301a60064029802d010a018c1da8367138202ac1318b9f00a1021600c8053005a00440198167068e3a4200cc0110b1e13043f582810f6202144d3837300c62d1400c809d802200cc0318319151e361c6719014810b014c00880331d2e014c260810b12fa1fac70489710812163c3d68725013604dc0428051110e25d2042c0110066014c2c184c114de3b8420487eb0502042c36c801900c61efc6938aa100a224e44be908112f640bc4a9888512e224541eb8a8719b6174c03ace8d0d4d00663f58a7f1dc2130402983470032170c023406d802200cc1a3806d0242078a036c3470462170c017800b008f004403640198afa154470081310461004e0f782c680230a3401787c10032002c00889cb00261f0c028804700c62f948b6813d04f5004e008801900261f04023828d208d004600c801100261f040238085209e02e404280110e7a00bc00587c100321a4404d807500262fbc02380630db6055c0cd4085810a1f0400c8075008e018c04e873d018a1b6c22c8a6913de09744a640c5813a02e639e8011005e002c04287c100321a4404d804700c603143e6910b075a24f204ec02f001602143e080190d22026c03a8047011e3622042c02f001601d400c86910022004c3e0804700c6163c08587eb04f6423c57e90cb209e1164534897f12ce2b541d940758022004c4eb80190d221f040238063005e002c03a858f02161fac13d897d1c12259456a90cb129603ec71880510bce04aa03ac7c1002627f400c802f00161c9c00889d7008e018c4f68c3d0f9a097402883ad129628244be401980a6011c03183dd003201d404280b906222c9c1d68e53168e297404e88af03b2170c51c823302f6081c27682391aad02e63e0809b0e4a011c03183dd0022004c4be8975081225e434e8d9f17a2254c7bd8a20810b006403a87c1013627d402387c10032026c0318075133e2e1c0088409018a1f0c0238013003201d43e0809b08122ea44cf801100a2021449789d6810b004c20480470f822ea44cf801100c602e470690a10109031647389b481731b7c0748ba880eb1f0404d802d008e) (ReplayFast.packedGroup 6 0xc52089c1bf0062021408980ab01e60c0409484a1013a0c4c141820d0f7a35cc0694301822602ac01880850e4a2f42094c1bf022602ac018808502521ef41418313013a0afe0e080e0825303cc0df8113015600c4042872501a60354094809d06262c9c14182678b920832094c56b020e1cec1b283950d921f3c17885c30d5204a20dfc113015600c404280df0e4a044408e831106360c7404e856b01ca1ef4069872f0e5a2f4406280d504ce28540df42678882395435481c7843614920dfc0f301d202e40b381bf0fa6103c3fb411381e60c04069811302f31714002411380620c0408980850e4a071c0bc82b105760afc6f787a1079e04b4774810f108603fc1b08225095a14f48a48266838f1e8426d853c82f303cc18387a101d20c540e3853f02f20fea182c7a101e603a4182430781e603a41e7812d108602743d08305a0920c52180c113006203cc06f87250e5e1cb42ec8b270f8e035407985d9010a037c04e830701220c1418087cf01fe0e5489e430182220c6c1178300860f06643718d0f15ce433c0868cf482270c1c191809d0062034c0b380b90f42157c3de80ef01e602e416e80d302ce14e40428283023a0f5c1b280e119aa034c04280e9062a207c60f82bb0582044c0278acd07f90c8e06983178626025a16ec4d709ba0b7218ac0570e6d0c1e0b380b901e6037c074872f0e5a06fc3fc88191a8a17640df8123013a0c1c088831d019a2e0a183c5d9060b0d943d0879f120a14fc3e783270139080e36c86e3040509ee3de827b04190c063d0853f0a7a2a643e7840510a504e6220833b115502de06f80d30e5e1e8407980e906260c5418b8283041a172430980b70272034a12cc7a10c2616da101cbb5012100c6348813d0062025a09dc13b04061dac6f8420384b2080c00b42e3944613d406240318d2204f406f86810e5600c439482e305f328f400242e385c6037a17ac5db0e9d0b8e34087a101e603a408c80050b8a0aba16dc7a30a6a0e2c499838885af04743d140318d2204f4018800485ab02745c2811082a30244005854681972e6c07940318d2204f40558031012f1ef4141403187ae03cc06f872b0e5203a401886130eb61d74388870f05c6172c3da880702a216f43d08390806300c4348813d0faa0f5c1c080f30c26037c39587290d0203a4065872105f20a742e58097070e0e1416b82db05e9032e1eb80f30c26037c395868101d21c5c1808d99019616c41c88321063e09aa065c0f30c260f5c18083810b6e0b543d1403181be1a4409e872b0e521a0407980e90e4a1ef408c800505060f5c06587e30b86224c17182f90e2e0c045a785b71b3204440a882d500620e241cb809d20fe041c07f83d301250c063d085b307210be639085b5053a14d400842e38eb61d7438785b902a2053c28040cb8f7a0a0c002811901e60e543ee82d707ae1cac39480e905d21e3c17187110196218a171c0e907ae0ba417182f5818a4084513809285d336640a7912485c71cac34082db0f420c8418f826b0e420e1c2de42db8e521cac3e987b50d020e241c5871705360a740a8886910aa201c20f844f08210b5e14183d70e561ca434080e9013a0c4c16b88d91b150b5e1eb83130712362c3af829d0a6a21a216ac283063e00ba157c2af097a16d2157c7a31b6e0c7c43442698a12098a0c9c6870eae298a0a4c6fb061a44743c98149042e09a20a4c2f7055d051e0a3819305d1051e0a481470e8e242a02ec9b914a60c74135805c80fb043c506807d1a050b1e2c082ef1d7a005a162cea305f2210a161c2ef1e71000e18a800280bb1e8402e41bf8bbe2fea0d2c1bf03490aae31a88e8855316ac32042a38b561822146c5ab0f890a062d5863c84ff16ac305401b8b56006a13dc5ab0c0509c62d584c684c716ac2614051a00a01420b0c16100a105760ae805084b717c402842598c76014212ac63300a1094e3188050847318bc02842378bda0142118c5eb00a108ae2f480508413179c02842038c720142002c7bb00a1000e001800483fb007450c40558a5201520f7c3f50c39069631281a480cf019c31f41d78826457a0bbc58d02ed04ce37d8e2a818714a40994025804a030a0e6c6f90e11070e24584a6804f009c0fe40298052233a0d0c2ef08d501be376806e83371da428e41938b2a20920bec41306a502fe0d58f16809301242cd80bf048a01240be41838b8201420bec6f515d209c412d417b821e0da41ae4043a09a010a005c00b1abd05d6005820882df002c1154125801604920b3c00b1eb10476005811c82bf002c2ba403b801600ea0abc00b1b39054e005903e8297002c4244145801644da09ec00b223104de0058fdc8263002c83b412f80163342096c00b1f9904ae0058efa8253002c7b7412180160f2208fc00b06f101fe005807e8233002c57d411380161682085c00b06f90426005837e81ff002c4b440f3801627c2074c00b1161037e0058a0281ab002c3f640d38016281a062c00b1379030600585a68173002c4ed40ab8016273204ec00b1301024e005894e8123002c4ff4085801627e2038c00b0e1501b654387c1050501762da85bb034239ea02dc52f1a9616da029c081133623142a9404780163fba021c0d5017500ce05784bd096e0422017c00b116226ac5018153029e09aa016c00b16a6276a011cd6f0e45))) (q (ReplayFast.packedGroup 6 0xa0c1e8811d162a0d2c07d80b9051a08e40c140438222001c392813b02b2010c48c86e310b602a46878213010209bc0b78f010172395c04980fb050604745af404382b204ec02180c50222001c39280910226047456480ff02e6086c1098ecf206e024c88180b90af235244cd41739592047c1db83b91155044e0ac8725027602440888ac9022603fa0acc0df0e4a001c088813b0266034c04e812b02220c44397869101d21c941ee8b4d1d4a197c0fa81df10b602441fd8a2102e6081c41788ca826717dc5aa87bd000a04342a78da308820b840c7813314d6191407f80910db22ed209dc0070e4a04f4090c00516aa044403b810d8af21644082c0b90e32024a03bc5f70fd2154405e807701ca0346033800c80ef0e5416a4043800e1c942c68043027a05a43f485f716aa1ef4291854f0cfa15440c78283087610c40d681771056075446e82c9059a036407f81f30f361e5c36381308087051c0034031942a10e42bf8a151cf213ac1518fcf030e084c021402795e640c46824011807e0d82004c6e310721ab2003c031000e002404e8725010a004400fc21b10b5004601880110156001c0138725010a007c37186ad0836034403b86e315ce1ab406a90cf05e205f445e40d1810a1c9437186ad0836009c5ff800480ef2cb405c402781e617642e2800501a50026003803101be0024008801f00ee0a0c05580270a520832013c0f302b203fc06880ab01e634443d1868f0e26009c26e85db0241009e04286e301fe02ac0798b2f0b6a024c09d810d1622031408290490a7a34fc29f864b0902009c012847f17d1034605580f30172149c16e904901a2048607485d9190a0c5203bc01f00ed0416042872509920ea2068c0f301d202e40b38460803f001c01880850e4a066404e86e90022007c06880610222391436740d185fe02140cc809d0d6e02ac43287690efa0344088812d03b20fe40698395072e1f8c13d828281a303cc1228a0b089a03441418137159e0d846a8809281a30f5c6948105012626a405c401f8e4a00c40428011000e1ba4004801f0f36035453581f5010a1c940cc809d06560e5c04b401f810a1ba4356817d141604440968349044a007a003c091002202ac06f800901a20a0c003820c81a3037c0048011015603440488007000903461c08011015603cc06985d902a502a621c86ac80731ba47f640118062021406f80f30152034c06880930022024400580050f7a0a0c01c82610bfe180404e813300ed00e601c8d81018900e634380e91c1a02e42bf82011cf21b6404e86b9166e064c2268453033a2bcc088401181a2024c05480d30062021400480df0f7a00f43928011112617fc53586e305961f5479040118506038404e839707ae00f406280f301d204640028121007202e46268451071233fc38b82b5053a004201cc57f03962bcc682810f1a9203642388c2300720a02090c00502320a0c070809d072e0f5c01e8111169208941c481211bde0a4c14e81bf0afe072c6a4854f04023e4406c41bf818a03cc07480b9081e33fc43440e1807a15ac07281c11026175c130884b0396038410986a9049e3382068c0a901a600c407987bd05060f5c0e483fb07360a440748a2705820c52054c031001203cc06f80e90e4a1cbc39680d10b861f242e485df0fa6205c05480f303920fec1eb8179841a0a0a054c53901be02140498179013a06fc04886870f4602a419641bf81262f443e380d512321b8c42d86ad1e4210e4165852500d609b407181cb19c10346018808500121c940688093016e05e65e880c50f8e035406f856b019203fc048800b0dbe1a1c56280b909420444089c12d1441034606f8031010a14e407980e90e4a072405b83250f9e0ec408980d102532b2407f411397a20312068c72f0e5a1f4c40b804501a1032601e819902f102de09587ce801300c406f8113012604a407f8009016e06fc07981c901d2071c1eb83df05061ef406480d30e5e21ac32641c7864a14e407981c901d2071c14187bd0192034c39787cf07621f4c02b881710be034402281e0838f03cc0e480e90522071a0dfc113012600c407980e909ba06fc14183d7038f07243ff8d7f07f60e6c18a41bf81e61ef413380d282f3216c48c86e3038d0566309820c816f027409481e305061ef405b40c98e5a027e3de80d28013044c04980f3039200c40558009013a03243ff809f09ba136c2a2409f81e6351418240098062021405580f30f421c9400486e30d5a106c04f815901a5027e3d080f302f214f2004c1130156024c09480ff01e607243d0803101d200241fd82c105220ffc181809f05ea0c5204fc5d910d62e6a004c09100620c9408980ab025203fc079809301be03a41eb82830f7a034c1ee83d70f421cb42ec81590a7e031c05388f511962014427800903ce027c21641598bb214f2094c7a100620214079872502521bec0ac80ab1a8a176404e8219096a1ad20acc031010a1c945648031010a04a437d82570226037c392812b158e085c0ac806b08821ab20acc72d0e5e03cc04981c901d205ac3fa884505bd04a601880850e4a034c09487bd05060474189809d0432098480e81591e160032094c0d302520c5c04e4129822602ac01880d301e6024c0e487a1010a03a410c87bd050604741eb9087203a02f41ca800d07fa132429f82bb0bb6) (q (ReplayFast.packedGroup 6 0x4fc1858017028a06e40db8b34828b19e40d481ab166904fe39280070fd2007c3f180b70086433c1878779010e0adc12680d716ba3cbc6ca40d78cf219cc78b813f034d02de045851f0ed21e5c3c882cd0dde0c3a00fc043000e1c942e1801f0a3e02dc3f485f7046202ac29480d702aa066c0a240d7800e02dc11885f7015614a443f80df01221a1c3de828301ae0f04548809c81af1c940038043003e02dc04880df01ae08c42e1887f0bee02ac0b7862301721fa40df87bd018a14a415887c701d2065c042814901fe1ddc36f8093008a34e418a84d709b6123a0cbc0c5144602aa0b7c687056203a404b81298a52030c15740d781be02443438007016e08c42fb80ab10fe0ac400f85c30c1e18d406b80850e5214a4074819c816f001c00f851f00861c9409e8155012204a432a82530c6a02dc08a415581161da4371913b0f2a247c1874129827a007c04580890086001c06f87250122002c0aa8667016e04a41048ecf022a32f40d0844d223a1b645344129800e037c021801f027a024400581550cce02dc062868701a61cbc04580e9015604a429487a30f3202e40ac81a30586024a0acc1e7160e2a62094c5c302dd02de09e8007003e147c2e180430e4a051c0a9820d0b86054c37c808b025202dc0e6830f0f2a143c25784a7009610f41b288d0816f02dc06941558d0e034c28f80890b861c940aa8153032e02e40ac80c50df2083409487cf219e073409541598aba2b1444380ff0db23dc40ac41978b86022428f815502a606fc0628197041906fe0448669021e08b20cbc0e901a61cbc05585c311ae061e29486870f46068c29e81e7166e11f454c41558412051c08a8d050af2063208ac0c5016b221c05c401f8b86010c0038725003e196432a8657016a08242fb85f51d9e04f41388147018a045408080b902aa0aa2080c6e30202216a0aac0df0122002c64682bd0f21045606980df05de18dc18481730f2e1e6c048800b05ee0bec36c86870d722c9c226809d19b215cc3f28114816b001c00f86570caa196430785c30086037c07487250156055411c82ef0c6e14a415b819710fe17ec15883090f2e1e6c43282f705f60244343836106b2043c05a81c1010902d637d86f9037e042405a8186832f1c9415b813d01a6054c60682f71e95055606f8007003e183c0aa80ab0172149c2e180e9032e21fc06b82b1010a055c0e0c729033906b620780c4832f037c055804301b6034a0aac5c3046205ba094c06900ca09fa00fc01f025206b406b80d3017202ac2e1804301be036c543817881b7149c0748623150e0a0c09b8b27013a1f3c1ca83b111ea208c60685b70b6a1c4c3d180af02aa065c734801701260bcc1b2903b067d035e05580b9000e037c074823110fe17f43de82b10506188c1eb80d7013a0c4c06180da81af02ac05c85270436035c32241ad803e02ac09480b90a4e170c00380df01d204f4042815704621ca43958623033b1ef415782828253007c02180070e4a04a409e819310fe1fa40ce8127191a19942c087910f2e0c34038419d9e7202ac11885290fd202142e1822d144603120c9c0ab046214a42e1817f028b051429e4129803e010c0038725025221fc0c9819d0dc605fc5e3803916262c520cec017022e21fc3f4876d038a06743cb8665024d06761658a8d0d65064e021800701be021c0b980910d0e17ec43f82310b861ef414180ab0a5202ac548853f013a02f40c3c00d117504a6021801f0156170c00380df0e4a034c0c98159030e005c0b982d901221a1c0058153026e04a417b82eb038215bc226819d035a19ac3c941c18cce19947a5412981d204a20dfc7e5047604220d6c68705b202ac0748725033a04a417b9120825314a460686270c521fec094419d8db21ae20c3c0070e4a010c00f819302b2034c2e18087022e06740c3827f09d6034c0a9813706c20d6c3e7812b06c6094435941878b86061a0cec043022e007c00380d30b8606740c3c1cf030e06ec09b8a8705050676371819302b2076c13f41938b8601a4032827f02df08340a9401f8b86010c0038725041217dc2fc8ecf027a051c00f8d050af232f4093816f02e71b8c487416f88ea2b0c60185530436016200fc147017203140698887164e024400f809c82c32f1c7d88cd682b308ac11b806a8277128c28584f0825b07f47d882d11416087207dc51f0a221e4206bc6e30df2024404fcb2b0189026e37d80fa8087035c10680d70086027a02ec1a30189010e02180ab01be026c06b838100b904a674388f480bb04b42e7872f0a520444074872500ba1f3c04883b1178e23d44dc841b1046150c03d826b1c690176397811101d21f3c1d888f51046017207dc20301fd036e2948d110f461a3c38a88690721035e06b809d0506036c04a80d281b7001402180ab0a520a0c06b809d15220a0c06b809d072e04441e8811d01be1c541c440d7823a010c05580d7027a055c17c40d785061c9406b885b026204a206bc21901fe0a0c09882190426086c0888283008602ac003819501a60e7409d80d7018a307c03580db1b0e03bc05d87cf0b9e058206bc2830432001c0ca813b01a60e74109811101f6035c6c380ef01760534612413b8e4a002207dc4790e4a001c10c86e30506010c088809301f62c44089d027017103ee0ca810b148a024c5e38f8f0222) (ReplayFast.packedGroup 6 0x2ac044808b050502260e6812b0111021e069808b010e0a0a045c6fb012a37a404e40878172031422c8086811336341064087833e02e2030c0df01221a1c3f487e30f7a0a0c0028061011202ac294808701721e8c189809d0f323b5c06240878fd2001406f87e30f7a018404480ab05060e5479c80930116021c33c8521001a22e404e40878fd219c478b80bf010e323408b8cf70f2e09f47c2408b9e72049c78b867681131fa40488147022a15e401f8f391a92088a030c005012201840a380c5016a01c631a805080c31fa400287bd05061f8c05581250626027400683c3103e3b5c29080f5018a1b643cc8b37017208941778ea3056e2e8c44540378e4a001c021801f002204f401b8061013a1fa43f1839501be0214395872901221a1c07487bd000a0a0c1eb831305b5018628f808b0fd21f8c3de800d07823dfc03080f5061e01c4281813b0f2d018628f808b06c60d641ad8089114a140c139806081130d8c28f827904da03ec030ce510cf219cc09a89d8806f1c9400f813d000e1fa43f18043002200dc00b876d00c200341e085210f2e1e44187828504f229cc0da835880c3021400880910e4a001c09e87e9003e1f8c01b80430eda022406286db0016037c343806100a202ea044c5230f2e1e441668707061d01860088043000e04f401b801700161c9400f87e901be02143f18091018a1b6c04f806101121ef46094089859a0e541df806b015203440e7818f012609d413b8e0280c31c940038011027a007c3f487e3010a024406286db008600dc3b6800b01be0e5434387970a420efc0548093058602ea01bc0110086001c09e800b0e4a007c3f487e3010a024406f8087006e022404f806104821fa400683630a420adc1ac406184821c9404480c50fd201843f183950f7a034634380a9012605ec05dcac5017102a604e828306262c94055409f8fd2021407f807101ea0efc0068283194a0272044c0870fd21f8c29182b7013e1e5c17d8088813f1fa429182b7010e1f8c176808981ae0014154858106c219f40878f1680c31b7436d80ff018a0c2c17240378086001c09e8011003e1c9401b80518fd21f8c2bc89090a9e063c01f8ac302ee148c24a9028807f24240c785790fd215cc44b80d11b6900de003813d000a004404880b9055214bc3118169013d004e2ae80b88023004409e8141006e1b8c16580690e4a001c0218143010e004c084801f007e02243718bc703ae104c09384730a4604fc3ca403f8e4a001c021801f002204f43718141028600dc0328d0f042e08440698109010e004c0448bc717da00fc04e81f501be036c5218282807f0224054803f00c2014405d818302ea22b4146405180a2058c146406184aa06cc26f828f051900de0a08725000e010c008813d0dc6050c04380130212007c0308bc702aa2464035813f039e2afc01b41558e4a001c0218011027a1b8c0a081430112034c0848087002601845e38bed003e037c09f8abf01b60a3412a818302ba2f3c02840db8156022410683eb0b9e0e4c06d81b3035e15dc05c413f81122fb4365815507d604fc1c94155851a09540c1815d1a1606c41b04037815200da0a2c089022e18dc2bb81d70ced01863718143010e0224030830f0f261e54291866f024e05820a1c86500c237c400b851f178a1e520a0c01121da04f209fc1af06c10426008813d0e4a042442d412d8dc6219466b8df110ee36e2084c011027a010c00f80070e4a1b8c5e3810915ce05cc08b8637024e15dc09681d682132f1c16886e3016e02245f68109086e104c0358a0b0da606142568e57051a09540c1410985a22f1c05b808900421b8c09f8523183e20ac035818b10f2084c55f8c010322075c24b810902b6050a09fc08922e6110c01f812d9f2a317409b833506b502de371886500c2335c6f888771f6211b478140218dc6051c48c80a910b60b44415806b04de45cc670895910f20914187801710ca147c3ca40118086007c00387250fd21f8c05b802101561ef4002804f028204b400683c1080214840338919027e051419b8555086a3ec40a48363002203d20a4c01710ca3652008c6ef010e0ab418787970d8e07cc71f8010828b0d044ec86791d3e0aa209fc3c1066a04fc3778b8b0912087a09fd15316b504b60038725004202ac0028043003e1fa43f180b70f7a013c05c852f050604fc3718a6b028e04b45e3413f827e02720a0c0070e4a008405580050086007c3f487e3016e1ef402780b90a5e0a0c02f80e505c20274535813f862602660ab87a2809f15e43d3854f024e005c4328173121e09346ca8f2303ee35e41628c128043007c39280070fd21f8c02186b700420ef416883c1059a0a0c535809d010a329407f807f05ca1bbc144828b06d20132010c5390e4a007c00387e90fc602dc02183950132148c290806b077e00340c2818b031e0a0c04e83130042013c07f8b91010a1b8c5358bc7095a3162027c09d009e309c17e8060809f0c4c0a04021813a0c4c29180c5027e00841ae804f02830da45928092809f027407f804f0212050c2c28b91010a1b8c3b34021813a1adc03f824506a212b40a08a6b01260084042413f86c20d6c12682450212005c02781430cb606ea04cc725003e001c3f48043027e1e5c3cd88650d8e2aec33c81b9013104fe39280070fd2007c3f180b70086)))) (q (q (ReplayFast.packedGroup 6 0x2402781f71d82013400e841300b219f4062809d010a0a0c06f803f00ca32945aa822101fe01fc3c187870515013e2bc85f70a9e24243de87e9141a1ddc071841308ea1ff40278b5480431ee401b85f7008e1d0c5aa802100c1017e3f485f70b1a018a023c0090f7a1ee404e80b90506055c1898e81000900de2fb8009008e164403387e90f7a05a4291867d03a607443fe8b55006e0f145fa82c905a210c402f85030f2e03645a881f280cf011c2c88123001217dc3dc87e90f7a00146988b4501d20444062809d01be0a0c03380b90396038c3fe807716a9019e1cb86430c46463407e8b491b160e241fd82e7029e01e414e8299037a09ac3ad845510b213fa023c5f7008e16343f480638a46222c33e81890aa1011e03180470009018e3f485f7001224242bc806700c61d0c3f1818f1056222c20e8a6b0a3e20ca031c5790bee153c3f481f708260f62023c105022100be38c80b88033039404f40098f72002400c85c30bee096c44983c1020e03cc04981c90c2619340794019805e07ec00c404582da01aa00cc093005e000406f80090fd21ef4002828307ae00641ca800d07820f0c3ed852100ce100409c8579018a055c05c8e31189a115422881ef07f21c7417f8bba80331fa45aa80190e961ff43a480e7088a0d0c3c682d2805f0024017873b01ca0d9408382bf03960b4400680b9013e0314042800902a2001471880ef1e2a0262017c0451c4e055c23c80f30126072407487bd0506001408c83d7005e02e42978d9909aa30543288a2704ca0ffa017c28307ae037c00080e90f4e15ec005855103e221041fd871b017a0774158839b097a09ac0178075064214dc07880b2808b03cc0498045072a0eec5138282808b01140428009018a03cc04981c9008e02f40318b0101fd018e05e80df04ae0d8c03f8af106b9011e06280010f1a15541a180ff083607d437086a4808b03140798093039200243de8917050603fc0228b630aa203041eb8005122e03fc3a180c501e6024c0e4800101be03a442585551d361aa421c88a701ba02840b581730122002c34383fb0dbe2f6438d82b9166e08a413540098f7204440048005021a228c3fe8120801300240ab806304b6011c05c8e810f7a0472023c06311260f040048157000202140238a1508361a8c0fa8b6a808f03cc031825b0c26170c023406381e6037c00481570002021408880e9013602e40b3825d01261ef40029021023a0a0c297861b0ab603145a48d9900c611345718150813703cc06f811107ba00240ab800101d23cfc04981c90f7a001408c811d05060f9c1fd83990736018c431824280131ee406f81110e8604cc3de811d103e2d2407f822f0122026c07080c90012229c08587d70ee9027e21d890681332e2c1ae407f844a01fc36d8b3680f701ec06740418e1a0004074871b00821c72043c129053207aa01cc56701890046386809902ae00e43de8283010e024443f82b10bee02ac11885c3032603a400880b881331ef41418087012221fc53581f504360274045c313072e0caa01cc087012221fc3a585f70fd2022c53586e300722f1c108810102fa3862045c7bd023a08c42fb80ab0a521c3404c408790fe17dc05582310b861fa434380870a46022c3de82b101d20a0c08e81290c1e188c05c8581024e340c0c6408b8d0e08c42fb8089947a02aa043c687046217dc05585290f4621fc3a587bd018a1a1c11885f7015621fc15885c30e1a00040748283023a04a4189860f0c46027405c83c11e72302c042821b0d66191c1a140758506037c000871d05361c6c0748063097600bc1cd8da702bd010e14382890e0e013201bc5950a9d00ce45b80e304dd007e22e880a8023188c09440018086001c06f8725003e004401b806101a61cbc000808700ba00cc055405d9e72051c2bc8dfd024e35242b78ec108ea147c33a40338022002c39280070086007c01b80610002037c069872f010e3ce4049872d012200cc02e80e902f20e741eb8929013a2b2403a80fe80bb037c021801f0022024401b8725000e018406980010e5e021c005803301122a6402e81788113113422b856f0b02031202eca69073a0f5c045808901fd00ce79c809301a61cbc01985291e72024c34380e90f46027c093856f02b2005c232805c813f173c0748581030e0312019c0d30e5e03a416c80330c52189c3fd88f5018e0aca019c0d30b9e054c1f48529068e03a4529814b075a04ac78785b51b6e03fc0198d750db23a62043c06101a602441a380df01d2183c17782390016009c05581250a52173c6bb81531b6e16d41f48033181a079c17582f70d761b640f64027847218d41778637028e15e46fe854f1a922b0c0138ffd048e0a347cc82130549000600880df0e4a001c021801f006e01840698091068e002c04380ff013e02a400080aa81530a0c05c8147018a11640cf400181fe02e4048868700021574062400181a603fc04f828301721a4423c85230df2000422681c30836149c741820c800303a404880d30172149c343812f00020f841ef852701a603a405488f510361fea054ce8701a50006396872f14d22a64743825f045223d46a683f9100a1f2405380010a85027e05c80910d0e03a41ce83d70aba03140a380ab025e3a1c190831f11ea202c2d4845d1532022612f83f8810f034c3928087028e) (q (ReplayFast.packedGroup 6 0x17542e9854f0fa6106c406806303f21a9c42a801d00bd007e01a80ff019a0a0c0428043009e01940558283007e00dc07480910dba19fc21480b90d3224542f187b5003e18b43158806808704c407f401f806e03a405c80910cfe3a5c54387330e62178c097878f1b420c8418f801e806b00d40658037007702ac3f98282806b03a401b80cd05060324386839d0122021433f80cb006a02e429786231d023a5c543803b063e1ccc2e18089008606b402f403581960a0c06480cd00f2024c38680910af202f401a80cf018a03a404880850db6044414183d70cfe00ec66d85370a6a019a067c0e9006e0474088828307ae0e740bb82b1007e0d24119868900bd00d604480348197032c14140cd806e0a0c0798d83019703ac064c03700023a5a05dc03717ca037a045c09f110602ea03dc579017a01ea030c08b0df601844818883013e02b200ac6ef0af2230405e8053008a08fc5ee8b19002a0a2c1778ecf0efa1dfc3394033806600c2013c913004d031e79f8026806300c4013405380a6009a061cac1004d030608380268103020401340bf8e76009a05ec8a3004d02ee45380268167066401340b19d5e009a057d003004d02b672a80268153047c01340a79e2a009a052ce57004d028e6fc8026814339b4013409f81ce009a04ec0e5004d026e19b8026800b001410240998686009a04bc3b7004d025610d8026811f083c013408b8432009a044c363004d021e1b780268067009c2c280e5142a00cc2208f6c8107009c10490368023009c39d810705a20ee4008407f804e03940e585c3011901f6290867480f715e445b40798bca009a027c04f004d010e01385e50b1a07c4451823d041605dc1868042806b009c2f28579024e228c022833d006a0c34021823d0482068203bcadb004d00e601c8b1b0a49017e2ea85d30f1e017c02a4075804e1d8c2bc82ab1146049c43d814908de014c15384ab0045006668780268023009c767801900d5001e038858d000e0144025806f0082004202cc58d0a461bb402c824b21de2aec0ad867509be308a008c58d0a461bb4104801100b2095487740718e6a009a028c0270a461bb42c689011b9601441258059010221e4767887b20e60592003c027007a1bb400380e506ca06444724067863232841a580f70d81019601380e50e76041c1688f0080c70f5474640619592009a02fc3211015016e26e88da80b3009c2c681f0808b009c10a820b1d9e011202ac5d30baa1e3c4348811054101464328f06809315e42a784411a9237f402e863500062b0c13187390eca1c8c1538ffc808f1f04000808e804f0274002c037012a0012001c003004d00c600180308083000c146403f8006054a01cc00301a900de00180d2806b000c1e54025966e079438e40218f1e09ac408829e8023082433a8181030603ac2838bed0a9d0026377858d0a46240404180090041003638e871b03ca12f401a8b48801329447568864800f0da402440058506285c3e0800080071ee40048003000a001c05580f30c260044048800b001a025a008c0ab0a5203cc2e28743096a2f1a003c00901e6000c055800501be02140ab800700221714294861301be03a4048800b14a6302c12c8055015e32ac29e84a503d618543258421049207a414b815e8023000c00480f30156021401285c50a52184c07486b700220274597809305c602e46d0805b1bba32cc2054011801203cc00180ab0b8a14a43098085064a01543d18cab196614fc2da80cb002100962e285290c2603a40888b4f118614fc4138db70c2a0292008c64b014e12ec28c80cd103a217a004c7b901be004400080030156011c3f487bd05060024048800b000a003430786230172111c0628c0b010a1d0c030400d8a52037c343800101d2021c3d185d1063e0c8402040098f7a0a0c06f8011000602ac02387e9000a14a40068325007e009400480850e8629ac5e3812d0fc60b440a281cf078900260bf80c5194a109c07f89a9001100961cb8313000602ac29483d70172188c01b80850e862f1c20d80890d1e1a342a0838901860a640124037862644d2006c047013a2b6c07f8037010a000c05587bd000a0a0c06f801100021fa402887e3001a03d4376803880a32b6c01b808502ae000c05580df00021fa43fe816b01fe14a43d18567063e0c8406280410a461bb43a982ce809f1614421836500f9011e3dc80030156037c02387bd000a14a402780910d0e0b5a027c7e90e8600443f183950f7a0a0c535803703ea2f9c04e404780061ef408e800502ae022201fcc13142100de40f8194804311a488b82ef0c9100266f6809280071ee4004809d0002037c3de82830626000c048800b0d0e3ecc38d87a30b660012001c7bd05060024001809d14d607d4045401d88b612e420840038f7a000c00e80090a720274042828301e6011c2ac8005194a34d407f80930fce0082001c7bd008e001404280c50a7200242ac801d01e60084141834701e6184c1eb809d062614e46528d3503c6024c2bf8a0d1352113404888af19fe33e436d867f19b6000c05640218c260a0c1eb809d072e044416a8d35231a0ba4051807b19f2040a00ec0370bee1fa401089090af2049c01f804f003a3b043a1817300e219da01fc9090bee05fc02f82950162014200ec5f7004215e42a78037024e24243de87e90f72) (ReplayFast.packedGroup 5 0x2c08881130013000c0028009009a0052006c037050600140498d8501e5002e03b8002800b00dc0748085001603fc002808300260e040088111003e02e4113802b001e20fc01280df0002055c47f8e810baa174c18e87d30f1e0084006807310c500963e08012803f00dc03f80128023164404e8011018202fc06280a503ea1b842fa87c10aae000420d86a4802700dc074800501060214141839d0026047400f80b91d022a1c74b86810d061a143998054803f00dc7be80c680270194002c03701e6004c2e4808d0009004e1068004801701e401b8087000a028c1ca811a800b00dc0798283073a03b40ff4003806e007400180ab004a00047444003806e007c00e80050122018407f802501be00040058687187a03cc0a380c5002600dc002801d004a000461e80f3028e007c030803300f601a404b8747012a02b405480270c8e000c02e40258f82007e01b801d00760a0c002809100520f5c064801f0172007400280c301fe04c401285790062049c3b24029803a0014048800b0e722f4406280b50016001406187390ea60a0c00e80250af201ec0348095180600c405482c90e461c040144031800a1ce403d809518061d04034857917a2007409380490a9a026416484ab0e4600a6134856e804b00dc07980311b0a024a00fc03701d20e74348870d0e72030c5e880ff018a15743cf8a871d2e363c1c5817100b5007610680ca800b00dc0028085003e02ac2e78042800b00dc07480290172007c297801d07020244042867f0a721f0406f8001001602ec52985d50ba60544015800f0e3a1c6c02b8831107e07a425e8851004a10ac36e80050d4500a601b8085012200a407f89150dba007c00e83810122021433f87c101be0004005803511fe00da01ac03701d217542e9878f10220092014c03701d2007c01f8035003a0244042867f0052011408887c101be000400587cb0e3617542d687a313720c74015826a808b15e405e80450112049c0578c190142075476782ef00f900a6042867f0156013c02f8111006e173c29487cb0e661e8c723831b1d0e00a45ff405f8b0202240938c19058d013e01b80ab0b9e14a40cb8084808702ec3e0801c806b00740488085007e010c07f804f0069010e01b80e9007e048c00e80790156235c106403f806e007404280f3003e17243e080ba806b1f04088800b14cd007e106801d806e03a404880850cfe0a0c01a80ff0dba245434c801f0126007405c80cb1d2e2a1c39885d5034a1ed47f38806803b00dc00f8091006a03fc066828301920e7400e80ab1b1a032a00ec093010a1c34141857901d600fc0748037122a0f5c1ce867f0b86))) (q (ReplayFast.packedGroup 4 0x8d4002c005012600340078111005e00dc00780050016001c04280030f4e00243e080c501fe042c06f86e10161003e00680070006004405c800f00262e7c61140138006092c1f58c4d089a3c92007c037010a001c3e080df12c6001c00187c10002037c042800f018a003400880b9002603fc3708017010a001c00680110172003c0628003000a004c07f86e10f82037c0058001003e00942978623013e008400a814d0302006c0d985bd0046152c20986750f1219dc3bd86cc804b00dc00181370ed211b436b83510161005600080df010a1b841c98293004a0054011402582ae000438f80de8047188c2598419089a312a010c037013602c200fc081010a005e2aa8015883631f2009cb9f014d004600780030016001c00282ab0af2049c09b80bd10ca005c0ea824d1b2a37c479183610ada014c3c49059011e3b3a007c03700160014042800300e21634028804b00de037c4b18058801b0834003400b806e03cc0238007800a024c141800d000e044408e8113006e0f5c1ce80030af21e9c74b81ff150e0e2439287630b860a4c0114007806e03a414183d7073a002c07f800d000a024c0428003000e031400780b9002203ac7188c4d01f22a1c22a802b0ba61a9a008c1ff006d003e001800d000e0a0c03a80c88017003414180050126) (q (ReplayFast.packedGroup 2 0x173c0364003800a000c3718019001201ec05c80070a5e022c311800b022200b478080928017001c00280030dc600640048ecf00f62464035808b007a155421c8ce1049621e405b87390d5602b40204009806e03cc00280030dc6006401e8007187a1c940598038800f00dc0038001041a3a5c14140078006) (ReplayFast.packedGroup 0 0x6e000c055801d0b9e1f2c00080370156)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458390 : (runProg 6 (evenMask 217) (s2458390,get4 s2458390 0) p2458390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h44 h58 h59 h61 h63 h64 h120 h122 h125 h191
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2458390 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z860,Z4156,Z860,Z860⟩,(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),Z2374⟩,⟨⟨(R u71 Z308 71),Z3905,(R u71 Z308 71),(R u71 Z308 71)⟩,Z988,Z1812,(R u57 Z2493 57)⟩,⟨⟨Z495,Z3982,Z495,Z495⟩,Z1164,(R u71 Z1991 71),Z2689⟩,⟨⟨(R u70 Z661 70),(R Z4060 u60 60),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,Z2254,(R u120 Z2896 120)⟩⟩,⟨⟨⟨Z35,Z3427,Z35,Z35⟩,Z896,Z1701,Z2393⟩,⟨⟨Z368,Z3923,Z368,Z368⟩,(R Z1027 u5 5),Z1836,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z526,Z4000,Z526,Z526⟩,(R u57 Z1235 57),(R u120 Z2051 120),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u7 Z701 7),Z4081,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1487,Z2270,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3545,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z929,Z1736,(R Z2434 u127 127)⟩,⟨⟨Z425,Z3944,Z425,Z425⟩,(R u6 Z1077 6),(R Z1875 u5 5),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z574,Z4021,Z574,Z574⟩,(R (R Z1319 u89 89) u122 122),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2786⟩,⟨⟨Z746,Z4113,Z746,Z746⟩,Z1525,(R Z2324 u105 105),(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3746,(R u70 Z275 70),(R u70 Z275 70)⟩,Z963,Z1769,Z2469⟩,⟨⟨Z459,Z3962,Z459,Z459⟩,(R u7 Z1120 7),(R u70 Z1938 70),Z2663⟩,⟨⟨Z613,Z4040,Z613,Z613⟩,(R (R Z1374 u89 89) u123 123),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u63 Z2824 63)⟩,⟨⟨(R u1 Z798 1),Z4133,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u63 (R u32 Z1544 32) 63),Z2346,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3380,(R u1 Z17 1),(R u1 Z17 1)⟩,Z872,(R u1 Z1650 1),Z2379⟩,⟨⟨(R u71 Z312 71),Z3909,(R u71 Z312 71),(R u71 Z312 71)⟩,Z999,(R (R Z1821 u44 44) u164 164),(R u57 Z2502 57)⟩,⟨⟨Z504,Z3986,Z504,Z504⟩,(R u120 Z1193 120),(R u71 Z1999 71),Z2693⟩,⟨⟨(R u70 Z670 70),Z4066,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1450 u61 61) u157 157),Z2258,(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3446,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z902,Z1710,(R u63 Z2398 63)⟩,⟨⟨(R u1 Z377 1),Z3927,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1051 u69 69),Z1847,Z2583⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z4004,(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,Z1277,(R u57 Z2070 57),Z2759⟩,⟨⟨(R u71 Z717 71),Z4085,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1492 32),Z2275,Z3097⟩⟩,⟨⟨⟨Z187,Z3559,Z187,Z187⟩,Z937,Z1744,Z2450⟩,⟨⟨Z437,Z3948,Z437,Z437⟩,(R u70 Z1091 70),Z1905,Z2630⟩,⟨⟨Z578,Z4025,Z578,Z578⟩,(R (R (R Z1344 u28 28) u59 59) u155 155),Z2156,(R u120 Z2793 120)⟩,⟨⟨(R u32 Z758 32),Z4117,(R u32 Z758 32),(R u32 Z758 32)⟩,(R Z1530 u96 96),Z2332,Z3178⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3817,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z975 u28 28) u148 148),Z1780,Z2474⟩,⟨⟨Z468,Z3966,Z468,Z468⟩,(R u7 Z1129 7),(R u70 Z1947 70),Z2677⟩,⟨⟨(R Z628 u69 69),(R Z4045 u60 60),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1409,Z2203,(R u120 Z2838 120)⟩,⟨⟨(R u1 Z809 1),Z4138,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1571,Z2357,(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3386,(R u65 Z23 65),(R u65 Z23 65)⟩,Z878,(R Z1661 u161 161),Z2383⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3915,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1003,Z1826,Z2541⟩,⟨⟨Z512,Z3992,Z512,Z512⟩,(R u57 Z1220 57),(R u71 Z2004 71),Z2704⟩,⟨⟨(R u70 Z677 70),Z4070,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1454 u61 61) u157 157),Z2262,(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3495,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z911,Z1721,Z2410⟩,⟨⟨(R u1 Z386 1),(R Z3933 u60 60),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1057,Z1851,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z556,(R Z4010 u60 60),Z556,Z556⟩,(R (R Z1294 u58 58) u154 154),(R u57 Z2078 57),Z2770⟩,⟨⟨(R u71 Z726 71),Z4103,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1497 32),Z2285,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3641,(R u6 Z255 6),(R u6 Z255 6)⟩,Z947,Z1748,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z446,Z3952,Z446,Z446⟩,(R u70 Z1100 70),(R u6 Z1915 6),(R Z2643 u113 113)⟩,⟨⟨Z596,Z4030,Z596,Z596⟩,Z1353,(R (R Z2166 u105 105) u122 122),Z2804⟩,⟨⟨Z772,Z4123,Z772,Z772⟩,(R u32 Z1535 32),Z2336,(R (R (R Z3182 u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3868,(R u7 Z287 7),(R u7 Z287 7)⟩,Z980,Z1789,Z2479⟩,⟨⟨Z475,Z3970,Z475,Z475⟩,(R u71 Z1146 71),Z1952,Z2681⟩,⟨⟨(R u6 Z642 6),Z4051,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1416,(R (R Z2219 u105 105) u123 123),(R u120 Z2888 120)⟩,⟨⟨(R u65 Z830 65),(R Z4144 u60 60),(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1584 u96 96) u127 127),Z2361,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3417,(R u65 Z31 65),(R u65 Z31 65)⟩,Z886,(R (R Z1687 u105 105) u113 113),(R u63 Z2388 63)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3919,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1013,Z1830,Z2557⟩,⟨⟨Z521,Z3996,Z521,Z521⟩,(R u57 Z1229 57),(R Z2034 u56 56),Z2719⟩,⟨⟨(R u7 Z688 7),Z4075,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1483 32),Z2266,(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3517,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z921,Z1727,Z2419⟩,⟨⟨(R u65 Z405 65),Z3940,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u6 Z1071 6),Z1863,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z567,Z4016,Z567,Z567⟩,Z1309,Z2117,(R u120 Z2780 120)⟩,⟨⟨(R u71 Z732 71),Z4107,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1513,(R (R Z2300 u61 61) u173 173),(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3665,(R u70 Z271 70),(R u70 Z271 70)⟩,Z952,Z1754,Z2464⟩,⟨⟨Z451,Z3958,Z451,Z451⟩,Z1110,(R u6 Z1923 6),Z2647⟩,⟨⟨Z607,Z4036,Z607,Z607⟩,(R (R Z1370 u89 89) u123 123),Z2170,Z2819⟩,⟨⟨(R Z790 u96 96),Z4127,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1539 32),Z2341,(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3901,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z984,Z1799,Z2485⟩,⟨⟨Z481,Z3976,Z481,Z481⟩,(R u71 Z1153 71),(R u7 Z1967 7),(R u120 Z2685 120)⟩,⟨⟨(R u6 Z650 6),Z4055,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1423 u96 96),Z2250,(R u120 Z2892 120)⟩,⟨⟨Z849,(R Z4150 u60 60),Z849,Z849⟩,(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),Z2368,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3375,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z863,(R Z4159 u60 60),Z863,Z863⟩,Z1640,Z2376⟩,⟨⟨(R u71 Z309 71),Z3906,(R u71 Z309 71),(R u71 Z309 71)⟩,Z994,Z1815,(R u57 Z2496 57)⟩,⟨⟨Z496,Z3983,Z496,Z496⟩,(R u32 Z1168 32),(R u71 Z1993 71),(R u120 Z2690 120)⟩,⟨⟨(R u70 Z664 70),Z4061,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1434,Z2255,(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3441,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z897,Z1704,(R u63 Z2394 63)⟩,⟨⟨(R u1 Z370 1),Z3924,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1035,Z1837,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z527,Z4001,Z527,Z527⟩,Z1237,(R u120 Z2054 120),(R Z2749 u113 113)⟩,⟨⟨(R u7 Z706 7),Z4082,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1488,Z2271,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3546,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z931,Z1741,Z2435⟩,⟨⟨Z431,Z3945,Z431,Z431⟩,(R Z1079 u150 150),(R Z1900 u69 69),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z575,Z4022,Z575,Z575⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2142 u58 58) u170 170),(R u120 Z2790 120)⟩,⟨⟨(R u32 Z749 32),Z4114,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1526,Z2329,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3749,(R u70 Z276 70),(R u70 Z276 70)⟩,Z964,Z1775,Z2470⟩,⟨⟨Z460,Z3963,Z460,Z460⟩,(R u7 Z1122 7),(R u70 Z1940 70),(R u120 Z2674 120)⟩,⟨⟨Z618,Z4041,Z618,Z618⟩,Z1403,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z2833 120)⟩,⟨⟨(R u1 Z802 1),Z4134,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u63 Z1547 63),Z2348,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3382,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z873,(R u1 Z1653 1),Z2380⟩,⟨⟨(R u71 Z313 71),Z3910,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1000,(R (R Z1823 u44 44) u164 164),(R u57 Z2503 57)⟩,⟨⟨Z506,Z3987,Z506,Z506⟩,(R u120 Z1196 120),(R u71 Z2000 71),Z2697⟩,⟨⟨(R u70 Z673 70),Z4067,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1451 u61 61) u157 157),Z2259,(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3472,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z903,Z1715,(R u63 Z2399 63)⟩,⟨⟨(R u1 Z379 1),Z3928,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1053 u69 69),Z1848,Z2586⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z4005,(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),(R u57 Z2072 57),Z2760⟩,⟨⟨(R u71 Z720 71),(R Z4087 u60 60),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1493 32),Z2276,Z3098⟩⟩,⟨⟨⟨Z188,Z3613,Z188,Z188⟩,Z939,Z1745,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z440,Z3949,Z440,Z440⟩,(R u70 Z1095 70),(R u6 Z1909 6),Z2639⟩,⟨⟨Z579,Z4026,Z579,Z579⟩,(R (R (R Z1345 u28 28) u59 59) u155 155),Z2158,(R u120 Z2794 120)⟩,⟨⟨Z761,Z4118,Z761,Z761⟩,(R Z1531 u96 96),Z2333,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3823,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z977 u28 28) u148 148),Z1783,Z2475⟩,⟨⟨Z469,Z3967,Z469,Z469⟩,(R u71 Z1139 71),(R u70 Z1949 70),(R u120 Z2678 120)⟩,⟨⟨Z633,Z4046,Z633,Z633⟩,Z1410,Z2205,(R u120 Z2839 120)⟩,⟨⟨(R u1 Z811 1),Z4140,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1572,Z2358,(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,(R u65 Z25 65),(R u65 Z25 65)⟩,Z880,(R u65 Z1670 65),(R u63 Z2385 63)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3916,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1004,Z1827,Z2547⟩,⟨⟨Z513,Z3993,Z513,Z513⟩,(R u57 Z1223 57),Z2011,Z2706⟩,⟨⟨(R u70 Z679 70),Z4071,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1475 u89 89),Z2263,(R u120 Z2907 120)⟩⟩,⟨⟨⟨Z88,Z3498,Z88,Z88⟩,Z913,Z1722,Z2412⟩,⟨⟨(R Z391 u137 137),(R Z3934 u60 60),(R Z391 u137 137),(R Z391 u137 137)⟩,(R u6 Z1063 6),Z1852,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z557,Z4011,Z557,Z557⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),(R u57 Z2080 57),Z2771⟩,⟨⟨(R u71 Z727 71),Z4104,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1499,Z2294,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3642,(R u6 Z256 6),(R u6 Z256 6)⟩,Z949,Z1749,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z447,Z3955,Z447,Z447⟩,(R u70 Z1102 70),(R u6 Z1918 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z599,Z4032,Z599,Z599⟩,Z1354,(R (R Z2167 u105 105) u122 122),Z2806⟩,⟨⟨Z778,Z4124,Z778,Z778⟩,(R u32 Z1536 32),Z2337,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3896,(R u7 Z295 7),(R u7 Z295 7)⟩,Z981,Z1794,Z2482⟩,⟨⟨Z477,(R Z3973 u60 60),Z477,Z477⟩,(R u71 Z1148 71),Z1958,Z2682⟩,⟨⟨(R u6 Z644 6),Z4052,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1417,(R (R Z2220 u105 105) u123 123),(R u120 Z2889 120)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4145,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1585 u96 96) u127 127),Z2362,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3418,(R u65 Z32 65),(R u65 Z32 65)⟩,Z889,Z1693,Z2389⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3920,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1019,Z1832,Z2560⟩,⟨⟨Z522,Z3997,Z522,Z522⟩,(R u57 Z1231 57),(R Z2035 u56 56),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u7 Z691 7),Z4078,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1484 32),Z2267,(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3521,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z925,Z1730,Z2421⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3941,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u6 Z1073 6),Z1866,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z569,Z4017,Z569,Z569⟩,Z1312,Z2124,(R u120 Z2781 120)⟩,⟨⟨Z735,Z4108,Z735,Z735⟩,Z1514,(R (R Z2301 u61 61) u173 173),(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3689,(R u70 Z272 70),(R u70 Z272 70)⟩,Z955,Z1758,Z2466⟩,⟨⟨Z453,Z3959,Z453,Z453⟩,(R u7 Z1113 7),(R u6 Z1924 6),Z2650⟩,⟨⟨Z609,Z4037,Z609,Z609⟩,(R (R Z1371 u89 89) u123 123),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u63 Z2820 63)⟩,⟨⟨(R Z791 u96 96),(R Z4129 u60 60),(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1540 32),Z2342,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3902,(R u71 Z301 71),(R u71 Z301 71)⟩,Z985,Z1800,Z2486⟩,⟨⟨Z484,Z3979,Z484,Z484⟩,(R u71 Z1155 71),(R u7 Z1971 7),(R u120 Z2686 120)⟩,⟨⟨(R u6 Z651 6),Z4056,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1425,Z2251,(R u120 Z2893 120)⟩,⟨⟨Z854,Z4151,Z854,Z854⟩,(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),Z2369,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3376,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,Z4160,Z866,Z866⟩,(R u1 Z1644 1),Z2377⟩,⟨⟨(R u71 Z310 71),Z3907,(R u71 Z310 71),(R u71 Z310 71)⟩,Z995,Z1818,(R u57 Z2497 57)⟩,⟨⟨Z501,Z3984,Z501,Z501⟩,(R u32 Z1174 32),(R u71 Z1994 71),(R u120 Z2691 120)⟩,⟨⟨(R u70 Z667 70),Z4063,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1436,Z2256,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3443,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z898,Z1705,Z2395⟩,⟨⟨(R u1 Z373 1),Z3925,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1041,Z1839,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z528,Z4002,Z528,Z528⟩,Z1269,Z2059,Z2753⟩,⟨⟨(R Z709 u143 143),Z4083,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1490,Z2273,Z3095⟩⟩,⟨⟨⟨Z161,Z3550,Z161,Z161⟩,Z933,Z1742,Z2439⟩,⟨⟨Z433,Z3946,Z433,Z433⟩,(R u70 Z1086 70),(R Z1901 u69 69),Z2626⟩,⟨⟨Z576,Z4023,Z576,Z576⟩,(R Z1321 u122 122),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z2791 120)⟩,⟨⟨(R u32 Z751 32),Z4115,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1528 u96 96),Z2330,(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3756,(R u70 Z277 70),(R u70 Z277 70)⟩,Z970,Z1777,Z2472⟩,⟨⟨Z463,Z3964,Z463,Z463⟩,(R u7 Z1124 7),(R u70 Z1944 70),Z2675⟩,⟨⟨Z619,Z4042,Z619,Z619⟩,Z1404,(R (R Z2196 u59 59) u171 171),(R u120 Z2835 120)⟩,⟨⟨(R u1 Z804 1),Z4135,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u63 Z1550 63),Z2351,(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,(R u65 Z21 65),(R u65 Z21 65)⟩,Z875,(R u1 Z1656 1),Z2381⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3911,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1001,(R (R Z1824 u44 44) u164 164),(R u57 Z2505 57)⟩,⟨⟨Z507,Z3988,Z507,Z507⟩,(R u120 Z1202 120),(R u71 Z2002 71),Z2700⟩,⟨⟨(R u70 Z674 70),Z4068,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1452 u61 61) u157 157),Z2260,(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3488,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z905,Z1716,(R u63 Z2401 63)⟩,⟨⟨(R u1 Z383 1),Z3929,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1054 u69 69),Z1849,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z4006,(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),(R u57 Z2074 57),Z2761⟩,⟨⟨(R u71 Z721 71),Z4088,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1494 32),Z2281,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨Z189,Z3632,Z189,Z189⟩,Z942,Z1746,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z442,Z3950,Z442,Z442⟩,(R u70 Z1097 70),(R u6 Z1912 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z580,Z4027,Z580,Z580⟩,(R (R (R Z1346 u28 28) u59 59) u155 155),Z2161,Z2796⟩,⟨⟨Z766,(R Z4120 u60 60),Z766,Z766⟩,(R Z1533 u96 96),Z2334,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3854,(R u7 Z285 7),(R u7 Z285 7)⟩,Z978,Z1784,Z2477⟩,⟨⟨Z472,Z3968,Z472,Z472⟩,(R u71 Z1142 71),(R u70 Z1950 70),(R u120 Z2679 120)⟩,⟨⟨(R u6 Z635 6),Z4048,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1411,Z2214,(R Z2858 u127 127)⟩,⟨⟨(R u65 Z821 65),Z4141,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1582 u96 96) u127 127),Z2359,(R (R Z3313 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3413,(R u65 Z26 65),(R u65 Z26 65)⟩,Z882,(R u65 Z1673 65),Z2386⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3917,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1006,Z1828,Z2548⟩,⟨⟨Z516,Z3994,Z516,Z516⟩,(R u57 Z1225 57),Z2016,Z2707⟩,⟨⟨Z682,Z4072,Z682,Z682⟩,Z1481,Z2264,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3500,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z916,Z1724,Z2413⟩,⟨⟨(R u65 Z396 65),Z3935,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1067 6),Z1854,(R Z2593 u122 122)⟩,⟨⟨Z560,Z4012,Z560,Z560⟩,Z1306,(R u57 Z2081 57),(R Z2776 u56 56)⟩,⟨⟨(R u71 Z729 71),Z4105,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1500,(R (R Z2297 u61 61) u173 173),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3651,(R u6 Z257 6),(R u6 Z257 6)⟩,Z950,Z1751,Z2462⟩,⟨⟨Z448,Z3956,Z448,Z448⟩,(R u70 Z1103 70),(R u6 Z1920 6),(R Z2645 u123 123)⟩,⟨⟨(R Z601 u5 5),Z4033,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1356,(R (R Z2168 u105 105) u122 122),(R u63 Z2817 63)⟩,⟨⟨(R Z786 u96 96),Z4125,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1537 32),Z2339,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3897,(R u7 Z296 7),(R u7 Z296 7)⟩,Z982,Z1795,Z2483⟩,⟨⟨Z478,(R Z3974 u60 60),Z478,Z478⟩,(R u71 Z1150 71),(R u7 Z1962 7),Z2683⟩,⟨⟨(R u6 Z647 6),Z4053,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1421,(R Z2221 u123 123),(R u120 Z2890 120)⟩,⟨⟨Z845,Z4147,Z845,Z845⟩,(R u32 Z1601 32),Z2366,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3420,(R u65 Z33 65),(R u65 Z33 65)⟩,Z892,Z1695,(R u63 Z2390 63)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3921,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1022,Z1834,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z524,Z3998,Z524,Z524⟩,(R u57 Z1232 57),(R u120 Z2043 120),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u7 Z697 7),Z4079,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1485 32),Z2268,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3522,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z926,Z1731,(R Z2432 u127 127)⟩,⟨⟨Z421,Z3942,Z421,Z421⟩,(R u6 Z1074 6),Z1869,(R Z2617 u179 179)⟩,⟨⟨Z570,Z4018,Z570,Z570⟩,(R (R Z1317 u89 89) u122 122),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z2782 120)⟩,⟨⟨Z739,(R Z4110 u60 60),Z739,Z739⟩,Z1516,(R (R Z2302 u61 61) u173 173),(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3690,(R u70 Z273 70),(R u70 Z273 70)⟩,Z957,Z1760,Z2467⟩,⟨⟨Z454,Z3960,Z454,Z454⟩,(R u7 Z1116 7),(R u6 Z1925 6),Z2651⟩,⟨⟨Z610,Z4038,Z610,Z610⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2192 u44 44) u171 171),(R u63 Z2821 63)⟩,⟨⟨Z792,Z4130,Z792,Z792⟩,(R u63 (R u32 Z1541 32) 63),Z2343,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3903,(R u71 Z302 71),(R u71 Z302 71)⟩,Z986,Z1802,Z2487⟩,⟨⟨Z490,Z3980,Z490,Z490⟩,(R u71 Z1156 71),(R u7 Z1973 7),Z2687⟩,⟨⟨(R u6 Z653 6),Z4057,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1426 u96 96),Z2252,(R u120 Z2894 120)⟩,⟨⟨Z856,Z4153,Z856,Z856⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2371,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3378,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,(R Z4165 u60 60),Z868,Z868⟩,(R u1 Z1647 1),Z2378⟩,⟨⟨(R u71 Z311 71),Z3908,(R u71 Z311 71),(R u71 Z311 71)⟩,Z998,(R (R Z1820 u44 44) u164 164),(R u57 Z2499 57)⟩,⟨⟨Z503,Z3985,Z503,Z503⟩,(R Z1186 u56 56),(R u71 Z1997 71),(R u120 Z2692 120)⟩,⟨⟨(R u70 Z668 70),Z4065,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1445,Z2257,(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3445,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z900,Z1707,(R u63 Z2396 63)⟩,⟨⟨(R u1 Z376 1),Z3926,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1043,Z1846,Z2579⟩,⟨⟨(R (R Z548 u28 28) u140 140),Z4003,(R (R Z548 u28 28) u140 140),(R (R Z548 u28 28) u140 140)⟩,Z1275,(R u57 Z2067 57),Z2758⟩,⟨⟨(R u71 Z714 71),Z4084,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1491,Z2274,Z3096⟩⟩,⟨⟨⟨Z164,Z3553,Z164,Z164⟩,Z935,Z1743,Z2444⟩,⟨⟨Z434,Z3947,Z434,Z434⟩,(R u70 Z1089 70),(R Z1902 u69 69),Z2627⟩,⟨⟨Z577,Z4024,Z577,Z577⟩,Z1322,Z2154,(R u120 Z2792 120)⟩,⟨⟨(R u32 Z755 32),Z4116,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1529 u96 96),Z2331,Z3158⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3816,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z973 u28 28) u148 148),Z1778,Z2473⟩,⟨⟨Z466,Z3965,Z466,Z466⟩,(R u7 Z1127 7),(R u70 Z1946 70),Z2676⟩,⟨⟨(R Z627 u69 69),Z4043,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1405,Z2201,(R u120 Z2836 120)⟩,⟨⟨(R u1 Z806 1),(R Z4137 u60 60),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u63 Z1553 63),Z2356,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,(R u65 Z22 65),(R u65 Z22 65)⟩,Z876,(R u1 Z1659 1),Z2382⟩,⟨⟨Z315,Z3912,Z315,Z315⟩,Z1002,(R (R Z1825 u44 44) u164 164),(R u57 Z2506 57)⟩,⟨⟨Z510,Z3991,Z510,Z510⟩,(R Z1210 u96 96),(R u71 Z2003 71),Z2703⟩,⟨⟨(R u70 Z676 70),Z4069,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1453 u61 61) u157 157),Z2261,(R u120 Z2905 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3491,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z907,Z1720,Z2409⟩,⟨⟨(R u1 Z385 1),Z3930,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1056 u69 69),Z1850,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),(R Z4009 u60 60),(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),(R u57 Z2076 57),Z2762⟩,⟨⟨(R u71 Z723 71),Z4102,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1496 32),Z2283,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z190,Z3635,Z190,Z190⟩,Z945,Z1747,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z443,Z3951,Z443,Z443⟩,(R u70 Z1099 70),(R u6 Z1914 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z590,(R Z4029 u60 60),Z590,Z590⟩,(R (R (R Z1347 u28 28) u59 59) u155 155),(R (R Z2164 u105 105) u122 122),Z2797⟩,⟨⟨Z769,Z4121,Z769,Z769⟩,Z1534,Z2335,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3866,(R u7 Z286 7),(R u7 Z286 7)⟩,Z979,Z1786,Z2478⟩,⟨⟨Z474,Z3969,Z474,Z474⟩,(R u71 Z1144 71),(R u70 Z1951 70),(R u120 Z2680 120)⟩,⟨⟨(R u6 Z638 6),Z4049,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1415,(R (R Z2217 u105 105) u123 123),(R u120 Z2887 120)⟩,⟨⟨(R u65 Z824 65),Z4142,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1583 u96 96) u127 127),Z2360,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3415,(R u65 Z27 65),(R u65 Z27 65)⟩,Z884,(R u65 Z1679 65),Z2387⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3918,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1008,Z1829,Z2551⟩,⟨⟨Z519,Z3995,Z519,Z519⟩,(R u57 Z1226 57),Z2022,Z2710⟩,⟨⟨Z686,(R Z4074 u60 60),Z686,Z686⟩,(R u32 Z1482 32),Z2265,(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3501,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z919,Z1725,Z2415⟩,⟨⟨(R u65 Z399 65),Z3936,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1069 6),Z1860,Z2594⟩,⟨⟨Z565,Z4015,Z565,Z565⟩,Z1307,(R u57 Z2083 57),(R Z2779 u56 56)⟩,⟨⟨(R u71 Z730 71),Z4106,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1512,(R (R Z2299 u61 61) u173 173),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3661,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z951,Z1752,Z2463⟩,⟨⟨Z450,Z3957,Z450,Z450⟩,Z1105,(R u6 Z1921 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z602 u5 5),Z4034,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1365,(R Z2169 u122 122),Z2818⟩,⟨⟨(R Z789 u96 96),Z4126,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u63 (R u32 Z1538 32) 63),Z2340,(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3900,(R u7 Z297 7),(R u7 Z297 7)⟩,Z983,Z1798,Z2484⟩,⟨⟨Z480,Z3975,Z480,Z480⟩,(R u71 Z1152 71),(R u7 Z1965 7),(R u120 Z2684 120)⟩,⟨⟨(R u6 Z648 6),Z4054,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1422 u96 96),(R (R Z2222 u105 105) u123 123),(R u120 Z2891 120)⟩,⟨⟨Z847,Z4148,Z847,Z847⟩,(R (R u32 (R Z1608 u28 28) 32) u160 160),Z2367,Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3424,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z894,Z1696,(R u63 Z2392 63)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3922,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1025 u5 5),Z1835,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z525,Z3999,Z525,Z525⟩,(R u57 Z1234 57),(R u120 Z2045 120),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u7 Z700 7),Z4080,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1486,Z2269,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3524,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z928,Z1733,(R Z2433 u127 127)⟩,⟨⟨Z424,Z3943,Z424,Z424⟩,(R u6 Z1076 6),(R Z1874 u5 5),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z572,Z4020,Z572,Z572⟩,(R (R Z1318 u89 89) u122 122),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z2783 120)⟩,⟨⟨(R u32 Z745 32),Z4111,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1517,(R u125 Z2305 125),(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3696,(R u70 Z274 70),(R u70 Z274 70)⟩,Z958,Z1763,Z2468⟩,⟨⟨Z457,Z3961,Z457,Z457⟩,(R u7 Z1118 7),(R u70 Z1935 70),Z2657⟩,⟨⟨Z612,Z4039,Z612,Z612⟩,(R Z1373 u123 123),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u63 Z2823 63)⟩,⟨⟨(R u1 Z795 1),Z4132,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u63 (R u32 Z1543 32) 63),Z2345,Z3198⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3904,(R u71 Z303 71),(R u71 Z303 71)⟩,Z987,Z1811,(R u57 Z2490 57)⟩,⟨⟨Z493,Z3981,Z493,Z493⟩,Z1163,(R Z1979 u167 167),Z2688⟩,⟨⟨(R Z656 u142 142),Z4058,(R Z656 u142 142),(R Z656 u142 142)⟩,(R Z1427 u96 96),Z2253,(R u120 Z2895 120)⟩,⟨⟨Z858,(R Z4155 u60 60),Z858,Z858⟩,(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),Z2372,Z3372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458390 ok2458390)
