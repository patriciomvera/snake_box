import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 141303956300009) (lf 548869) (lf 548869)) (node (lf 95668787273862) (lf 12080021509) (lf 95668787273862) (lf 95668787273862)) (lf 9445602263833815416992) (lf 69825498701903)) (node (node (lf 1187977) (lf 1157564758318907584) (lf 1187977) (lf 1187977)) (node (lf 1433647) (lf 12482723857) (lf 1433647) (lf 1433647)) (lf 128107132035269) (lf 1876069)) (node (node (lf 10330428900450345598996) (lf 3457321) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3825639465) (lf 125356405981236) (lf 3825639465) (lf 3825639465)) (lf 114912858317001) (lf 136904835915945)) (node (node (lf 10805829783) (lf 3342685) (lf 10805829783) (lf 10805829783)) (node (lf 95509714830349899919622172) (lf 128657491050586) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 119311441666201) (lf 140203907735787))) (node (node (node (lf 1613957) (lf 1024107) (lf 1613957) (lf 1613957)) (node (lf 128104447402149) (lf 15301640197) (lf 128104447402149) (lf 128104447402149)) (lf 125907840344261) (lf 122610245099727)) (node (node (lf 14161240211) (lf 3178761) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 15435874321) (lf 16040583343) (lf 16040583343)) (lf 129207314784459) (lf 1062977070778040484)) (node (node (lf 101715631349897) (lf 3473719) (lf 101715631349897) (lf 101715631349897)) (node (lf 66524816023593) (lf 16107651130) (lf 66524816023593) (lf 66524816023593)) (lf 14698602707) (lf 9150666052579047833768)) (node (node (lf 53330676293661) (lf 3359079) (lf 53330676293661) (lf 53330676293661)) (node (lf 69823350956091) (lf 15301836900) (lf 69823350956091) (lf 69823350956091)) (lf 9150593986187843141784) (lf 9372026984762097385646))) (node (node (node (lf 6198790635083801870468) (lf 8523735103) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118005452542083208) (lf 1187975) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687948871) (lf 53332555735073)) (node (node (lf 99516339626131) (lf 3326223) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855234388183685070992) (lf 116558433779736) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14832771277) (lf 131407277777095)) (node (node (lf 120409073885339) (lf 3490115) (lf 120409073885339) (lf 120409073885339)) (node (lf 1116994424494424216) (lf 116561655005256) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 8117540287063797563540) (lf 1071986469458493610)) (node (node (lf 8265006124671490523280) (lf 3252619) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 864796144299262110) (lf 17046683772) (lf 864796144299262110) (lf 864796144299262110)) (lf 990912328639266970) (lf 141303419347121))) (node (node (node (lf 9961593105864873607174) (lf 1153061708313116862) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094042157) (lf 15301927012) (lf 4094042157) (lf 4094042157)) (lf 57729796874249) (lf 141302345474257)) (node (node (lf 5838675991) (lf 3277083) (lf 5838675991) (lf 5838675991)) (node (lf 99517816152213) (lf 119858042454056) (lf 99517816152213) (lf 99517816152213)) (lf 14027448523) (lf 57731273498665)) (node (node (lf 14832345243) (lf 3178833) (lf 14832345243) (lf 14832345243)) (node (lf 855787295844155546) (lf 16107864148) (lf 855787295844155546) (lf 855787295844155546)) (lf 122609976533143) (lf 132507057823949)) (node (node (lf 125906229469349) (lf 3539325) (lf 125906229469349) (lf 125906229469349)) (lf 106115691389105) (lf 123709890977997) (lf 1859763)))) (node (node (node (node (lf 9518817198302440767492) (lf 136905775456441) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1384489) (lf 12885426181) (lf 1384489) (lf 1384489)) (lf 46734143692867) (lf 69825364418591)) (node (node (lf 1204243) (lf 3195139) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 13422362641) (lf 4228243495) (lf 4228243495)) (lf 128107668971721) (lf 1603340847951945764)) (node (node (lf 119307280507029) (lf 3211569) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362543129) (lf 136351522422836) (lf 4362543129) (lf 4362543129)) (lf 132506252353743) (lf 132506789388457)) (node (node (lf 12819095707) (lf 3342687) (lf 12819095707) (lf 12819095707)) (node (lf 106115557187741) (lf 139652607492186) (lf 106115557187741) (lf 106115557187741)) (lf 123709622493337) (lf 132507192058063))) (node (node (node (lf 319495) (lf 1040475) (lf 319495) (lf 319495)) (node (lf 128105521160359) (lf 15704342533) (lf 128105521160359) (lf 128105521160359)) (lf 1026932878649892996) (lf 140202699612319)) (node (node (lf 46730922074131) (lf 3326217) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737416605737) (lf 1966097) (lf 35737416605737) (lf 35737416605737)) (lf 1679437) (lf 1892455)) (node (node (lf 7969714099905612644488) (lf 3178813) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115288703129) (lf 109964048269376) (lf 106115288703129) (lf 106115288703129)) (lf 1744981) (lf 131407546245347)) (node (node (lf 123705863954589) (lf 3506535) (lf 123705863954589) (lf 123705863954589)) (node (lf 69823350956079) (lf 136354877866086) (lf 69823350956079) (lf 69823350956079)) (lf 12765570287955624935450) (lf 132507192107217))) (node (node (node (lf 630829) (lf 141304358953183) (lf 630829) (lf 630829)) (node (lf 58826892337187) (lf 12482723847) (lf 58826892337187) (lf 58826892337187)) (lf 118211393167559) (lf 1585320401457250336)) (node (node (lf 117108525703317) (lf 3195157) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170899) (lf 126454038577176) (lf 12148170899) (lf 12148170899)) (lf 15906611405) (lf 135805726941351)) (node (node (lf 120409073868947) (lf 3342661) (lf 120409073868947) (lf 120409073868947)) (node (lf 105016045559987) (lf 126457259802696) (lf 105016045559987) (lf 105016045559987)) (lf 990910679573102740) (lf 68726792478821)) (node (node (lf 29139809902627) (lf 3449251) (lf 29139809902627) (lf 29139809902627)) (lf 1144019321196232862) (lf 68725987057755) (lf 132506789224625))) (node (node (node (lf 1302663) (lf 141304358969569) (lf 1302663) (lf 1302663)) (node (lf 7315365933) (lf 1966087) (lf 7315365933) (lf 7315365933)) (lf 12101532530700077023240) (lf 123709622460577)) (node (node (lf 87421443301523) (lf 3359011) (lf 87421443301523) (lf 87421443301523)) (node (lf 846777897163571364) (lf 128654135607336) (lf 846777897163571364) (lf 846777897163571364)) (lf 13893198023) (lf 66527500738633)) (node (node (lf 12684861589) (lf 3391829) (lf 12684861589) (lf 12684861589)) (node (lf 35738222026805) (lf 119861129461846) (lf 35738222026805) (lf 35738222026805)) (lf 9076798002144061571222) (lf 1080994218401956012)) (node (node (lf 1026919682362613892) (lf 57349) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 141300197744817) (lf 123709890928845) (lf 16712130791)))) (node (node (node (node (lf 1089541) (lf 141303956054201) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 14227767301) (lf 57727649128487) (lf 57727649128487)) (lf 55531042021443) (lf 123710025195727)) (node (node (lf 10134659219) (lf 3326211) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 14362001425) (lf 11879702695) (lf 11879702695)) (lf 8560226109437932765320) (lf 128108474425541)) (node (node (lf 119307280507017) (lf 3391797) (lf 119307280507017) (lf 119307280507017)) (node (lf 8120639513) (lf 109963645616186) (lf 8120639513) (lf 8120639513)) (lf 132506252353737) (lf 136905372803273)) (node (node (lf 14966841503) (lf 3490145) (lf 14966841503) (lf 14966841503)) (node (lf 106115557138589) (lf 16107962464) (lf 106115557138589) (lf 106115557138589)) (lf 136904298930377) (lf 140203773485287))) (node (node (node (lf 1368199) (lf 745531) (lf 1368199) (lf 1368199)) (node (lf 128104984289445) (lf 16643981317) (lf 128104984289445) (lf 128104984289445)) (lf 1630279) (lf 8265145767599913156766)) (node (node (lf 46731190542357) (lf 3260685) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751783081) (lf 1187964) (lf 106114751783081) (lf 106114751783081)) (lf 6241755205) (lf 1612349146718330918)) (node (node (lf 7969822190145161560200) (lf 3375425) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 136901614280857) (lf 123158187999296) (lf 136901614280857) (lf 136901614280857)) (lf 186922681532436) (lf 130307900334251)) (node (node (lf 106113677893785) (lf 3309933) (lf 106113677893785) (lf 106113677893785)) (node (lf 96114251527134608856825886) (lf 136355146301546) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 121510733439179) (lf 132507192074417))) (node (node (node (lf 1679505) (lf 141304358756543) (lf 1679505) (lf 1679505)) (node (lf 129205167038635) (lf 14227767303) (lf 129205167038635) (lf 129205167038635)) (lf 963883583378350214) (lf 141302345490653)) (node (node (lf 7822122132367603810436) (lf 3277079) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 33538661720085) (lf 10201563160) (lf 33538661720085) (lf 33538661720085)) (lf 6376005711) (lf 9076870068535266394278)) (node (node (lf 2214830101) (lf 3375433) (lf 2214830101) (lf 2214830101)) (node (lf 103916399648923) (lf 13422788680) (lf 103916399648923) (lf 103916399648923)) (lf 188022797295638) (lf 68726792429613)) (node (node (lf 29140078370853) (lf 3187075) (lf 29140078370853) (lf 29140078370853)) (lf 35738356162593) (lf 68725987057749) (lf 8892402629997261095088))) (node (node (node (lf 1695903) (lf 141304358772929) (lf 1695903) (lf 1695903)) (node (lf 15906218155) (lf 1106044) (lf 15906218155) (lf 15906218155)) (lf 128106595147973) (lf 9445746397716005191840)) (node (node (lf 711652314142883974) (lf 3178789) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 846777897163456660) (lf 139649252048936) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040714439) (lf 132506789404901)) (node (node (lf 1302559) (lf 3539285) (lf 1302559) (lf 1302559)) (node (lf 35738221977645) (lf 128657222615126) (lf 35738221977645) (lf 35738221977645)) (lf 123709622509781) (lf 69826438324327)) (node (node (lf 56627600613411) (lf 139269) (lf 56627600613411) (lf 56627600613411)) (lf 141300197728417) (lf 995415378645057692) (lf 16577781975)))) (node (node (node (node (lf 565253) (lf 1153058410315055288) (lf 565253) (lf 565253)) (node (lf 89464347826477860678582280) (lf 14630469637) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 55531042086981) (lf 140202833862871)) (node (node (lf 10403111059) (lf 3482023) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 15033171985) (lf 12819226795) (lf 12819226795)) (lf 1663051) (lf 130307766132901)) (node (node (lf 119307817394325) (lf 3522869) (lf 119307817394325) (lf 119307817394325)) (node (lf 31339638497305) (lf 123157785346106) (lf 31339638497305) (lf 31339638497305)) (lf 8855446076609772716176) (lf 9150666052579048063176)) (node (node (lf 53328528793625) (lf 3424613) (lf 53328528793625) (lf 53328528793625)) (node (lf 851282596235411612) (lf 126459138850916) (lf 851282596235411612) (lf 851282596235411612)) (lf 9150593986187843240136) (lf 140203773485231))) (node (node (node (lf 79790579942186610048679940) (lf 68726792364093) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160329) (lf 17046683653) (lf 128105521160329) (lf 128105521160329)) (lf 56630151028807) (lf 1843297)) (node (node (lf 83418980732527781374738436) (lf 3211535) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030833321) (lf 98966247473176) (lf 132503030833321) (lf 132503030833321)) (lf 13758980293) (lf 1612349146650951718)) (node (node (lf 102815008792731) (lf 3522881) (lf 102815008792731) (lf 102815008792731)) (node (lf 136901614182553) (lf 16107700288) (lf 136901614182553) (lf 136901614182553)) (lf 121510599237781) (lf 131407411765419)) (node (node (lf 7084274890716363292816) (lf 3285391) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 140200686117039) (lf 1966204) (lf 140200686117039) (lf 140200686117039)) (lf 122610245001371) (lf 141303419347177))) (node (node (node (lf 1417373) (lf 140203773386943) (lf 1417373) (lf 1417373)) (node (lf 128655344124075) (lf 14630469639) (lf 128655344124075) (lf 128655344124075)) (lf 1646665) (lf 141302345490641)) (node (node (lf 1237015) (lf 3473689) (lf 1237015) (lf 1237015)) (node (lf 11363464596172608667668) (lf 105564391079976) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6375989319) (lf 9076870067985174806694)) (node (node (lf 6241624093) (lf 3162443) (lf 6241624093) (lf 6241624093)) (node (lf 105015911211163) (lf 123159530176596) (lf 105015911211163) (lf 105015911211163)) (lf 122610110881991) (lf 132507057873101)) (node (node (lf 88253503491431971867082756) (lf 3416479) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11806208974138999439392) (lf 68725718556749) (lf 2023651))) (node (node (node (lf 139273) (lf 141303419248833) (lf 139273) (lf 139273)) (node (lf 12684992677) (lf 10201735192) (lf 12684992677) (lf 12684992677)) (lf 114912455614601) (lf 15504023779)) (node (node (lf 1253401) (lf 3211559) (lf 1253401) (lf 1253401)) (node (lf 170428060712982) (lf 116560312827956) (lf 170428060712982) (lf 170428060712982)) (lf 53331750412361) (lf 136905372803303)) (node (node (lf 4228112407) (lf 3473751) (lf 4228112407) (lf 4228112407)) (node (lf 68723839311901) (lf 139652339056726) (lf 68723839311901) (lf 68723839311901)) (lf 123709622509769) (lf 69826438291503)) (node (node (lf 6912532515) (lf 10200743941) (lf 6912532515) (lf 6912532515)) (lf 9445602264933595545776) (lf 69825498701915) (lf 206716307046456))))) (node (node (node (node (node (lf 286739) (lf 141303956299993) (lf 286739) (lf 286739)) (node (lf 1035923583082487942) (lf 12080685108) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 4765294659) (lf 69825498701855)) (node (node (lf 1319057) (lf 1157561459784024256) (lf 1319057) (lf 1319057)) (node (lf 3288719399) (lf 12483436602) (lf 3288719399) (lf 3288719399)) (lf 128107668906181) (lf 59930430971941)) (node (node (lf 10330428896601853558792) (lf 3522857) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825639449) (lf 126455917625396) (lf 3825639449) (lf 3825639449)) (lf 132505178595533) (lf 128108608430249)) (node (node (lf 12819112095) (lf 3211615) (lf 12819112095) (lf 12819112095)) (node (lf 95509714816837451367415836) (lf 16107913306) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 136903762043033) (lf 132507192090831))) (node (node (node (lf 1105927) (lf 1024091) (lf 1105927) (lf 1105927)) (node (lf 101716705222823) (lf 15301910628) (lf 101716705222823) (lf 101716705222823)) (lf 125908377215173) (lf 140202699612375)) (node (node (lf 7748434236364146507923) (lf 3211529) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715651750) (lf 15436226662) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129207314800843) (lf 1044961022799544484)) (node (node (lf 119307817394313) (lf 3506487) (lf 119307817394313) (lf 119307817394313)) (node (lf 66524816023577) (lf 136351925076026) (lf 66524816023577) (lf 66524816023577)) (lf 14430134419) (lf 9150666052578913616040)) (node (node (lf 53330676293657) (lf 3408231) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592303) (lf 139653278580836) (lf 4362592303) (lf 4362592303)) (lf 9150593986187708924056) (lf 9372022478413690945710))) (node (node (node (lf 7379382255801213173892) (lf 8523604031) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034123400) (lf 10201653272) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 98530627489893313900199942) (lf 1585320401457348688)) (node (node (lf 117108525670547) (lf 3490067) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855301943827497320592) (lf 119856968712216) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15906513101) (lf 131407143526599)) (node (node (lf 102815008776339) (lf 3178821) (lf 102815008776339) (lf 102815008776339)) (node (lf 1116998273120665752) (lf 119860189937736) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 990910679573217428) (lf 1062978719843958954)) (node (node (lf 2617548835) (lf 3375481) (lf 2617548835) (lf 2617548835)) (lf 1144019871287689390) (lf 999919527894007962) (lf 132507057660081))) (node (node (node (lf 1302673) (lf 9445881518900173848766) (lf 1302673) (lf 1302673)) (node (lf 7315267629) (lf 15436144742) (lf 7315267629) (lf 7315267629)) (lf 12101532530700077023300) (lf 123709890896033)) (node (node (lf 5838659603) (lf 3211553) (lf 5838659603) (lf 5838659603)) (node (lf 103916265447589) (lf 123156577386536) (lf 103916265447589) (lf 103916265447589)) (lf 14027448519) (lf 66527500755017)) (node (node (lf 10805813397) (lf 3211601) (lf 10805813397) (lf 10805813397)) (node (lf 846779546229620890) (lf 136353669906516) (lf 846779546229620890) (lf 846779546229620890)) (lf 135804116066455) (lf 132507057823917)) (node (node (lf 125906229502117) (lf 3359103) (lf 125906229502117) (lf 125906229502117)) (lf 106115691389089) (lf 123709890977949) (lf 1728691)))) (node (node (node (node (lf 1204357) (lf 136905775325369) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 12885991488) (lf 26940786663461) (lf 26940786663461)) (lf 55530236715075) (lf 105785658228184424664121374)) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 13422960712) (lf 7449468967) (lf 7449468967)) (lf 119311039013001) (lf 1603338648727093284)) (node (node (lf 101715631349911) (lf 3244337) (lf 101715631349911) (lf 101715631349911)) (node (lf 8120705081) (lf 12080611380) (lf 8120705081) (lf 8120705081)) (lf 123709085556937) (lf 136904835899593)) (node (node (lf 14966579355) (lf 3375457) (lf 14966579355) (lf 14966579355)) (node (lf 103916399665325) (lf 125359358771296) (lf 103916399665325) (lf 103916399665325)) (lf 136903762026697) (lf 132507192058031))) (node (node (node (lf 581639) (lf 1040443) (lf 581639) (lf 581639)) (node (lf 128104447402121) (lf 15704563818) (lf 128104447402121) (lf 128104447402121)) (lf 1026937276696404100) (lf 140202699579599)) (node (node (lf 46731190509587) (lf 3178765) (lf 46731190509587) (lf 46731190509587)) (node (lf 11215841098488869093392) (lf 1966225) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 5436448837) (lf 57731273252903)) (node (node (lf 7969822190145161576596) (lf 3277117) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 136902151184565) (lf 116561118134336) (lf 136902151184565) (lf 136902151184565)) (lf 51132995510293) (lf 131407546245323)) (node (node (lf 106113677910169) (lf 3539303) (lf 106113677910169) (lf 106113677910169)) (node (lf 69823350956063) (lf 15436054630) (lf 69823350956063) (lf 69823350956063)) (lf 122610379350227) (lf 132507192107185))) (node (node (node (lf 9887797121271134814212) (lf 141304358953151) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994736881380318609451) (lf 12483354682) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 127007486189767) (lf 1585320401323032608)) (node (node (lf 117110136316053) (lf 3227925) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550824083) (lf 128653061865496) (lf 12550824083) (lf 12550824083)) (lf 8707854109071898132676) (lf 131407143297191)) (node (node (lf 837756402579759250) (lf 3162439) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105016045559979) (lf 128656283091016) (lf 105016045559979) (lf 105016045559979)) (lf 1761367) (lf 59930565189709)) (node (node (lf 55528088969251) (lf 3473785) (lf 55528088969251) (lf 55528088969251)) (lf 1581121) (lf 68725718605909) (lf 141303419117745))) (node (node (node (lf 1433735) (lf 141304358969537) (lf 1433735) (lf 1433735)) (node (lf 11879686315) (lf 1966215) (lf 11879686315) (lf 11879686315)) (lf 12101532530700077006856) (lf 141302345441441)) (node (node (lf 118207768879251) (lf 3391779) (lf 118207768879251) (lf 118207768879251)) (node (lf 846777897163571348) (lf 16107503656) (lf 846777897163571348) (lf 846777897163571348)) (lf 14966972619) (lf 66527500738601)) (node (node (lf 14832345237) (lf 3424597) (lf 14832345237) (lf 14832345237)) (node (lf 35738222026797) (lf 123159664394326) (lf 35738222026797) (lf 35738222026797)) (lf 9076770979996205891734) (lf 1067481769849749676)) (node (node (lf 1026919682631049348) (lf 1105925) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 141300197728441) (lf 123709890928797) (lf 16712130775)))) (node (node (node (node (lf 73733) (lf 136904835801273) (lf 73733) (lf 73733)) (node (lf 89462576903014139050622984) (lf 14228168788) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 46734412161093) (lf 140202833862875)) (node (node (lf 10403094675) (lf 3350935) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 14362484822) (lf 12819243183) (lf 12819243183)) (lf 8560262138234951729288) (lf 130307497681093)) (node (node (lf 119309428007063) (lf 3424565) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953542185) (lf 116560715481146) (lf 35737953542185) (lf 35737953542185)) (lf 8265082710607389065360) (lf 136905372803241)) (node (node (lf 8191210140627843104918) (lf 3514795) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 864795044787683500) (lf 136354475212896) (lf 864795044787683500) (lf 864795044787683500)) (lf 123709622395033) (lf 131407411994831))) (node (node (node (lf 1630343) (lf 8389501021) (lf 1630343) (lf 1630343)) (node (lf 128105521160357) (lf 16644087928) (lf 128105521160357) (lf 128105521160357)) (lf 47833655337027) (lf 9371954918371161194654)) (node (node (lf 46732801155093) (lf 3293453) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849705) (lf 17046683665) (lf 132503030849705) (lf 132503030849705)) (lf 7315497029) (lf 13208364209916567142438)) (node (node (lf 1269787) (lf 3408193) (lf 1269787) (lf 1269787)) (node (lf 106115288604825) (lf 125357211287616) (lf 106115288604825) (lf 106115288604825)) (lf 1531274456545656852) (lf 130307900137643)) (node (node (lf 123705863938201) (lf 3342701) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691405487) (lf 15704490090) (lf 106115691405487) (lf 106115691405487)) (lf 121510733439131) (lf 141303419363537))) (node (node (node (lf 1286277) (lf 140204310388959) (lf 1286277) (lf 1286277)) (node (lf 129205167055019) (lf 14228185172) (lf 129205167055019) (lf 129205167055019)) (lf 1035941177416278150) (lf 123710025179345)) (node (node (lf 7822230218758660702340) (lf 3375385) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1387141674337476644) (lf 139648178307096) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 7449747535) (lf 8781695141208057757862)) (node (node (lf 6241394717) (lf 3457353) (lf 6241394717) (lf 6241394717)) (node (lf 103916399583387) (lf 139651399532616) (lf 103916399583387) (lf 103916399583387)) (lf 188022327394326) (lf 13429720636300764741676)) (node (node (lf 55528357437477) (lf 3219847) (lf 55528357437477) (lf 55528357437477)) (lf 11806208975238779568176) (lf 53332555767837) (lf 9445818464107209818288))) (node (node (node (lf 1695919) (lf 141303956250849) (lf 1695919) (lf 1695919)) (node (lf 11879686309) (lf 17046683655) (lf 11879686309) (lf 11879686309)) (lf 110514274869385) (lf 9445746397716005126304)) (node (node (lf 963853893275631750) (lf 3195173) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228177943) (lf 102266661453876) (lf 4228177943) (lf 4228177943)) (lf 16040845519) (lf 136904835916005)) (node (node (lf 2214846487) (lf 3359063) (lf 2214846487) (lf 2214846487)) (node (lf 35738221977629) (lf 16107880534) (lf 35738221977629) (lf 35738221977629)) (lf 119311441764553) (lf 61030076833871)) (node (node (lf 3154452519) (lf 1187845) (lf 3154452519) (lf 3154452519)) (lf 106115288670369) (lf 1008927826794610844) (lf 1144050661371723990)))) (node (node (node (node (lf 1122437) (lf 1121531562716496056) (lf 1122437) (lf 1122437)) (node (lf 89464347826477860678565896) (lf 14630821978) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 97926090784102505085681668) (lf 123710025162911)) (node (node (lf 12013723795) (lf 3514795) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 15033573472) (lf 16040452267) (lf 16040452267)) (lf 12175328519692063703115) (lf 128108474179749)) (node (node (lf 101715094446217) (lf 3359031) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524279119913) (lf 125356808634426) (lf 66524279119913) (lf 66524279119913)) (lf 14430150867) (lf 9150666052579048063144)) (node (node (lf 53330676293663) (lf 3457381) (lf 53330676293663) (lf 53330676293663)) (node (lf 864795044384964764) (lf 128658162139236) (lf 864795044384964764) (lf 864795044384964764)) (lf 8265118743802991411352) (lf 140203773452495))) (node (node (node (lf 79791760533807327459983364) (lf 1711436585126035516) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6789194545579406164104) (lf 17046741118) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687899719) (lf 53332690051153)) (node (node (lf 86321931657363) (lf 3244303) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607917) (lf 102264782405656) (lf 132504104607917) (lf 132504104607917)) (lf 14832738507) (lf 131407277777123)) (node (node (lf 120407194837147) (lf 3547567) (lf 120407194837147) (lf 120407194837147)) (node (lf 864792845361676440) (lf 136352327729216) (lf 864792845361676440) (lf 864792845361676440)) (lf 119311307415701) (lf 129207851638955)) (node (node (lf 8264866511433774596240) (lf 3309935) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 140200686117023) (lf 17047617662) (lf 140200686117023) (lf 140200686117023)) (lf 999920078253867210) (lf 132507057856721))) (node (node (node (lf 1679517) (lf 1153061708850118878) (lf 1679517) (lf 1679517)) (node (lf 1417261) (lf 14630838362) (lf 1417261) (lf 1417261)) (lf 44535120453701) (lf 123710025113761)) (node (node (lf 1677910035) (lf 3490073) (lf 1677910035) (lf 1677910035)) (node (lf 103916265447603) (lf 109962437656616) (lf 103916265447603) (lf 103916265447603)) (lf 7449731143) (lf 1908841)) (node (node (lf 10805813403) (lf 3195211) (lf 10805813403) (lf 10805813403)) (node (lf 102816351084699) (lf 125358553464916) (lf 102816351084699) (lf 102816351084699)) (lf 135804653084887) (lf 132507057873069)) (node (node (lf 88255274378863047984037892) (lf 3441021) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691421873) (lf 68725718556701) (lf 2023635))) (node (node (node (lf 270353) (lf 1157564758855909600) (lf 270353) (lf 270353)) (node (lf 15906218149) (lf 11275477032) (lf 15906218149) (lf 15906218149)) (lf 128107668906183) (lf 15772459235)) (node (node (lf 18143619768341) (lf 3227943) (lf 18143619768341) (lf 18143619768341)) (node (lf 1396149973103722518) (lf 117659824472116) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 53331750395977) (lf 132506789404873)) (node (node (lf 6375596055) (lf 3490135) (lf 6375596055) (lf 6375596055)) (node (lf 68723570810925) (lf 123159932829786) (lf 68723570810925) (lf 68723570810925)) (lf 136904298930391) (lf 13503584176538450182190)) (node (node (lf 6912598055) (lf 10201636888) (lf 6912598055) (lf 6912598055)) (lf 9445602264933595545760) (lf 53332690001999) (lf 25233924152))))) (node (node (node (node (node (lf 548883) (lf 141303956299961) (lf 548883) (lf 548883)) (node (lf 126455112851590) (lf 12482723845) (lf 126455112851590) (lf 126455112851590)) (lf 1450199766641705027) (lf 69825364451415)) (node (node (lf 1450129) (lf 3162371) (lf 1450129) (lf 1450129)) (node (lf 4228259887) (lf 12885426193) (lf 4228259887) (lf 4228259887)) (lf 119310502109321) (lf 59930162274341)) (node (node (lf 10330428900450345598984) (lf 3162411) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8120639541) (lf 128654940913716) (lf 8120639541) (lf 8120639541)) (lf 123709085573321) (lf 136905372803301)) (node (node (lf 14966595743) (lf 3277151) (lf 14966595743) (lf 14966595743)) (node (lf 106115557187765) (lf 136354072559706) (lf 106115557187765) (lf 106115557187765)) (lf 123709622493385) (lf 132507192090799))) (node (node (node (lf 73735) (lf 1024059) (lf 73735) (lf 73735)) (node (lf 97318121824393) (lf 15435874309) (lf 97318121824393) (lf 97318121824393)) (lf 125908377247941) (lf 122610245099679)) (node (node (lf 1220629) (lf 3227913) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 15704342545) (lf 1450033) (lf 1450033)) (lf 119860593524939) (lf 1062975421309026468)) (node (node (lf 119309428072601) (lf 3522871) (lf 119309428072601) (lf 119309428072601)) (node (lf 66524279021593) (lf 12483264570) (lf 66524279021593) (lf 66524279021593)) (lf 14698569875) (lf 1925227)) (node (node (lf 87045020344130017658339344) (lf 3424615) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4362592287) (lf 128658296356966) (lf 4362592287) (lf 4362592287)) (lf 1794139) (lf 132507192107241))) (node (node (node (lf 7379454313395251101828) (lf 1720444884026638398) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034107016) (lf 11275395112) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 98531217785703672605851654) (lf 1585320401457348640)) (node (node (lf 117110136283283) (lf 3522835) (lf 117110136283283) (lf 117110136283283)) (node (lf 8855301943827497287824) (lf 123155503644696) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14832738501) (lf 131407143526567)) (node (node (lf 120407194820755) (lf 3195205) (lf 120407194820755) (lf 120407194820755)) (node (lf 1531963) (lf 123158724870216) (lf 1531963) (lf 1531963)) (lf 972894631594852500) (lf 1071985919098699946)) (node (node (lf 1306066984232058915) (lf 3408249) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 1144019871287689374) (lf 1810525) (lf 141303419314385))) (node (node (node (lf 1433745) (lf 1148553160883421374) (lf 1433745) (lf 1433745)) (node (lf 4094009381) (lf 15704342535) (lf 4094009381) (lf 4094009381)) (lf 12101424440460528091144) (lf 141302345474209)) (node (node (lf 5838725143) (lf 3244321) (lf 5838725143) (lf 5838725143)) (node (lf 103916265447573) (lf 125355600674856) (lf 103916265447573) (lf 103916265447573)) (lf 14966989007) (lf 66527500754985)) (node (node (lf 12684894365) (lf 3342673) (lf 12684894365) (lf 12684894365)) (node (lf 855786745484361882) (lf 14228095060) (lf 855786745484361882) (lf 855786745484361882)) (lf 9076798002144061571270) (lf 1080994218402152652)) (node (node (lf 810742502202318980) (lf 3383707) (lf 810742502202318980) (lf 810742502202318980)) (lf 141300197744825) (lf 121510733455565) (lf 135255098540210)))) (node (node (node (node (lf 1204359) (lf 141303956185305) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 13422362629) (lf 22542605918217) (lf 22542605918217)) (lf 46734412128323) (lf 105785658223678075989245982)) (node (node (lf 1812127763) (lf 3227907) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 14227767313) (lf 7449600047) (lf 7449600047)) (lf 8560262142083443769540) (lf 1603340847750348836)) (node (node (lf 119307817394327) (lf 3260721) (lf 119307817394327) (lf 119307817394327)) (node (lf 3825541145) (lf 139650057355316) (lf 3825541145) (lf 3825541145)) (lf 132505178579145) (lf 136904835899561)) (node (node (lf 12819095703) (lf 3408225) (lf 12819095703) (lf 12819095703)) (node (lf 103916399665309) (lf 126458870415456) (lf 103916399665309) (lf 103916399665309)) (lf 119311307448473) (lf 140203907735759))) (node (node (node (lf 1122439) (lf 876635) (lf 1122439) (lf 1122439)) (node (lf 101716705222821) (lf 1966085) (lf 101716705222821) (lf 101716705222821)) (lf 1026937276964839556) (lf 140202699579551)) (node (node (lf 46732801122323) (lf 3195149) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751783085) (lf 16644186232) (lf 106114751783085) (lf 106114751783085)) (lf 6241787981) (lf 61029808136231)) (node (node (lf 7969822186296669536392) (lf 3277119) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101716973658265) (lf 117660629778496) (lf 101716973658265) (lf 101716973658265)) (lf 186923151433796) (lf 131407546245291)) (node (node (lf 123705863954585) (lf 3178861) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228341807) (lf 139653412798566) (lf 4228341807) (lf 4228341807)) (lf 122610379350219) (lf 141303419363561))) (node (node (node (lf 1286289) (lf 141304358887647) (lf 1286289) (lf 1286289)) (node (lf 102816082665643) (lf 12886007872) (lf 102816082665643) (lf 102816082665643)) (lf 127008023060679) (lf 123710025212121)) (node (node (lf 117110136348821) (lf 3277077) (lf 117110136348821) (lf 117110136348821)) (node (lf 102266662445202) (lf 16107372568) (lf 102266662445202) (lf 102266662445202)) (lf 1695823) (lf 135805189808295)) (node (node (lf 981871590655615122) (lf 3227975) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105016045559963) (lf 16107765832) (lf 105016045559963) (lf 105016045559963)) (lf 52232641372183) (lf 59930565189677)) (node (node (lf 29140078338083) (lf 3506553) (lf 29140078338083) (lf 29140078338083)) (lf 35738356260913) (lf 68725718605853) (lf 9445818464107210014928))) (node (node (node (lf 1695879) (lf 141304358904033) (lf 1695879) (lf 1695879)) (node (lf 11611234469) (lf 16644104312) (lf 11611234469) (lf 11611234469)) (lf 114912455614661) (lf 9445746397716005191888)) (node (node (lf 118208171548823) (lf 3457315) (lf 118208171548823) (lf 118208171548823)) (node (lf 828761849185206420) (lf 136350717116456) (lf 828761849185206420) (lf 828761849185206420)) (lf 16040714443) (lf 57731139051561)) (node (node (lf 14832607389) (lf 3473749) (lf 14832607389) (lf 14832607389)) (node (lf 68723839311931) (lf 125358687682646) (lf 68723839311931) (lf 68723839311931)) (lf 9076798002144061472918) (lf 1080994217999302828)) (node (node (lf 1368103) (lf 1089543) (lf 1368103) (lf 1368103)) (lf 106115557105825) (lf 8265136760400524181660) (lf 17114783975)))) (node (node (node (node (lf 172037) (lf 1153058410315186392) (lf 172037) (lf 172037)) (node (lf 89464347826477860678582308) (lf 14362001413) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 55530505183301) (lf 123710025195679)) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 14630469649) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443769480) (lf 125909316706469)) (node (node (lf 88520954912905) (lf 3473717) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737953542169) (lf 117660227125306) (lf 35737953542169) (lf 35737953542169)) (lf 8855378520966094717072) (lf 132506789159081)) (node (node (lf 1318945) (lf 3375461) (lf 1318945) (lf 1318945)) (node (lf 864795044787683484) (lf 15033401440) (lf 864795044787683484) (lf 864795044787683484)) (lf 136904298930329) (lf 131407411994799))) (node (node (node (lf 1122313) (lf 8389500989) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 1015813) (lf 128104447385737) (lf 128104447385737)) (lf 56629748359235) (lf 9371954918370892693662)) (node (node (lf 46732801187861) (lf 3326221) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607919) (lf 17046839422) (lf 132504104607919) (lf 132504104607919)) (lf 7315628109) (lf 1612345848116068390)) (node (node (lf 10404368998033204142098) (lf 3440961) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 136902151184553) (lf 126456722931776) (lf 136902151184553) (lf 136902151184553)) (lf 119311307530437) (lf 131407411962059)) (node (node (lf 123708011454621) (lf 3162479) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691405471) (lf 139653681234026) (lf 106115691405471) (lf 106115691405471)) (lf 121510733373595) (lf 141303419363505))) (node (node (node (lf 1417349) (lf 140204310388927) (lf 1417349) (lf 1417349)) (node (lf 102266259734699) (lf 14362001415) (lf 102266259734699) (lf 102266259734699)) (lf 1035945575462789254) (lf 141302345490649)) (node (node (lf 7822230220957683957892) (lf 3408153) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387141674337476628) (lf 98967321215016) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 6375989323) (lf 9076843046387410583718)) (node (node (lf 4093878293) (lf 3490121) (lf 4093878293) (lf 4093878293)) (node (lf 105015911276715) (lf 117661971955796) (lf 105015911276715) (lf 105015911276715)) (lf 1540282755446259734) (lf 13429788191944845393964)) (node (node (lf 55528894308389) (lf 3375485) (lf 55528894308389) (lf 55528894308389)) (lf 11806208975238779568160) (lf 68725987057741) (lf 9445818464106941382832))) (node (node (node (lf 927837191354318982) (lf 141303956250817) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12685025453) (lf 17046757502) (lf 12685025453) (lf 12685025453)) (lf 119311039013063) (lf 9445746397715736690848)) (node (node (lf 963857191877664902) (lf 3309861) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 170428463513638) (lf 105565196386356) (lf 170428463513638) (lf 170428463513638)) (lf 8781650092566125297862) (lf 128108608659657)) (node (node (lf 4228128799) (lf 3408215) (lf 4228128799) (lf 4228128799)) (node (lf 68723839311925) (lf 136353804124246) (lf 68723839311925) (lf 68723839311925)) (lf 136903762043093) (lf 61030076833839)) (node (node (lf 56628003282983) (lf 1089553) (lf 56628003282983) (lf 56628003282983)) (lf 141300197630113) (lf 1826911) (lf 2039929)))) (node (node (node (node (lf 1220741) (lf 1153058409375531192) (lf 1220741) (lf 1220741)) (node (lf 97318121824421) (lf 15033171973) (lf 97318121824421) (lf 97318121824421)) (lf 97926681079912863791333380) (lf 140202833862863)) (node (node (lf 14161207443) (lf 3547567) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 15301640209) (lf 12819226791) (lf 12819226791)) (lf 120410416455883) (lf 130307497435301)) (node (node (lf 119307280490633) (lf 3408183) (lf 119307280490633) (lf 119307280490633)) (node (lf 66524279119897) (lf 126456320278586) (lf 66524279119897) (lf 66524279119897)) (lf 14698586323) (lf 8855486620552901755048)) (node (node (lf 35736342732825) (lf 3506533) (lf 35736342732825) (lf 35736342732825)) (node (lf 1564735) (lf 16107995236) (lf 1564735) (lf 1564735)) (lf 9150593986187843240088) (lf 140203773452463))) (node (node (node (lf 79791760605864921497911300) (lf 2089087) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034123428) (lf 1187847) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 47834057990211) (lf 53332690051105)) (node (node (lf 99516071190675) (lf 3260687) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607913) (lf 105563317338136) (lf 132504104607913) (lf 132504104607913)) (lf 15906480331) (lf 128108608643271)) (node (node (lf 102814874558611) (lf 3391811) (lf 102814874558611) (lf 102814874558611)) (node (lf 1116998273120764072) (lf 12885917760) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 121510330671253) (lf 1071986469458690250)) (node (node (lf 8265006124671624773776) (lf 3342703) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 140200551866543) (lf 16644014200) (lf 140200551866543) (lf 140200551866543)) (lf 999920078253867162) (lf 132507057856689))) (node (node (node (lf 1679533) (lf 1153061708850118846) (lf 1679533) (lf 1679533)) (node (lf 3288703019) (lf 15033491552) (lf 3288703019) (lf 3288703019)) (lf 40136939708425) (lf 123709890961617)) (node (node (lf 47830433718291) (lf 3522841) (lf 47830433718291) (lf 47830433718291)) (node (lf 101716973740197) (lf 116559507521576) (lf 101716973740197) (lf 101716973740197)) (lf 7449862223) (lf 66527500755045)) (node (node (lf 10537361557) (lf 3342667) (lf 10537361557) (lf 10537361557)) (node (lf 855787295844221098) (lf 126458065109076) (lf 855787295844221098) (lf 855787295844221098)) (lf 122610110881943) (lf 130307900350669)) (node (node (lf 99517413531813) (lf 3473789) (lf 99517413531813) (lf 99517413531813)) (lf 106115691421857) (lf 105181121531399715726917660) (lf 2023603))) (node (node (node (lf 401425) (lf 1157564758855909568) (lf 401425) (lf 401425)) (node (lf 15906349229) (lf 12080021521) (lf 15906349229) (lf 15906349229)) (lf 119310502125705) (lf 15772475619)) (node (node (lf 18143619768329) (lf 3375401) (lf 18143619768329) (lf 18143619768329)) (node (lf 1515577) (lf 119858847760436) (lf 1515577) (lf 1515577)) (lf 12396576851988690042896) (lf 132506789404841)) (node (node (lf 6375858207) (lf 3539287) (lf 6375858207) (lf 6375858207)) (node (lf 68723570810909) (lf 125358956118106) (lf 68723570810909) (lf 68723570810909)) (lf 123709622509721) (lf 13503584176538449985582)) (node (node (lf 88859811084653856798556166) (lf 11274616837) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9445602264933595480224) (lf 69825498701911) (lf 206716307046456))))) (node (node (node (node (node (lf 548899) (lf 136905775456473) (lf 548899) (lf 548899)) (node (lf 126455515504774) (lf 12483338298) (lf 126455515504774) (lf 126455515504774)) (lf 1613893) (lf 69825364418639)) (node (node (lf 1712273) (lf 3187075) (lf 1712273) (lf 1712273)) (node (lf 7449485359) (lf 12886089792) (lf 7449485359) (lf 7449485359)) (lf 128106595131529) (lf 1603340847951945796)) (node (node (lf 10330428900450345582600) (lf 3178801) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4362543145) (lf 16107601972) (lf 4362543145) (lf 4362543145)) (lf 132505178595529) (lf 132506789388489)) (node (node (lf 10671579287) (lf 3318163) (lf 10671579287) (lf 10671579287)) (node (lf 106115557187757) (lf 14630748250) (lf 106115557187757) (lf 106115557187757)) (lf 136904298930389) (lf 140203907735783))) (node (node (node (lf 188423) (lf 1040491) (lf 188423) (lf 188423)) (node (lf 101716168335497) (lf 15436128358) (lf 101716168335497) (lf 101716168335497)) (lf 954875284611965060) (lf 140202699612367)) (node (node (lf 29138736029715) (lf 3260681) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737416622121) (lf 15704662122) (lf 35737416622121) (lf 35737416622121)) (lf 128656686547147) (lf 1062977070777794724)) (node (node (lf 6789122479188201341064) (lf 3391803) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115288703145) (lf 139650460008506) (lf 106115288703145) (lf 106115288703145)) (lf 981902380739747986) (lf 7449976939)) (node (node (lf 87046200935750735069642768) (lf 3457383) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8523358271) (lf 16108011622) (lf 8523358271) (lf 8523358271)) (lf 6376104027) (lf 141303419363565))) (node (node (node (lf 368669) (lf 141304358953199) (lf 368669) (lf 368669)) (node (lf 1400875) (lf 12080701492) (lf 1400875) (lf 1400875)) (lf 98531217821735768159698950) (lf 12986944728738600452128)) (node (node (lf 99516339658901) (lf 3178773) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550840499) (lf 125354526933016) (lf 12550840499) (lf 12550840499)) (lf 15906480325) (lf 135805726941383)) (node (node (lf 120409073901723) (lf 3227973) (lf 120409073901723) (lf 120409073901723)) (node (lf 11584834534455803985946) (lf 125357748158536) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 990909030104334484) (lf 1941613)) (node (node (lf 1351717) (lf 3424633) (lf 1351717) (lf 1351717)) (lf 1144019871287591070) (lf 53332555817045) (lf 141303419314353))) (node (node (node (lf 1695889) (lf 141304358969585) (lf 1695889) (lf 1695889)) (node (lf 7315234853) (lf 15704580202) (lf 7315234853) (lf 7315234853)) (lf 12101532526851584983048) (lf 141302345441489)) (node (node (lf 84023517438318590189256710) (lf 3277089) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915996881045) (lf 126455112319016) (lf 103915996881045) (lf 103915996881045)) (lf 16040730831) (lf 57731273269289)) (node (node (lf 14832378013) (lf 3375445) (lf 14832378013) (lf 14832378013)) (node (lf 1548349) (lf 139652204838996) (lf 1548349) (lf 1548349)) (lf 8191327264458147414166) (lf 1080994218402152620)) (node (node (lf 1026915284316102788) (lf 3441023) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 106115691323553) (lf 121510733455517) (lf 17114800375)))) (node (node (node (node (lf 9798992004) (lf 141303956185273) (lf 9798992004) (lf 9798992004)) (node (lf 26940786663433) (lf 13422862408) (lf 26940786663433) (lf 26940786663433)) (lf 55530505150531) (lf 123710025195735)) (node (node (lf 1234000593027235859) (lf 3252619) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 11879702699) (lf 14228267092) (lf 11879702699) (lf 11879702699)) (lf 7969930299079227113608) (lf 13134568226422339960868)) (node (node (lf 101715094462601) (lf 3375413) (lf 101715094462601) (lf 101715094462601)) (node (lf 8120639529) (lf 105565599039546) (lf 8120639529) (lf 8120639529)) (lf 132506252353741) (lf 128108474212521)) (node (node (lf 14966579351) (lf 3440993) (lf 14966579351) (lf 14966579351)) (node (lf 106115557138605) (lf 128657893703776) (lf 106115557138605) (lf 106115557138605)) (lf 136903762026649) (lf 140203907735727))) (node (node (node (lf 1237127) (lf 876603) (lf 1237127) (lf 1237127)) (node (lf 97318121808009) (lf 1966213) (lf 97318121808009) (lf 97318121808009)) (lf 8412670172896167501956) (lf 9371954918371161194702)) (node (node (lf 29139004497941) (lf 3244301) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030849709) (lf 1015825) (lf 132503030849709) (lf 132503030849709)) (lf 7315529805) (lf 1612349146718330950)) (node (node (lf 7969822190145161576584) (lf 3350935) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 136901614280873) (lf 119859653066816) (lf 136901614280873) (lf 136901614280873)) (lf 186923151433748) (lf 130307900334283)) (node (node (lf 123708011454623) (lf 3195245) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341883) (lf 16108044394) (lf 8523341883) (lf 8523341883)) (lf 122610379350171) (lf 132507192074449))) (node (node (node (lf 1417361) (lf 141304358887615) (lf 1417361) (lf 1417361)) (node (lf 129204361732267) (lf 13422878792) (lf 129204361732267) (lf 129204361732267)) (lf 127008023109831) (lf 123710025212113)) (node (node (lf 6641530511650192507012) (lf 3211543) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 136349643374616) (lf 1482805) (lf 1482805)) (lf 5436465223) (lf 9076870068535266394310)) (node (node (lf 1286173) (lf 3260743) (lf 1286173) (lf 1286173)) (node (lf 103916399648939) (lf 136352864600136) (lf 103916399648939) (lf 103916399648939)) (lf 188022797295686) (lf 68726792429645)) (node (node (lf 55528894275619) (lf 3539321) (lf 55528894275619) (lf 55528894275619)) (lf 35738356260897) (lf 53332555767885) (lf 9445818464107210014896))) (node (node (node (lf 1433759) (lf 141304358904001) (lf 1433759) (lf 1433759)) (node (lf 12684992683) (lf 1015815) (lf 12684992683) (lf 12684992683)) (lf 119310502125765) (lf 8302034753247350751392)) (node (node (lf 118208171532435) (lf 3522851) (lf 118208171532435) (lf 118208171532435)) (node (lf 846776247694688404) (lf 11275305000) (lf 846776247694688404) (lf 846776247694688404)) (lf 14966972615) (lf 66527500509225)) (node (node (lf 8117414157133615939732) (lf 3490133) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570860085) (lf 126458199326806) (lf 68723570860085) (lf 68723570860085)) (lf 9076798001593970114710) (lf 1957999)) (node (node (lf 2751782947) (lf 1106053) (lf 2751782947) (lf 2751782947)) (lf 141300197728433) (lf 1008927827197264028) (lf 17114783959)))) (node (node (node (node (lf 303109) (lf 1153058410315186360) (lf 303109) (lf 303109)) (node (lf 89464347826474012186542088) (lf 14362386518) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 55531042054213) (lf 123710025162959)) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 14630920282) (lf 11745452199) (lf 11745452199)) (lf 8560262142083443753096) (lf 130307766132933)) (node (node (lf 101715631349909) (lf 3506485) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524816023605) (lf 119859250413626) (lf 66524816023605) (lf 66524816023605)) (lf 8855446076609906966672) (lf 136904835670185)) (node (node (lf 35736342749209) (lf 3391845) (lf 35736342749209) (lf 35736342749209)) (node (lf 864795044787617948) (lf 139653010145376) (lf 864795044787617948) (lf 864795044787617948)) (lf 136903761928345) (lf 140203773485263))) (node (node (node (lf 40134926082057) (lf 8389369917) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222793) (lf 1089660) (lf 101716705222793) (lf 101716705222793)) (lf 47834058006599) (lf 9371950412022486253726)) (node (node (lf 83417800140907063963435012) (lf 3162383) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751766697) (lf 92369177608216) (lf 106114751766697) (lf 106114751766697)) (lf 14027432139) (lf 13208364209916567142438)) (node (node (lf 10404369013426501156891) (lf 3506497) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 136902151184537) (lf 128655746220096) (lf 136902151184537) (lf 136902151184537)) (lf 121510599237829) (lf 131407411962027)) (node (node (lf 123708011454617) (lf 3211631) (lf 123708011454617) (lf 123708011454617)) (node (lf 140200686117051) (lf 16644964472) (lf 140200686117051) (lf 140200686117051)) (lf 122610245066955) (lf 132507191877809))) (node (node (node (lf 1679493) (lf 140204310257855) (lf 1679493) (lf 1679493)) (node (lf 128654538801323) (lf 14362402902) (lf 128654538801323) (lf 128654538801323)) (lf 1035945575865442438) (lf 123710025179297)) (node (node (lf 7822230220957885309060) (lf 3424537) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1387139475112755220) (lf 102265856147496) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 7449731147) (lf 9076870068535266164902)) (node (node (lf 6241361941) (lf 3539273) (lf 6241361941) (lf 6241361941)) (node (lf 105015911276699) (lf 119860995244116) (lf 105015911276699) (lf 105015911276699)) (lf 1540282755446259734) (lf 132507057873125)) (node (node (lf 55528894341157) (lf 3391869) (lf 55528894341157) (lf 55528894341157)) (lf 11806208975238511067168) (lf 68725987057693) (lf 9445818463007429755056))) (node (node (node (lf 1187857) (lf 141303956119745) (lf 1187857) (lf 1187857)) (node (lf 15906250925) (lf 10200743953) (lf 15906250925) (lf 15906250925)) (lf 128107132035271) (lf 9445746396616225063072)) (node (node (lf 963857191810515078) (lf 3326245) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 170428463513622) (lf 109963242962996) (lf 170428463513622) (lf 170428463513622)) (lf 1712209) (lf 128108608659625)) (node (node (lf 2080595991) (lf 3424599) (lf 2080595991) (lf 2080595991)) (node (lf 68723839311917) (lf 14362312790) (lf 68723839311917) (lf 68723839311917)) (lf 119311441764505) (lf 69826438291535)) (node (node (lf 6912548903) (lf 1187973) (lf 6912548903) (lf 6912548903)) (lf 7121298999747529801888) (lf 53332690034775) (lf 25233924200)))) (node (node (node (node (lf 1351813) (lf 1040509) (lf 1351813) (lf 1351813)) (node (lf 101716168335525) (lf 15033475168) (lf 101716168335525) (lf 101716168335525)) (lf 117111747322053) (lf 140202833862815)) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 15302008932) (lf 16040452263) (lf 16040452263)) (lf 129206509478091) (lf 1062977070778040516)) (node (node (lf 119309428007061) (lf 3424567) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953443865) (lf 128655343566906) (lf 35737953443865) (lf 35737953443865)) (lf 14295916691) (lf 9150634525732254580904)) (node (node (lf 53328528777241) (lf 3539301) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592315) (lf 136354743648356) (lf 4362592315) (lf 4362592315)) (lf 9150562459341049888920) (lf 8855513644349823500462))) (node (node (node (lf 110512261243017) (lf 8523735135) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 1105937) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687883331) (lf 53332689952801)) (node (node (lf 117108257235091) (lf 3293455) (lf 117108257235091) (lf 117108257235091)) (node (lf 7084346957107568115856) (lf 109961363914776) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14027432133) (lf 135805726957799)) (node (node (lf 120407060603027) (lf 3457347) (lf 120407060603027) (lf 120407060603027)) (node (lf 1116998273120764056) (lf 139650862661696) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 990910679573217476) (lf 1071986469458690218)) (node (node (lf 8265006124671624741008) (lf 3482023) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 140200551866527) (lf 139654620758136) (lf 140200551866527) (lf 140200551866527)) (lf 999920078253801626) (lf 141303419347153))) (node (node (node (lf 918828892453732484) (lf 1153061708849987774) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288703013) (lf 15301640199) (lf 3288703013) (lf 3288703013)) (lf 44535120453641) (lf 141302345474265)) (node (node (lf 2080579607) (lf 3195163) (lf 2080579607) (lf 2080579607)) (node (lf 103915996995749) (lf 117659019165736) (lf 103915996995749) (lf 103915996995749)) (lf 100949364644900102929465414) (lf 57731273498697)) (node (node (lf 12684861595) (lf 3440975) (lf 12684861595) (lf 12684861595)) (node (lf 855787295844221082) (lf 128657088397396) (lf 855787295844221082) (lf 855787295844221082)) (lf 118211661586583) (lf 130307900350637)) (node (node (lf 125905692598437) (lf 3506557) (lf 125905692598437) (lf 125905692598437)) (lf 141300197744829) (lf 123709890978005) (lf 1859795))) (node (node (node (lf 663569) (lf 1157564758855778496) (lf 663569) (lf 663569)) (node (lf 8707709976289488486564) (lf 12080783412) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119311039013061) (lf 128658297356515)) (node (node (lf 84626873552489231146975240) (lf 3408169) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4362543157) (lf 123157382692916) (lf 4362543157) (lf 4362543157)) (lf 12396644407632502292496) (lf 136904835915977)) (node (node (lf 10805829787) (lf 3359067) (lf 10805829787) (lf 10805829787)) (node (lf 95507501207548606221221916) (lf 126458467762266) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 136903762043081) (lf 132507192090855)) (node (node (lf 127005338443943) (lf 11275378728) (lf 127005338443943) (lf 127005338443943)) (lf 9445602264933327044768) (lf 53332690001951) (lf 206716307046456))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x6400a8013120215d4508853112d2225446a810703461b04504490198de1fac00a8013191a041c0d18a09129a245448b8899113624044b78d0a991b006400a88d511b2225444c896912023322637cc8d1412324c6378a1c99271fac4f58019002e005400980110346041c46a88d7112a225c4888969131e0b5c2988a011422146c2ba8c390bea19142e28543018a003a633ccff0a65311e4b489d913191b06658896912de225444d89170fd6319c47f801700261b6c66d8c9288ef1fac4f989eb0c3215b440a885f10b630bc360818308ed24063f588150db6146c2b584310032004c480895308ce28346238cce9a3b05241b24d1b8ec2017a481c89d120534663ab87d09a2f1fac00c8017002a0bf41868303061227f45008a09191a33dc40b85750afe1b6c3868a11141a288468acc8f187d344e00c80170d153446211869e9a1f1d843eb4bcd979a244a686c43b0d69342e6588a109a13265c47f4d078c5634163cd885a9a0711343674d01853a01d267fc96b0c9633f644b898e99f71be440a4cf999ea24ca494c9290701333e00b80130db61c5c6674cf78656206267ac9d91221319e00b801518cd33ce3078568929b005c00a894d1031311e3f5857f188d265e4ec899699e32f6c47e4cef939a33b64c988da99d71fac61c4ce98e222052673c41f0a7d339648d8cdd93ca24c2623c81503da311c66e4ce3912e271a670c36707a9337e4e389c91269336e51686f90e26336c5124cdd944a1c5c66dc1f713f9336638b8c8499af06441e34cd58c32217a669c2c706bd237e4e988de9927085c64989fc99a30af41ff4ccf842e27f2666c78d0a121f4a665c42500bd33262988a10998f22644804cc58c42330e25185c2998317442994cbf8e0232f619a881699771e1c42e4cb9938a32de4ec89d6996b21dc40a4cb38aea206a23bc7eb0af621a430c86750ada138c40a847708a532c600c80150a6132be1958816995b2f6c4874cab876e2f52654c6e5194f005c00989f193e2085a63ac6dd18e9329617a8c6b98d6246a651c2bd0801218e4f989eb10c618ac316807490c727cc4f5856f089e1b2c03a83bb10c5328628e85df0b79246644e8918993f0cd415e8242993b15ec6254c9b85ae32664888895192f27143fd4c95938a276448882d699271c4c5164c91913625ba647c5311337266c4df896c991b21ac6364c8b92de32264c98916990f27644b44c85865e206a641cc111229320626485ee98ff146c2b885690c32183c51c8829143131f61938c7b83c208f24f1c9e513c531e63578c779882270a63ac019002e1a2c639cc1f0ff931c6311856e98df21a4636ca39103e28d2635c89f18d3270c3fd48fb938223ea633c94d102d31462268c5293e3314448049e98846125a4a6c32b05ae2802447c6f3102900064f88019002600044f480611176223c4a687ff088e27342338c6591362552631c58b10293186220854f09ba1aba62fc9771392279a62ec32b10ea205a62dc44d0da9316645d8c579382253262ac43b08cd314e28d85730ad5314644c89cb0ff9313e44f89c30ff931363fe8c1d983a2442624c01900263122625c8731029312623384cf08d5311e3f8844d0dfe15fc36a87df0ad531161b782d298870c040fb82d70d6a243c620c9e5134130fe20b868a987b1f9c4348595103130ee1c7805e9873146c2ba8568986f1a8c35084c70ec6017a61ac6a30d42131c2134c2f89e230ba619c77f0e8930c63f487e4985f0a8403a4c2d8fce219c42d4c2b897a09c402f4a5d94ba30a65c788211729309e25e85c0984b1f8c1a885bc984709341b04c21877e0ef403a4c1f932e30764ec89c4983703940718c149833248460bc9bf134d30560fc81fb17a32f440044c03814a14ba5fbc1c70d492fae3f783bf0c5a219252eca5d17292f9605282d694bb2fac5f2825304a22a6c52e8a1f103e208c5cb8b7b094612845fb800f00ea017c601814905960efc0b6835e98270d7c0c885bc98072f941298a9b14ba287c40f8823172e2dec601800f17df05242de4beb94ba287c5f78bf717d5304644c899a981f038417b4c0d882e14b2602c1f705e92fee5fd897297df2fbc6024c0b8292003a604c4c90e79301660285c317d51cc639887e4980b2f941298c0517d5301e1af87dd10b9301654d8a5d17e6300e314862700e9300644a891105a92ffe3f6867d0fc92ff642e87d90e792fee44f896697f31a9434f870d03c92f8600481d717c12fde292800e97cb2fcc5fb8bef17ca1f841b287df153629741df83bd00ea2e544118b7b0c4e170a5fbcbef17ca1f841b28a9b14ba2f9c5cb83bf077a01d42518bea97cb297454d8be7172e2fe45f2874517de287c5ca882316f6128c03a83bd17ed2fe65f38b9717de297450f83bf17ef0d945fac2cb001d2fce5f38b9697e31cfc3a2827d097a017a5f7cbed02922faa5f6ca5d143e003a5f5cb7b17d3208c5ca4be7903e2e525f2c7990f2e01d245cc8b9115b012c445c88b11592216442800897c700245f0c04b110a27444554bdf85ea2f764e18bdb93ca246a5ecc8b713a225825ebc4a30c4e16ea5eac2c7070a0d7a5e9c44d0ac92f46030888913a622e25e7c8b900c12f3644b89da9797032c2a24bc986161fea5e3cbc5178e0c3c18581e115b12f1e17e82e9178b0c141858af497872edc5ce86dd174d) (ReplayFast.packedGroup 6 0x271444a89d71cae0d9c1ba836d1042208c53f8a83154e2a5c163851d0b5e0d7c1b188570e6139867288ab09cbb2ac47288e5c9cbf28744c54e5d8fce021c04287d50db61be43898711154629ec54581f7060e10ec42e86b5073a226272dc71514f5275655889d5076e394e4128a8293ab2ac4042808307fe0ff417e83671cae2754729889f155a246c3f38335066e217453d8a790f0e03845518e5983ee0be272bc087010a20ec41087471cab2a9c3c087d29ca70bf46ac4e518f02374a727c7a10e7938de71b8dfc9c9b207c55a4e4b819604c26fbc08701021b6c3748df69c9332dc4c64e4799fa1fda722c39d10b9390e2188de69c77029471d4e41818a0bba71fc34305d938f619e80cb068538ee20385449c7307543444899934e226449082f498bf317c48d4e378c46013402886190bdd38d64e1889f13423702719c583193538c64e187f69c5f300c0514e2d874e2112715c6f90fa938a63a3868698b331640304e27889a1bfc2bf84949c4b15fc40d4e2381660b5a48fc9c9123d38864f389a59392269270fc1d505a6320c61f4e1d8de22aaa70dc0b31abb35743fe4e198cfa1cf270bc3230ff517c66fe8051009a17cc30985f09c2b07e43584e1392f638464c989229c1f047c08980a29c1b10ec20b854f17f614b2705c0870102019c520805113ee115c21684909c1329044fb800e9c0f378453c4e059b96378e6f189c29c070bf40528e019aba1fea6ffc32303461fec3228cfd99fa271a6fecab51bf7207c5584d5b85ae356c48b4a2d945a14ba6fcc705155537c60598df09bef125c5454df5943a270a6f9c6ef0ff937c66f7852e994f329c4bd4deb913e03646f54def9bc6259a6f6c89f1bd725cc2a84de59bca0b526f4c6130ce5379e3b786ae9bcb28744874de3913e25cc6f0c0e10aa1377e3748d17187d377618287fc9bb70cbc40b4dd9833219226ebc969154537564e287fc9ba720845534dd19a2e1a226e7cc1f0d11355604380810db61bb46aa4dcd956a209c5534dcb86221fea6e4c4a70b8531c63f78c70927319fc3f2489d913a24e26e3c4a70b81371643a8aaa9b871dbc6e0c1f70d6136fe36e87f69b7b0c2c3fe4dbb8db61fda6dcc7710d6136de18787fc9b6b10543434db3881610cc2334db181c236be1cf82f69b5b174c2974dab880e151a6d4c1f70d69369e2e88a9a97bb2f7417b4da58592003a3a5c74b08321a1a6d1c91b13ca234a6d0c55308ba040a47cc00911f222264e988889b3f068445cc8b900c1367607085529b37021c0428051009e1e1c6ccc76b0fa1365e132825f07b1365607082f89b272a9c4108ab09b230cbc1224d8f8e922ac26c6c0b30a61362e11d80651482081a6c4c1a30c91361e1b483d48d671acc4d380e11132248417c4d85847e1dbc0f686b09b070c5c6c0c36905a535fe0e387470d1135f63e98aaa915722ac0254d7b85fa1ff26bcc787155535de2fa86729aeb188c5494d73863a1fea6b8c86f155535be1db83fc9adb29e46b5c0b30a5d35a637484170d0d359e68b86869acb2ad46b1c86d1555221e6478686910b221c4424d618876153a6afc3110ff935764e68d5b992214ba6acc9db112f225c4e387fa9aaf02cc16a4d5589222a2a6a9c4170d0e266c2964cc58a4233126a8cc830d1125664e88958872b12e42164393872a01641c94d4f8a3a16f2687c50f1a1d353604d80f09a97130c25f869e99a3113c6684d49898a109a6a3c4c5085935163c587d49a871e1c5514d41809e0144043876b0fad34fe5a986ed174534ce6998b9c9a7b1b6c00f8021141e1b9c3768d3b944e288c69cc6790d4534de18c8037020d34d65bc857516cd34ce5a686ed15d534c66988b490dda2b9a698c6df0dc22b6a697c56908ea15ba696c4ed09c21f52695c78d0a0e1f52694c333036e04ba693c5930ce9349622586ce9a471bec3684d2183ee27c268fc3170ff5345e60f87f69a170a543e64cff938a1fda679c9e719c61fda4a9c9bf12a5336e23389531132272c3fb4cd18f121b3a667c5f70c89332664389c4998325bc653c7f91136273264dc33110313236198881698ff227c4b9854e98db1e046164c5f93ca2652518cc5f0a9d25de4e48976945b2fec2a74a1d93ca25ca50ac27905d928266208994800303840004a01917a26e449649fd83c21c24350496988761aba23bc67b0fc9000623b8a31062211dc51887fb142a036423b8a31145a005400989cd1136236c08381730ff6285450e8a0901f2006400b8015002627144e589cd112a226444d891112d2236c16b8531020e2804508851b18da28e44fe8cc1000127f66468c7513fa288419381e1192628144128a3498db27ac008882b1052281450c82c7001e312606281490145287650e8a2d8fde31b250ec7fb0032005400989c5139a225444d896911b614c40838a11034631fc50e4a25802e005464d4a0d8a7a0bba431c32719a1000650a851b032a27cc4f58011144a28b46288a0d0002010c4fe8327057a1bf41ff82430772218a000c9530dde312465381f30001328e1938ca2998321bc5164ca9803200546604c93858e0e141744c8d83ee32a2637c327057a0fda460c9891127018444988c088ef038423b494d8fc21cfa23bc0d9142a345c23b46c18292170a23bc7eb18de1b0450e857b08ee28e44148a191203148467946c198de)) (q (ReplayFast.packedGroup 6 0x3c3e26185129e1b0c1c785c39f05e93c263898dda9e0f20c45c04f0588b6190a781c6e7113307dc44c86ae9a0300c46804f018f1e3bfe1de885c9dfb0acc3c787d49df700c414e82009df3007401085449def1fac2bf8ce89deb075420b8ed49de71c143534ef18a4216f2777c96f0a593bb628d85750a85308603a8c210c5a217a771c1d51dc638e2775ca6d00e93ba60c6856e9dcf1f9c3f78b749dcb129c2df4d099a12085a45bc9d1116d3b8e64182d294131b7c5044ee1970a162c5a14a098d5e28243434edf803a00842a34edb9db62aaa76ec86510b60edc4414edb954637ec55a87ed156217c43c38ead10b526d64e889b49db31bec5554ed783a20dc41694e3192e627947184eb99d72049a76ac52d13361a2a769c35702953b4606c812714f13b3e3f3886710293b2e55585f11d962ac2766c711189d3b2e40f8ab51ca230b2764c7e715693b1e3ab8dd29b4b1e045554a4193ee29046d24d19810e02143bf8d1893d3162c4f4496b939225aa1adc35b0fc938463c8885a933327244cc4dcd9b36373246bc9c911ad255670889549d1307546214d5f9d12357c5568a93009a01442ba857b0be53a265588e891d873aa47294eb190d62062754c9f714822fd2744ce6f1abe2ab455885f115261fac29085691d123aa44fb8a411d6203ac0074ebf90ea33ea758c7eb0a4215a4042808100ca018c02789f71482019c02880f10122151472687eb0a4215a404c85650fca3ac42e1867b0cfa1cd421481eb040e39ec238823f10d60cec40d4ea99cde3a242ef8a9b1abe2ab42f88a930fd614842b4806500c6290403380511cba29e40788d4d01323afc55a87e51d62170c39a88651cf621ac7544ebf8fd614842b4809900ce0144761839d075e3afc5414ec38fd614842b4809901b22ac45558ec31d8b21d467b4ec3907a0194031806700a22a1c1e381a306123afc541836d1d830f5467282f69d7f35c41b287e51d7b1cec2e14e898be2357c5568087010601340288e890be5357e6af8a92912b15cc44a4ebb810e02143a387d30fae1dfc3788ebb154d357e6af8dfc9d771d2454f4eb9873a226a75bc7711b813ad648f82f69d670c145ee492592762492757cc791b7d3aae12a873e9abf3aac3f78e6f155614842f880870106018c520806700a221b433a8e7b0af215f43b787870f022a2c53c8aa30dc6357c4e589bf134e1abc2188eb30add3aae3f78e6f155614842f88063009a290403380510be63aac3fb89cb137e269c757876f0f0e1e0455186af086239f42b785771d6703c4758c0991b913abe2f88ab11cf63ab6412884f15053aae5558ead1d562a8a756c6dd0dc62a7c54585731d153aae3f785f100ca018c3c388651cf621bc754c84f07813a9e39d83629d4b1cec1b24ea383c208ea750c063009a3a7e04f814a9d3b27dc5208da50fc93a6e19983f69d330e7417b48958fe2225274bc43b1d2b153c3578e93982e25e2627c0870102290403384570929268662789a099f71fa467d4e91810e02143a387490fa21dfc5534e6f9cde2a5a745c6db0dc63a2a744ce890ce93a3e163847693d31c2c4f44e8d8e0e2aaa745c9e915153a264398aaa93d3021c04089e89d0f1fdc742ccc90a593a0e3f785649d031c1c6884e7f8e0a1f5a73ec51b0ac9322633c81e10dee1a8a4b7c96f19120b5273dc7ef10b539e63748417198333042964e7781c20c246f083a71ceb384c17b4e7397b6259a738c2f718360bd26ebcdd7155522ee45d80609cdf208c5584e678db6399a6ebc76f0f0e375a736c0e11cd710ec2a94e6998f21fda65cccb90fed399e3ea86e31a85399640983fe9cc717dc6f04e618ede1f4a72fcc4f123533f60d1864519fa1ffa5e9cc6b05ed26464c98990909f0144026884f1ac617ba44ac51b17a5213e6b1889510962904028804d13ee17cc28e884f17ea1f9244fc7fb1559213e44a83b7150e213c1ce85f1155630b4556830b0ff62ac4543830b009a01442f98dd31386227c48d87e10a3a17c4520804f009a27dc00781490b861cec1b1839b018a226c0514d7182923722605c8671555225644a85f11482014402689f7155621b455885ef1ba61e0443287dd18160d7a4ebccb91075226e06c82f6912b013c0268895058e226a44ac04f009a225444dcd71073522566b185f100ce014402685f30bde147444a87e710ca38240a485c306ca1ce42534895809a01442f985ef0a3a2a6c1c28a8715620d9c2f8806314822ab4441830b112a029429c80cb018a29e407881a30ff6273444d88db0202038454987ef0ad12256185851d0be2171451e89f3010e021403b8a4113ee394443287d90fde1fb45498aa30ff6270c4e2889f112a246c4b989a113ae20ec4108747154e1cf43e885b50db6003c63080890146036417b85530aa20be40be843f182917c62f88aaa9cbb020c04083310b1e392a71bc1a31bc2275672f86448e631d1c350465190a61cf22f8cab11bfa38dc54985f10bea17140338063148227dc398865110a22134433886f153618c45568a870a3a16b42d78dff14f20c2c3fd89c3138a227c44a897313ae2754065882515060b1c00785511caf036405149d595622a1c027804d14fe0e6c1ba883b104220943a38aa715061cf43f0835e8e6317142f88e37152637f44ea8a871562021c0428e5d155a39843ea87d31b76) (ReplayFast.packedGroup 6 0x20c0de420580620812103c031040d080e0188202885b00842164429804210a2217c021085d3e4600f81ea83cf007c0f341e9803e07a20f2c01f03c93d060418f409ee300747b84f8f8972129a1cac02107293e36386881a9f1703845e94f8983ba095a7c3c26b05853e160d1831507a93d860b685f31ebf01741cd4f5b807e04ba79bc4a30b753cc6339866d036e167a797c4a30e793cb627984e50fa93cae3e784e70fad340e251867d0f261cf246dc8db076e3d3a610c03f0929280625184f493930c0c60748db93922d0446d8a0116b9236e46d86db151e284c37186df16c22d8c5ad82bd066a21d479c83f90fb20e241c3805f0ece352c3eb49c9939228065008b610f0e1dfc5b3882716bd284601f81309393236c5478a131e6227241c4838716ca017c36d8b61057a14343eb8759142127267988b5d1402236c36d8a53151e284c6108b6316c21b7415e8b5b07fa3cb41fc83331ebe1f841fc833307fa3d041b0829b13921cb44884c21866a3d824e4c69f0d42272421081df00bd28067988a01168230845ae8bfd1e9d33463f88cd0997f1fa465f4c2191b61b6c5478a130dc61b7c5b08b6316b60af43e783350ece0e241fc4a019e6e28041c38a8f14260e2402f8f3111b61b6c6104bf58fe2340a500cf371e62236c36d8a53151e284c1fc833317ea280261cc7330b8127265fa8f2b001d244e4e4891298433cd45b04bfd8fda2172546c7e710b929465b28a1190422d7a500cf5f1e5e2d824e3c75d0e7a12e434f49a783160d7a46dcb65103e236a4b9c7590eb6017a45bc8b700c1246e24f873c922309c412b48db96ce3cc461c8b6314222d045fe8333064e2b0457c8d73138627944b988db16b233545aa8d9d1bc210ec2fa8b5d0fda217a46dcc3916c628445a08b6717fa0ccc560832715f235cc4e6899311b6270c4f289731236271c4e4898f139626fc4d389c513b2244417e8f311eb6294c5478a1300860f2c1a28a8d14a218e45b082bd18422d5407082f705f20a240f68a011f0e0d9c16981c7047e1bf47c24f879ebe0ff43ee819510be04142fa845f0aa930863f7885f1e0218ac6104cd58fde33525fecbfd16c93e164b48b5c97fb3cc45478a1316c20af41fc8389070e017c410882316be2d5c3c0875909422ff27c1c76f0bea21827c0c28d05160bd27bfc0af06fa0b52500cf7f0bfe17ec5004f7f8c9215540cc8437140122ce025898711653df63f1835e9ef717245ab4c3996ca30e47bcc81f16cd3dde33487d69e6b1f3c26187d498733cd461c83351ed71f9c40b4f67830a0ffa7a2c0e106060be47098554942308247a282fd066a2d8c199832715f23cc422c83cb158228447a74f49836a0ff2508c345151a2844528883d1eb63d2407087fd1396270c4e689bf13ca264c4d3891b12e6236c17c82f705123d9c3f68b5d1c2a1abc220843f1ed605d45004f6b820a040401e80a71146222644480089ebf3d7c1fe4f6790be17d46f04f4994a62a3c5aa87ef1e913d6e3b7885d10c21fbc3f685f516aa2d7407087fd1386279448d897305f21ab42aa488b8096222c484494d929a0d724a3c04b083622bc4e089469e970a1414182f49e8b3cdc7a28f5115f23d6c56083031e9603843878f31151e284c1fc83ff06ce0e241c3819500be10847b58f6716c63ce440e87d90fba164434f8f4103761d741b2806f04ad3d9e3fe8cef1ecd3d9605282d49e8b3cc47a58f5b158203847b28b6306221ff44e289c3139a27644f289931222246c46d8f371e8925164e989449e8b0fe41ff8367070a06547a28af89ecb3d6c7b28f3114a62a3c50987e90e2e20742c88f3707f20ffc1c28389070e06ec03781eb040e08f27adcf371e623dd45b1803f07f20d9c1c28f5b15f13dd638b859710393d9679b8f4b1eca2b040708f3107f20ffc1b38385032a2be41818f7316c61ff44e289c3139a27644f289931222246c46d8f4585a60be47b381c71e893dce38b88169ecb3cdc01f8f3107f20d9c1c28af91eca2d8c7adc3050fee27144ec891105a6071c7ad4f658e2e3d927adcf5b04893dc6049815d01a93dbe01f81269edb00fc2cb812e9ed7091412181c703da0b4c65682f89ed303845604f67806a00fc56080e1062204127b2c59710353d8e136835c9bdb37b43fb4f619e6e0fe2500c06114020ec27afcf4106bd3cc67988f4e9ebb13f45eccbd900c13d6e38a8b608acf1f6c2b34f598e2e206a7abc3671eab071c1694e258fd638927a9c7eb10353d460f08c929e973d2c7a7cb671e9b207c5b24f4b96aa1fbc5298a8f1e623d2642e885f0c5630843c78b609e8f188c4324f4583da08ea7a1c8d302093cb628881b51e593d060bf815b03753cfe0d78f3d828e064a79dc713102d3ce638688169e6f0af45b04f358e262d82799c9bf0ede269c35b4f3190de2d82797c8790a221f52796c7670fad37b66f689c29e5704f41af4f2988421a7a793c36506ba057c5f84d1b8a9a0be23b3c7631a351d963b2805d0ecd028605089389e4b018445b8906929727444a54c3990ea2d821e2c18d032230e21e1c3c500de0f0a66ec309034637841ea8cdd12e53c8e371843b0fee37d42aa4f2188a2138c27887d09e3f0a6c12b4f1d8ff630741694f1b8bf6192478cc4cf0a9d3c5e36e87f91e2b31dc35a4f1385da0ba40b480d0986b30d4788c0210d45))) (q (q (ReplayFast.packedGroup 6 0x356a825c5cf207d41263aa804b1365411e2ba87eb102941160ea8e3b932e33d43458e3b05ad410e0fa81f117a1410627b8642a07f13ec321503d8d461a7c13d81e4a077352c28950398fee2eda81bc0b30b8e14ba81ac43b169940ce3828bb8a06313e445c502f8e0a2eea816c7050d4140ae1d78c04a0530cdc40e5027918e02e2812c4f108a1408e33c86f30fd21b3a810c31b0ff5407e60e8d1ea03b1be440b501b8e222eea807c7e9201d40666f08ad2a02f1b6c34450078b1e401a80ac8cb115d404e37c8bb8a02312d4455500f8dfe2052806c07f00f61922805c597103140266368b82952f2a5c0068940801300640048948a00f0cdc40c50058fce217a801c78717714006415883117113ffe0d2889111cd3ff62e784190a59356e0598d5a9ff73fec190831715a93fee56c831b15e93fe6187830515a929361b48a4c9fef20ac4148b169feb3fd47fb8b7b0c0a2daa7fbc5f90bfa2da27facb9716f217dc5c44ff3849e1d027f8c4e509de12527f7c39f06da0f4a7f6c47f09061f427f5c821135d3fa6066839105d5155607085549fcf0c441878ab69fcb062c0a64fe397461bac5784fe1830a06ea7efc76700be10943524fdd92e61cf27edc07309d63f663a28a4304a93f5e37d86ce9fab20944108b1e9fa700cc017856a9fa3063c07a4fcf89de115a7e6c8231f9720845c04fc9976a1d245d14fc78316052a7e2c7490d0d3f0e343895e9f832ebc3a48b9c9e23007c7884fbf95e236a45d64fbd89e61e847ddc06f0c6918ce00f801d05d918be31980710c5d3ee603680690c693ede3d687b90e793ed6412881f164d3ece2a88fb19c260be27d7c41f091d3eb60c780f69f57079c1784045810201127d4c30706122ada7d3c00b05993e9614b8255009e00327d1c0e115853e862a2816b0a7d3e7e164851f0fc93e7603380630c61298e2f885e514c53e6e4118f99904a2c5a7cbc26b0e7d3e1e4a085c917d929861648a609dc7016c0a54a75803e00741784a71806600c436c4a6d8e7a290c3b64a6b946e1a92533c1d51889298e2d685e71486017a530c0c514b70bb4175827903cd295e28e84a10b5a10a429f4a538b16293e37f881a949b0c4c525c1d505a5291e2c58a458e16206a521c73d04e21d1251fc1a3063e0f6251bc26d03c9286e67283d293df074c34449eb8dc23b8a007ca2f001d276650b89d893a7284c4e949d1941627424e0ca37138126fe51989be937328ec4dc49af945626ba4c9ca0f1325261e501898692ff27ec4bf497b944e25ea4afca2312bd256e4ff895a929f281c4a749419436250203ac9f700e924fe4fa893e805b006c016402393da008a497c011125d07ae00f81ea93cb0a3c7c3404580360112020c01b0081010e00d8042807701e401d403980f200e201ec079007900ee012803a8073009401c403d804a00f203ac9ef00e900360068074801f29ac00749d994ae003a4e9ca53001d2746526800e938329c400749bf94da003a4dcca75001d26be533800e9327293c0074987948e003a4bfca43001d25ee531800e92bf2984007495b948a003a4a7ca4b001d250652d800e927f28fc007406b80d6003a034c069001d00ce019800e806300c4007402d805a003a011c023001d24be4f5800e80db01b4007402f805e003a025c92f00950026497800891ef24bc47b48a9925e22a2030c98700c122c64dc88b0912326e4448493d9372253a486c9b91219229e4dc88a6911b270444648cb9382232a452c9c1114924ee4e989ae924f274c4ad48f393a623ca464c9d3119124164e8890491d3276447448c393b2230a477c9d9124d22f64f288bc91db27944bf48bf927622fa047c93b011d237649d88dc918b264c46248b5932622d2475c99312f510164df8404838b26fc0e244df92be137a202c93f080923a649e8404918b250420241c591da0712461c8eb038922fe47781c4917b23a40e2408f918a023a45ac8c3011d018645f8060916322f4030404b916a012a457c8af00952246458804a80132244004488d911a00227c5c3111f15387e3768e1e9aa71b7c6a94c1b804e306a60ac02918293c860198f208143027c0504e1b863a386a6b8c5251ae1271e33d89c69d9b162c7664d41810a35027bac3391ee932ee3f68cba997b1c3465e4f6d86723db2619c6e11c7128961828a2481cf009c07344478cfa30ca155c07d0555069603d81a4834f01ec0d340b9802a02e20ecc01703b1076e00b81da83fb00a40fe44438056110a222c02b088d107601584448033006420e441b8032106a01dc013007500e6009803889ff01fc27f44fd80fe13f201ec013007902de00a80b69f2b1c2c71241eb84da07aa1e2c7eb07893e4e1958c929f0f02147c34f51864e3d42787c0871e1d34663788d189a9300846a44d478042351a6a6c02f1a9931463f88c5088af00cc22b44518066114222ac03308a9114e0198452885700842154045805a011228cc0870a31144e04385128a2f021c28b4515810e1452067c01d019d034e00e80d281a3007406840d5803a0352160c08505810afe04282be858b021416241b9810606e20dfc083037d010601680408383020c0e04043805a010a0ddc083037530be0198c2e81e300bc07840f5805e03d2079c02f01e50806018820081ef00bc07b44278042109a06bc01d01ad0b0e04282c2837b) (ReplayFast.packedGroup 6 0xd44509165099a45fc22b8b972167144424a490b97820bf43f487eb16f245b4203911d066a2cfc19c8ad301c20dd43ed880b175a03fc05782d5121e2f6c8a78cf5126628740eb8209156628e43a7890b09ae155e7368b5289af0bf43f487eb16f245b4203911d0412116401e84d585fa1fa43f58b7922da101c88e8335167e0ce456980e106ea42cc16a44058a2219da057c1d7039e03841ba8ab314e628e405280b3015e029c5b3854309aa277c49189a90d1a453c17b874f0d060e9445788ad111a2f3c21f86af09ae137420289790aad13560708ab314e628e426a868d13b6266448f868705f21aac8be518190462e228bfc5fb0aa945f64758d9c8d1b171441d44d591d61d243a7804b115e2574446843f0aae231426a8823093503fe5bc80e117822cfc1ba8209175a101c17e8ab314e628e41698915121e245c67a8c1117b6287467689330d1a1a2c17c914f05ee1d443a786df0d5607e41d2890b007a03fc45688ab179e45f40538885080a13542ab517d85fa040a07fc0af033a03fa485c37511462294456890b033a45c615583d8a23b2eb45598a7315e207dc0ea86e1217a26544cf8c4117b6240c7df86b105f2085c21d84411f020394070911ca2db0b3c3f48bad101220143ec82fd178245b419c833715e22cfc0fb917106ea0b4c48a8cc7182e40f45d189eb0dc21d1c10a86b117760a943b787cea2f7057c1cd517381c22b4a8b8c1c703aa45c2600cc01123945c63518ba2a2db1f6c4058ad322da1fac5bc80e10fd22eb440482fd178245c48b95179967e0e7c59351778fba0d7c8bac36504de0e6a8b9c8090fb20bf416b82d5038e0dd43518b3f17460cd40ea8af0a2e3243c48b8a1d19da154c0818431087600d42498b52a2df0d7c1378364a2db0294059854516cd24466698363053224428b5c1e10d41458e0ea9162a2d31f9404a8032a2cf0de40ce83d8a2cb0bdc8a783a5116d458e4cc8688a2c3147489585df21b616f452bca570b81457e0c281b8a2bb209452e8b18a2b72a6c0068bec97c3073c5f050578cfa415a649c329192545663f7862b0f3621928abc5d11c0145560c380f0a2a713648a8c17d179d453e17b828905f145362198552a297029c16a514988162f8a665c5430a8a05b46654c3b9fd230ea7ecc7e11fb1451e37587f8a0bb0c6c82e51458efe1b428a1c01d004215228a0c56b09de114a89fc07f00f211ac5445105880e441289ec2bb07f944ee15d87d2a27302cc6b98c1d983a0b5289bc551226b37d43fd4731838e1cc2899c0ad111944c6082912f91ba25f26abc3151aad44b62388428a25714742ef8542a25325a4507488f8fd2223a30dc61b0c2e41a2893c1d5042d449604180871abe19ca10dc21b03aa2a72891c41308c544868908083010e17c433b51218106021c33a511f8056009c2a9511d916e228401d511b8096259288cc7e90df2206a88bc31f222b068c1eb511383e21ac2888c4b90851443e86d854682ef1bd40bb4e499c92192a886c8a5115d442e19e8130a21310cc2a751078342055c3225105814a151a881c51b0ae614fa5f2c1c717c944062bb8542a1ff165c52250fd8d421a943858426a1f70c646ab4bcd979a0b5287cc51b0a3a3fd287bc4230a89420e18a9082a1eb160c7a950f381b21542527c597149d294e3f48a52a1e3162c85750ef9dda436c6a750ed90ea2ee286fd0df0b7543ae3ab869ea1d3232c05c50e7946e1d0a872c3691f09438e01b8466a1c3062c05150df83161702473c1a51162239a86ec649095a191286dc15d0126033a86cc1d51741435e27c843708d143563a889eea1a7030c0b750d1895e22e2867c6e5219b07dc5ef87f8a19712dc28950c986da431e0d183d4a18b104c23550c394fe00344c34f7b8ba23dea0bbc6791a2104d628d8544811b05dc0468134a183036472c50bf82fa17ec5e750bd8dc21a2a64ccc9905a940fe2ea903ea177022c2a850b989f21922000c0150026000408150b78942144a85ac4230d4d42ce48b8ced020542c633e86d0a15f108c29f50ad83922f8a7b2cf650a8542ae0ba8644a15342441a28fb4a14f02b429750a590321c2c2cd50a389b6153a850c74f17c5425e45b9097179d427e3f486d8a13b22dc5e790531c0214b420c8411115602ac444509b8df62fd284cc4171d0d02a645b8bcf20a6380405880a9212f22ac2068888a12b17f42a850938cf219ec5c68771171d42464158bc0a11f414c6b5508d8e222ee2845c91719da324448a8953016600dc20b8c0d1a6e19042355089916e2f3c45d888d1156414c2065087816a02b445588af110a22940f890858076085a841c36920dd41ce2cb9072a10325bc297420d841a1ad210dc07900fa086a83fc2870516085283ec7fb138a321c45b88bb179e22ac829840d111a41ee0568e00881b10342964deb9bd6049a83cc4170d1d403e2bf900ea0ef1c145175075882e14ca839c70b102941c650b89fb20a30cdc3f59050a0df02cc7c28cf999f20b52836c19b07a9243609a88e1121a0aaa835c0b505a941a60068030a0bf19e43ab905ea0cf1d5c5dc50658cf61d7c3525063806e11aa830c67920bf1bc4350505d83aa1bac626cc4d05a5416e05c88cb117541662758f8ea0af1dfc36750558e0a2e42829c5d30b9e22b2828c583103132b66568a4ca09f320c16b504d8632)) (q (ReplayFast.packedGroup 6 0x45542b451cb8fc23c4451183512312284c507841703aa34f434551bb86a2462450987dd016627ec2c1919fa33e205269bc7e11e22288c1a8918914261f740058d37016627ec2c1881b066e0ce4505895b23330dd45254d378fc23c44511801b0016007c16a82d706ea07544e889ff066a091415e800e86a31f740058a1706a227048e691d1142646644c391cb12fe02cc8eb8a23145e21cc69b8815102e1644507841709aa14c41ba897113a2246419a91bb05ad34de059800b0df21c44389897b141e256c0ea8d3705ad475e0059199130e0d448e88a13239625fc0598a17239a1f84010801f0d461c2c379870d141e25ec4ad8037087603846ce912f020534de21d80370db602cc48a890f122e254c50e8c9119da11a46b0852f1a6e13dc2fa85c5032a474e339880d0cdd472e0059199130e0d448e88a13239a27043ee859523960cdc505837523a6475640a800f0e0a46a451151d3801647241a851cb86a2165400587dd239547463f185871df1473e41289c0a333002c8cc89c0a39b002c1a887dd00aa014c17e91cd14060b1c53a839710ee33dc2ca897f061a27fc784800ea39b0bf400583510fba0c0c4fd8595239720648e4c873001d46ae8d58a229bcb02cc6f28de0a38f0e7460751c5905a28aa8e1c829128147060f68f44a37f068c6b591bd988e19128ddc1d512b546b68c8899286a3002c1a889c09da71bfc228435186a2287c50b805300ae002c2f78ed30bea17f451d800f10ce46b28dcc821135e46de636800ea35f1f748c6c3b710d6217a769ca1706a2014c02b85ef0fc617cc77c858b0016163c4bf91af141e463451187dd0036007c769897b08761b7c8db876f103e20946b08a3b129e25e44be82c7182e24944c386b5060603840f681f705ee27fc1ce8241102221728dbc6df08761abc4d488eb0aa93b4e8d887dd0fc61f84029800b236a1b3c22880710c4e13a44328ed30b8546d600591b38f0e003a8d7d18d0016204c40691a70016468438e91af2363207c51d51af8fba015402991ad0c4e18a403a878f1e0221741dc839714ea3e9a8d6c7dd0fc6015c6168c6d10be1e3c3c684a700ea06242e151ab8e0a003a8d3c6f9001d4686389800ea31b1f84010801f20ee1a8a1a8c7e31dbe284c00589c1143e174450b87e10042007c1a88a0b234246344fd91a7130e0bfc1ba8a2f2356288c38286a2a3571f7400591a9102e205419c859712b6283c0ea841705a6322e645852ca353002c389871112b6387c50751a780aa014c1638331072e29d28d2c419234710445f1518d8ba2002c07081a3231a25c46b588252315468600589c1233f002c40f8a3b10ce003a1a8c00b06a2467643a800e86a3002c4e083512332280a8cdc82b147546661639197904a281a1a8ca1f0fc63b7c509800b1382465c2e88a170fba0b3c16683510692207c51d885f233217d419b8df112fd46663f18edf1426285c3ee801d0036015c005885f10ba17d47d684f31be227ec09381ab00ea18c43cc8dc6a32f174450b87dd003a006c0059197130e0b3440f8a3b076e217c42e85f51f5a13cc6f889fb066e049c1fc81ab052a01d28cbc32b14e94656163882b140d464e3f181bd02fe45f42de51918e22003a8c7c4eb0b814636184800b11ba249408082f701660e7c8c5ca03058e253a8c4c7e30aea3be28c3c92311d637828c2c1c10372195c8c1c18310bd45f60c281bc86ef1d441bb883aa2f7075c344516d8ebe1d7402f4f6586623a4e06582ea9ce7016c02c876a92ab0d9c177490b8aa6155e74986b487a307dc070843b0dce00dc6ce897912fa331c46e8925043204141e882fa84271c4424b40ff887e11045e840afa2da101c3f48bad0fd62de440487d905fa2f040578ba301fe1d1c350890b15a603842ab833504262bc45a981f708460be45b3891d0166321c298455795a6071c20382fd167e0dd426a82d316ce243c2118a1d0aad242e3ec80af1746202407f87470d42071c5e082cf0fd22eb43ee82fd06720cdc5788a37167e07dc1ba82d3121e2f6c17a839d073e2c9c1b2835d04f245ea07fc0ff17751a360a085c081ff2f048b684070fd22eb43f58b79100a202c3ed82fd01fe2d4c21d8213167e242c19c8af103ee1b9c35a89a31352321c3468c6511d62d9c29684630a9e17142e884f70bea19b45cb490b86ea10ec56980e109aa2d9c34689750aa51a361ba8cb719ea1a347b242138fd62de43f48bad087645b420382fd066e0cd45698af101c207dc373803705f2255423340ff815e2e8c8b684070fd22eb43f58b7905fa108c5b380ff167e0cdc19a8ad315e2038405981f705f239cc29840ff8fd62de48b680af1746108c5b384211782101c16787e9175a2024402880b0fba1f6417e8ab514760dd426a8ad306722bc40fb80ff014a02d48be81c7146e0b4c48a890f1216331c5ed825b05520be417a805f042603641ce839f006a2c9c094815b06c945f63508757223b20845da490b956629cc51c890f122e2f6c50e8c9105f20bd407283a30a5a17142ec85d1115a2e5c5e78511088219b42fa854e89af1d5c3e640ff85fa03fa26ac0b301ff25bc29840af978245b420387e9175a1fac5bc880910161f6c17e8ab314e6447419a8339167e2b4c1ba80e101fe02bc16a8915121e30445ed8a1d05f22eec48586870dbe1aac5a984d509ae) (ReplayFast.packedGroup 6 0xd444e28cb721162094428894f104620841df8357077a25044d785c3094601d21a8c00b06a226fc21a886f14160c2c347508b886a21b450f800b1382422c4378a0b0fba1f84412894f104620841638941135e261c3c0837510ca20ec31486270e8e01d4850c2530e7d422e3f18edf801617142e88edf13a510d68e58a3b0016270421a87dd10ba216c0c88fa70c4e01d478091969f4f002c788c9c11d33208c4a0464d874e0bd221ac00b0c9a1dbc21a82fd00160d444df87dd0fc61f844fa89ed0042004400f87870f1e1e343c0897b00ea28ac0b88f110d4a288c36e87f91396270c60b8bdb0d621abc2188e9910be0e740c6856f1c2a07ec17b8a1701c603fa74cc00b1d313c463c08a2b00161e1c4bd8351137e1dbc3f0801b003e1d1c3d287ab1e22288c36e87fd138a272c4cb8c170d121ac40f6823f12b60754417918a9d8314ac16b4deb8dd6474253ac77f21351a3e00583510ff626fa21ac00b086a19368e48a3a886b1a3c3ee8fa71d8246543478fa714ea282c010801d0fc6002c21a89d30a8e171477c8351137e261c3ee805300361e3442d85f50c9a18ac50f917d142e347c6ff89c31bd627ea7d3c00b0fba217442f878f0f1a1e0403a8a2b1d3318a44168940886b1a3c3ee8e99239628ec21a8a7510ba217c3c7878d0f563d9c03a4a75876e3e9a21ad1d70fc2008400f86a514463a64005868f130e0d444df89c1060a422c0058351137e27d44f6801b0022007c3fe89c51396265c67a8c1705a60b540ea81cf03ae02b405a89ff057a29d438a86fd0476283c4bd81ed082e1ad434384352141475e8e58a3b1d32002c34789870fba0d9c4e0836f129e0edc780885d10be0fec3c6818500e9474618d8dcea397002c8e4c81f138129d600d801f14e9422e0058351137e1f8400d801f0db63c4451186eb211546a628884969d33002c347898714163a648cfc3751381466e3758dcf83aa373c3fc519580ea3c047d351838c3e01d2760c3bf1f4d3a66005868f130e282c1a889bf062e3a6489c897e9d33002c34789871416465451d8351137e0c5c3ee8053003a006c7608e9913b215f48cd812722fa460c0de519b8fba1574076919d10b53a667608a0b00160d444df87dd00a6007400d87fb1386273c5ed8a1d113a466c09380d90aa217d474c885ea3371f740ca83d5073a217c32b917c9d83282c0058053003a006c098812d030206f407b8cd5073a3b028cac00b06a226fc18b913913f6002c1a889bf003a006c1d387fb1386273c5ed889d05ee0f548c4c0d9032a049a760c01d003604c4096819501b23b02347c68f232a28ea845c9ff14eb0af412248998eae1a92347d18900160d444df8a7506ce1f74029801d00361a3c44c862b0c3218b450f80750f1e21741dc8a0b22fa0c2c8cd89fb024e1574845519b80160d444df8e7583460f5449a8ce31c2d2266347918900160d444df87dd0fc61f8400d801f10be216c3b787870f1e1e344bd820700ea0eec0c68a0b0ad215bc185843108a611ec78882411446256c36e88988d1f0b1c50387dd1cea1a3c42d4e75942e462453a87dd00a6007400d800b1f5a39d48cd89fb025a049c32b917d07ba21748cec78f0f1a01d28cdc00b06a23e2c4df4e758bea285c0058351137e007400d8185024e25fc6f080e1062239d28c4c2c7140e1f741ce83af14762174347c781105e28aa1a8c7dd06a21a3c50182c7140e466c53a919d233e46241ce83af1476217442f878f0f1a18b403a519f80aa014c43a8396a31346748cd868f14060d448c48a130fba002c40b88191dee3c2436d87050df2160c507895b144625ec4bf830d2351466e005800f06a2467c2bf8a0f2312284c3f088131e22288c20b800b0d1e280c197895b066225fc01b857b1a7a20441638a070656282c1cf82fd0fba015402b8e61144e3344289919b0faa1b4414882bea3371e1c8cd51ad8d9e46ae36a878b0401467e3478a03058e281c1958a0b073e002c197895b066225fc17e83512312284c8cf86db101e28bc77b87050df2283c511897b235300dc20b8e6183ee0bd448e8921132e331c4a98c170d0e086423586b10e8e0a9427b8e60a33f1f7440a868f14060b1c005919d10ce3ed44e0519d8016003a845c053003a006c098812d01da06f283bc1d521160b5a838c241048a0a44161468f80161a3c4e0504f8672206269bc1f704291a3e0058d37235a46ac8cf8d3706a246245098053003a006c005907714461a3c407904f143e17448e580b313f604c40968181233a06f2827c00b23911a3e1a89189142641dc51184172356467c69b86db0a961f74005881923520dd44e89071066a02cc4ad91cb03aa20e4827868ea3530d448c48a1320ee288c8cf8d37001646a40075077a0ee34da8e6c07108a546ae8cf8d3706a24624509800b0afe160c2bd8a0f12fe287c05985d12356472e00584170a6625c448c82d703aa472a8cfd1cd05fa1f74005881905fe467a8e6cd3706a2002c2c1897f0632472e8d089fe9a6f0d443ee800b1a6e0bf440d88170b0625fc18a919fa33a274269bc3510fba34dc2bf919ea37707543708c429a6f1f847888a2306a2462450987dd141e105c69b8915122e304464891bb239627fc8e6881b0af614cc2e88a1ea39b0d448c48a130fba1f8c00583390a6617142e585d11282287c30785bd0af6)))) (q (q (q (ReplayFast.packedGroup 6 0x6c005812d026245360c080f6a1a31c0440d44d5a1a2287c90685c50016029c50582ff09aa26fc4e0921713a6486450b80e106ea27d44f680111ae627144e18cf517b628748a582d305ee453c17c81c32286154c6f0858522a6283c8a68888a433008400e85710a361502906c00b014e282c17f84d5137e483450980b31c01485e1ba9138a41b434450f800b0042007490689410a3a177c2a3521187360d7a906c00b10462702868c00b1382002c26a89bf014e282c6b989cf113a27344c889c519ea32dc0d1863905fe0dd47bf82d31f0a365c1d183a50762068c4fa89ed002237fc41d864b09a2434226ac0a714160bfc00584d5143e27049069215074e274c9088a3aa42b0dd405985d1210148460538a0b241a0e941d1800b13820dd426a8a1f03460bfc9058fa70b16285c5079211131e0ec432288210bea484e4d78c6d145d0ec650f800b076142e62fd90b8a42303844fa89ed0022244c48f897722960b4c17c914d0386222485f8bcf086e1552906c0a71416002c4e0837509aa287c0d182ff20de0f544e989351f4e247c6078a169b43095c4b7c781001d13569068a1701c2029c50582ff001627041ba896f0b0e16445098a0f0166135416a890f122e28746768da092df029c505800b13820dd417f801d242217144b789d322563a624b7c0b312de35aa908c0a714160dd49068a1701c20bfc010801d0a92284c0598de505aa17d4487891717b633b417b8101074e065451d88690ce1483e40c88150e1a0cea906c57b1dbe284c00589c10af61fac9068869236148360538a0b06ea475617f800b23a941de0599076a417014c010801d00ae15148a1851d0bdd48260818da305f13d160fb843b1e89481e35187d91029481643a87111039480e0ea86ed187d480610086d0a3ff080436c51fda39628ea8fbc1d111593e1e378800e8bdb008400f86db0dca17b21d8c3b11f0d47c63fd91eb9bea154a053d1eb014e46c28f6c021003e1c2435351eb801627028d4c51d0a8d0e061c09197912224aa8c3c02100361b6c8d48d3c8c0b18148c34fa78aea3b7e28d8ef8925b1f6c40c43b18016174476f851d13a5029e00589c1232e002c8f6800b014e47c449689bf10ba3e9c314862700ea0a0400587ef142e1fb44bd83ad23d61ff44e189cb182e17d441e83b123ed47ee49282f8925b1f9c435885c876328741e589f513da00442a8854f01ca038c22080ff1162018470a892d13760ec4417877ca3f31b5c51351f78bea27d44f6801100161fb43f783ad12f6285c3fe89c317b6287417a82f703f607e407280e301fe153a8f8c0a7001647c44e051f587c619c28f9c7db10b547c68f98861232f0edc8cb51e99ac225ea855c5ff215547760728550916b0d7439f83670e8e20ea053d1e7014e22d28dad1290ff922d6501800b23d226fc1dd88b5142e47cc8da885f0bea0d4400e800b003e47ac176832912fe378c3fd51b586a20074005801f0fda47ac176897b064e0ca44ad897f0ff607dc070912993862f6c17c48b58776002c45a4e1b912224ac1bf40a78016479c1dd80a713b222d63f7862d23e1029e00591e723d226fc037801b003e22d405386db145e1e1c4bd82070dca27fc15e823e8bdb34e451343ad80161f643f691f912f5029e00591e9137e152c18283bb02e21dbc4fa89ed00a6004402b87fd138a272c4e18c87182e2f6c50e80a7142644a48f991b50b8a17b470d90a70c5227ec42f81ab0fda25ec70a83ad23f6064a1d6ce15035605c44fa89ed003a006c008800b030e051c0938a070666256c0fb86b705ea0eb407f51b5801627040058825129e47dc31481470b7944a61dd800b0fb6149c31491f0814f002c8f489bf060a1ff44e18a1d143e05c43b7801d003644a428e89410bee37842a889fb01b206ac09480a723e944a63b78ef9014e46d451340a7801626fc18287fd1396305c70a80a713f6163489440a7939a33b44e18a1d17b6002c4df854b143e0c144fa89ed002203e40708de10b42453c17c85530bf611640fb80ff116e029c450803d020522d68f3800b23d226fc18283bb0ede21c430f885f0fb21f6c3f6897b23f21ff44e18a1d116a274c77c85890b0a25fc7368a0e916b0c143fe89cb182e38544e18a1d17b627340d7854b02e227d44f68011001647f48ee897f01e603840598193229e154c09988b501fd477600e801b0b26283c21d85530d6e03640fb91dd024d47f618287fd138628745ed89c5190e27d44f6801d0036004433885c51c36429c4fd812923f703648a780ff0aa547e6010801f0db61b743518a22a3ef002c74c51f3801647b28f4c3bb00161f9c435885f0bea18b40c78185142e47cc4bf8de112f225f460b892501c221ac3b7801b0016007c8f4898706060be40f691f713fe32fc19a824112f61b6c38b9128a3ef002c0fb91f5a366289a8f9c01d00360cdc09351e986a2007400f91e8a3e3217c8f6c86f001d479e8f691e6a3df20844e051ed80161e3c00751eb86a20bf41828633140547a619582eca3cf01d4005878d001d47962dd8f86a3c715dc078435180160d4400751e1852a0b028efc5f510c9477619989fea3b712ac256852ca3b3475c1ea815302a214ba8ebc15902aa14ba8cac5810ad1462e3b78844a1170d3c12a468f8c26217a21ac79d00e90d4600589c1236210d43f1800b1382) (ReplayFast.packedGroup 6 0xf3e0d083cf01720b52023c8c90a52002c02380b9233e0b52023c04706e645c24fbc2cf014e082419e800b0afa253c453839d03a213544fd835100aa014c00e801b13ee03640938ce1837a281e0bf921093ef002c453839d01ce285c0e889bf014e282c17f87fb138628745ed82f903ee289c3f685510bea217c43287871105229e0e88a1f001626fc0538a0b05fe1fec4e7889d13862f6c26a89fb059e014c00e801b05ee036446788a704120cf409388d1832a06f40c1817f11a1233e1b981a119bd229e0538a0b0a52002c8cf80e7142e029c50582ff03a2287c3fd89c317b60bdc07182f520d6273c44e89cb12a6271467a84d513ea27b416a83d304223d2c05c88c7119a22dc453803921ad15f600591ce888b07dc5138d391c3e288a073c00b13ee002c26a89fb0afa160c0538a0b03a2287c222840d142601bc167805500a6233c0c4818b02fe051c4a085c701ce0e9c51d87ef10be21941cd835100aa0d7412b88f38f02220a073c00b09aa27ec2be8583137e029c0e8844501da10345098a0b05fe287c83d82cf003a006c093833d04121fec4e28cf51a76273c44e89cd1322270c5ed89cb12a6321c2c08a0f02e2152c17b80e705e9233e0538a0b05fe13544fd81d1088a03b42068a13001615f42c189bf143e1fec4e28cf51a76273c44e89cd1322270c5ed89cb12a6321c2c08a0f02e2152c167801d0036233c1ce8191077e060c17b82f51476049c19e88290412250429085bd0b8a41ec073c8f306e2039a467c2cf014e0d4402a8053242115f622284d513f603b400d801d0252060c02980a703a245f42be88cf14762194005817f00de24f44fbd1cf140d24f61a88055001636841b248d1814e282c17f835100160f546c38367242d233e05384d513f6074422280ed0016014c00d801d025245f42be91430ad115f626a89fb088a03b4053801b003a04a40bf8183032a282c17f835100161fbc3f58a3b137e0e9c41587fb129e273c1af889d19c104d62bb8134888b002c22289c088cb1bf43684445a362002c2be8623128218ac03a80531fca0d44418894f095a4712209d10d007110362bb8ede81cf27d44f6801101ce233c4689053115a229c49e84fb2096104c2068039111211940fc84d9088923ce0e88a1f014e282c17f83d503360f4c2a584d513f60b3c00e801b0016036409481270b0616042bb833d137e283c50982090ff641ec4e289c301ce33d45ed88cf05a60bd4479825f0386084484c81da8afb1fbc05381d100a606f42a58a1f09aa27ec50582ff059e27d402a8011001627041cd83750afa27dc2c185810aee26fc5078a13179217444e289c3139e41ec6438cb719ea2f6c44e883b05a634ec17b83d504ce066c29680e7082622b446749f7814e282c26a89fb05fe007400d800b025203644fb8bd3137d27de00591b8886b1e6c21a457d814e282c1a8805500160e741cf894f06ba487443241d1801607444ec91cb147618643f789c109aa27ec2be89f71046250429089011d0603b48ea8e7b185e33528eac00b238721b400751438a42470a47dc8fb03f9431615083c691cb0a6c03a452786a2014c005861d0c3e184c7f28075128220b441889af129e12b612983bd06c9074600581d1138110ce3098fe483a3029c505837503a2472c51d88690fce13544fd85952286475450941d1a286284c31c84d513f6029c50582ff001626fc2938593141e12b43fe89c51386273c67a8bdb113a34ec83581d107463d2c1eb81a711c623944528432a0d70bfc1d280e505ed07460538a0b05fe450c509800b137e13544fd85270b2612b43fe89c519ea34ec4e18a1d1396254c50789f513da41ac4518bcf086e153c2a984d101c6118c2348413081200e40e890ada33e0b4a0e8c9f513da00440e890aca0d7029c50582ff2286284c00589bf09aa27ec2938593095a1ff44e28cf51a76270c50e89cb12a6283c4fa89ed002210cc45088a5116e10dc2a7855309a2038c2318413081222bc4448371039a0b4a69dc37320d510ce3fe89c5190e002c8cf8432895b283c010801f0db61ba43718d3a88671ff44e289cb19ea254c16a82d3015a27d44f68011086622240e481cd00724312219c9f500221024219852d08c6119c25691f70071084615281ed0036007c36d8211047e27fa66fc7fb19be0f528a9c4370a9d431645691db2189149e8a1800b137e152c26a89fb014e282c17f801d0036454c3ed8527244228ec1d3920ca4430b3c0538a0b06a20154029800b0c2648841ce839f10ca253c1cd835f06ba051c90e522189aa27ec0538a0b05fe007400d800b241b1fec4e189cf17b6227417b80d9025206548cf83d4a2a70b3c05384d513f6152c8a9833d001648344df521f9bea3582906c2092419361e17f839f1b0d487614d80750f2e095a906c0a714160bfc3fd89cf113a270c50e8bdb1396305c4e28cf509aa27ec16789f513da0154029801d0036002c4e0839b06ea0b4c90c8129032a0f541ec8d97074e0e8c1d28a3b241a1fb41d6897b18c2486e45b8907055548662a580a714160bfc1a8800b01b203dc0c382f7031a0e7c90bc35f129d483626a89fb014e282c17f835100aa014c0058195035a0f541ce839f074e253c51d835f06ba0534309886510be0a6c33282571e6e01d28a1c4d513f6002c2c489c12286177c74c5153803a)) (q (ReplayFast.packedGroup 6 0x7440108d390f0e288c2938a1701c215f44538a1f0b0e16445098a0f1a7a105c46882fb03da1b5c228861d10b5234601b891d1242248c643895319da23ac2969063020a15442e284f7116b06546bb48a783a2023c1a8801d003e000c50182ed0a4e285c005833112fe0384408857d1d6a18ce49a82ef06ce029c8638a0a8afb0e7465d45278016000c5018351003a007c176833112fe0bbc1b3808f102207440538a0b0af6287c4e081a3083a32ec1ce83d489ab219c67d443d92fe038417d408f8006280c0538a0b06a2014c00e80570016007c047839d073e0e9c4a78a3b087a0bbc4e0920b0be60ec4222843d0006280c00580a71416023c1a8801d003e27041d88a1f05da0e9c51d839d03a2276c4ef8ce313221fec51987e7066225fc0d18645145e17d4433885e888b0d9c1a8800b107620844118747145e26bc4a08781088a18a43138075095a094c2dc8740888b21943ec87db116a0d4c2de443d814e282c04783a71476002c8e1800b011e029c50583a714760e744e0852710c220844b789ae811f074404744358c3a460a0e8c00314060d4417e8632811f000c50180a714160d4400e800b003e074448e8921123e24944cb8c87182e24d44e787fb14660bb4177832f06620d9c4ad897f07aa0f4c15382a9032e068c0ce8a2f143e023c439918719f625ec21e8a230d6a111421a89d2888b27d44f680110d6a1ac426d8bcf115a106434384b50a5910f6010801f0e0a481a21ac00b19f625ec7d38ef9142e1f6c21d88150e22264a0e8c00b03a224d46718435137e000c5018351003a002c00f82ed087a27ec196895b0ff21bac2f68a22887b029c70b8a0a886b074417a82f701b2000c50180a714160d4400e800b003e0bb4197833112b625fc0fb80e1144e27643f4843512023c4221ac00b143e068c4e0841d943e24dc4c8800b0762191440f88210bea484c51d41d185ea000c50180a714160d4400e800b003e0744519808f05da0bbc50f833106ce431c4bf41fd8832405405b41d185ee0bd406c80031406029c5058351003a006c005801f05de0d9c1ea83d3032a084409487ff12fe271407080fb0346321c4ec8edf1426270450f800b13b2039c4a089010fde46c2073c5cb0a5d023e0018a0306a20074005801f05da0cbc4ad81f7144e28bc023c87319f5000e8fe80e7142e074426a89fb059e029c00e801b001615f44a780030fce011c047892311d607f41de83bf00ea03dc09481270b2e0ce44088813141e08048f3885b0bea13bc6b091f883fb07f405382cf03a2002c2be894f0006011c26a89fb003a006c21a8129083a049a21ac1fd00de000c3f3800b0afa253c0738fad030e24f4432441d8fce0d4402a80531022217c0c5921083fb023c49188eb014e0b3c0e8800b0afa253c00180470fce039c50b84d513f6007400d80f70252049c2cb8811141e2a3442f84350bea47a2047c0a7059e0744005857d129e000c02387e709aa27ec50582ff06a2007400d808f0252049c2c785971022204c19c8a13141e256c20e89c106ea07f4546885f06be0d74279818b11c907f6010801f03f9107605382cf00aa014c1cd41fd873a111417a408f81ce285c16780a7011d011e1a8805500a606f40c18a068007002c2be894f03a213544fd80a714160bfc167835100aa014c00e801b137e1fec4e189cf17b622740018047073a07f4670812883fb002c0538a0b137e039c50b82ff0ff6270c5ed82cf011f0154029839b2431011e0e884d513f6029c50582ff00a6007400d82f701b22344094400381ce285c0e88a1f001626fc0538a0b05fe1fec4e68991138628745ed84d513f60b3c0018a13008e082419e81fd011e0e8c0f982f4811f029c50582ff01ce285c0e88a1f0ff6271467a8ed71a76270c5ed906b139a2644643800b0afa253c4fa89ed00222f3c83e9053115a07bc8ed82f505f2023c32141fd803a006c2fd8f1b23121542023c00b137e029c50582ff0ff6273c44e89c317b6011c1d18f4b233e0f4a023c9ff014e282c17f80e7142e074450f800b137e1fec4e28cf50006284c69d89c317b641ac4e7889d008e0bdc17a80e3079e07f40e190ac83fb1fec4e18a1d13ea27b4008907d0bf6153c07f843d11f207f21e7c37105a604de12f83d2808f039c0e880030b3211640538a0b05fe285c50f800b137e1fec50989c317b641ac4e68991143a15f44a789f513da004402380e305e6023c2a78431026e25ec07f8441179e24ec50f800b137e282c3fd89c519ea32dc64389c106ea174441082d3107614b40e781cd09661d4a09bca1f0042006c0058703092213dc32185d11381023e1ce87fb1396305c1a88055001617d42fb854d1282023c51387ed10ca10d43ce8791028e095c1b2408f8d721ad43b783ad10c9011e0538a0b05fe039c50b81d1143e1fec4e28cf51a76270c5ed906b139e227450e8c8713ea27b400882f90aa2154c2fb90bf0bf6237c45d813718ae011c047852d0806305420e408f93ea004431e905306e2365c1694047815a023a001c0a71416039c50b81d1143e002c4df82ff0ff6270c5ed906b143a13544fd89f513da163450788a7074627dc023800301c60be42a885530bf610ec47d88ba808f1fec4e7889d139a26444e18a1d138a33d44fa89ed008e42fc8a98bce808f14a44fa89ed11920f3c85c8f25008d) (ReplayFast.packedGroup 6 0x2fc60018c2a97c3000c61b4a3b80062fe202fc00300bd28ce0018bf0945f02cc0d18289020e423c451803c9457021c0418de8944f05b40b083609447131c2144a1f8b1a033a50bc58d0251284e25c84a4941f09bc8454a0b84ea0b0a503c3231ce9280e0af814a93ff09b412a49fb82c60ff24fbc167037527d61828c4c93db0c9c75144d189a245424aac67d0fda1b624a0c2eb05de0cbc0f3493d8bfa190a49dc375107523ee20c841117c12396001803100661b6c36e88e491f306e433948e592f6234633e877f0da522964528899116a234226cc55309b2154244cc68913de2262468d043179e085413188ac916b07d483f86b0914f154445a8100914b074c44cc1cb17c51ea6383800e8c83075416b4633839e0b5a2f6c0e10201149e38882d889ff3324298435181660d42222c713103910f633e8795214110d63c8885c881b0dec78e43b18f5219ca1a8c417191e480a16cc59110290a261b881d705b10a0e21d82118bee153a107c6250ad1082e229856e83a31b8421d841721c5069e3c0885c833b1c54007419789ee124207ec1a30201029e4198e86811f161c434881880eb17dc2a8405589e22182029c4170077174429640218b76007e279873c803b1e5c3138864803721943d6885e80170a24005401183860b4a005c28307a5000e0058a2f0006288c00889ff23da1d5c03a89c08023002c008897b0006288c0298055137e07442f690cc8023000c5118a2f0042007c3788d388007002c02a89bf145e014c0e880031406029c505801b003e1fec4e189cf17b622741d883d307aa0a9407e89930422285c0088715033a09140f6832d087900460538a0b03a2014c0058055137e023c3fd89cf113a0ec41ea80fd1326084450b89c317b6083c1e981a704c627344c88a1d138a321c4fa89ed0022256c00e82a71426082c0cb89fb0b26287c0cd803b117622bc2fd84af096a190a01dc00b00aa26fc0e887fb138a321c4e18bdb143a029c5058053139e22741d883d5034e0f4c13180fd1326083c1088a1712b60a9c00e8a130416065c37589cb198e000c4f68011114a232c01d80b70a621a14208821703de22320cbc05303a2029c50589f513da004407081971bc20bec2a984d903de22dc80890968423023c0538a0b001616042bc897f0346287a107c0530016023c0e882f701b6038c4fd858113b1082e0058055137e07443fd89cf113a27146438053014e476450541a7801603f44c981d1014e282c0298055137e1fec4e7889d07620f4c15289c5132e28bc0d381ed042206744ad820b0d11007602a808f0006280c0538351003a007c2c68e3e833b006c00f8715047d03f60e8800b00aa26fc3fd89c5132e1ba407e820f1b6a0672107c00b00aa26fc1d880fd0dd207440538a0b00a61fec4e7889d07a627144cb825f0d1106760e880a71416014c0058055137e1fec4e7889d07620f4c07e81a705061ba41ea89cb12a627144cb89f5002210340a988ad121206741558a13041641e207ec00b00aa26fc0e880530ff6270c5ed82f513ea03f425a801103a2029c5058053001601544df87fb139e22741d883d304c60f540a988ad12c6242437489cb12a60a0c0ce82ab1426083c20b846b08ce1904219c4cf09fd03f60e880a71416014c0058055137e1fec4e7889d07620f4c13186e907aa270c5ed89cb12a6000c5018351003a007c0d3840d082a12bc235820f13fe0bb4196897f01fa0bda206c00b00aa26fc1d881a70dd2029c50581d100a61fec4e7889d07aa0f4c4e58953086606744e941a7801601544df81d10ff6270c5ed805305e906764fa8011033a22b44848351003a007c0018a0305da015404780a714160a0c1558209068616240d3819b143d067604780a7141606840ce8a1f0b1227ea0d3c351003a007c0018a0305da015405389f513da004445588ad116e238c48482ab0412083c1a180f9081a069c86b8a168867002c02a89bf03a239e220ecc8718190ec60018a0306a2007400f8954875b068c6ff80578c96134427e40538006280c1a8801d003e255400580a714160e7c4a789c1074e28ec1ce835100a628bc03a878100ae21b421a8861086612b202bc00b014e282c1d38a3b00ae1fb44bd8a2f0fb2270403a841d14461c943f78a1700aa26fc1d68bc9139a26444e18a1d1396305c4e28cb7074a0e8c4fa89ed0022287c1d8883b06ee1d3c63088b700c2258445589bb03421df432586af087613f221ac86d086a218220ec021003e226202bc00b1382015c03ac8211455015e51780a714160e9c51d839d0f022174432886d0016029c505839f129e0e9c51d80031406015c02a89bf13822f244e28cb7073a0d4400e801f05de0ec4222405786a2014c02b85ef0b5e18a431384ad00e90156005800f23fa023c1a8801d003e000c50182ed1022202c0538a0b00aa002c20e839d073e253c5468f0110be46743c0825703160d9220ec00b0006280c1a8801d003e0bb4198897f05de0d9c04781d1014e282c29389d90af6287c4e081a3083a0f52293c00b0a4e25ec0018a0306a2007400f82ed066225fc197895b011e07440538a0b0c66287c2c883d1141d18ce005852712f6000c5018351003a007c176832f12b607dc0e8833112fe038417d891f0c65149e005800314060d4400e801f05da0cc44bf832f12b6023c40988111016))) (q (q (ReplayFast.packedGroup 6 0x487c3fb51f98e521ee44368d55154647148f6c67b1ba547160e88aad0dc62a6c3fb89c5196e116439487470fbe013c0288a9f0ed610a48e18d99151e38246e6853f0a8e35d605f85a09aab19f433c8d9a8e532aac3948d551aea2a8c33e8dd29aeb074455686db0bea019403180670fee270c50e88231ac235d454b511b86ea0b526aacd5515561ca436d81d1155a1f7c043808500ca018c0338a8b0e0e1bec38a8a9f154629ec88d8dcd1c162a4c547853f0a8e16342c28d9314f22a6c3fb8781064a271470487d3132e031443790c3150e075470b90bca23707445568d5515561ca454586fb15461c5453d8707153e1b6c2fa87df010e02148e28a9b22362a3c29f858d1b2629e43c08dff0fa621bc54351c580ca018c03386132363208c54b511b83a22ab42fa807700ca018c4f980670fee27144e589c3139a265c6438c17143a264486a86430c8a208c54b8623152614bc8ed8c611d4f0544744d11b09f938fe4b184fc9c17019403180670ba2172c54d8613152d3736032806300ce188c30c8a970b922a6a6d3c4b108b2074455687df00ee019403189f300ce17442eb8a8f0836151c2c680c5129229e4861804b063a10326ccce090fc21f7c032806300ce20ec411882506ce2a5c54181491d4e17026aac40703a22ab43ef80511aaa2a7c216842915561ca436d86fb0e2a120c5518a7b0a8636fc4e289970d16075453f80c51c11363e43691209aab1a445558729810e02143e8884d0fad07460e88a9f0cf6364a0e8d1c51d960194031806700a21a045558d551b322a8c0e885750b1647b45498a8b014a364c21d8e09018a430c6c787290e263a2453d4d8f80ce019403181d100a23b2c8e2868123da364c70480c52186024c6cc8aa30b162a2c2ba8a930876161c54d87df0e5e38fc2e08995152e28741084729810e02148d887d083a336645558681238a2a3c0e88a8b0afe1c4470541d19b262aac394871314f6471440684171b322a8c6aa8087010a47e43e987470d0e2ac44ce91c318ca2a6c2bd85951526074453c47299b322a8c6aa8aab010e02146c78a931b2610ec6d3876f0f021ca474a8ab50fae17f44398a9a9b4f021c04287d10faa1d1c4398d531b4e2ac26c7cd9915462aac8e28087010a15ec54d8d8f23f21f443a38dcca3f32aac8d8c7811bf9363e8e2857b153636645518aa71b1e37368e18ab09b332aac340867d0df237326aac681238a01446cc858b151610a436f8d551545366636d8681238a01442168d5515461b7c545857f1c15355636d8aab0d0247143ec8085010219f46cc86c50d86355453d91b123ef20441214d99810e021402780511b3138fe551804f059e1a047c891c500ca1d1c6198a7b040e38fa8f6c7df0b1610a42a351c5a38a47a655591e790ce37f28eac1490b81472e103823ea38b37f48908a9b0fb2205476587df00a22aac67d87050e222a8c54f8a8b085214fc5478ab11caa470e2e88d529cab021c04287470e9239528dcc781154d35be04280831add46c60278f091f2238fa892ca930c3244928c7cfd10145461e1ff83b70731407e3fa854b2312407c1e5833d230e37ec8c78ab4a30f152c8d88edb230d46c6558854b23120bf454d87fb138628740268051151e17cc8cfc54b23120bf4041808100ca018c03385d11c02029409480d901ee154403a809d013217d48cec5bd152d461e041808100c6032c0948543013a03da76dc6a91db5407e033806500c6152c8c4832d21860ccc54382fd010602048c380d9025202945588375203e0b528c7cd6322414626041808100c645c28c3cdfb156a0bf455587ed156220848f88aa70862415a8c1c4070d3d1b5e3ec86d6a2e304bc098809101ed45b635480870102019c36d86e322a62a2a8b4c0cb0a85454e22b8494a10b0af43e74f258dee3c926a8c6ed03aa354452644358fda10d20e5c9c317b60be407180e105ea05e44e58c17198e1ac421d8f8101fe22dc0e588a12109210e421860a8ea7208465b8c870ba214b485380b50ea620ea886c2ed05d205a48865151858e0ba48a1c38b071a017a886c27d00bd433644989bca18f0ef41298799215b2194847c7d90e7d422e3808c84a0ff1f741af836502da09bc02f507d98821aba83cc32f06620102831c51b20c541a62928625028a16f2831c5750a7d412e264816d00bd410e1638e92a02b14442c2866ca0231bf47f2c1ff0da136d63a78db49fbf18b47eec3bb10bd3f4e1dc885c9f7321ac65f4fa7967a3c2c5924f27859219f43ee8a709e4b1bf43b64f1b8a2221e433b49b399ea32dc643831706ea24ec85388211e3a029c69d875384ce23ec259804b13661d4a789c51d231e353a623c0b51dbe311c2974f1194f200344bf4ef985fe0bd276fc1a10ba6191275ac09701a53a8e73c82f505ee07dc0708ac89cf330145b74e758906352271fc085010208fc409823a881b075c2064e17880e151c0d187fb139a33b405285ec9bd3100c2a74c3b80ca018c033851d0a9e17dc54b4003800630ea30dc0030c353686001916c9997000c6654d77800645a269ec00320d133860018fde80d7000c0354cc980063ee2647c0031fb9298e0018a6280d3000c034402f800600ba036c00300d900c600180308067000c0194a71800629c261bc0031fa51d9e00187669857000c7934973800625ca5fcc0031e25) (ReplayFast.packedGroup 6 0x2a7a6c7c17d2242164c5459125087632e436d8595155a021c04180810ede3a5435785f5134626a460b8673190e23ac4e585c50aa61ff429780d905fa02940934cb99562021c0428e510fa928ae04380850f0e38aa0beca7902fa28ac6e58aac945737ec55a8d651562019403180671d9628ac8d8417d9aca021c0418cb90bea19cc7658e6f1b1e29e44e18a1d0b4a2f6c31c8aad062205f265cc9c3143a381c6c74989861202cc1ba8c011971182e44989890c152fbe26e90a2918314945f748438a4a38220beca3d00ee03846f0914f181e13640be88c11085363e6b28d8e9bc7172c2964d659562207c6b24da7814e16f43f282c71d41363e6c78ab09b3329ec3fb81e10db609126c7d1251c99362e04f8e089b0b03441774d7d858e0bba6aac1c70d1132e61d38c0e989f0c446f187fc987f2f6c6074737863a44e2397c0891c111ca613183d28be31fdc60f868a849739b454941d1873a3e12053cab1014e3b6c55181d123da2a7a0e8c1d1155a029c73785f10b8a1f843ec881f1b7e2ad44e28cb7049620ec412882106ce2a0c553884f10b6382439b83eb82920d8a125c0a715563ab472a40a7814e1ca40e88aad0fbe01443978a8f0a7e092c54f842907d61b745518aab23f232e21f5c1d1155a345c02887df014e1cbc547853f0e52092c2148a9f080e0fac3ec806500c6019c34586870e922aac553867d1c12024406285692186313c0ea8e5a84971f7c29f81d1155a1f640338679215e2a8c2298e8b1cfa1fdc54989cb182e092a397c3eb014a029c39481d1155a1f7c3ec806500c6019c0288c3f0cf219ec5518e09094e02442dd8569152e45b439780e6987f1ca40418087014e19bc54d85d10a520fac05281d1155a014454f842d1bee14bc397cc8719fd0fae0e88aad0fc21cbc53c83eb05fa0c741918a7f150e0bac1c28e52920b1d2434443eb8e5e29e43948083010e029c3378a9b0fbe150c54785d103a22ab43fd8e01138a02cc6438a7f0a5a2aac8f680a7151e101c0e88aad010e020454f8df7082e0fac545867f0df6125a45fc41715151cbe04180a70fbe150c5478081026204a417e8e090e52020c04380a70cde2a6c0e88aad01d62a4c89a919e8d87232c05b45cd810a02040328207061e0c2c1828a7b150e27b453f424b83a22ab433c8aa308462a2c371843b0d5e2aac3b78d8e814f47b40e88aad00ca018c0278067153e1b0c6c9867d154638246df8089138a32dc12582fd0e5e430c7c888bf120a2a3c2e680a68c670dbc16a40a783a22ab46df89c5081a33d464386330166029a2e6c5d90e9e3662053c1d1155a36fc4e28c8719ea103431980b51396331c51e807713e6029c20b841111f617348438a7a814f265c0e88aad014e1a1a319ca3d00ee27cc319852f0a62176c2ec91a281af047c06b490580ce0194031872f2186013c7c888bf1c121ca43ef85470126353c8d848bf953e07445568d930cfa2a8c6df89cb182e27144cb86c3010e02140408051080e10a4343868b09061d1c0ea8aab14f636143e8472f953e07445568d930cfa2a8c6df89c5190e265c70486c30fbe021c0428051117e0fac2a3840708521a1c241874715561f443c08e4c87d7382454f81d1155a19f45518dbf138a321c45f824b0e521f843ef8087010a0194031804f009a019c0288a8f085a30fc0f382ef10462a5c2dd89050e5e1cd41cb83eb1af930fe0e88aad1b7e271464388bf0e521f840328063009e013403383270b9a071c1778397236224163ef8bee8b9b07445568dbf1396305c4e28997010e02140408dd1187e2aac3a3890484972a7c0e88aad0cfa2a8c6df89cb182e271464389971c121f843ef8087010a020412585cd117e0bb40e38dd10d162aac3a384070a8e2a3c61f890595161c542488e430fa122fe39487df00ca018c03380a5012603142de8a8f01ce2a5a2e6c7290fc21f7c032806300ce298452d8a8f014a024c073919c84972a7c0e88aad0cfa2a8c6df89cb182e331c4e28cf5132e273c70480890e4a0194031804f00ce430c7c885cd0e9e1d446aa8a7b0636299c0ea868b116a0df412584031b51092e4f98077115e28f412581f111190df61be8f1c849728f403b89f3115e22ac4468905049622fa6aac0850102362a362c207047517360e88aad0cfa2a8c6df89cb182e271465b89971c12022439487df147a0214040807700ca018c4f980671b3237443438c3303ae073c20384b114f608ec0f686b50806221445585db0b9a2a3c54b8547012616f2361ca9f03a22ab404380850102013c02886db0dd21b743758aab15162a8c53d867d1aaa47e46a087d10d8a1b0c121823f09223e4421683270b0a21fa394c7291c99363e043808500a210a434886930fa132e60e88aad010e021404086db0dba1f4424a86c315451ca60e88aad009e0144394874723f22a8c90191c51516481c54f876b0dba1cbc7048da71b1e482c6e68cb91b31482e3ef80870102018c033805108ae18c424785c1085a024c2a14da78e52014402791f924062a8c8e28a8b240e1dac70481d1155a2a7c36e87470bea1fdc4e289c3132e32dc50e86871b32101c6e68e0b15262a3c6f485851b4e2a6a903c08701021c1c3498491092e15647e75203809e01443b4867b0ed947e602780510cfa19e43b551c5a3f217d40e88aad0dc647b48e2912523fb)) (q (ReplayFast.packedGroup 6 0xb54547839d050a0e940e780a51dda2174549876f01fe41f2484cdfb156a037c55181ef1822272c5588dbf155a1f9c44b804f009a0e6c1cc8821076e2a9c6d2885c912f07bc60889cb01be2a8c6fd8ab51b7e302c556437f82fa2a6c032806300ce17442e48e6f151d07be06f8aa31bf62ad40be8a9b15562ac40f7889710ce21bc5568a870dba1fdc19189cf113a0dfc5418907873e43221bfc37f1bf62ad455881ef01be2a8c555889710de219c55686dd02fa2a6c6e88749154e029c4838a7f150e3e742f88323058e213c3f28e171b6d241e5438ab106ea27d244bcab11bf62ad472a9017075907be5588aab1bf62ad451e807700ca018c4f9806703de2a1c4378e55075a1b6c3438897218607540eb81cf14f61c4c38a8aad15161fdc18e8db50816271467a8f7f104a22ac54188851ade0d9c8a54897956237ec55a81ef150e2aac341c86f0557394c1c28d6e83df071c06f8aa301f237ec55a817d153628f403b83cb034607bc3ee87ef0fce2a4c556830901c21b743fb89c3139a273c50e8ced113a04046cb80a50d0629fc17682ef06860d9c1048cdf07b20aac14283a5120e22dc220917e8d0707bc0be8a9b156237ec55a87ef0fce037c5518aad0dba1fdc4e28cb706122a4c555837f1b263e74341893b0d0e171470b41ef9bf62ad406f8aab06fe2ac46c98f9d02fa2a6c0d180a700ee019403189f300ce35043f28ed9218607540eb81cf062a0dd489c91350b8a17542eb88ad12120aac49a891303de362c2de8dcd0bea25dc5498897155a44247668a8aa26b0dd40be8a9b0f0244d449d513980ca018c03391b0a26b277c4f08991113a0f541ce91df0c893e760be8a9b00ca018c033851b0a3a2a4c7ce8a970bee31b42e48dff15593b661638e529a832aac6fd8ab51b261e041bf80a700ce01443a3873d0d0629fc2528c3b814e147474e4683955637ec55a8ab11caa219c556817d15361a0c3fb89cf113a271467a83230e9e1d440d1807713e607541ba8f7f18750aae1ea83d9050a0aaa61dc3d507b222b4142890905552fd63c0886f14570edc42e48bf904a2a0c033806500c6430c05290db05aa0d9c1ba835f076e2a1a1bfca8f155637ec55a8ab106fe219c72a83ad0db61c4445f8686875b37ec55a8681010e02143ea87811a810dfe547817d1536174455580df154637ec55a807713e62ab46df89c5139a321c4c8837f0ea21d3c72a886f150e28ac4568963181a0eb2515c323016238021bfc17d1536037c5518dbf139a26444e28cb7190e1b742e8807713e6470c34486871076106413288250a5e35ac05888ad1122258c49583ad06fd07be51e807713e60c541ba914b1efe2f8a06fc1ef15163b6406f463f8a46382206fc63f01be07bc5458dfb156a03e43408d7902fa029c043808100a22fd42ce842d092d037e31f8aad03de2a2c06f8dfb156a44e489a91291bf62ad489c87fa8c7f37ec0cf8ab483df2aac0f7817d153637ec55a87ed01f21a04053808501021e1c0cc8aad0c7e21bc5438ab106461ffc4e289c3132e321c50e8a2b14f61bf46cd86cf1d2210c434481c7048a0cfc7938c3b00a7014c5474c3b98762ffa5e8cd970d1128ae0f7863f1bf62ad40cc8aad10de2a1c19187ff1396331c4e28c871562037c01b821703aa29fc5158a8f104a20845418aa7058e313c5ff4a2b82fa014c54d463f9bf62ad40cc8aad0f0e1fb40538087010a01943ea86fd14f647fc2188037064a07bc0be8a9b01be37ec55a87fd1396270c4e68cc712a62874676821708d2119c0ea863f082e29fc5498a8f0a3629045ff8d9283df37ec55a86e9155a067e555819990ce28aa06fcdfb156a1fb405381ed01be1b6c6bc86d081bf37ec55a913902fa2a6c8a78a8b03da1fb40538087010a45b436c86d108622aac37e86f914f62ab40f781f3006e1ff44e589cd12a633b4234846709f213ec20580df020a068c0cc8a870e8e21bc3e940df947a01dc4f980df01b62f420ccc17d15361ff44e28997147a01dc4f98199033e2f3c4f788ac8c7f03842aa863f020930ee0be8a9b0a3630ec549518983861a228b6cdfb1af22ad28a7c0a71bf62ad40f68d23155544e6184830d06222a1c53d8fb91559348e3f687871a4544d606c80e118a22a4a75cc085010602044fa82d706ce029475c83f6a24b071c6e85121932e1a1a2a4c4290a9133c617c8cf1042d428e32285c71c862a5a843c58f22313b6e20c8e869d8f05f454d806500c6019c2fa85f9152e38ac2de4ead896a12bc3254ea1862a4852737c51d152d39b619091469ccf0c1c37081f70d62396e4d589250c99390e42187e49c5701940278e0902920952705c5770ad1054e0a983d49acb029416a80cb14fd222e44582aa82fb35940be49b5936a22aa6fbc1491a9d36de3f78a92989f147c704417d9b6e2ac404380830ce605f43098e4c82fb2aac0be8a8f224215c4549806300ce021c0418db70ce618dc2c38aad0b0a2a2c2c48a790bea363c6274db782fa2a3c2ef8e6e9b1f021c0428e6682fb2ac40be8e4c9ac71fac8c44cb9810602040268131025e024406a417d9ac62aac705817d224216545568593151632e436d8d8f15461bc437e8a9f14f6105c2968c87138a36da6c7ce0b02fa44842c98a8b1562363c6fb4e0b9562021c04185c51c1619ca6fbc085010e1f4c3a38d531d8e) (ReplayFast.packedGroup 6 0x2ad43f7824a8a6b05f40298a9f0fea029c62784230a6a168440f88031d39313e0298a9f0332078405386a318771c245554c0b909e302c4ed484f8b8a207c49d882510762ad45438a8306ce213c6b74c0b99c635ca484c1e11b210dfe3f687e4833329ec0cc837f15461cbe0298a9f155634646e946b3874e3be21bfc053153e1b943738aad13d22a2a0ccca7b03322ab41bf8aa3061e1fe44e58c170d661cbc6d448038fde2ad2397c30f0ff2270c5ed81f70e5e2a4c3f78e4c8e5f10c40298a9f010e020421d8a8b0846123c2c68d9514f11ace1d680a7104a1f947548a82875b019403180670a3a46c21bfc81f156a35e4032881f156a1fb40538053153e080470e86d0833329ec484837f15462aac0cc8e4c86ff2aac0298a9f13d22a2c2ba8a9308761aa41d68a79010e0214382872f06fe2a1c43a88170faa0bf43b781f70d6515268fd89aa86ff014c54f870513d22a2c21d83ad14f200dc765817d1536021c04281a3063e0dfc55a88670faa1dbc35789a919da15221bfc17d15360c7c0d1843b006e17f463f898b11a62544322810708ce0dfc882472f80a62a7c3828087010a019403387e710061cba4cec6f30fd2206a484c05305562a7a397c7d70faa1d5c3d145499d96041c08280a501c23bb454943ad80a62a7c2c782ab95561c147678e4c83fb358c40d419f90ea40a206fc7e710d6401a029cdfb156a07f460582ab03fa037c53c8dfb156a05f454d806500c6019c558819f21862aac0cc83ad0e261c445518a7b151630cc4ce8c910a92163c02945499bf62ad40fe8aab03322a8c1d6871115162ac4155817d153615248e18a8e8a930aac033806500c6067c8618aab075a07f43898a7b1bf62ad40cc8aa31866267c48c81d50e221f9c765868100a2152440c80a505fa0b5a0cfcab1055637ec55a81fd0fce037c53c817d1536397464d8a8f0b2e17445458d53033d0aae1558d41156113662c180f6833f067c55142aba3d207f2101d197070507f60fe8203155a37ec55a8aab10de2a1c155832114f61cbc67f42ab955a2aac55882ab03fa1ffc4e289cb190e305c3978a7b09b21bec5518da71b5120de2c685428e5f321c5588aab05561c5426c4533882e071c29980a505e11b160be8a9b0b8a17441bf8a8f0196151a26ccdfb156a2ac455584d90e922a9c34082030556029c7db911115161b1406f8a79106620946068a83151e313c065884f0a8d1b161018aab15620aac3d68dfb156a13643a48aa7014e1ee439f886f150e07f4556806500c6013c026806721860e6c18b83750ffe27144e18cf517b6208c41282d5152e2a0c7158e0905960d7c1ce82f7014a210c72b44d99bf62ad4101886f150e2ab40fe87f7138a32dc67a80df02fa2a6c03b806500c627cc03384d921860c5c1ba840d127617442ea85d705aa2244466872f017113666fd8ab5040621bc5438aad03fa1fdc4e2899701be29e4042808100ca13641858aa30d1236dc0e38a7b065a1b1226ccdfb156a2ab40fe87f7138a209454182c7190e0aac032806300ce1fb437d8dcd151630344118a8f18762a5a155c2ab1bf62ad404380850e8e1d248dc87d085572ab40fe8dfb156a080c4378a870fee271467a8cb7132e037c53c817d15360c2c155883b0b8a17441bf8687151e101c6b28546855737ec55a820310de2a1c556830b03fa1fdc4e280a700ca0dd453f82ab14f636dc55187ed0f0e4802155c99703fa037c53c808501020cb46aa824483fb080c55680df14f237ec55a868102fa2a6c03b89f30db61b743748aa315162aac55887ed1d22366c82b886f089a2a1c1858a9311ca1fec80f8089138a16346438cb7151e174441d8377127614bc296837903f9080e41b8aad1bf62ad455884d905562a1c4848a7b06421ffc6fd8ab5138628745ed890914f60c84032806300ce36dc551882110462a9c54b82031b253736053837f0fc936de0fb8f171b4f10c40fb89cb182e1ac426d89c317b637ec55a8a3d00ee019403189f300ce208c0e582f9152e2a4c06c8da58a4231c26c9c0a70fda1e4436c885b086217d4311854f1525080e0f6820305ea0e7421a490986161ffc4e289c3132e2f6c06f8a79065a05f454d8d41010a020c0408689038e08ec0f682f901b2049c05280cb22ae2a3a26cc17d15362ac46a080df14f228f403b806500c627cc03390c3060a242454383750fee27144e18997196e33d45ed8a1d0d1224ec0eb85c50ba217542eb837f1156224434382d5151e233420380a5017215040458577152613648b249099bf62ad4033806500c6430c1828ab101be29e46c5833314f624246ea4d8b810a020c027804d230e1002484c9971a8238e244bc32d0b1a032c50840df912e037c41bc6db075a2aaa06fc0df121107be3f380a71db21f9206fc367112e2ac46fd8ab502fa2a6c06f8aa303de30444e58dbf155a1f9c765899d1322019403180671046209441b8a97150635bc54381a306ea191453f85f513bb210c6d34909912e2ac46a08dfb156a037c55181ef1822272c6df8aad0fce2774053806500c6019c41d837f104a2a0c3f282c721860c0c4844d419bf62ad472a8aaa9213019c0328063218624246fd8ab502fa2a6c06f8aa303de30444e58ab11b7e2ab43f38ecb112e267c44e8919132a28f403b89f31ade2a1c0d18375242a3e141ec914b05a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ac47268aab0552014c54f8087010a1b143fb89cb182e375c3e886f1154610ec35a86c50fee272c60b8053153e2aac04282a9010e375c3e8870914f61bc40fb8aa28d8b2aac1548087010a1b6c3718d430fa11a0e1d381f71df118fe28d842689b3066c6cf424b8552092c6e284d9049517360298a9f010e021473f44d980a62a7c04380851cfe2aaa125c24b155513463f7851b0fc9092e2688a7f04962ac2268cab1155a014c54f8087010a01343a38e4d155621bc6c783050fa61f5c75d87ff0e122a8c4e58a7b182e370a22fcf8f0b750eb618b83751e390b8651b835c80ef01dc0298a9f014e0aa434f407780a62a7c03b8df915590aae0be8a9b00ca018c03385f50bee277454b407780a62a7c70e8aab00ee2a4c551843b0db6014c54f870914f60c3c3ff81f71e29020e60b86b480ef014c54f8aab0e0a1c245568a7b061e2aac1548053153e1c1455686f115461c2453d854b1abe1b6c053807714fe1a940e3863f055607dc4f880830fde2ad43ff89cb139a305c4c88db9154e029c0be8a9b0d621ad43b7845f0e7e3b1c32186c51561020e04180d92369020e0298a9f014e0aa4352863f010602043f282e105ba049a155c053153e029c15486a5038e2ab453c80371a4101de0298a9f15561c1455686db0ffa271467a82a90a96357c0538077151e146c3528be50a8d01de0298a9f15561c1455686f115461b6c3fe89c317b61c2453d81f705ea0e744e58c1700ee2a1c6fe87ef10de0aac42e42a98e8e0aa203bc053153e2aac3828aad0db61bc455187fd13862f6c3848a7b03ee0bd41ce89cb182e27143268ab500ee0aae3b786b080ef1fbc0be8a9b0a5228f403b89f310ca188c5588f7b13650aa6558804d95560134155824b903e1a0c55a41ef8e0a31720ccc30f14f501361d684d913b6338c44f8ec31006029c0268a93016318fc3f2404d855606640be8a9b151e174476183ad09b2276c4b5897713be26444f0889d10060134032806300ce14bc052881f156a02c4175833114f2038403a8a97108607ba058c17d1536029c041808100ca018c03382e30fca210c54b85f700ea3784768404d849629ec5438a8f02fa2a6c51e807713e601341b385cd05da0cc453c81a3147e14bc296864b0c8a0f5415382a9016212ac45684d08b9b300c547404d814e013417482ef0662034404b87e489b30eb40be8a9b150e0aac7618199151e1744053806500c6019c40f882310762ad454b84d9155a1f9c72144d986ce05f454d85d100a62a7c05387fb1c02272c4e180a5198e2f6c17781c703c229ec421837f154607dc3728215079a0bd21d6c17d15362a1c1558ec303322a3c2e88053153e0bf426c883b06ce0ba40f083ac89b30bf45438053153e021404089db19c6136455683211b311366543824b075b0c1c53d42ab80ca018c03390c305560eb417f8a86875b0eb4033806500c6430c1808a7b09b239321d6c06700ca018c861830515590aae2e68aad104a2a0c155806700ca018c8618199151e05f454d85d112e225ac48c89db1276207c5438ab509b221ac53d8d6f1b160d9c19b90fb14f10aae2e68aad00ce019403190c303322a3c0be8a9b0ba20aac4ed893b150e207c55a886b1b160cdc6b642ab8b9a2ab4033806500c6430c7618199151e05f454d85d1014e244c4bb82ab1ad614bc2968a79014a101c39783ad0fca200e3f38e4c875b019c0328063218614941d68053153e029c041808100c60cdc54380f706ea04a41698813038e1a8a397ca9300a62a7c0be8a9b014e020c040806500c6019c54b807501b2049c0948339102640f2155c06700ca018c8618199151e05f454d85d11ad617345568053153e29e42c182aa8b9b394c033806500c6430c0be8a9b1d86066454785d100ca018c033881f10461fec55a8a97138a32dc49d883b150e0d9c1db835f1c560d721d6c04d01aa020c040806307591366125886b066a362a1d6ccb909b2049a0ccc053153e0194031806703322ab440f88211046209455a8aa7152e2a0c3f3851d1d5211da18ec2070485092e0298a9f0e1a021404089088333019403180670496430c0cc8a791ae60c744e28cf5075a01340678095103e22fc55a43ad82fa06640298a9f0e5e019c03280630496430c53c8c0b10462a5c28e854708461fd42a185a108a60eb40788c711c990eb6031806500ce05f40cc8a790496430c4118a9700a62a7c60587f50a3e151c2a184230b42207c4128ab51506188c6fb41998e5e06640298a9f1c12147c05f85cd075a0ccc4278a86875b014c54f83ad1c121cbc05f85cd0a3e071c033806500c6092c8618aa301060204098858d0ff62a2c4e289c30dc6213c67a8bdb1d722a1a1d6c06700ca018c12590c30e5e2a8c0cc8053153e021404083ad1006014c54f82fd023e0ccc7458a870ff20dd44e28cf51ac90eb60cc8c3b05fa0ccc54383ad109f3564033806500c6092c861817d15361cbc5518053153e213c49d85470a86101c211857715161fec54986e31396270c21d8953143a118c31d8d60987706640298a9f010a0204401cc3b0489092e0cc8053153e0784520824b019614d619682ec8497014c54f819903c21cbc55180a714f214d474583ad0fee270c50e88030d461c3c125480380a62a7c29a872f15463a2c1d68a790fee270c50e842304972a2c053881f1d3a) (ReplayFast.packedGroup 6 0x238e02691428007013474982ed000609e40b68396834b09f413d82f081f714bc32290bb02a203ec0d280b71192238a728c643220e3a22726c5650ade160407843b18f4e0ec2721c4ed1c7314842e18da50b7638ae0b08a9a9a13269c2b4851b0a4603424d3c09101e124a60c889a692070e9c1d78b3d1f262c92130cd092179085618081f70dc207543458995133e31045ed890312321ac435a82f505f222d410a82d305ae136c0bc8261079a055445b89289c3b10b402e8f908bd301342f485eb00bd385e2f285c09c1337e42928e07938237f640f89b89bf717f473b4df99bde46045e04def903e20a45c34de59772375e40f8bba9bab2eec4148b829ba71d0c39e829b04a93736026800d129d37166cd87409b731f6442a873c9b6f0e7c6d3c30b1ce1367e3c0874110ba366e14c82549b332c844188b829b2b05ac1754d93888a2c1a6c8c04d084642bc34f86a31f42132413d805e9b1f1fa48684d8b8fce3ac26bcc1f70dce1ad2222c33510ea11126b9c7e10fbe063c8704d6f89d212926b6c04d0942017c2f1813b0b79316e3818c5a9acb0b2c4c34d638f3a219254dc1871535357e37886d09ab31ba420b84629aab1bd43684d4382820d8a6a0c6dd160534f6224856493bb1c544ee4d25817e03ac095437983ee07e40ec4153939e22744e28cb706f2054c41d4d21836e19d268cc03f0b39341e3c6885a9a030eec1dc90c299fb06340514cb9a2a6013411b804099230ce45084c8b89c2432a63fc5150cd931c68548af2989f1f3c61dc26b057d302e026865b036a25cc3e94c018afe06625f2c57b0ac9282620b8a08956b05240354ab1809a14442c892050cda0cdc19a80411a8e084a556c4bb094d2aae58d81d515ad2a9e0c683c09547170c2dd816102952a7e02c85f2953702640a549e1809a217c4f0885a95272bd455c8af3120f0c244834a8f809a003401748fb96ba2c0c47d8b8c8b973dec5ac85cb16f52a2e5c88b6123862d32543c86717712a0e27084b70a2d29fe1ca85c30b76058453dc4c50be503f6059831501f929e60b4839a949f18ac520c79710b528fe3cc885c947b0a843cf48a781c202cc1818c0f123a248c6438ced11d614bc2e288a693e7300460749ef809a00344e049e98926125425f842c93c3063461749df807e09124eec03f0485255614f8909809a34f247dcac91d422cd23a9c2d10ea522fe18c88be91cf1d348bd46c58fb21b1236bc04d02ba017a369c6d70da51d4e00a8752917f1bb483b4017802e23ea1e8c30707a103fe01580fe913f0c0c6f2484f80f6239a421c32319f9202e1898ed690071b844f7472f89e63f6a362c7df186d1a4e37090d48c7f1fbc68345cd8f164042155c7e9149d023e3f3808e85531e444aa40af8fce02ba0fec29704a90666274845282fb1a4c51140b181324552053c67d135d021e026800d12f50216026800d13a1019e6928065809a00345384063817e028a029c04d1a0101462e88cc0809f2f0484a8b76809b01445458053153e3a34558804f00ce019403180b12186014c54f817d1536029c02683750e8e0664350869f151e02060e384070ba2322c03b404f80ce019403180b12186013c040830314f1020602782fd00a62a7c0288a8b010e2ab4385859703f9013e0408087155a2ac40588053153e0144545870b014e013c026874703ca1a82040c053153e01445458087155a27a45478a87066a02143858081048a071c033806500c602c4861817d15360aac3f490ff156229e42e88d5a810f0aa453d8a87010e2ac2155c053153e0144545870f010a0204032831c810f01343a38053153e0144545870f010e021455587d710de3932154c63f156205f454d804d0e8e066454785d100a62a7c053869f080e3a14033806500c602c481090c2833301445458053153e029c68840b185522ab4058819901620bf40288a8b00a62a7c042808103c21c3c12242a981620bf40298a9f00a22a2c0be8a9b1d961c2c7ca8a9315620aa44b38a1d0556014c54f8051151602c417e8f9515261c2c04380810a9e10c439740b180a62a7c0288a8b01622a1c2e6870b06562ac436287e9102e21ac72646c580a62a7c0288a8b0b9a02c4543832b1f2a2a4c558870b0552259c50e86c5010e020403384570e5f12542cb8e068d8b014c54f8051151617340588a8706563e545498ecb02fa2a6c155c5fd1d920aaa058c0b10b9b2ab40298a9f00a22a2c55887fb138a321c74682a9809a1d1c0288a8b00a62a7c053869f0b9a108c54740b180a62a7c0288a8b1d9627a43858a8f01622a4c15486c521fe29e455882ab1bde1732362c80315610aa65498053153e0144545870b010e020403382a90fd2202c8a942a982fa2a6c1988a790346014c54f8051151627a4547870b1d96029c558804d0b9a1d1c64386a1131a0b7415440b194821fac05380b08c7f014c54f80511d1a2a2a2e6c053153e05f454d80a7009a17443a391830a590aa60be8a9b014e019403180670556428a125c37500ef0bfc169405180a22ab455582a923ce1732028caab0552092c0be8087010a1fd402886db0d8a21fc3eb405195621cbc549824b150e1fdc6fe89c317b6014422c80770c7e2aac1548053153e021c042806500c6019c42187d10e121bc453d8aa308a60c840fb82f901b231c48d848439bfa2ac47288aaa8e5f)) (q (ReplayFast.packedGroup 6 0x4b8e5d18b6716a62f045d68fc923862e5a526cb2516162cf45268aeea5c3120425f842ea5bf016c02e8396a5bb2ccc1ba8b009e8b2c1c5d38aeb169a2b347a28b72a5b7156422852d9832206246a752d7910220627e0cfc117714b5688687f8a5a72eec4138baea5a34a0c96152cf95e239b459f52cd8ffe2eda965cfb510562c92964d0cf156d4b1e15082990e7d4b165788bbf161a0c6c5788bad219e2efa961d2a117814b0643c87d2a57f17c45ce5297a52e2efa95ec191031216fa95dc15d02954ae68548b209a1b2de45d68d0d16a54ade241854299b708ec01a8bb7174e2d345b9843b19b513fe27f87f69cbb39745b052b5825a04bc0b180d4a5672e3458e8b35160643945644e5d96422ce45838b9121062b32571ce5d15c54ac62908e82a55f120c2388564a55b35845b85273a4e62d6a955c07300e20f1a954c68b1f8a2c140ea8ae8a54f3fe43fc52a1903e4a82952c3e507c21f4a951c3291d254a864138bb2a22b2cdc5c7911515954a7e436866ca53b3fec3ff529b977e2f045b3927d172d4a661ba8cdea52f209c5d85291a5222c3294ac81f17554a369468bc0a527209c5cd5291977e2bc45d1928f83aa17c2946cbbf15e22e8c7e48deb16194a2e19782e8842b2e845378aaf17562bbc10a8b0aa5132f045bb85fd172949d693a8b6ca50f2eec5b985fd17214a163b88e94a06b40d45d35283903e447293fd27f17714a065cb803b16cd49fe5b08bb7172249f62e88e86a4f72dd42fe8b92a4f32bac5ce8bb71bd62c1a93bc5d1172149d62fe8b8aa4e717445c5527185d20bbc19680d0a4df20845d8526d862e433a935c91d138a1fdc56789c916e934163f68d04a4d32ee4933c821175d499623f84bf084d498e3f8856aa4bf05040b483629d33003474c8825129d3a66006816b02da497c3fd89cf113a270c50e8bdb138a33d4643816102ce171402c814f00b6008c49f892f005a00cc4848a8f0fba3bac1b1839d04ae207c90882a90fde0edc04389d9010a3a642f385e313a6456c17b82f5181e433c07180e503f207ec4bf895b01fe049c2a7832d0bf6430c1e79096a4c3305417a525f8fba0bf418282eb130d49760a085210b7a189492c525b903e484292cd21124af207c4f7525580be12846475253858e1cfc3ac89731a87238c6a14187831a061c1b25251853a0f1a927c187013203da926c5e71dd9492e02d805d073149260ea8313042d491e43c8d2093431b744d086b0a48b0b2c1b2524383c20c9c178524183ea1dd43584c59857a1bf412141cb83ee272c60b86b109b6270c5ed81cb05f20bd47c0844302f2316291fc51d1e263e3c2e0523d8a8e029464c523b8fa61f34147826b0e120afa91cc7d92222323a693c5111a4d48de2c2921ca46b1e4443252338fca48c61648032a45f1f84176522d8cf21b3c36c86f7040148ae29180ef0add48a683b857722d1489e0ee82f0882706840d1841291db23b44e15225819604d2911c6790dee1b42910c3950921487e316862b121141e633c9078a43b19e437a8d909a7b15cc69e52198a8a3e840674ec98f363b22232c78708c9485e1ba83d4a42b0a4c3e95213832213cc1509211801a26e2906c5231371482e3c4878b151d481e3ea87cd04ee0afa901c78710de21828fcc44f001a00ca8f6c165037147ae00689d8a3d33b0c03286bd0fbe15ba8f3c00d001d11ae441885e8867119c219846a8587090c12082730585477e3cb8864a38b017c212853ea3732d444108b4aa36b0c9401b87ff19de040a4f8c325006e27c28d8c2730581468e2718450a33f16242f48542a33b1e6c3ce8a8ea32f01142cc812ca30f11242b3466b808a04b4093866b0b3135b630a8d6ca3071e1415987d0a2ff0b244dc517b9be20384711889f0ba2174c2e780fd03ae0e026eec6dd1bb945b614882c0a2bf09543a05123a3b6448a8abc3bb10b915b68f587f68acf159c2b651558f8e1ee413f515187220e3c02f514f8b8e38028a1d1430b79452e28e8d4f228716ec0a084a100bd44e6292897a9def21d477b51358fd615d473e510d86220c2c55e510595960c8c59b50fb8cee457c33650e1905e20b458b50d58b161c4476750258da2409436a50d18082123a857c79d10b9428e3e28670a0ff0e241c3805ea0f31bd403350778a362ddc28d851d10462da2825c2e91c7a0bba394c2690e5104de1328136a03f0d646cd50178f061e140065011817e20da7edcf9d15ca1b945cc4f9d8dba1bac5734f9597421bac5774f7f9726171c5c2404d809a412a7bdc04d20f13bae026907e9db301348864ed7809a454230dc04d0c3536860268da0999701346654ce1809a3382647c04d191d0036026800c8ecf01343b34c2b809a30aa4b9c04d12e52fc60268bf097c301345f04041809a0102021c04d008530be0268c2e80bf013402f4a33809a28ca768c2d305ae1a2c0aa84b3115d3b3636e81d70d1209a41694ecb8df61e24764c44b0da53b1e5c3882917813b0e0268909001a00cc3694ebb8dba1a1a75cc04d0bce179402f4eb18a3e00ba754c0cb02ca059c74987e30a85000e06580029d3b09e47c84e9184f60bba746c04d0c4e18a47754e8b901622b2744c04d03c245ac35184c7221939fe2b08fd09cdf31046bc4e5d83ee2e3272bc7d90fb6364228ac6710cea130428a4e558a4603c2729c8731ded) (ReplayFast.packedGroup 6 0x101c5db93759d0e2d82690c8711a414d4e973872f26a616b49a281911a8e3ae4262842909024dd41e481910c4e479a9bac19107920644428885922760f029a9d2bf26a64c2a9b9d373164a2e5459e8bbd16162b441b48a06a6e7209458c8b0f15762c8c5798375140d4dc61b7836d15e94dbe42d87d90fba36e496385b507822a9c9b5c0a300d14d4e39792e726be1204243848326a613143c0842d0bbe14f475c936b26db21bc89d536b8f0230b437d8715073a1b6c9b583c1154e060c094834300d2298496492b326cd4b267fd8fa916754ace9b0893525664d943fc92c913862f6c6078adea6d71c5437d8781073a0a6414987d300d64c0c53082fd26ce209458e8b2326d3433c56b536797562ef48678aeea6cb20945915363904a2c6a9b0c91f19c61fe45768c0517514d7e2628428a6a71cbc262912d0a424d7c3f786230aca120c9a9535fa5ce1cbc9af81910b5a4d141e4535f8a424b9c39784c5225a4d4c24185650ace1f640c692c707914d4e29084c5085e44442f3853726a54d768a882eaa42b0a8490a535ba54a0baa9acc87522754d4e2b38a9b0b854d464ed89990d0e2e7297bc9ef1d1a359e00689af12be1d246b3526b90de1e3489d4fc380e20624629cf8f0b851ea60b0818902951cbe7e1872f18a61a4434d92c70f524b6493592f724d6147496388c12296353c0368251069a0d5c39f827f08ee1ec435f87a0a4d71474935885910ae1cfc1aa87e4a4d714748a58d4f04a20d5c39f885508ed1ea67e18c530d224b1c39793510f52064497b47a99f86314c39788c124d61ea29a8cc530d221cbc7e1935110b2215c771873f0b6e0d5423b53518e5e0efc1db8fc318a61a44963869b073a23043d4806d006200cc4e884a121220aa487e870f010e26fc4ad91b78616433a88bc8e305dd314e88b935125b21cbc8db8c5325ef4ce47035117a6a24b6439791b718a64ce428e8fc3080e214442c86270c263b8c98284a12222120c97b895f073a445c2a14c53a36e4d4496c851d0e5e0d147e1840700e60a841d983bd05324b1c21e806b1dc61f643f08149094244441b1848308e2120480888e30a86269c0618c530c6a43ec9a987110e2e4d5e6eb8214a6a71b6c43e871526a608529aac81f177d4d4e40f9290a36f4d4496c872f1182257c8db89b900d601b492b51b79f861cbc4608d4f069a452c128851d0b76101c36d83b713a24d4c3ec873510b64d5460889cb1b7a46dc4df53558db61a2c0e39155001d4d4e4b7873ea6a31cbc7e1839523aa1ea477188592392484a9a7c7110dfe1e82771c73d0e821f7c1ac85c08f5316ec2df87df06b21d0a397cee30f524b647e18691258e0f243d492d91f863b8c34892c7269e1cbc006885110b2184c39f930504aa09ac3e9800ea69f4b1c6a78f37029601646cd873f07923cdc4b747a99f863b8c34892c7269e0644397800d0f524d2a93ec00d137e274c309927d22b54d3e7e18ee30d224b1c9a58707269a003c79bc5251e6e00329a6c18900d214942de534ba1224d1c21353498b7649ae3d490909dc749ac7e18ee325b20f247e18ee325b249ac28e8bd7001a257c1ce8407265621644288613260a4d24241841f0a864bdc88bd15b001a1b6c2f887f7139e227400787d30e2a0a944ad81d5218645a4066897f00be445c89d8084a69344449a48428a65714742dd85bd22224ba495b526b9f863b8c96c851d080e4b1c9a291110fb21284035848308e212042a192e90122353c629926b257f4b2c98d526b818a1474808829305320a841ce86db077221443e9932b038e07a438b92bf173e2c24345899724d53b8e1ca92bd268a3b8c97685bb09e610b49a4c05d1b893b8e1ca8ee30b8210b43ef934780ba374a9a2c2a11fe637127e1d2e71f8648fc0a493219fd627027e1cfc325ce4c84382870b268742449a0d1d5001d4c8697386db26424b4299fc8c1263216ea99cc00d09d6475629291d4a6434c8420383bd2672189c99ec6131d1a003499dc9ef22b649f44e95339877a4c84460931925de4cde7f589eea66b2efc98a87f89c830b2472050e396962ba45d28b7121c62b2a999c82516394cc62b785650b0602c2997c111047547d61f291f4a12312e42134e79a1222c9256fce7915bd4cb68a882eea6570314061839304fe017a871c43b21c527e600089f8a65301ac1e05327962a378455d53258a4a4c8e4e089d317da49f44df532180e23e3c95e531f90562c8298dd0a9164d3f0e7e192e7247e052498c835725b2101c98d92d0a63b21fc3e98718a63714742dd86db077a4bbc42b89ef135e257c3a486871822272c3f2867f0fee469c746531980da3e3a931d1690a86269c062803324c54c5e5558af2a62b0c145865313818a01aa988c47108a14c3e32986550fa54c365d9877117554c2e5dc9309904a2c82983c32d05d54c1624084bf0a254c0e3e3871510de07a41c9827ea60318448f352ff83d209fa97acb4b255b4ab45d24fc3a5ea3f0c96852fd8e021fa48ff52fb8a4a003a97ccc1f1f893f0e1ca92bd080e1b6c977800d13de10ac4d7895f0e923f0c60889cb0fee4bde8c889bea5eb4b9c1de92d0a5e734ec82452f1978a0bfc59d52ef8c4e16ec976c52500d93b8e0068ee308594bae975882b104e2c7a975cb27105e2ed2974c09325754b9e7ea8b25105e2eca972c52500d5))) (q (q (ReplayFast.packedGroup 6 0x16c41a285c5080e1b6c21684290a3a14f438b86ff1f824e9496883b7042a4d44583882112762cda9d2c2c711c60bac4048938a7470b1c0f453978e0a1c4421452cd85320a4c13f4a0b860a2c0235dc2510e8514662d8872f098a4e5c75c85190d764e8450586910dee4e749684a0b8e5e4e5c2ef8519098a1aec9d0887b1d7214f473a85b10db644b421484870e06282c1da8387056e4b349688251273a09fc3f0823306c61004927812d13ed4b3675c83870a3a4b44128939d0fb21f841f58c369417177c75c85e70a3a4b449ce87d90fc2282c96683c7031a051c9b552cd873a4b4403782a11fe601ac0de85b50146036407a8a1105fa2f749664a0b9d72282c1508ff30b5a39f29d0c7090e2a10a29b7c621151d3f0e0c88fc2a5ff1fc43f2889b859630da35dc5191bca1cbc9cb85191d7216c435d869b11360e1c15d827f252709449684c53974a433c574489b8e5e4e5c2d886bb0d361bc421186910bbe146475c851d1cea21fc44d91cd078e1fcc038814703224dbc62951cd941647341e3489b80e64c1490a46bb8e5e4e5c28c8eb90a7a16c426284070db610a437d889b070e0aec94982c70d754a4e1a2821525264a5e12892fea5274a5c94692a7252627144cb92a891371cbc26284290df612048968519272e3ae429e85df0a3a39d42d884070db621fc90a889b14161fcc1e3818d028e06447e1939f03d24dba9cfc7e126d54dbe12887e50e7e1ec41a451158e86128c92d4a0b878e06340c8856691373ae416388e30d77445c0e3826d06c605244af85f1137d146639793970a7a179c2ef8e750b6213141ce83bd076e0efc0de86bb0d36108c88b8a0b0dee1c2428c888321c6115444d8a01001a02148ad8a8f218627bc4df802d26dd226e36d8bb70fee270c88a8bdb008608e4583812b25e2226a88ac9c3139e2f6c44e8bb9160e4bc417b82f501b207b4094833f04760a944109114a1c7188c9588c2f1cf5282e9cb86bb08461a6c34885b1076e0ef43978eb90a3a282c9d2872094171cbc9cb85b10d761a4475c93a10b621cbc73a9397077e1aec3488423008a177c1db85e7037a14f4262869b222e0cf40988a0b27521bc41ce84070db64a9c4e589c312a62f6c871882125332ddc58589c915a1282e28e87ef0c4613446a685688d771cbc9cb85df0b620edc2f383bf037a0ef475c853d0a3a39d4262839d080e1b6c8968429090e120495886bb04f209b49cf8a0b03d208cc9d5813114023c44006808522b6430c4f7830303464a644df4a0b84da09e416381dd14154e7e38a939f058e282e17583630686493c50b46bb877e0edc1de839d0db6445c9d1939f0d761c0c9d58251040e280454781291415280631387971401282e3f0833f0476282c1b191218292003a35dc7e10fb21b6c38d833d17fe1aec0988edd25924484746539f868a1b6c37d8715042a0cf409892c9273e09443c0874109460034043895b219e26fa9d1c3bf076e0ef41ce86db27464eac128873f0f2e0034042915b151e430c4f789bf26df0dd4094936ea7572c1c978912127532ec49d3c821177944867e08bb90ff220844e2912117354e96162834906fd4e8e1a286db0df61c5410a833d02624e7c9d0c2510f021cfa9cfd2c924de1fdc4e2899725522e648678ae4a563188c9585117858e445a9ced2c704a21cfc3a184a30f414e6e0c68a8ea7333a644f753978e5e351c6a4870726ef1b6c9bb53959d0e274a1a4c355069209fa9c9c5ad0e7a13cc3d04e758a6e39d22d8c5b1257d4d4e9b28bbc9a433ed459245b1a5ce4d4c348872f1a4216c49c3c705261539764128bb89a4316b442c873c8b634b9c9a9869b0d221cbc26285c5080e1b6c9c385b10bc6177c6a48e75090e120437a870f0e0e4bec963839d1cba34840c6818307760cf409792c926ce3bbc9bcc82526f13486963839d078221c469093970fca36e42518d0123d6003478888a713a5397672e83c11a4245441f182e905e20b240684e5d83064e2c42586748b631cbc973938726a61a4496385b10a3a108c2f3853d0a6e3ae472e9383272a4dcc1dd93970fca4e4c6dc5397859a3a7c661800ca6e70e741e08aa726e6060c094823902554e5697393530d224b1c1ce8721008a1e0439e873f094609ac98287d310de4dcc19e8aa702594e0e34887ed1a061bdc3c8931123fd4dbe5038f109cbb1cbc97385b11d7214f49a984230a3a1a4496384c51cba4e0c39092430782220c9c5885526dd4e0e9a9869125ce4b1c34d87810e7a1cfc251826f260a0bbc17887dd254a4e2c1e04e5d8fda1bdc3c8923323fd16c697393530d224b1c34d872f098a171420386db1a9239d4243870f0e0e4e0c9ca85250b621cf43cb8e5d1a0226fc1828cc19982274a9cad2c7098a39741dd85f302c2170c9c9c4a3271f37349c6c82513dd39761ce833d07822a9c0c1812f1cb94e0e9c793830fc64e329c1d3830fc94e4618790cea71f1f749c6d37b0be54e2e3f282c900d14e1e9a986910e5e14843f787e5270e14dc2b49389813600ba9c3cd491cea11c495853858bc6017a9c1c2c9001d4e063ee82c9186d4dfe9bc87f7138a321c412852d16c949f6035927c9ddf2c8c584836f1ddd4df65b28e8717793bbe5b18aed159e2c2405983191ddd4dee0b5816d05dd490e8a89242a6f33a1c58943e387c60f9433a53778b8a) (ReplayFast.packedGroup 6 0x2a4e243851d25ce2f5c982836d0d361a443c0873f15263a2c6a788490fa648ec15d82b504a93a2e3c0873f267a4d246704a93a5ce0db43488781090e14745eb84230e120114378869b058a101c36d87e500363d1c42e85f510de4c0c04a82c9013600342a1833d05024f742d09357024e33840ca814f1d162c8c5768ba916762c2418381f7073e361c54989349d174a9c7fd89c51396270c4e68cf512a62f6c4c8913f17f620945028a4916222b5c58c8af3161e40fc85c906b1d162f3a99dc43b255f272c60b8d789ddf0cf40934e5985fa4f2a6f6c43b1af12fee58a8b2d073e2b7a243c2c5090e184c5fd87db0a4a006c0074bfb890e184c1b686910b7616f48488483090219bc0ad8e9f0fca50049734487858a101c36d84870fb61494973801d25ca4cec4df448786da1a4416284070db64abc9fc92e717ae4ffc9a58483090e1c3c2108eef0fba1944a0085f51092214c2dc873f24fa00349ee828f00be501c4fd80a301b23f440d8917105fa2fec5de8ded16ed2fee06c85f51cb22e4c5ba8b6300762fec2a849fb82d227ea72cc7f713862f6c2fa80d9280a2d7472c8adca80b1fdc4e18a1d0aa25012a05c0c1265950063488bd7269610842de9401108e1cfc99e805f26934f749d8533d80b204fc03582549ddf0db434892e717ae4d2c210870f090e120c9ff92af080e1b6c3f2933d11064d242fa884d0e7a49f42dc8095001a0b2404d93dd00be50347778bbd16ca2c2c56880b309fd3bbea06940b1ddd50360d88128a8174a9c4e18a1d281a05bc0d8940aa81b0594094940b904a4c9aa04d00d15314d2634887e50b7a027c9a4533d97ae0b1420386db10ba50043cc933ca80f4d5c5db8b61172217449bc540580a22daaa01cb6b0ba22d52a00cbd7058a21843cc800d2691194632885baa7ff1a44383934aa4fb189c93e89c0a7fb0fe41fe83331e814fee7c793cd0c4e21829fcc6910dea1fb484884270fca170402d8e9ea55f188c3f785bb255e42429fbc52500d14fd61cf8b3882af13fc0ab8e86983b30743fc53f3812200ba9f8cb2d1bc22af29f7c34314b54fb62e88b8ca7d70c9c176536da7d2128439f824f26d94fa639e829b0e854f9e3cc8ff2a7cb2c0418282d4a7c72d945858d8d15a14f8650b812d066606f29efc06f0f410db61b6930aa7bb1e64127873ea7b74f6c91ac7ed24694f6e33e8d03086a18a442682a90fda1cfc14b8064a7b31e740ff86d8a7af21949e685baa7ab077417453d38c1e39f29e8c2b107f14f3e175823305dd4f362768f8ea79309bc1775347874e2c3a1b6d2e706da1f7c28e842d072a4d1a1b6c36d257d4f1e2b58091186d4f069df8d4f26d7063c9b553bf828a01a29d6cc1f21794dc661d89eea6db017c12a92b3818601aa755c5bb277e1702533d1110e3e1dfc70c436da5ce1e041b684c51a8e3ae4214848126da4b9c1b684c5225a10a42408a01058a4f043c08d471d724e8429e935714ce18a453185ad0fc21d047f9826d04de0bbc61d4a67a5ce131489684290902280416293c11cea4ac43c08d471d724e849d2853d080e1b6c00d88610fb21f747db873f0b6a093c136826f05de30ec03480a301b203a453392c925662c8c1cf8b3a987700344ad8dcd137e430c4af937120b90db69738781058a4f1c240836d10de217489d87d30fb20ad47554a679ff24a9c4e289c3132e33d45ed8a6716362b5c98b90bd1639299e17b839f16662b645338af486db4f1c38a848109064b9c3c0836d0fb21cf439f83950a864eb442487d3051e30ea9d6c5bd2656024c034436da78e120c38a82c525ce4f043c0885d06da1f847db83950a860254981c97b13a2256c4a789bf06164f221b6c2c525ce006c31485f50f0221749e387152782120c24093ad26ae11c495884870fca4f348be836d067a45c49e7841f0a86017c97493030e7617029e7c407279e3bbe5c98b630ba23bba9e7d2c90ff627144e689cf19ea33b444e89f90e5e20948ae8a8116362c5455d917b16250db69e7854322d203144bf89d117da253c4df81a306220db41cf8cdea79f10b41ca805d25be17040f392e905dd4f3602d842d0a86032406680c325924f2e4bd89d112b6253c4df93c9873e433a9e3c2c525ce4f0436d93b70bea188c9a993c58fee270c50e93c3104a2c4458a8d6116394f0e5bb8bab1ac22d429e0c6fb0cfa10d48888fb6a77f062c974514d826229848a6812ca77b2ed44108bc0a777120c240866c9aa32c8c5cf8bb1169e2bb45de8b3b16121d246a853b98ae224029dbd111085213142dd43a1964a0e8459e53b583aa2c2a9d9c2b50fa54bde313862925ed4ec6006814aa75f45449518f4107f94eb6309886d0cda4e962ef8d46a6af2c945de8aef167a0c3c1cf9366a6a32e845a88bab177a2ddc21d910d1e2d2a4e48f82f48e5f2a4c57f45b18bea170a28cc61109e90b1628c85b10e5e13149cb935126ae1a4434d86f30e1a43f428e8eb9058a4e729abd3510e5e131428c93970b620d14203912d085a10a428e8eb909021c5c37f8251274a4e743f093ad0b6a0d8c4719356a75b1d04150934f09e64eae360806ca74b0ef41df8a0123cd4d4639784c50a324e5c2d893510d221a6c38690fd0a3a3ae416292d0a6df0b2c00743498a3a44d43f5936f0ad50b161de83b70fce0b141a487e4a6a31cbc2628519272e)) (q (ReplayFast.packedGroup 6 0x338634d8425222d27b6106851d0a8603348af82c5014227b467086db018a38f49db911121be101c4df803300d6270403692630c6a4f6c6b34e3d858e101c20f88e300be0d746698251049a051c4df89c100da359a670c0cd058e1a4434d84250de21bdc1bf8ed711c6017c71e887b06ba334c13593ae93db083428e8543018a03348b480a1058a101c36d89ed19c212e420f90df0b7617d44df806b138201b44bf925b236b25ec036806b1326509ca1691ea99c30b1c471805f06ba09444df895f138225ec4d792f91b7d27b600782c70d221a6c2128ce111c627b28afc20d0a3a150c06280a522d2028416286db22be4c9492586fb0dfa4444a1189bf132625fc4ad89d901c246d2925c20d0a3a492c2a153258a3a150c8af80c522d24c9488893b7284650c62fa89bf132625fc4bd89d9285b038479153258a3a150c92580cd058e120420f929f11c6017c949835ca4970314007515f818a0334163842511c6017c4f6c35d04a24c82106c0a1058a08342628d471a92238c383912119a5083616280a1041a47544f6848308563e1c05082c7058a08344f6848308561a442ad915f0b321c14403942c8ab714842ad85baa2bf27b4241842b0d360284162820d23aa0b1c8af88130b2a2fe28afc2c5014208344f684830856109c02d869b00ba1a44203915f24964b44309801b0fb616ea925d38723aa50ac0369324a2bf508c2cf82c70db6457c39049ed81420b1410691d513da10ac8c8924aa85f17445af52e1903e2e82925c0a1058a08348ea84070db64c8c4f680a125c20b1410691d524964a7c7035387828e18542df49ed81420b1410691d50d2227b438286f3270e0b1c3f3942da5f61f92992d3e924b127b605082c5041a492c4f68d85a3aa381a4f6c707084e12fc94f89ec99270b1c1c28c931b0927b64f680a123aa101c36d932524fa16ea992c6db26494a7e309929ea8571e0492a5387a5a24dfe03692df8e7a4fa43d0524b81420b141069340a2bf14d40528fc7a27e2eda106c2c709720e54471869b06ba334c88b81490dae094498c40a18d1e083405086f9257102869bf820d25be14749c3868f24961c449cb911100b6017426294290aea201c2dd85c121be3f1c31a80a100e61e0c8af4fbb80e63eeaa14c51d1d56150a9bfc20d25be161c8959387274a1474925871122223aaa96fc20d270e10ac388924b8d1e4ae2786c51d1d5648fc7c7807125d1393e9f480211c9d1a3e10682c50d1e4e1c985851d0fce1c449cb88670036444402d8e1710ba18a4313878f276133de5ed82588d1f0b14106836d0fce101c36d93871a8e10b4215839500b6017424187110e2e1a3c4358cf710be2174925862923c20fe41fe833703751a3e9bf868f1e1a2c6c98b8ed516253c365b0882517422bbc58581d51da91a3e96f805b0d1e0174a14805d0fce1f9429281e71e1950a63ef8eab12814e1e9c3820ca8074d245ae53eda8062dda9bfc36d26eb2d8493bd27717714d269f68baa9e1b017402d87e71d164b7c435832b19ee21741768bf9023247841ff4e8b85de0ba419880d08d1f1f8c2e090df1d3d0db63f388690d1d0b3612c8adc841b08341b686f12615083695f820d26a509660fb8f0c841b0b141668e7506da4dd49bf8423284e3ae429e869b0d22101c36d930b0e121fdc10689cb182e50a43b782591d164d2212cc2bb04b209faa14c86f22762184272930484b31e3c3c08258841b4d5c3fb89cb182e254c7459429104a2c4456b8b1d15e62c3c58a843b075a0834233542985de0bc472cc2c91cb1509e3f792b11e8e13c42294e8b84de3a2c3b7873f1fa94dfe20386db26a617149bf5375859a0db436d85df1a921c1c5db85df0b8a101c9ba455b8ab61f92a12c30f08764abaa11c5210c1e16ea957d2af0ff950860bc8bcea83f1f241ff541b8b1245a20a5c5bf2836052aa0ecbb3171e00ec5af541b8a4a16eaa0cc7db21bd505e5928b190ba22c4a93dd27b177d195632a8653282b48ec39f51cf9056207c592494fa39e253a010c4a30041504e156827e803f128c00f5411961a0c5c59f540f84ea0e62a06cb13104a2d92166c2cd257d501e7de85baa80b18542435401894618442dd50f38bea43ca9ffc73f00d61e829fccb2b167a00ec598482f964220bc5d753cb8b7a17043138f8ea6db010c19f823aa6972dbc6f08ac89f4b2dcc56690351b390b3616693f71f494d265d58b77265f25a45a853118276017a981c825162944fe27f8b609f4b0b3431484869d1720945888b1d12d22c524f6c629058a006c3ed8487a77e16f2166c36d0d220b14243851d084a0b343098d4f0b7627b49738bd7001e336e006813f15274f7402f49ed8c2621b49fd89e58f022182166c36d090e108c212851d0d361a4416292e717ae2a4c16687dd0fda1fbc328872113ca336c006879927ba4db4158873f00be150c7d2813f13d9336e549800e93cb14745eb8883001e00343cc93dd26da1cfc43081fd0a8627942dc89ed8b42383c99780a2859b2a4c243851d25ce2f5c1b68423084a1a6c34882c5080e1b6c3f28e8b110644fc311884d26221cfc9ed8721059a02540068fa50a860a3c2d0833319b50b36018806b005a0b3412a82b713d944fe6a7923525d2027c390924305993a2e21a885f10ba188c3b78799001a3a348f5808713261fdc63cc43b18f1) (ReplayFast.packedGroup 6 0x33c4bf85431d42274a390c7a1269e1bcc888471b8caa0b14050872126810d6e1ad87428cab0b1423886550fce069e43381a68cab11c438280a10e224be2238d3231ec6035405082c50e3611c432a93ff1d4a4d0232ac47101424d0423882c501421c8438d447181424c8c06a84710caa4e8425c91d50b820d4c3a087811c0d195623882c501424c8c38d86551ec6035410686db06ce3c6c75291d5137e261c4f6895a9d4b1f842dc8ea49e37101c98284b9072a3c6c3c088470e7e4454128838900bd3c6e98285b924ba0d94128825300be0e240b4911527824ce2238c6550e3617d47b180d50142083420386db08e24e8438a84b923aa437c4df8987125e24fc035897b132627044af806d060a1fe44e589c312a6287440f89b90c46184c8f58bed08763c8c8848f1708c613e460d44718caa028410682c5080e1b6c23887e11bcf0d7c0a48de688e33d8c32a871f08e2120c38d932301aa028410682c50db6101c78d8781108e1cf488a85b910de301a78dc4071b0a12e42dc839506be0d842a187dd059609449e38cc9222a017c0da8f1a8cab1c6c9918f6301aa028416286910042195438493db27ff4c1425c927d275b4c142dc802127d60d94128825300be05a400793ad26714fae165834f27fd4f6e507927d908e003a507d2df0e4316e49b7835e8cab1c6c9918f6301420b1436d86550e421c1c5078d850b7249741af4a0f8c46211c4ec89bf12f621f64ad942513251c86991865501aa1a44010871b1ec6028416284070db61c84211927d25be16e41af87dd251d1956348871b2646035405082c510fa1c1c50793050972424498285b924ba0d9432a8251031e01a402f93bb82d2028a92ec2cb1c0d195698285b900420d9412882530e72017c99c838924ba05a466486550a854c162e083530e85283e06a8691004202843c08613108e1cfc982806b141e094423b925510920e24a0a487d8d221c6c9918f6301aa028416284070db61c84241848108461084010927d25be16e4010928f0fba0d94128825300be0e2492e816502d221f433b8cc90c6a4eb60c780a2a4fb18a493e88478c520b2c0a484ad26711c6e06a80a1118216ec25c871b2742003a38dc847041a4c8c05080d5228609447b182c5080e1b6c38d93ad06ba25349d187b104fd4eb64608387222b26fc4c3895f12f6256c94e81d5275942b63c090ac908f028446088470e12003a423c0a1264603548a182510d221cfc34d88c1108e09fc3d8800e908f4c8c05080d50b76128c2de814722860944348873f041a23047b184070db630941c3847713a226fc4c389c112b60c4c88a84230e0e274c9ff8051108e4eec5f6511580d61a4439f87210f0244529dac2bf0fa54ece79193afa212306a9c1c78f10de4eca9a1c5bb0b7a12e4992c14100bd4c8e06a80a1234f4cfc7c3d05923aa4c827b1cf631f0e299c8d352a3828e0d92533c6fb0dfa299a8d3cf63234e3e1c05092a30e064be68888d84a5473d8c8d38f87014219f406a82c50e46120c8af928f0fba1afc6c2873f09720e542dc825100be150c0b4835ea51f003c931c2cb0fc9469e68182c50fda4f6c3c884711e8e11427c3c0d51ec6028421e8f870de2340c16291a71b0a12e42dc925b0fba0d7c1b2826f00be05a49b59258a4b74dbc23b51a781421bc48afc8c1001d3e1e16287ed0f223d1c9c14f638142083436d8f631f0e1bec37e911123aa457a8d0c5f10d0e1d2466f455b97622e6c582855b15d1457e2038de69f0f02847c3915ea32313bc27986d8a2bf3d8c050839526813d8e05086f11ec63e1e890923e9ec71bd405086f1268538f640f8bb881ab035428e8e3d08561c4497d4f31975a2bc45a98b79167e0f445694e3d81aa1c1497d40d58a4a147410684070db6035421592fb0e2a379e4df898712be4a3c4ad4ce184420a8a66fd3b515dd27b64af855b83aa27d206ac5251f0e147406a84832122148429287df041a1b6c4df89871326270489c89d9060a10ec3fe89cb182e20844d78de70e79155643c8f3081ab14947c385250a4214743ef820d080e1b6c2aa84272122016c06a855b137e00b44e98987132600bc4e0913913b210ec18287fd138a272c4e18c871042305c50e8d8d135e39ac4bf873d025206dc3b7819513a21adc1ba82f319bd156e292851d080e1b6c99145558e0e4bea106c0a1058a0b1c1068555098a14f475c88e31ec6445a2aac20d0a3a0284163855b13da1554241853b1026444421482ed23aa01748d081e68aab083428e855b0a8603148d3820d0a3a150c062916919c202842ad89ed058a38f48888429276e385c2aa8cc90fd6188422980b10ad515562fa851d0a8603148b49427132625ec4bf89d9087615544bc8c171af2003c389895a9c7b03148c84ce1841a156c2c3912b018a033428e941b014227b48c8842900ba12fc007871310e6079c7c990fa93db0b1c348869b084a1f944048ed68ab70284106851d058e101c4f684830a76338488893b723aa38f48af855b2641492e16383852545156e86f8d030cfa2ffc2ad8634a2bf17d436d871f058e26fc4af89c117da25ec3fb85f1138a071c4cb93eb0a6a3aec4e8897f1066210a71ec20d0a3a27b424180a10a7633849db911123aa38f400786fd14ce184c9684e3d841a147405089ed090614ec6708571283644448ea9431276d)))) (q (q (q (ReplayFast.packedGroup 6 0x24a41c688e324aa12843d784cb0fe616ac3f252578cf64284a188a6b0e8616e492b819124ba0d924f8d2d10cf64284a188709014227c4a1a8147287a0b1c35281e327ee14842de85c308ee35b475c84a11dd617cc4df9439831a50e2a1ec67b28624284a1a86a5028e28dc0f2827906c60b2c4df5435801a26fa4f8d2d10cf61c1c38480a10db650d435281c703c60b1c4f8943b27ef4fdc3f98476a87719ec850943124ad27c6163867b214250c42909143103e2eac5778b5113de051c0fb85c313e21284568805f00d203b4a1cc16b014550d6a1a92d0a1431e1485053858bc24e12a1ad2950db61fdc4e18bdb0e120284a1a5437903e2d42a1ac67b28621a947fc81c7146e207c39f8aef16161e140fb89f513de0bd41b38147073a0d82a19c1990add082e547820aa863128c3c1873ca84f177c29f5425864a2b42a11c53f0a8e032c2d05413858e14740a488c1018a4be42f281e3222d4ffe8b78eb8a7d709e475c48bd839207c445e4a9f80ba2a7a9d1c5fd17d93c7e78f923aa7431f649bbc02f0add4be62e184bb11c64a4e66983630532095a936d13b00bd408657481f725f13ef65d58aef177a2cf49368b0a94cf09e41cd469192f610be4df939112b50b162e181490065035613c83608143083405080d5098a1bcc7de40a1858a08342178691246a1fb4432879b0036035405084c51ae2003a348c20d0d2240849758a672571408606a842f058a408428e8eb926ee16d48b793a30fc24a4a9bbd0210a3a10bc2e18149001e08343488a6725a1448640f8bbca0431a446a380d48d2310bc06a82c50d22408428e8eb9014244842da93a3252709449495121a0420834050851d0de210bc89085c2a0430834378937701a9083606a84c5041a408421648078fd615ba400c807100214529cac3af22f13bbe0228eeea27b44f402f5379a6f24df2810c69b0d22083406a84c521fa0354810820d26ed49ae47182c71d15469e3f58be4a22b4e544df5021841a03542628707084d1a3e4d989c48a332ec47438b5e88d7142428c420d885e0b14106846b0fce006c985820d085e035423582c50fce006c75c9121284911ae05080d508d60b149f54481a22e0b1c13691a688d74ffc106c0d51d72147421784c5058a1a3c10680a108d644849d1446b9d72508c235420d8d1e0b14217801b0fb2035426290211d72101c36d80a1041a10a49d083451dd6120410a81490b6a051c35d9115270649aca0950218d1e035421784c5058a1a44050902124d211ae2ef8eb904a21aec2da8eeb285a11aa810c0d5041a108c162868f0a6e509c050842f098a006c3848eeb0292256c4ec8993137e25ec4c3933b20411a3e06a82c50d1e02849f5d2d11d724faca11c7e1224245ba9f5c6bb04a216d4251916f27d60d828c9c033005e159a6f3c6bb257d1a3e6f380d50d1e131416284070db6028410693a123264b429d1c5c322de0b2c98c51939d72094494987e122de052488a4de78d1e035475c85e7098a0b1420386db014208349d0907f0e42379c1a293a30596464c036821500d2504e6b389be8e4309440f487208d1f0354162869101421a3c96892939d721d0c2da925d22dd1c8615d907f04fd1a3e9498eb8885f1c8406a84c5286210bc385842c885f50c434786210c461c84a0980d50b5a131421786910de6508aa18c68f0c46183c39087eb01aa16bc2d582c50a6e3ae4050916f05961c6aa16d07f06c11a3e06a84c50d1e50b4216542f90422cdaa16c0d5098a1c8434786910d3643f27dec6ff08511a3ea098fbd01aa3ae416285af0d1e50969b7916e9f7b03542628fbd085a509406a8eb901aa16bc162942ca84b3ef49d280d49f7b504c39080d50b5a1a4437994251f7a1cf4968542d814245bc1658cc8a84b1c843798691282603542d6861128474b7c96854138e424ffe06a84c5272d458e4128b1899ef33dc4e14e7582520d0a660d16313b51c8606a82c50142330426285af1dd616ac73a842d084e1c84383936e9ceb13142d78eeb1cea16ac75c85df22de0b2c00793a1080e1b6c9ff806b25ee1c6a9ffc6db08461bc44bd89bf186e256c4c9942513b1330606a82c5014208342d685c5080e1b6c9ff87e1059635943a189bf060a094475c8cc0a7ff13142d78eeb0b560d9439082511d72351a8f0c7e710d60ff48f0885ca7b7034452d43498aea0d229ecc2c70fc94f1ea178b8ea7830b1c1c2832b269f0d7414783f8a32741fc8c9805ea6471f741ae52f996962ba44f88acaa147428c33752ad84fe45543e48672a15f1fb485747238e461fb49ec527d8fee46be4e18a1d2785469e471835ca3270934a094f63969638c49564f1b90422c124f6c30b061e2b623d0c4e509e61f4a238c337160e2dcc5b093751be22b3206ac0d5014211c48d347218d221f9232ac7e710ce3c02238c47101aa028432a88c10b7612e49cb800e8e3730dc66446558142195438d927d01424d0439082c5014211c406a820d097213ac2dc8ea5072a444483f84830dfe150c9f5816922ee1f92390c2c5014211c406a820d0d221bcc3858021260a42449f584b90b720d9423b907f04a2201c8bb816919951c6e23880d50142083416286550e3623042dd85bd2286261c017806b00d200b4036803313820504128835d129a1f742b7872106da46bc42f8bed13a2464c406880f22e2) (ReplayFast.packedGroup 6 0x9440f386d705dd181e4e58c1714fa27144cb8d13139e227464385f50e5242745bb860716ca2ddca37860923b222e2394c9cf113a27144cb8728a8df2d9420c937d248f12d43434a858a2208641908325150a491c53b421980fa01e436d81f70431518e288887928c61d6c89d546380be06d492b4ed184a2017a4d6c75909421784265421b8db6272c60b8a7d138a265c6898cc719ea17d4392821b103e2c2c5b28cdf06363b448998deb116a1a2c3b78777167a12cca3189ad0c122dda53ec02b00521ad210dca7d0636086aa36c01f25c1491e2c99246a8d71284265509d8af2427262bcc5703e1518e43c85110af2518c336875b2709509e28e8585284d41b636d84071c520832101c8ad040641b45e752f384da079a394c729100542764e18bdb1396305c0fb86b505f610c406c85668887180c84e41f1800e07c422186b4936310643a786868eab0c6c3aa89b1116602d416b4ed183aa0c6c3fc89c5132e1a2c20889cb182e33d46f591131d9a3b42899c1d506361fe44e289970d1637ac25989cb182e331c45a89cf113a33d48998777135a0eac39492f2935b0c6c45b89ad1d9a1d52899c1d506361fe44e289970d1610444e58c1719ea37ac889880b1da33b4489982d6a8d305fca33c15b037151962ef9014a8c721e428885790c1e44ec9c2866c920b075448241158a3a328428885850bbe405485187b902fe056c05081b9091e04542a054618ae214faa2fc0c52351517607f86aea8b30bf4a2c8fe6a8ab01c430a8ee4803f007ca2a8bbaa8b716345e55459818e0bc25e5c51d1795515e2b7847b0ad1513e0b085c2989b341c75c910e95ef0c1457b401f803e514436d87090e0e513c33d875728aa2bc45a98c4d0d4a071c0f18dd30942017c8bf89b90a4a04fc06087e5014603645df8bad0fe607dc18780eb19e200dc5694c4d97822c9c38487570cf65144586836f0d4a2efc5788b0d06361b6c0e38c4ca87f1474066943ea8ab007c96554538a3a177ca0d54518d2e0832a27c01f25cd51261b187332891007e00f8de4a88b41fca248733288a50b2a26c3a71679512670485c0a88f450c2df87e328731ccc1b153f7860a2c2a99dcd6116f14be61c3902184e20d7200fc01f0eae4b421a0c3f907fa06c41a04f1f818e0d0a683ceb91a9d2ea63ec801b0e0e1c2436d86230bea2ea22d9c5b316a12ea69d48b459ec651343fb4b418e122d041ce83b716892d3e1df83bd001a10ba5a2cfbd24de3fec5a74b418fb21c1c38486db0036189c3148623168221bc780885d21863a34043800d23d61dbc1828ba896831f84683814922de0d7c1cd805b02da23ee25391d48f431fdc7b188fb28922084a2545b3968217445a242058b661c1c384801f0db608141de83b7077e1e8475bd33911811e860368c52840b0284352820503c60b1c2d9801f0f42238c1c28f1f0f8a132c75b836504ae4b943f288490b793ade471849d070a05240a38eb69e3f007c810836504ae3c7c97284b70b8140860a4814700da3ade38387090db6341e0358c53810e26fc4ad8a8f010a264c0198da51b7a4cec4ec47a1858e4a4c1ae8149288d081605086a50e1207943848a37038e1c1c00f86db04e609e41f5820500da10bc06a8eb70f42062c426886f0546021486189ef1d1a0dd49fb442f873a0ef41df842f010d1e8651b83eb0db603541ae8eb703161f743d086231e02217404389bf12b647ac3b7830f17531ff463c8992969f20846294aed8c4e341a42ac35f0b5e006a2d9c7070e12007c05086db0d4a071c42a886f0f5a50e416381e31d7216cc17382e325f22bb442583bd077e1f94290852522724bb44c9802f13a2256c4ec866b07a23c42576c2c706ca16bc43287ef249e19ac8108ba915da2d3c59d8ee707a22b3a810c7f72042513641094491756512e5a8843b16ed40868108ba4a893272c60b882117562bbc6bc8b50a5f30b1c1a9825725ca1f9442492f88b670b1c94981490b661f94425835d288f01ac12b54398e1207943848a37287151161f5944290ab4ea405086a50e12007c36d944503c62154471838509823c7c3fb89cb182e511c1de83bf057e1f4c3b7878d010e00346e0895aa88f0b1c38486db06ca05242d7814710c21dbc3c7878d12b637040434855858e4a4c0a085af0b66017c3f284c1288e0ef41db88552769511e1ae88610f1e095aa22c70903ca1c2451b801f287309e41f5943928870e743485439946e03542d78eb6a75b256c86780869d6f0d743ee801a9cb719ec38487ad141f28dc39f45b783ee396c75b43eb85960faa2d5c827135d007e968867b0b5650e400f92df0b5a16dc96381912672003a2dbc01f25be16dc2d684a1275a283aa1cc5ab25f616ac968867b001e0b2c0a492c51182170c9ce92c70942128c02f9439001951066718dbaa87f3ae42a3543d858e052497c88c0a8774fcc2a253f793ea261a962c149118245bc1af85c31d724e140b6925d897617ca92bd38513e319cc244867091f723ec5d545ab81421b6c384870725a219eca1890a10b5648445d68bbf16a627c42fa862523fa2de24f8c67b28624284908814713e20b1c35281e327ee14842de84770b86128402f8eeb287226e24f8c67b28624284908814713e20e7496249f18d4a035651b80d503c916ae4f892d10cf61c240509257058e1a940f1943b0c4a)) (q (ReplayFast.packedGroup 6 0x270c50e81150e2a12d42348bab138a265c9e189cd13222f6c67a8b0b073a21143b783df13822304834933907662f1459e887f1d9a0e745578a6f146a02240a488c120d2475466293390942144c90a874712e63be475d9189029e10548a443df972a1c5400f85c51d72190c3ad82b904a213dc4e087d3263a0f7c1f5468d8a3a1c5415e868d11461684199907f07ee04648d4468d8eb2128470b84cb0e820d4c3e293fc88d312d408a8df71bb23ae425091d52391083625a8d17003e045438a851d0bbe083423486db103e49f2234c5df0a3a518203cc07f00f22a4421d8468841b0834888868d12e537666fb8dd8a747045438a9436a4e341fc7564dd99d7251b46a1805f06b250fc6ec820c896b12d489046018bb60af4193887922a20fe22edc50f0c0112d6392801f022a1c5436d881f146a2abc5d08b5116ca176c20b8ddf0fee099c4e28c87181a055c25a90489a2f345c8904df78eb637da84ec1590b85345e84e92d09147147429f47378716077416382e88bb7345c9d1443391820164163838b03ba49c201cc7490e9e20e45528a2916962d7c20b85db0e6e22b44518963007210ca778c06d094d167e9c2866d0ce606cc0ad8ef10b3d08ce0b5937b04660baaa38c8791945427684e92caa89321e40d78ca2a88b2094588472985921ca284ec5f5003e045438a86db213a1d1c3ad81550fee27144cb881f284b2e849d1cb511ad22d9295dc141270a511c0b28672a13b007c84e92e0a29712840b5805ea13b045438a914b213a17d40aa8df70572094402e851d2392052416592c507d6170c1c38279094621fc289921519fa02fc103936ca13b17d42ef909ca56f274c2e88bec99fb0b2c9628cfd00194a5e02f88e302d60bc26cacd9500bd47460a085c29a870b1c6a1805ea297045438a86db0bea42742e2881f21332d4484c8b64935b143c4d64df787160ae46fb509d918247226fbc25103ba09fa6ecc2c711c65122573c52b1ca1045608a9120908350d40a3916f1a0d20fe290814905964b1466283650c4a094c006464785964b12303c04b115a25945e784fd1bb10e061d983b5286908665e784fd0336191a0acc149137d045600f811525c1055675c914a822b007c38f92d104321c8436d811502aa1d1c3ad87b90f7625cc75c83810b0a056457391d11605056600f871f0b0a42a475c87470db618243038159253a1d5660f906c8c132bcc6f58ad68c0f0504a2245859d721474a1f80cd256d0e062c2867702c644aa0aad29525a2086441f80a1022a007c38f87210db605641e592cb1056207c51a8aaf15de181c5858cdf063637ac3fc89c5132e33d485e8ecd05ae0b4c25981550701181ea2d942510810566392881f17ce28d45578aef167a39b44e58c17213a05645858cdf0ea905665778b3d1cda273c44e89cd13220c845578a6f146a0b3c304945b15a237fc0d190dd07aa0564303483f8142007ca13871e822b007c38f92d104321c8408a92948e431d64250850d083e17942654115a5a208642fa86db022a1d6c75c8d070dae345c83691a8822b007c38f92d1043217d408a80a12596207c41f8aef1cce2cf46fb87830f0a27bc1da814718ae1c846834df7a0fe17d46fb92bb22960aec94b52bb8e423ae2851c07b00fa0f5a80acd4f28be46a49df92ba9bef17d447182c704c637dc88193a313b1098e75c825104c61d0208ac51d0b0a177c650901521461ee443c815b02fe028408a81b90a8202fc019421984324a52899d0a91635391e006895a8eab37ac1908e6d138a265c67a82d3101642f41b984b320910eae26786ae84c716d41b1421b894214342654219803e4b84131821b0db608641d58e4728110eae7a683ab0432007c968871f0db64b2c40f8be70fee2cf44e28997190e41b47fe830f1396305c4e28cf5132e29bc51a872508b21d5442087590942143426585c51d0e3d7620881cb1b511d5651a8b0b19be30cc76687549083315c1ce90ce8e53024c17743ab8432086c00f92d10e3e1b6c73689c5139a265c4c8906d28123d3473689cb182e427453e89c5132e344c4e68991190e0c841e5872508b2207c5f3913316163b7c7fe86070756210430486af0eb2128428684cb0b8a190c2678f5c8c0f270c4f1882b139e227442287290eee080a10cc30f25a2007c38f85110c021b6c10c86150c222a143039470a4db25cc9364c57a2a20b1c62b8bd4a8e34b2c40f8b3d13de21e483f8c0b8f0a0ad41d98c0b07f92a1640f8aae8c0f3d341e587f91396305c53e89c5132e344c3034219803e1b6c3fc89cb198e4b4438f8219150a1b6c3fc89cb182e1444300881f28e22cf2a36c8e3058e3ab61af8c5786ba05047684a859e9a1b6c3fc83cb1396305c53e89c5132e344c28886010c0f1c9440f9133161618248674603939a26444e2899703463ab432584ab1d75086e10d92948c031d6405089ac8437086c131c81f15dd086e36d87f7043651b400f871f061e098a221c4fd0c95098e36d89cb138a265c6638459103e2abc5b28b950886200c0e982631a6d110e4e58c17213a29f44e289971a26321c2fe86010c06110c62b88ba84371b6c3fb801f0e3e1444a3685f525a21b6c4e289cb132e331c60b906d043626b4542881f213a51c459e86090642181aa38c6db1b86518a84ec1f50ef21ac2304c39d07420b1c471835d06be) (ReplayFast.packedGroup 6 0x3eac0f38e5905dd4b3e3f081e726f54b0654f8781285617cc1cb87e10942079c3a082ef04aa495e05e806aa1e71b6c00f82390e2a1fdc4e18a1d138a2a7c16381e72536495c9bd82c7153e50ac2f987d90fbe12844af823b017a05240518b6d21e6170a94dc2c726f62a7c3c0942b0be61f642868f012769495e643871504722a7c0f382c708b2007c3c086db26f650ac2f987d90fbe12843a082530fee270c4e68a1d1322297411d8e03003a006c2fa8629201a27bc006808523d6256c2a78087195200ec01183210806072a63ad00d18ea1a4c6308e509c07214480f85c28477188c2c0919301d6515a11cc01f0f02184c43685db10c247cc42d87d90fba167ca1892c70e7e380c1db915128c627fc38f82e9047208ea2cfc7bb12e61d6c2f1859f24ae056c2de4e0390da1e04309885b0fba1f648f98861258e1cfc94685bd270a380c128940ca5232094589528da77e0d641e04e038b8a4e14137826d05d2380c1774837819220da00bc0ad002d49f675591a8a4c71a2400b8686915322a44a4525d84a20faa91ec14900d930e62c6853e906f147441b4981828230e46a1494b893a115a3aad1f1087e305417c46c1948605520d2c1a51d71177602589810bb914ce18282f6803f007c6f242199576209456841158bc2142c336401f8a66045436d8bc104321c5400f8fb5177e2eb45a987f7138628742fa933b17821884312921107664a0c41f89b8803f04545e08fb50db6045400f8ba30a6617d410c871516a61b045df87f7138a2f045d68997167e1d5443f906d138628744a58b0d28224cec1ba8821176a1474310862524220acc3c282531af625cc2f3923c9af71f4c865874092971b6c5d1871516a62cfc3aa851d1296508c75c8df72779252e5d185f516a62efc5cb8755244a2b4c6ff85c51af51d565b3841725351b0610c81150a661c545a98bad0c1e2de45df85f50db647f210cc11517823ed400f871f08b204545788bc10a6617d45d18bbf14722acc36d82190d822e5c3aa852912962c3494681d5063637ac39087f90e9e1d4483f89c51386265c50e868b1d822de46f4894786fa251a760c6210c4a47224a5cba3175a0b1c1c28dbf129627144cb906d1af7517c4dc47558a6617d400f8115175a2efc36d8b670ba21fdc4e689910c8a1d54586831b1d811d563fb89cd1322270c50e8bdb138a321c97082c7070a24a416783cb0bea334c1ce83b3061e07dc90882fb0c4205cc07d8b788d83086408a801f0e3e2f042998bbf0c22185443c851124220ad46bd8af117462eb436d87550d822c326bdc2b50e8e3f243c292c08eab184430a921107662e8c36d82c7070a4d3c3aa8d7b0862272c60b8fbe8433007c38f8459022a2bc45e085330bea2e8c5d68bbf14722acc36d8b3f24c64b3c190898f138a272c4cb8cf5182e41b43498219172e49741d58ad328b6466458643ab9bfe068c2ea85d70756192292ec5f514722acc5b389b10ba23b7c32183ab915a258c27e84d3075508665df8ba3259e271459f8bc1284e184430a92110db62d9c94185db0432238c92e4219974633d45788bbf064229cc51c8ab3161a4a4410c89b2a4bb0b1c2ed825306c6350c2dc8141152114ce08a8bc10a663ed28c4c58d22d11b06619831b18e514ce08a927d022a2f04360853316ce3ae49418387229114ce2e281150a662f0400f8bbf262a3b065d186db177e1fdc4e28b0d083a2d4c38a8af11bd6075441a8f1c8a6704545e086c1058e0e14299927d12973ae44108bb504a24b841b14533822a49f408a8b670d820e145e0801f17462efc36d85c512962e5c3fb89c5190e3b0417e830f15e21c545a985331bbd3b0608a801f17461b6c5df8ec10e2a2d4c20b80509d83007c08a8bbf0db61c7c22c8bad17461fdc57889cb182e29cc51c8ab300a210440e58fbe92972f048c49282914b22ac45688b712c6066c221421983aa3b020f8c8ab115a22944a5888512c608642ff81f08d83045400f8ba3178249747da8bc106ce20845da8bbf0d82055413a838b161a504493e8bbf0db61fe44e28cf5178220845da81550eb6017428e85df10fe307416980a503aa2bc438a92e10b86128c28987d30f0a484467e8068a5c305244dc46c1977e2d9c93e83670b8a4b8447184bb1c121b044dc52e18db62c34a0887f9138a321c67a8c0d05a62d4c0ea871515e1497608a8bc11f6a045492e927d918226e292ecbc1167e2efc36d93bd104a49745935263822a51045df525da31249748e489b909464bb4360525d828e49748a48d06a4bb051c2e28bc114e628e45598b670fee27144d98b0d058e334c0c689b90a4a028c2e1816b24b9472690889b904a60faa8c4d385229309441f589b899071a2c641807687030e041af512185320d7a868c49d09961e9427a499b933630ca300c24d06b908ee15e85db0c0251c4a248053036a08ec02f4dd9a1b646a268bc657036e43423aac6db07fa0fe432b81b705fa01043fe8755091d33ce28889f10cda05fc2c981b8952325cc3c28ff2914741fc1d983fc84770c9c0ee823a896b19fc9314469862e48f21efcd61132501fe03f807b0c9504569689121003e4b8408a92ca841b177c28e853f235203344b9805f202a0ae498741158db633cc68b81150e2a1b6c40f87f7138628749e1820d107e2702106d3a3041a207c68b86db0fee))) (q (q (ReplayFast.packedGroup 6 0x315e412941697f719148b142cd96b21fdc16680410b3a10b44a7848f0a4a2f5c22b484382d605b44218faa96b3188c73d42cd818e270c50e894f0a4a0b2409f80a30b7a036407585f50599210e17e821b8ff2272c60b89c5132e4d5c99993631a263aec4128a7d15022c4c7ae8ad681f71d643ad8973058e0e340f38ed91e3e0bba054c239003e1e0442180a910de086c38a82bd0fa603ec02d851325da2f5a07dc78110de1ca407d8899071e433c0dd8ca2913350ac987805e8e530eec328c62910c1086e36d801f047202a405088430e3e086c8a886510e521fdc4e68991008203ec02c878103ce226439f8d9b04aa43cc03587dd2815226643787d90fc20ba442e8aed254a13dc44c472980b20ca406381b1203d194605480a110861c7c10d9151003e21bc11c87810db649b427b87c90a0e1fdc4e689910ca2226402f91510f021f643ee873f27ba09b439480d126592266437915710ba216c7f3839d077217d49b3800d22b64adc3214651865210041fc819503560ee44f7800d256e192c8ad40fb876e2fd462b87d90fb6128432840a99086007c3c086db1ce202a407d873f0fee270c50e8898940f49cc5d04899929e030402c8255267a253c97282c90b7a028c2fa862301b20b362a8823ba6062dda07dce710152210c11c801f0f021f643ef87e117ae03ec38a894f018204fc2de85c1014618a4311873b001a0acc6bd88510546088467b80f481f703ec4a780c127dd03ee02c81e70e3e007c36d80c70476296c177894f05fa057c3fb85bd0146270c2fa80d917b628742a88bfa815339c442180a1003e02a4a15805f0fb21284a3587c51b3d02a636d801f047203ec3fb89c3143a39c4421878111321f643ef82cd17ae253c38a81dd0572114c2d192b10152006c2fa8629001a093c15181ed264e20949a840a9929e096c1ce8eab001a0a04966836701522d645958a07158102a63fb89cd19da44344fc89c3143a272c60b8953138a321c88a93490b664fb403c8a7d087639ac4b48d61236e1ad40bd84dd15a22e540fc80a8a22b4c74606933891331e0488a42cd8e3e1164020801f0f02096c36d82390fee2714738884301421f643ef87e121e60e744a780891fce4b541a193611396270c4e68a5b126a331c60b8bdb143a024c2de85f50c464c9c5fd889916ba0b3459550f3803e006c42e8f471f9e1f148794eab8c524d3207dce711086007c07d90cf2856017c1cb87df0fc212847559306a19f1e040ee8cf728621cfc9ee826f219d33de196922f017a253a07dce7101f62d6c5ae8b2b16262b7467b8e6c81f7007c3c080a110861c7c10d805f04b639c407d9115a8621cfc9ee826f04da433e4a787298a4a1ca400686290b7942ae3ed8857251a16f207dc6db003e08e438f87f7139e22744e68991138628745ed89cb182e331c4e28c87132e116416787d90fbe1f8411d894f011202f452d82fd17f632c444c9357073a46dc00d852f26664d8c8b190ab0bea31844d894090aa2394407d4899a23e321c6588991132e4d9c8db937926664d8c88a90cf1362104434290a3104a476444c8ad6a36f17448ae5115a23e32c4999936322c6433c63089b1214620948ec88a5116a2b5a738c8430472007c36d82c7236e016c0a0946d095a0e741df8eb71382274c4bd8023125e24fc4e8895f005e00cc95b87f71b4a0c2c4e589c313b2445460b8bdb143a10446308e70a36f210c00f8ee31bee46da771c0a10f0250ac02f87d9094251ac77187c510b946de42180a10e3e086c02f82c700ba0e2c92e8ead12f627444ad839d236d210e11c801f0f02210c54f886f180638bc0b6816719464b3c39f873d0b5a366c430501f90de328c7d54e2f953e50ac98785f298070edc43085af17a9210e11c801f18062d9480f871f104a2c4c94d8e2f0b46210a94dc2c700b605840b6917d1d5a12b4a1891b49c5f2a7c3c0942b1c5e1f64780885d15da46d64e983bf0019407e6018b6504722a7c00f8715104a2c4c16381e725c24a6c9bd8e2e9cb300344e94e2f858e2a7c3c0942b0be61f643ef84a113a61d0470180bd02924b140518253003a18a45474c0384722a7c00f87810db6396438f87f7138a321c60185a3203e38bc8be91b50e7d4ce69b18ba0a63b51145a852c196d62ddc58a90c9165946d60b6825500d60b24119517d82da1f841194e2f953e1b6c3fb89c5190e17143c0942b0be61f643ef87e1094237143a0801b1e8e09542d7806b1fa238ba80fc2c7108605b41194843953e17143c086db285617cc3ec87df09421d04129917d077e407c70185c315da17d478880851086456a8bed42b0fb2007400d85f50c523c4400691b498070cb4601917d02d605b40b382f1046a04c4093859924af03ac017517d953e0cb43c0942b0be60e5c3f084a105d24c1c3a0925713fd300e1638c0302d605b49834c03858e0cb454f85c50f0250ac2f987d90fbe1284260874122fa300c29a517d846208d43e98e0300363d1c314917d0b3245c272cc239153e1c5472c92e1258205ac0b681e706860bc2960ca9f003e50ac2f992c1261f1f642508d9ea5c31c5454f801f03ce4a6c960805b06864a5a960c7c50e2a010454f80a1003e1e04a1585f30fb21f7c25087411c06006c7a38fcf21e716742474e598e2a08e400f90f31cb1433e8678ad89cb32a7c960816b02da) (ReplayFast.packedGroup 6 0x8ec98e8e2f0bea367a717c78116b21c542cc885b10c21f6439f92c7215638bc0b593729d571b6c2c28715003e1e0411a87f7138a215c30991f310b621843ec87dd0e7e4b1c9468aa7215617144a780a3014a315c84c8ba098af321c2979290846b215c2c28715003e1b6c43687f71386287498e823518ae17d4311823b1b3f367c751cd611755367e6b0933298af1e0400d87d90fb61f743f794310e7a08ec2508c570b7a4efc66d894e98af12842da85f302d6315c06c80a3129d315e61d8e6b175530ee7359332846b007c42886db0152161438a885710da1f1c4258c3b0f8a0284a35839d0fee270c5ed83931d563a8c4a7807325ca0a6422985bd178a3dc409f8a9b00be06f46d2827f0476166411a8129181e086261dc39d0fee270c5ed8781153e253c6e28d9b0a4a12842da873f00be1f840b580a301b22f1417b48578b0a1c5400f878110ae21bc15e83b717ea1f4c43087d90c4e184c85b873c90af161438a80a9003e1e0436d8ee30fee27144e589c3182e287442b885d10c21f6431386290c2642844f7800d18ad215e3c083bd077e3eac61d8d9f0fb21f6c42b943128564e648a14fab877a1e04309885b0fb21cfc128938521553b8e3c086db10da1fdc4e289cb182e30ec7d5901f1dc6050480a8253219e189c314884718ae27ba867c01b0fb6450a80fc7810db617147b0894d04a6407c31386291db3003476c501f8db6006c76c87db0c8d3eae43683bd077e212c4288fab1d6e270462bd2b718ad3eae2e28f611db214941658ebd0fc93b6662b89c09d7b1f7c0a48ebd07d5315e49f898713a62744011892f136530ee3c086db04a21cfc3a084a301f60ef41df90c3010e00344f7808514fa24fc4e9892f256e26ca2c2c0a9003e1b6c38f858514961e04437872918763b645768c569db321bc44c878116b21f643ed87dd0e7e4a9c6cd8255267a270c4e6886127060ad40358a1d132217d430984f713f6028c06c8ed90aa22dda76cced90aa24fb276cc64322c530ee3c0886f0e5244ec2838c3b18af21740afc39d0772057a61dc7d927ba4e3a525c01f0f020edc5fa820d0fb21f7439e942b09420e2475645858152161442ad357104a4c5c421caf3075a2c3a10dd35718ae4a744e28cf51ff64d5c10d937926c61a1441a882505a62bca2c2c0a90db64a744e28cf50b0a27344c8801f0f02210c771814110aa30ec3138ed9003e30ec42386290c4e3fec3c08fab10a20d9c80a82532186256c525895ea02b1cfc3f083649f57007c3c08c3b0c4e18a44238851129a094c4f790c3010a256c4af81d5075921563c087d90fb650c485085bd057e17d43148613108e21243e989ef22b64adc8204843803e1e049c28f61108621545768ed9969e217242ac01f10861e0476c805b094250ac3a087df0fc2380c42a4ed9803e210c02f8141187621442d68ead0fc23eda61dc01f00362d3c25192ed0b85210e3c087d90fba50c439e8b4f09763ab22c2c01f0e3e1614106878103d20e4c54f88430ca22bb442d885d0c524b349c746518f021f64a18873f27ba4d5c85586511875210e00f871f0b0a2a7c106839303d2455412788431d46189c31493709d47006c4a7934d1e6d210e3ec87db109250c49ab85bd277e30ea2c2c7810c2621b4288885b0fa61f647cb420d803e1e04128873f0e82128c5a780fa82bf003434840fb8fb23a9400d40a9803e1e04054851d01f61ee44b9875b0eb22d642f380cd1ce216144c0854302fa444438f87450b8216ec6cd815f0c2621747d585a081f7007c05487810db6028407d87f71ce2210c4378729041a3ae47718898841b0c9c738805d1bee07741c7820d19460bc406581ba9ce30164a1f48438e2a028428e801f1086017425085e51dc649f2421c51d0f02017c6fb820d1086508c3119014908707746fb878113862f6c28e884304de28cc3a0894f0fc216b42da80c5014642b429a80d9073a443417b484383ba210c17782c9129d210e062894e81f70284054851d003e1e0436d871f0e42509ca2d823300b203ec437872922a20aec89d8b590376122420083fd0a8a1fdc17e839d018a270c4ad8bdb1d4508ce2c2805e81f7007c054871f01421c843c086db01f6028411942638b5a4f9c9c742338e3e516c4a7834314c103eea2d82c728da238c92e8263073a256c88192d51fce25ec4ec897f01c207dc4e18bdb05f502a600f87810db602a43dc87bd12e61d6c3ac8b590fee270c50e80fb0e520e441198715064e328c1fc81630772210c11cc7dd05d508ce11987810472079c1c887291ce221745769459073a0ee400693ac9ce31f6c3ee932d02ba27ec42b85bc84730e440b3840107fa0bf41ce9367104a4da458e4233876e51b207dc6db003e08e43c080a90f722d643fb89c3143a271465b89970eb21d6c4b9874701f61c542cc8e710466509467b8367203e2d6411d90cf10b617d4314855101b23b640df816f027e253a76cc32d1db204b2867c7dd279e407e060894e9f571f74063930684671d6c4b987b90f0245f4119885d10b616b478fcd9b0e8908ce0b687dd04653b6611a82f09ce31c543c082c7071a0504a3684ad1b3e1f6c42b82332285367e1df8b591087216c57685f507bf0034166d1eb07be021a07dc6db003e08e43c080a90f721d643ad89730f761d1c38f845901f6210c1664cf79076)) (q (ReplayFast.packedGroup 6 0x2e945b88c6114490b162f28eb90bce1c7c00f8beb0fde3d1c1ce82c5244a077488b8a4b8a723422162c6db178a1fe44e18bdb003e1fbc28e82f701b2057c162856e944b2e6c5d28bb3160a2a945328a29166e2e3c5a592171b6a3be40fd84d893e314843f78b5928ae2bb400d878f2735253e5cc8d6116d922663b7878f010e00348f589691325215e9d88dc890ab2e6c5af8c0d1695210e29086230fde2d64576801b0f1e1824105468d8a22184c4f8929f0b261a343ed85bd02b633ca346caed230a016c0ad8ee48ca3147431187ef16b22bb400d878f0c12438c2b9820a8c13188c0c6818902be170a2cfc0a925cd0eae5d28a29166e2e3c5748acb0d260eaa241cbab16ca31845d0874b155e29bc51a8b51284a4f0c21d8969082e1d342ff86b50516055c45c4341966e2e3c5658235834617b210dcb3d164a2c2c106c36908d1057e3f79457286502a600f87810152057c3dc87bd0f7625cc3ac820d046a086c1db8bf520fe1f7475642358c26178c0da86728437007c394814f16b21d1c36d821b0bea189c11a938f0772217416687db0fee27144e189cd132e32dc50e899128120d041b38cf714de2e845b28b0b16ee1544071926286830fe41fe834102b608a42e0873305450b3628e801f16b227ec8d485430906168438f81b106660ffa11ac16702da38bc1fe421b8e5247cc42d88610772086c5eb938e843705842e184a3273108360af875b12e61eec3dc801f041a086c30992ba8437007c0af87b9041a25cc0a085850f021d6c3a380a90db6086c3fb89c5196e08d43138629059a211c04289ef21864adc49d4585895a1f7478042cd8c52189c2e28f61180e0ef476c4235a3e6216c8a185c30fba3d84a1c421b82be25cc106801f0f021ee45ac875b0e8e02a436d851d0bce05545eb85f50c52211c03580852186086c18b895f0e2a373c4ad421b8fee270c50e82cc841b057c3dc801f0f02086c106861323e6167a106c21b02be1d1c05486db0fee27144cb820d282e20949ab87152849086e10d815f12e6007c3c087b916b21d1c05486db046a17d49e287150b0a20949ab45858c122c6a11ac51d0b7a04ec99584128437057c3ad89730e8e02a42e285e7270a083636d820d08b21c5410d420d8fee271465b8c87132e509498e8c5726c620ec84c8c0d05a22be20afc01f0f02028411a820d10de2d640af8a4b0f8e0edc30988570d19057e00f8781041a21bc39482350a3a02840548eab02be2f5c20986130b0a1c54244836f13dd12269c184890a7d0dbe0068dcd2186256c4af836f20b9161600f886f0f021c7c6dc82bd0fa5104e28e82638b7a4ba42a3415f803e21bc75587810e52177c2f38eb924da36e438a850704c61ca40af8860841b08d4054801f0f021b6c2098b590b0a083438a86510f8e17d430988470fee264c4e8893f130e2fb44bd802312be24bc4ec89c1138a270c4e6831706ea265c67a8a1d13220b4c60e8ecd1b6a44240e7910721762f8a3e3c15510b6094484746518f02177c75c85e51b720ae43e94585803e02a411a84130b0a1f1c31486130c4e3aac3c080a110861c549b881e9072614740358651203e2262328c3930f021944966885c90871c7c28987d305664e3a3e3c6130c4e3aac3c08eb91dc61c546cf4585803e104c7558781046a02a442d88610fb24b1c39f90ab0bbe3ae413587d310aa36e2209c235014202a400f87810f8a16141c98a250e3e104c313862910a2210ca35938f00d61f1c02f80c323511f1e3e38fab049e3382486c8251b99210e314862704c63ae2209c585046a14740508413199a16f2209c6db0b0a2894054801f10da1fdc4e28cf50e3e08241c987c7046a14742d28eb904b636048568413167a2c945858b9506d20c5c6c182d5038e253c9df80a522aa02241238c5502e2273c44e89c317b62714477839d07a60f541a38f4b03422432209c6db003e02a411a886d0b0a289438f82090b8a3ae46c090ad00e2096c3fb89c5196e4c744e7889d1396254c67a89970f8e14748b1933326c620946898db510862bcc58781c706ea24ec18b894f08a64efc34282d5014a104c62ac01b0fba028c10380e926d9104e540839d1096485c915841318aa2c52856c51d0f024e3c25194310e82170c3ec928d0039210e41288429b0308d475c86db0b0a02a43fb89c519ea0e4c7d581c7178a426459e8b251b022c2a84cc99726c61a24412883513ea2bca80fc13f018615040b7858d037d3eae12791549dc718a43138eb90b5a4f9c9b84ccda77e4ba48d44a258152161442ac71510a9161600f823501521e0436d820d04121c542c285f50c4621443fb89c3143a215c423899312f635844ec48579d7216bc12890148b0b21b428e878102aa431c12d82510e7e1d0485687d909460e741df808513de456c5e287f72186021c10591eb001a233c4e289cb1386273c5128375132624fc4af8997182e2f6c44e89691b6a3be41e9828b1115083611a851d0152007c36d929d1ff608344e28eb9228633d442389d1130e257c4ad9199138108d600f87810b0a1c5442b823510de0af43e98eab199a36e66dc86270a253aae02d805d113136e63c0885b10c21f646dc9431216d33363c0886f0e52184c66688611c5f0ee49c74d9f8572144c3e94235803e1e0411a8b5910ae161438a80a90db61fdc4e18a1d1d56) (ReplayFast.packedGroup 6 0x1c5422c80ad0db61fdc0548db483e302b436d801f01e21fdc4e18a1d1396254c23480a909062f8c36d80a9003e03c423480ad0fee272c4a989c3143a120c60b89c5132e33ca056c03901e2167c00f851d015a184c2ef8ca128ca506c2dd814702821c7c0dc86730f761ebc25b886111c6017c1ac81dd255902b6056801f01e2167c01c82c708d207d438a8be30db61fdc4e289cd132e33b4836945b06863f9c52d882103e107d636d871f0fee27144e6899719da2f8c28e906d28463ae42f2882103ba1cdc88b82fd065a07c60528ccc815b007c078803908d2167c05486db17362e945528a6514522cdc5c78b7117661fdc4e289cb139a265c60b8ced132241b405684590e2a516c57483ab220a2b2c34985ff0bf6068c0f885c50baa175c8d488ad014a2f3c08081f50a9a1ad20f8c1a3138a265c34989cf113a27344c886030c9613f44b08963116e22b41539166815b2dc428e871f28463ae42f281dd0e6e445c17e832d014a0d0201cc01f01e211a405486db086600e42fa861303e2116438a80ad0fee27344c894091b9e27120f8c6db003e03c421980390c2617d423480a91b9100e6219801f01e202a436d80390e2a4a744e281f10d1a171442a8a5e83e303c401c871508b210cc00f846901521b6c20e80ad90422e8494e89cd1322270c50e89cb182e331c4e28cf5132e3fec41091a1146a29bc5578bab167a2d945ca8b0b16ee2bbca37841111ce49043208c61015a14ac05a81f0883b1b6c94e89c5154a373a01cc433003e03c423480a90db6169438f8209083a18e401c8be30bba20845a845dd8fee27145108997104228d45578b6503af5094a3784170e9a055c2ee403997362e945828aa514522d7c5a58b710fee377c20b843b138a272c0eb851902ae265c64389531ad2448c01c85dc89072e6c5d28b8f16be2d2c5b892f50876105c6ac863b0a31107636d84330fee270c50e89cb182e27144cb801f01e211a4054893909061072234c62313e2210a219c6db08d21c54054843288d3007c07886510a3a02a436d894f0c26177c2dd9111128e2ecc5828b3706ea11a24a7c01f01e2194405486db0fee253c2fa8c551ec5253e36d801f01e219440548939128f20845d08b3d16160c5c57c49398fee273c44e89c317b6272c60b89c5132e2e6c5d28bb3160a2cdc5c78b4b16e225a418b876f081a21841ce815f0bf62892078c59f068a02a400f86db10da03c42fa8623128e0b3c49c87f7138a272c4e189cd139e265c60b8a1d13222274a04894f08b21c5463a8821146a29bc5d58ba1167a2d945ca8b7728de2bbc76f8551064249046308803115a508410148038e9a200a63ac7f7139a26444e18a1d1396305c4e28c87132e2e6c5d28bb3166e2e3c5af8ae916e22a744d8832118ea14ba4a7c6db0fee270c50e89cb182e27144cb8f6319e6253c5a34939858e007c424851d12712b9e2d793fe928f007c07886230bea21b405486db128e1fdc4e289cb138627344cb8cf5182e28744c894091b92116438a8ffb1b9e208451a8bab17422cf45b28b9516162ddca378aef234219044738c6115cd373e5d98b0514ca28a459b8b5f153a26ca6e4c7f7138628744e28f63083a16cc9f688211d45251e00f80f10c4617d405486db0a5236ec4e289c3143a360422c871510aa3fec4cb8b9b174a2ecc5828aa514522ba45b892a90d26373c0ea8de90e9e251a6c0c15f18ab20848d7415f9386287497a40f1803e1eb4436859f01521b6c0af84590e2a31540788dbb1b0236d45f189cb182e1c5422c86db104228d45378aaf17562cf45bb8aef061607dc35a843f039536d64e58c1717362e945528a6514522cdc5af8ae9153a14646cfc30b1eb936062908beb0fde3d1ca2b83bd151e11247268cf79182338654f943c81e30b1c38a87ad0f720284436851d1b76516c4e683431fce33b453080f119c2296a078cbeb0fde03c4a2b4c558152057c38a86db0865281e4108fbc886710cc42ad29d1396305c5f1882117562c2c5778dc10e4e37aa219cbb3160a0b1659b83750ab5057e00f859f0f5a1ee4050886d01521b6c38f82c502be281c6dd8433138a272c4e18997190e305c50e8c5510aa2f8c679ca2109074fb441084831729215654e885498ab14845f587ef1e8e16f42dd83bd06b2082c24e8d42940f007c28e8c552845057e162801f0b3e1eb443680a90db62f143fc89c502be107454e8c5515f2281a62ac8c10a422fac3f78f47077a01b41054a9da78e2eca0afc01f0db6167c5e282c5118202a428e8d4f0b76051c0cc815f153a2f8c57ccc550ff12a7636d8b9b17662c1459b83170fee103457c415f8fde057c8f18564858b02a436d85c5058a36ec4e28c8710aa2f8c510c82116ca2d4420b937c883b288420e8a5f97662c145528a6514522cdc4d98b5e9443288454e8a5f17422d6c59989b3160110764108b65083a2d42162c71f0f7202843d6801f10da167c0548eb90bca096c1628dbb139a33b457c81dd0e6e445c17e832d19c3029462bcc571042333659e8b9516ee08d45684c5786822dc257cc9cf113a270c50e8bdb1396305c4e2899710da1b6c5e28af917c631564108a35155e2eac5a88b770817272c60b843b0d6a25a43b989c3143a27144cb87271cd61a1c2058c1a95f32e945b88b4b15f210ec35a82f31cd52f8e4108ba095f3)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eb4320d0c70d8250d20ebc7b903ae1c7a2aac78f07722182244c0fb26a50f7e21d820584b230646bc40fb80721c243838045003e1b6c24486410bea189c31486230c2615542cc87f71386287407d86510d3208143b087670f4a05041ef83bd180e238c83f816502d2442c3d040fb8e0e03ec1ef4555803e184c31186290c4e1c1c38494510a3a15543288699040a1d8c3b38eb90f633e848d480c90b411a6600f87070e121b6c3ec8ba91e021a62328c01f0f7221445d482048c8300e4244801f0e0e1c2436d86510c821eb4217c7b1040a1d843d28d71085e21823d8c7ad003e1c1c38486db0fb22ea478086c10d330edc34c47ad803e1c1c38486db0f7221bc1028ba90d820ef434cc00d18a5190636d801f00721c2438384890c8219443c6871f15da21848f987d90fba0e741db82050fee1a643b389c5028216f42e2937b140e297a38fc641003e1ee443682050fbe2d0467b806c8ca31e043ab90c70c76194436091eb001a21f404346c1877e1a4e03486478a4a191a328c5210fde2fac1054641803e1a3432087070e121b6c1028b4117521944a0983b7077a0efc629468d8ec61d9c0a08d068ca3007c3208b41282601b2320c67b0f021d5c39f825102a918ee33d94308913007c24480390e0e188c2fa86db2789177633d87810eae3aac6dc873f282a44ec9c182548aab147430986230cf61e043ab873f14c6508c5354489803e12242aa88610f024b9a2cfc5bd0ce605fe0bf815b276115562aa92e68b0b078c75c94228aab00e4a28801f0912006c3ec87b90d4a1eb443787ef0fba1f6c38387090db61cfc72d89ff04da50ac035933d0182028c9ab87f701b2270c50e931d187608ea244c03928a2007c20192e6890705ec3054433893a017a20ec4bb0b85100e3c0875703e90eae6a791a903124ba20fac67b258e1cfc4ff86a482bf03ec93740398072007c0af81f51d1a4ea407dc0fb0f7225cc0a0858481f7094c3c783bd214203ec3a0437d9d1a0ef44df884706830b2c57341f58072007c0af81f500361f6c32389be83eb00e400f815f177a0ef41df94350f1a07d4190caed23e61f6493782cd8946055ca278bd68467128c36041f5803e00e40af83bd077e50d45de87b924de075ea1887df094642720afc03926a5055e4b9943081e317d432140ad8b8a1702054c7ef1e8d00e6054803900972f8c5cd40398096007c01c886f08d202a436d80ad0c26167c1db815701e21c543fb89cb182e057a0abc86f10c21dbc36d8ba516e21fdc4e58c1702ae25a45748715169503c6309886f0db628842e285550f5e143c28491f3094e16ea056c039003e167c1db804b0db621bc3fb89cd1322270c50e89cb182e11a405480ad054e03c438f845902be17d4a048821146a29bc5d58aef0a9e10fc18781ca82bf21bc36d88211756055c57740f1854e0edc43786db0e2a236c51093490b6635847c18968815b1b6c3fb89cd1322270c50e89cb182e254c4e28c87132e21bc5d28aa514522d7c5b88bb3171e2a74a0e8483136214bc20b871518c22ba434981570bea191475386428097012c5f1804b003e00e4437851d01e2184c2ef8ca128ca16ec88880ad076e051c430878f0f1a045e41089ee815b007c43784690db636ec4e58821182e2eac5a88b77015a25a2078c6db19fe00e400f859f076e03c438f804b10de147436d899720da20845d58aef0fee272c60b81570c4e18a44f78f010fba2b9c24481170e8e0e146f58b0a82af370c4304117803e21bc3c783b9056a0b341fc83fd1fc2045c8d440f18096007c01c886f08d21b6c38a87f71396270c4a98c17143a07c42cf83b7104228d45d58b5116ee25a421d876f0ee61ad443085f5276502b63b787290825012e00f803910de147423480a90db62e945b8804b0c26177ca3285bb169644443fb89cb182e25a43b7872910c20edc209404b8152007c01c886f176611a45b88b9b0a5220f436d87f7138a265c83680ad0e3e116497383b700960e149258bd51e820ff43de87b10f920aec4308c03046616e4265404b974a1fdc4e2899715d21a4c4e18a1d1396305c6638a29154a2c14954831b03aa37ac1be88b50e9e22b402589b71292106c2018c610efa1aba056c01f007221bc05486db08d22dc43fb89cb182e2e9438a8b4b12d21dbc97383b710c217d40af403982ae2f8c0ab801f007203c405680a90db6075c38f84590d1a17143fb89cb182e208451a8a6f155e2eac59e8b6515de367c9be41d782ae007c01c863901e202b423486db0b4a1c543fb89c51442272c4a9899703e2208451a8b6503ae2d420f8caa100f22a220abc01f007203c40568469015220f436d8b9b174a2a945328a29166e2d7c5b887f7176627144e589c30616265c60b8a1d136231840ab8b4b0e2a1a3457485c503ee146435a84110395055e21d8969082e35a435a828b0efa055c3a889b48073007c07880ad08d21b6c3fb89c51396270c4e68997182e28744c881f10e2a07d401c8be30bea2084a0482a7146a29bc5d58b3d16ca2e54577946f0aa23b7c920880318c2039445c403983ea07c438a80ad01e200e4167859f17c6007c36d8469068a20843fb89cf113a270c50e89cb182e27146438997054e28d45378aaf17562cf45b28b9515de51bc190924110063704630876f10c20e748ec8202854f20845bb41f583e2) (ReplayFast.packedGroup 6 0x1f3c56b874713d54a4638987cea51b41cc2ee4c218b26144461041f58eae21b43c088610f9a1cf40fa8511212139467538b23104a3a9c5de41cb8dc2072a00ac0151ca149f63718968a4db00fc936519b8626466a915c757245547a63f891e8a3f719ec8fd52738dbe25a2527c7ef149d18fe3c88b590cfa10d431f87ef10b618b403282990e8a4b1c25e80531ade1b62937c7910fce21a442d86130cfa187442e819100a6427c03282990e8a4b1c25e8d6ea4c30bdc07280e324c128be18a8a2e8407428c1014607a01a181a8bdc30322f539468068e5097a31d445e84ed990f23b62760c6231d8126064c0805e8b0b14742c24cfd829233f2936c58d27c141be18a906e94370bfc50d524780b24aea915c67b2829098637082609a2f196c68b4b5f96be3cba2dbc3130b6d48a61d9934ea4270b1c94951e9951e47a2558c8751561311e2e98c4692230b1c48851fb80b24b3a3d6c67b0f590b3631382cca3c70ecc9e0448180ba1202786c53d1e1946de0c8934ca35f1fac99851a18fbe4e7a71cc6231c71233e18b88cea3331f8c9c048378bce20da548c0591521215630f8854908f211c46051858fbe4e828bec1412679459e2b893d288cb1fb423250118a3e40426aac6791aa91da62a59228899313243b440638a3e018a70bc51d1c2d358e3f68d629a4b15dc6924c5b8fe2316a8abc34527292f963078be48aab21bc2aa514d859e4bc289dc4ef25b544ce29e8d489b5b21649094d65858e3592026c27d0099277e19989de816b02d46d6407d80f601f41ec5123816a174c84048c58bfe066c322449b91d623142a785fb09350ea61d4877910891dd63ba81fb0d6144563a983ac8c771d5c31d4c01978a1fea403c7eb0ad2300440341978862065a885c7d71e56144a7b4d0e519ca272267bcf6916a929ae3f5848910d6205488287eb1cf629ac8028a4f0f3233da884c6e715dd432659f8b9715a645e45788259219144163f58e7b200a2bb43c78cf6a1e714842b4867b0fca026c8c950e7969a1b9c57550cf83c2091412082b1040d431e4aa8242a16f355c56250ad88a63692855c4bd0d3d27ce059830313e5426657685409923165c648508f90ea111415e847f0fad420e1e88aeea0cb165480f505d8b2a0cc440e45bf8ce6519c2df50298cf61d5c34f86a12122439a80fc33910393f9e3ed87d90b7a170c9c290910ec61a7a6e9c67b0eae1a7c350909103c6374a7d5c13f01453e0e4328f7783122ab62de8aad0b853dae19c90fe9ec743247aecce51b61349e4398591103a349c65c4be58a421fac2bd856917ca21a44f04f4789122052797c8770b2a40a26d8c3091b61349e43985111a4e19b409093a5042532e643985110cea19b40b39385037201c40378cb91deb1f5c3ea875b0f453b8e07081f712153b6615e82451d3a3e44200827b1eed19a615e8243040e0a7c14e87d50cd20ffa755c86b1ed53a9e7538bb926123a9e95f8c6d25cd33de3f385210afe082c0c4818d19ee170a751c81f172d398613c805e9cb7024c0ae80d09c9b0ce440d4e43978238ee59f8ad31d422c32717c825161538ae7068b5099b71b8466d4dcf9b9e38ac2f94dcf8992373a715c16d02ce10026efc9730be6373e26087d69b93115c2484dbb9756207c5d64db98dce2b926dad15d172934f694493c2995b34f45d349b795d62c845d38b9d160e2ce465689b693e314944f885c298e344cc8548c7116262b5c5888b19117e2aea6cfcb0d16a63bd45784a1b94363be26acc7eb0a4216f42dd8199266134f65b08b9d1aa62d32545cfc117722a2c5ce4d15853a081a67fc07127bd0e861d0908299ef066440340fb81f62b42679c4c90ed9336e0ea80b3188531d63f3900510b6057c51e4c558656362a629c51d0bbe161c29f4c3ba7e6296a60cc41716a5300e139827505dd12262448c0317713026006895e980712249844aa193560c3407091fa891312249738c6d15424c6a12ccce504b12f8e06583310b1e45325d4ce3b13452d7e43987110e26011419b81b70b2a04bc33a9171031a507a1d7c417075d2d060db8595025e45c40c683fa95f3105c17582e9014a071c68a4a5f8a42297c2b44aa189124b9c63692ca95132c744128baa875f00dc1d7830d1cc1297e2b2819914bd29b65d2882117550f7e5928b5115de0f7c59e4a0988761d245044a6b8fde39ec535885e90fb21f4430493992721ca2535c7bd1479297e2dd8e2b0b852896070830d05f128861cf9082802f02d400b4a0787720eeca1a49f189da129a4dbcb3904b22baa4dacb71181e2b2a4b1c30b166d08d658c8b0f162a08d455d494f8072003a4a3c4b1248d24e6038806f0f3d22d613e82ee90fb177c1d5485590e23f72421c7971e5d1f269c28d6d0b751ef62788e428f77336c03547ad8bce3ae46d0906504da1cfa3d0c4a314851c7e1dd890c872f1fbc1cb885e8c13128c5364397854214843049457185e390c547426f946609bc1cb4699830606340974651864e4d72320c4a11811122601c8489177115061dc83bb13dd122601c9308885f1fbc69e4321a5d215020ebc15f10c9052e02d84c90295057e0398071078103ee5b28d6b161500e600f80fb09122ef401c815f1d1900e600f8039091203ec38481d7064210bc3ab8640864300e407d801f0912075c5de878d0641075e00f87b903ae)) (q (ReplayFast.packedGroup 6 0x448a707c96b0076101c9418de515c71c147174a778fea2c4c3f393a50fea2c4c00b9399134a3de453b91131c1e2b8c3584e0f92d632a4707511397724a6c9974e0f934a25ac2e8803b214e101c7078aa915d62694889891f03ee41ac35b8ef9074603fa707c7e70e0a3b3c433929b102e40f43ef87e112d2264c0a48e0e94ef1fd458980172732244c4b58f79196229dc5628b95156f0dd46ab4a7791ae4e7c3f389a512d61744750803b214e2b3453b8ab7080e1c1432a8867222638bc5768acb1e2249040b8945ca7334e649da9348a77b207c58553b5a732005c7bc8bf312d632c44bb891f276a448e5578bc12512448a9dac70d12d600ec20392d11c5e37929d9c70d1ed6165c7ba803f0fb2220424b87bf0d3d4eb6750881f15a54e667bc80170fea2c4c3f39399274b2c1c32a886715da430c9d1c62927430efc42f53998fce269485b8f6b2552219c81a86aea16f244c46b939f06ea4e6485b539f95a202cc18a8ccca7331c344b58ea100762b342038e2f10422b2a7bcc7f51ef22c4a724ce4912754e5665b893a9ef32d845b28f79271b1f9c32a886715da46d472c86292009437607e912f0aa1181e0d190dd0c0d448e2a78441087e0e9c17f9260945f25ac46b8913145d242e01580270052242a00bd123160e448c6f29123002e2ee29c0d2ef26e64df69b489ee802f448c00b8b9ca6f74bbc9bcd36918124dce03582cb029212b29b8c3bd077e302200bd12316c21fd400b8b12a6d318a43605361877a0efc0424e4d8e2e393200bc7e717222ce493b8375002e276c410883b175e1d1c977933d26c2479c3cc825326cf01ac0a49014a6c318a49aec647001d4cf61de932b877e479a00bc37514d225ac489803b002e14ba977c627003a128c3cb92ed25de170c54f8cf306b21d028dac3bd2369005e554801700ed4b3e54f8cf2a2474b3c9a4933d00e601c496787f51626448c5d58b6517424cac2e28eb700d94cae9448aaf14de28d459e8b9517824cac5bb533d8fea2c4c967933d0c6a062c0c781911c1233249a8c2cb125245bc53c80a2a67b4b3c99e93499616207c586533da59e1fd4589912316ee2f045ca8bab16ca2cf45d09289155e29bc51a932b0b8a23044e0532b85fe0e9c706932b131e279c32188c5075221143bb88b712c213f48ed896717b64d240029260a65725ac48f8977214e41ac77c854f03f64cf2891d2cf103e2eb459f8ba316ce2e5c7508ad306ea17445598a7314722de417f908122464cac4c789db118a20ec1bb93510e9e22ac2fd88b703f60e8c77c891d19ea1d4c1695351814a38345a986430c8a12bc0ca80151922134c2678af10dc23a52995cb67172e17448408ab314e625ac4899281002e0b4a967c7f516261f9c32a886715da4cac2fa8629218627bc00680871cb247ac4af92b71c1a4b3c94d92aca657219c32a9005077e4cac4f751d1894647440ab534d80de051c2de85c3097617cc0b58cfd00d14cae4338655200a31b41df800d1fd54b362c8870b103934869668ea70c26348296dc8730b22144440e8f7b22a54b369958ea6a51b2edc503c86f259a2bb47468a0725194b36437885f15da281a7b9c1e121d52c4e5898f73177943ae12282410522081a839c1a3061236c46d185ec9ee72c4c9b24e2f8cf643aa589ce2f162534065788ad3203207dc18680e11f6128fe3f386270c5221ac6808a3f218538be7178d211c5e209473c4e2fa6163a9c3148627259a4b6a714c4cf00292c4e5448e2916422c545898b19161e3a9c2fa8b25282e38dc55d8fb50bea1f9c313862910ce373495d878f05264a6c8398b111c1a2c6a714ce291c5d39761978f729c2737847098db09c5f397485488671d4e1f9c2fa8e2f1e124d329a7c7470f9d4d369a6882507bf0f7c5bb534d90ce1f9c94d8711102e0bf44128b7715de2b440fb80e11f654d265ed8a1d20d63be42a7933d83f203fa714ce2926a54cb60db833726594cee19a871710394cb62ca9170a03f1644385930e845b16444398711103a14443eb86a104e608b40f24e518e26407a714ce511c52184c9968d20a6731024474530fa61e2052998c33b103910162c88404a65b3944714932b8c2642a255fc0e1157d4c9e2c88511088a4c5e02091529db30cd476c8444a61f02bc40e529185664a427b3c875066a0af4796863503223d9a978c9ff0e7d41ce38290731e1f1f5478787cea59f02148ad8f111d4227ba714ca891ca238a49678b21259e3972970c3b9147d4b3e9678b251f6a4b6e3138629258a3732967d2cf21514b5619b859724094b3e3138629259b4b149c652cb9ad62b4a962c7e707724aee433928d8f1e21727b6c597007e1c5c7f88635031e06147b64e299ca238a49468bb8a55b00344c952a986723ce2714ce51251a38a459252a58cf61d5c9634e29a1523944952928d0fce189c31488671c521c14767881716ee4aa42cb833907bd38a6728928d10ce18a431387e7254a17d4956929b16ee27bc5d08b510f1e105c36f8d6110ba25d4149829925ce265c7148d7aa55b219c31486270fce4aa65ca8b3d15a227bc1b4906f0f1e3912952d28d16c94a6e38885971d9d4a369469308a527130c28b528d904a2c545898b0f282e3ed458c85f5237e2aec1ba87e70c4e18a44338dcd0f1e217414992e705fe4a4c9468b1aa527383458887111eea) (ReplayFast.packedGroup 6 0xfaa613c4a111c529a63b68cf3184d1cc60a48525058e450c32385c3069612846ca4111817a044405146b98fea2c4c39887e70d7219544338aed14d24da4554c00d264129de3b08f2894d3219c3828ecf15c61e04932922a8d731fd458980010e6249a43f382c70d71286e2e88e36935701640f18be0934b238c02f8141242525de8ea89b892931434248490b8ec2108477947318e624b423b8d0a5102d1cc63fa8b1300020b1c33d87310e0a18ec571875721421a840f1877128da238c02f83c7125201a429280c119f91dc625084c51b091cc600087f516260b1c35c87db11ee1dc452e8b610e622ce45dd85fd1c6e2b323b8c3310ee123de33d875d09424fa472793930b8605249bf48a18e1a0cbc7444771858e238c76b82eb03c6031c02f47318ba22ee235cd2fb08ed0a1e35280a10d4100063fa8b1300020a1c35bc7e716e6102632a886715da4e8c8f542878002005e5bc881f16ed000600b87f5162600046dd87e717560a1c18ac82117490a1e33d937301fa0efc04386270f2e1e84251885b0e8a44e470140fda6e60074040d369010d000600b87f5162600043b7808101fa2e5c3f38b910caa219c6168aed0c52456a07ec76f20aa1dc48498b91171e1d5c31d86a121421cfc8ad826d028e01a492a852505964d34494818f277502063fa8b1301fa02020e4c81f167d03f63fa8b13002e00043b78f7901fa20f40e48bf306ea0a1c18a85f50bf617fc6168aa914d2224c4de88210ef90a1e143828d0516286a18ac3750ba20bfc840883d0ede1024489891f12ee01dc835911f0a9e1ab417a839d10422a3418a8867131a2aa43a94409907a1dbc4c788c50c86208427b831514ca29a4433922a862b403432184d303b743343be41c98fce1dbc5dc865510ce30b4576862913dd03f67bc801701fa207c5868bbb0e0a07244ed896b0076101c57192d08393174449d8747062a4a0a07ec7f51626005c000876f17722f049448705261a271c33d8ae30eae18ec85086a10e7e27bc2138a3700d214949a68f6d1cee2b42000c7f516260004040cb3d103e2cfc59c807d8fce19544338aed26c20214314885e80f31d149768e02800300043fa8a5d162500f68b7825680031fd4589803d17e61fd45898017007a00040e489351ef201e422c807d0db61ae48739029224501f617f808106ea174403e9081121603f44b4408188761f9c57783d103ee2b4435b8bb9135226ac3828ecf0caa219c475892515da205c6b082f513de044c09285f5073a3cf203cc7f51626005c01e80010392276c7bc81db0db601e435c85d1127620843a380810cf640d485b929b175d076e17f89db126a076c1ba85d11276208403e90810e8e242c2048dc101fb268c67a80fc88132b6c574870b0629076e3f38b510e162ee4433929b0676205a01ec1c913ce076c00b80011ef207244ed8409007a2f042e8893b10421d1c5da867b205e020201ec81f221200f2204cf790392279c4ed801701ba3a842e8893b16a620843a3870b176a0c5633d8080800300043fa8b1317e600040e489e703b73a845864001802e1c340e489e713b63de43fa8b130002076c3f38079206a4aa44339277177220845d7867b01021d1c49d408186ea1a84040869e83b71c3406e83750ba2207c49d8bbb0e8e4a0c33d8ae301021a8203cc1a3062a02cc07085ed21ba234c5ed8a1d0aa61aac68d4001802e3de40e489e70fea2c4c000807903b625a44d48ced1c1d076e01e93ad178101e621d81db0fce4aa4433807920fa259a03cc969134626a467a8c6511d601e488f9277177214bc1ba80fc83b700f45598a7305fe25a44d18cf501ba0dd42e8908101fb1d4c03b403d8bfa3a5a000cf79002e1c340e489e713b61fd45898001007a03f44b889191d422d4c7b587d901ba0dd42e8893b0e6201da07ec7f51626005c7bc81c913b6279c000803d1d422d4c5e0803b080e4eca06ecbc1251238b201ec7e71ed62d442d9893b10421d1c5a5867b26e6210c9b492ac8003082453b8ea301660c540d181db12ce25c46208a1d11ba2464454911f000203f408380dd007a228444286b10386388a0edcea303460c5405982090d02076c4bc897d182e237445489a483b74eb410486811d4602cc18a81a31ad636342e784072226076c4d48ced020e10249438de883b7068c18a80b304121a0445484090032041c4a488d511ee33d40ed511395c64b0a0edc3151c2a355c711837103b53a8e5698ea18bfa38b2707d39f1d4240d253bca77206a3a845dc4a778fce1954433903515da3a849d189ee8393005c4b581c916722cf49fc840715c650ba4d2cd6b1b1a041c2e78408915310fc3574409807a22a400c41c983924d240e48f79002e10244b58cb1222510267078ea2839329dc7bc80170fea2c4c3f38bf308121ae40e48b910caa219c57693a322b51ae63f386db17722bbc43386e7102e2d4494d833a839325ac6588bf3134a247c48983751d42174401d90a7080e40d49208aa915d641ac03b81f703923be41d180ff0d714906571929b2247208485bcb4b0dce2ba281ac7e7159a19544338aed27463c425f9c7e7274910263f3896b216e3dac954886717222aa45dc9277206a2d3401d840912ee153c2fd855302f625ac8538cb1134a305435c4a7794ee4d2453b8bf31ef229dc4b580171962383c889c977123e))) (q (q (ReplayFast.packedGroup 6 0x34f26abcde50002352e1ad92d09a7b15942b481990ee10d6e3f585210cf62b8c3ab909106b635242e04d1b892a124c25f85169a030cc487a4cf786d2355a670c33921e93156386832f1ee530ee48482c2965700042908ce11ab12be60588aac95172a2c5d34ad585fe0c1c56a4ac185fe0bda51fc037016648223b8c0b10b851ade2908565033216ea2d9c717102911c613e839a823309f453440018fea2c4c00086b70002005a07ec7db102d000600087f51626046407e8471058e3e4c1c285b3076e140c398d2f306b916ce6dd8f4f08e2000419587f516260b1c1c282eb01fa21d48f18f93023216cc49c83631cb64b5451f8731131a1dc249ccf8925e516ce19582c7070a3e4c49c8a3f0b66079c40f9148947f2e844c68b5092730cac163838505d63e4c96a87111cb631741b187d90fb624e4979498d8dbe2be2238c00101fa21d408c87f5162611c43f383b7271a4b14576885f17e64e8c04389ef0bea30248ad85d11c1a37c495692d5206911c696884711b7524e643a82bd0e260cd47b38dcf23a2450c2de805d00b21d6c1c3814721421f5c20089090a2627740dd44719e9e1fd45898a5d01fa046400087f516260d1423885d10b661cc449c85fd161a2bc40ea86e10602367c6ad92d515a524e62e88e0d0b661dc496a881f1a011dc640f8b528e63207c5d145b390ea0af438983351ece205c6e787d90fb647448a185bd070e051c40f91c888e321d45858ba1146a4a2439892d516a234f420b86df12ea085474b8997057a1c4c3b7934f0d0d03f600087f5162603f47c983850656379443583b71d56478c1fc8231236103f608c80010fea2c4c07e87710fce21ac1db885f12722174313879f052a21ac3f383b710be17d45d384710b651cc6557873115a116ce7e0886b0fce0edc42e876f1d56362c1fc83ff0db60e240dd8e970b2e16cc6564771a5a603f608c80010fea2c4c6f287e710d60edc42f92ef26e64e049d1937b01fa17d451f915b1cb22a3c2e8800d1c1a37c401692ad1e220cdc2cb92b48e6337844ba897d19ea23748bd411980021fd4589898d1f260e1419581e302321c140f788751d561f648f18731242626940a487611a961f3403687a28e63078c31d8771103e26e439891c88ee3270439889ee823300044c6832b0fea2c4c163838505d63e4c0f18f5115821f9c4358c55076e478408c8770958300043fa8b13131a3e4c0f1832b058e0e1417592d1070a0b1c47b8ead00be1b5c1da83b302d6496453bc4a325da17024c6c0010fea2c4c4c6870510ea29dc3f383b7271a4b145f98eab15da217c9d183370bea27bc8ad8f110ba237c253bc001131a1fd45898a7725a12a3619b859a94ef1c1433d863b15c61d5c3508a8d205228dc96a8a7720fe0fac4e08bed13a619ec3ab86a1038e174440f8b0d15e241345694a8d90ea1c1415e908f20761f5a4c6d26900021fd45898de50fce21ac1db9373274624f600e91e691ef19ec3ae84a111ee4bb496f480f866e43fa088c5c3028217ca000c7f51626000435b8110900b4da48f544098fce102235cc1e12515044600b8001822200043fa8b130d721f9c32a886715da1de69d18aa88d73000496845038fce219c7844111a4d2000635c87f51626363400087e726e64e34433807d18da1e045768a8d0bea18a49b8800d13de456c04392b71c1a38dc4c9929b2069000600087f516262014703822f1f7636343fa8b1300020b1c35c88050222381c2819017045e17d40a483c7001a3adc8b7835f09ca17148fd804d057e1f4c3e88f4f037a1c44406880f008a263461d812f103e3cc2281c22f0bea05243ef82c702e2380c49481911ae6238c75280a5095247542e28f4f0ef228b4297843b12ce28749a5422f82921f7c75e8c270b85044640287df000236343fa8b131bee381c0a481111f76094c2e184a11a8504463fa8b1300020b1c35c8d8d100a1f647038149065e1c4c40d87df127a405c1e3800d1d6e51b4323835f0b8a351c02684a90a0617d47e787d11e9e08bc875922f0222010c05284590a5e1de44b38a1d23b908be1178491131a207c5d68ba31c1a2d4a4c6cbab1c562e8206ec81f01b924f63fa8b1300020b1c6c688050fb2381c0a4832f0e26206c6fb87df00e205c470187311c1e166c8758ed7014a11642868485006a12a43ac84a128d6170c2e285f50ef22cac5b38cf715820e9c1848c3f11a6040a3bcce2d145a14bc01584db12ce321c50e898d203250249a58779116e258427e893d14b920160008d8d0d721fd458982c71b2a39dc70385250292388c63287e500e2380c70780c11e52201468d880924ba334c15f8ddf236d3ca61638d951c4601c429281491c06383c06080a51dae0174250925523aa170c3b785c50bea38b45ae8b2b16b62d9c7338adc9d472eac59e8ba11782399c5774e778fea2c4c0008d8d1b2a0b1c1978df71c0e14940a48e2300e2380c3988e0f25163b5c05281690eb2128492a93050b861dbc2e285f51e9e38b6297896713c6287406e881f2031388e0a483c7001a3adc1af804d28611cc60a48525058e01c47018e0f05ce0fac49487309c1f052429280a31fa233f2701c0bd01d2028a6cac78504a6494a06ec0dd1679363635c87f5162637943f3937325de36169b491e69a37052416388e305ca12840518fd10b85319697981e704f2) (ReplayFast.packedGroup 6 0x6e42de81651ef936360008de50cde36346cf8dbb1b9e0f446e985e10bc64e146b88b2a9ba7230403548f991c60e3428788f887a302148f592ad010e3c441e88e469b9f36ec38288730676262499888170fb21f6c3ee8fe702821d9c5f0869f14ce28dc848835d0b76197490a4dbb808a1c14439859520ba20543ec87db0fba3f9c0a0924f1ee21d9c5f081290d3e299c51b909106ba16ec86283c70526198c3ea4d9f80023634382887320ca010c62a89890566343c6ca85e302823b926cac2b30e0a1d9c02f929103be255411f4989810a27bc8f58e5924223c444c490c29b1b21cc57190911a92109c287866d0b2a16fa337c705000221cc038806f028e3f9c40a8d8d0cde1e8c2f1865d0ece1f326c6cae30d2642446a492bc9ab3484400691eb255a021c72389af08761b9c94242ad855a228a6abc33527a1352e7978337036e16548b8870d00892d0643b8337168132b62ca904f0e3a2052638c9f315a5309e021824497f71a8c34f84bd00bd2fb621d8ee29657078c9354a8ba70a450a532c5c5195929161ba8b0c8d471a8c13d869e875f051c1d7938692172ddc5d58b5121062b423bbc1e305dd19be0a393870b7a515484887df21550ebe33784b728a90b0e19c8f8c8003000429087eb0182188c75382c30afe4ac42b4844926d22a3c1de8647100d0b0e00087eb0182188c753918d0586219c234910510290b0e16180010182188c75387eb075e4bbc54543af800203043118ea726d21fac290820b06b74dcc93442c3800203043118ea70fd61484161835b0eee0ebc9b4820a8eef000406086231d4e356454f835b0992095c485800f0eee28ee7b083ea875f148423b801d06ae33121adc623077a4d72161c0010182188c75387eb0e1a338469e804326d20d6c0398207058620445ac84ed09e236521adc6230fd6148410583bd015240144aa829523ed0b7643a8335088a0af438985831e1e010c86340c181820d6c97540c180020d6c10a80c11dee4ae2060c21500020d6c75386250c421fac16e8a3b10ea28bc8288c710656317436d83af01820b2403540c18182296a1d7c3af1cb103063c282b500d603044b98fe11af60a641ff43af9b9a4ab49088e471e22021c1d78c0885bb0d6c10a80010fd628ec51782dd0e0a40a251dc35b2571035e1658149001a028c341816901ad28a65148a65154a22e21adc35b25a1242e29087eb0fca0b1c0f286a128a228ea403c03326ed0d6e000821506b6201c485857f0fd6148438d48078afe1fac29085650ad21124290919327e620fc1d98cfc86b7291410a800106b6379443a880712162caa45fc7eb0e36160c45f4b2ba0a2274c4ad899312be25ec4bf88bf03ee0c3420b80371f26071c130490b8c4a188441f83b3001922fe4e9895b1326257c5f6897f117e261a403c0010fd6201c290890a900f000440384a1006636521adc0010fd60d6c290925a900f000429088071ab1291600087eb042a3794517c33510ea3cea4b6c7eb0afe3d62485c83f02920ed41d98cc50415201e2f981410b8600bc403489ba1922c9a405c5d10432068c5fd42dd8fd61484382867b0eae374c3f286a10afe0b745224215842a4afa303c71319c108566f286070e2200042bf87eb0a42206c10a82c71ef60cc43f2880b13d2112411792d0910f0504341422f8a420b1c3f28033029208bc3128e7f001a028c172868290170cc4163857f0fd6148433d8af90e3618843128149001a1a0c47182e31215085610a92d08d0744841b1437197562c2c59e868315dd085600086070afe1fac6f2871110360dc419d82fd0a42226c61b82cb029203ac2b580a30862029410a8bad15e22c348dd8ba2842b1c941a2881f16ca2eac51a8b0b167a2bbc5578215174207dc20c864d123a265c67a8c331a76202c82446078c0e4b42422c7d70f9a0a5415f477780022cac01991848c0f00041b886070fd637941ad8d8d0c4218943bb881f175a2d9c5cb8b5313722e8c90891c3202e094c3a383eb184e1d023bbcea3138227bc3b7825307d6238c3ac84a10e81181e6f283710002181c59f8af1161a2f041ba8b5306262d9c70f8d4b1745181e9688de500020d6c1b88345103e15765b28ba116a2105c10a43719bca00042ae837116ce2e5c3f587130afe32146708e4286e34b446ab80010fd63794389855d0afe321422c820919c22f9c40f8b65175628d45688b0b17422cf45578a6f074e28bc837898f13ce0d9c1b88373110e17d41d488450eee181a443c5210ad2464c077883f05963af4711829907d515766ab8de50e2600043f58521110e4b8c4b682c7190a0cbc6708d8d0aba010c4dc8ec121d6052417380a292db3794389888717822e5c5b3800119c238ea443cde50e2600043f58887065e33844b692d09b2b14848d785c292db010c29082c70fca207c4b64d8d858e14843f2822f00da01ac034820a92db270441f8149045e3314312805313de0acc12148879aae379496892951e9a00043898ce117ce1c9440f8a3515a22c2c5d08b3d16a22abc4b680b3074e1b7c20b85cf0ba641bc1b89049110d319e7c890ea92db28d45688b0b17422cf45a88aaf0166105c0d183a70dbe41d4633906f12da13ec1b88373182241243434d7392ca13f26abc0010a42355c44d92d095f314842b2856908922be244dc57f0fd6226c23b4d3d8a42)) (q (ReplayFast.packedGroup 6 0x3f46878f2b20fe3d243b340fd90e60aec9c286730b760fcc07e40d39bca000406880d308d6176c968465d8a1221cc9ac80a1270a19cc22a81b521a2017a32bcb5f0c2a4cb22edc0d7008a176c83f927116821f843f185ab23a21a4c1a8446b8002034c06b88731e5e16ac323865701e63cfc1a885090faa1f3415d876b093a11aa32bc5ab0d260d44284864f0f9916ae308861506a1035e43987131db2419402140d3800221cc3828f2f0086157481480d30a1e16ac3e780d7057607922d5c50f20fe1d8c3b387c3270a06d40a089fb02dd035e2138ef281a71f543e682bb0ec21d9c9c2907f036a05040b786730cee0feca2a80d3134e3ad430880d68abb21cc19a8669088903466f280d1184600046f288730aba03441708293053216ac96885db11c6194e1f5806a8b573cd43e788e31a860fac02c89d2885736e45cc43af8fba1f641298c2a85c34b44129936712e60504922806a81a30ebc1708de5000221cc21580d10aba0b1c2d587af0cae0f1c32386530bc2178c471873124d5195e3d780710d261e8c0c185db23a6238c034925d270916ae0008de505c20ebc2ae842b01a2197428785090cae0f1c006921128da16aa32bc8e3058e051c32b83630bc64e1497982511ae23a2a32ec2c710e619744d683c70c8e227c32987d30bc2178c9c289d384f649aa4d6c2c710e601c44d6818323a619d42f085e30b2a204c6b893da935b051c163889f19a645bc1b287d3071a4e145f893868cbb176c32788e328da1f4c1e382bf24ba01a232bc8c100d1157617083af068a157440f8b6716a62cfc5d18b0d15e20dd456a8e1e8ca7367c2ca866c88d71154235464fa48e25ca215c6110c2a4962068c3af05c2379400088730c9e03441e38071028e194c3d1842b236e01a44d6938511c64972329c2c7240e143c4718363189e09c49c294470ed503460008de510e6193c82e82c7075e0b84323889f0ca61a4c1e885091e561e0c6cf8e73270a03442404653858e3cd43e788e328da1dac739827b1d15193e1d782e11bca000443989d326620cec79888170fb61f7432783c700e2051c2de85c3270a19749038ef50f461ce413a83628c9f1f74323889f0c9e1dbc34986530a123cac32b8d9e86a33c447238c09255a39641a890c293a70ebc6f2800105c20d144398595103a20542ae881f015d227e15f826b04ea0d7232bd385009a4082329ce47010a302473380868c9f481c79a87cf0a1223e40a381411c8e021460480872422430c4b986e10b6e26ba1d7cde5000221cc389906500860ebc308861524b20acc327832f103a090c329829f0fa9193e6f2800110e61c4c83283af0bea184430a92590566010c1708657073a4314928829925221f5479a823f0ca609ec40a805f0fba05041b183670c9e227a32bc2b30c2a184438988730cae205432987d50fae255411f898d84f63e4232bc2b30e261f7432b92911e6a26343ee917706ca094c73943af80023794439871320ca010c1d7806f0566274c197824324a2191c03549d39bca0ebc159806f000221cc389906500860b844e9839d218a49449488f35047e071c13d938500be1dac0a0944706ce193c5d68b6716a62cfc5d18b0d082e1b7c64149d39bca0ebc00088730e26419402189d3102a2fe40a08c2512e64b42612c00110e64a44611c78525a12fe65fc8dd3270a01346114bf985661c4c43992910fae0a6c32b865d184a0d824e9c2b30e261f7432b92911e6a23e44c6c14100be11c430048f98fb63bac2de465780de01cc14d895506ca0d7411f814114cd0ebe0008de510e61c4c83282e1075e0b1c784832f0fb6207432b83c70c8e2fe40ee938512be274c4c9897b11f2263232bc071028e16f49c2865d05723bd21d7c0011bca21cc389906500860ebc1e389890a12367c9c282b91e5609ec8e543af9bca1c4c000887300e2051c34981830cae1e8c1d78c710ce61f343ea8277270931c6287865d28a90ebe0a3871310e60ebc40a85e3270a1f7415c87cf0cdf09c423883628caf00046f28693073a051c439871320ca19bc3ad93850cae511a337c0011bca1a4c1ce814700e221cc38990650cde1f6c3ee85bd0f920ae41288ef506c619741b3881d0c9e02be0578b0c8cdf00046f288730e26205433782b9270a46da337c00110e61f5c32e91b68caf0d9c3278b6716f231c4586464f903e2ddc5b28b0b13e62b42170c0011bca21cc382866f0c22185432b864f07a20b8468590c505260a6468787cf0ec6350a685cd950282396c3b3848100be143c6858d0e9b2b0b1c669836511c60a3c68742e18c2a1c14439833b2662205c32982e1218a356614987d48c9f195c000866f0c2a18442fa8de50e0a21cc2ca905d102a40a43ec87db1ab20b8486282930faa1f3c327876702823652170c7dd0fb236ec0a08be114ce0b826ddc7db0fb245dc2f18d958b82424481e4657800219bc30a86111bca1c144399065008631544c482b31a1e36542f181411b760d9c34187dd05962054069865702dd36ee6f280010cde17d4439870520ca010c62a86150c2226246c692a1113f2d9c5bc8b0d113e2b4a6c6c7570cf64282337cde50e0a0004439866f1b1a01cc28483c70c8e373c6dd8d9f0bc2178c9c2876716563cac19d826b04ea4c8c40b4dcf8a121c1443990651b3e178c9c2876705723caa6cfc67328d2) (ReplayFast.packedGroup 6 0x1fa433b8b2b0aba196c31a8559111e113416e880918ba2d0455888be8cb72cac56a878b056a351479a865b1145046606b87e90cee046437c8b2b110e1974968877f20ae23dc92a814117ce20245808ec297cb2c2c3598b3c95632ac40694b2b89de13cc3674a658a9e2dca08cd2fb01ae1974532867716561bcc968811923ce051c5f28068823310f43ca82530e8a16e408c865285370a5c14d909e97f31f945f8c2cb0cd12cae5958a650cee035c3f492d117e218d42ae8809107e00ca5f8c0d70cba19dc3f4814717cf19a45f2c18f03224d425a0c63523f2157201ec03d06c92cae06b8a650cee1fa430a855d10122b549688b0184a6034c0194ad58c2a00343344291852a0a443684ab1852e0a6c3684a658cee035c3f48073232213bc27986cf0e02080233bc0d70cee28c633e92d09413107400749ad96022db44e48ac68e632de458689c915a519de33b80d70e6226b496849d3a5962d9a4d6c4a30f261e8497693850b751cc606b8de50cee4b4443986f90fd21dfc82b88f71516148439848f784a21d6c39f4731902a1644228467781ae19dc3ef867d0e620524460841d0b862a7c039849d11ed10760a4841d1181266e36587d08fa7016c7af45db97ce207c2ed8b3c8cef379433b92d101ae1be43e992ed23a11f4e06b87e910120ed43e94989953e23de2f9825702da0faa20ec41d1ae1221e29286688fa7051c03485250fa520262ae8053185e1b423e9c0d70cba1fa42de85c31ec212ec2f9866902d60b2c3418cfc8cef4d7432380d70cee1cc68f780a681e703cc0e081928cef191c06b86f90fd219a601880330da919761638c308caf2304036464f918216ec99f8033005a2a0c24845db8bfa28c475045bf96da2e8c93a854e8abb1b544aa86ce88d71c043f481b487a30b2c40342ad8da213c436a41b588a200c436a40d781ae00043098ea706da0efc3f3886910b630bc8c681b50b22205440c870b0e224cf428287970cda19d43b285e3014206e4090848e836b000406b86131d4e1f9c434885b0ede0db41df83bd17ca06d4156938d15da31b420492ad1812003404389ef141226ba156c00101ae184c75381b50fce21a442d836d077e4634656933d0f2e13b42738fc114ca16fa0dac00101ae184c75387e7231a0db44348be507a20ab45768705036a165476743d181ae00043098ea706da0efc1de87e7231a21a442d8be508d6010c62a83d109da139c2df93ab0bc2178c9c28525165511ae1988c3c855b000406b8613055a3a9a1d8d2ed275506d61df83bd073a430c8da936113de47ac0da8f10855b184c1b687e710d2216c99e92ed09da4eaa116c3bd23cd0456439871320c9042e274848c81af00040688de50fd6183c290857b0ad2469c4398e53103234f408586750a12114a068c0011a4200040688591045a035c90292d50e22144419593270c222ac41f1811481af0004116887701a2164499d80d7058e3e4c1c2832b23c646c4966840105d64bcc0db8e5b06c5035e000822d10ee03442c8933b01ae0ed41d982ad23ce1844282866d0cea0f8c2e29385036e20643ec83b10e8e4e747e043b188d62c1a156c3b3076a21dc2c892cd26020ecc1da83e30a0a479a06bc001045a21dc068859126760ec406b876526ba184430a91e70aba1f74156850b01422024914907f0bc2132c33b894b1a2d142e43b859126763cbc98b42ad8a16196c83f82ad110e017a2aec3b100024d7430a822d10ee03442c8933b0c22479c06b8765102a2064050833700824dbc7e78d17091e142c83f88a3051e0d7206bc00101ae4d7430891e704a6034c007446b9bae2eac5d08aef133603ea1d8c001045a21dc068859126761c2c797881500821f741d881150c22454c285865b20fe0ff41ae828f04d6095a08ac59110ee1c2c40a87dd0fb24cec08a907f11f20d740a08a3700be4be487e43b191ee49c2116c00101a216446f288730e22144440e83b1045a4b6c82e861119710ec62d58615046f060c33a422d8762000406885911bca1c4443988150fba1f6440e8511045a349c308861522a615743888f75046e26243ea87d7053639cc238835c845b21cc11687630ece4e140a0840502ca0d7a1d8c00101a216446f2871110e620543ec851108d60ec469386150b5743146ac83c688d7000406885911bca1c4443988150fb2207428880d70762349c308915308d615769988121080a17842d78eea88d71c447ba823713121e143ea43b18eae08b21a8c27107d50b8630a9142836b0dd44f940fd8c8e01b206bc6150d25034e1658d1c81a3000469080011bca034406982c71f260e1419582eb01ae03f40218e5b06c64bcc389855c81fb3cbc5a087130089035e439832b01ae0ed41c28f9303de352c0f187db1cb64e1490985c121222b8a06bc38517aa0fec0db8e5a81a703446f2800110e6034c1da83b301fa035c022865706a216ac28492d10f06193c32e842a81fb000443987051a96010c2ae82e10a12184421584ed01fa3cac3b18767270a06d41d842e185c23962215c5090c221f5415d83e7270a19ca170cf1123d64ab404390c31c8e03840598303006e07dc90440d39bca034c61182e087e734c42158b4685c3379417080d39bca000406880d307e6035c02286570b561a4c1a8878325a10fce00088730e0a3cbc021855d20521e8c284861109da)))) (q (q (q (ReplayFast.packedGroup 6 0x18a46128655168130965f38bcd052a01f402186270c5231346128fd10c52189c14a851d001e0b2c0a4800d01461a0c1de80c322e931363f387011b1e205c433884d187607fc61ed13b0da52f3603e8bcd18471e1c6164bcd97ce308c5e64c2594c2003a611c6c1001d2fce0368ec28d83147416581490d8203d44608539014503ce1df814701e52f365e6807c96030dd45804be780fa163c5e6d11924d12f2e4db917097532d040074b2d8a3a14fc90c8ae70c8d2aee0d18aba9623209449d8b1b19822b5a234c51d189901f603e8469150d0b0e2c782c296032f3449d446988d201f4433926726e64da48f38abd8a3a2af256cc0a50b8a150a55ec62709464eaa52fc51d11692836006802c936f06f40b181670a8524f66bc81d5175122d69b99369130e430c0a48c2490b319ec6c8446980fa219c985445f817e15120d2c58f0a3a45a40658331034a163c1988bcb0142206a1cbcbb916722b345c88b731642020e7ae890680fb020c3f3807d08be4e8c9b9893d0fce216422f40838fce11a44f5807d052a0e5c04188b5200a12241ce88150b0e4c2450648b58fce01f422f86270c5222d43f3846913d60e7414a861301060e5c4db8a0d964a2cf45ca8ad116163da45bb49b780fa4c22041c46900fa117c3f38e5d065e376c40c8f390912189c3148083116b22d442e446980fa117c3f3846927464dcc49e845f08d21f9c42cc07d136e216442d49b78c4e4cf242cc797267911a63f384690b0e184c7a3446980fa117c3f38a0d0fce0a542348abd091201f41cb845f10b2297c62789b6957b205440b858f0675297e28e8a5f0b1e205438e94510f5a14fa52fcbb90a3a0cec40b871d28a21eb42a380a515b217764128b0e88d301f41cb845f0fce28342ee84691ef6402c02043978fce411c3118e7b0aea0e5c52f4a0d90be217400e8629116b1e648f345dd8a3a117c3f3807d052a057c234858b102a1224314885907820a642ee93130a85177675c85e50b5a298c28b87410fc2115c247804d04f62832234c2950a3a117c3f384690cf63e7c9c5932888d301f422f82950fce147438e88150106216c3cc93b707822a9c1d5938b031214e48d04083852a18a442c83c10532020c204911102fa1d02204d45f00d5020e75c85ad14c614e43a087e104f622d203ec45f052a1f9c57690d508d21e04636885d0c52184c1ce807d0a061c4c76788171e1e163c17e82b31e2227bc8f5808522b6430c0d180e1165101f63f3845f0f0221741ce8c6d0c5211a486a8aed052a147402285dd0caa102403e92ad010e391c21d81f70dce2af48618ef90106248255ece47058e11dc5f18aa11e21177622f8c6d0c2643542ee87e70f0221742348aed052a14745808299052635ec3ad8eb902fa14fc2a380a50b1e2af41ef8ad99592209458a8ad716222a8455d4779904a24ec579417da22205f43a2445f8fce147422f862710b613b49d5877893d7163c8274737865e1cda3bcc45f0c4e0a543f38aed18e9117e3f38ad908be1e7c42d862923cd117e56c82950fce1474234845f0b1e413c64d8ecf10321c1417e92e7274601f45f984b5010e27bc7238c0906ea26bc3a489ea88d311a4823445f95b21f9c3bc845e96530bdc672921688bf2b6422f82950fce14745808b290e26205c17e8b2d10be18a40428f1122b627bc8f58dcd073e3d8a596c3c110b23dda594c29521aa3f541ef4b018fce30b442e862907812b663f392691e024b9a563cb8b158e2c6c8398b6c95932b245c68b6f20e62c7255ecb35157a2cb45948aa115b10f7e1ef8baa95ab05f4050445f8a3a177c629861308bd16ce2c585b2869314749e591a8852b21ac14a834914d7189c682434990d60a541b6834915aa479a1b6c3b9215d0a561a480df10d61f9c14a8627231a29ac2448eab102a0cd42c58b73174e2bac5668aa116990a565f38c3d06da0d2456a80df10d61f9c00683b925c2308c42f885d0cfe17d431182951602313e3858c6296032c0462780c51e890db62ef85870c260db48fa808e987b1f9c28e87e515aa21ac5f3809f187a31c43138f1310b617944f84c718a3a1f9c4358ad517ce1f9404f8c3d012a3e7c1a480df001a2ab41dc85f50c46184c42e8c23052a313c40a858b1e89313e28e8c4f28a21d963b280a0989f151c2a289f71cc930f6970800d184b189c6614c23866a21ac3f383b91aae0ac442f83ff02ca3f825f3c349001d2c066578f4486932b5406f886b0fce2bb486a92c5145e391c00692ad1e2200cc1a489d916022d0637c89889603021c550c43b1af207dc5504ad590d618a41dd900495630b2461847958f2a3f92546c4510ab9109e61a903d03ca01742134a318f2a1d12116c0d70fd204641168629077e4e8c91a886724d108b608c80d70fd208b437c88670caa2bb44c4c7871d8508b608c822d0c4e003c1ad800c85570cc415548fb877a42ba116c22d001e035c08c88bf0a4a0524460800d0b86128c24e8988917f0ef46b1478b8982145a116c11901ae21a4309836d1a0a08b233bc04d0fa1196e3e98f6111f5046606b8a3102310b7614b80d2823319dc16e861501ae379437c81190c4a3d9c03787e90cb61dfc900465b85ba19dc0a38191007b01bc03482cb00791566546881685bb035c3f486771bca1be4595811910ea196c31a85210232035c6f286f910ea) (ReplayFast.packedGroup 6 0x2ab204cd2e70036025431187ed0a3a02643cd841d100d027e89487fa8133188c3f680671db9025631187ed277232848b380990065006e28e80a70036177c3098ca117ae48d40c4845100a60aa200dc0a70f2219f43f684d5012a006c2f387ad0e46055c04f401b814e006c04a92350f2219f43f6851d17ae0eac04fc45101421b3a04ac0a70a3a2ffc3c8867d0fda298c04f8a71014202548d444d5814e1e4433e801b0fda147426a9235276e2b6c166845105521b3c14e8af78dfa080256dd23507561c8e3c887ed10b648d433e80671d721e8450488830776019226ac0a70f2219f43f686270c5201f439184d515af1e4433e84510552014c14b84350f721cfa391c6270c52029c33e879100fa019c22887ed0e461572409d10d0ff50d5e1ab88131ff6325a56ac7ed00e23e0a526c7fb15ee1ba4505421f856e0fdc10f827e8d2f2ddc6d88b3c81431a5c0504a098fda1e746b189e190b60ee444148cf9faa2ef227dc9cd13224c747ea9409146a29bc5ca8b77167a191432188c5034213ec818484d90de0db2409ccf51faa29345d04357940e35421a4c825161e2c6c56b919b15e507ce3ce81ff08a21b4a053d2e700371fb400d867d0f224dcc03e8233246a0efc032407d8fda189c314806480371fb4033851d00fa1b6c1a487870de21bf440988bf0036216c1ce83bf076e21b44268eb90bca096c1ab80a70b6a129c77884cd119e07cc9d448cf818a11a20f9c7f713862f6c4e2899703e60b161628f1a83e728d45578a6f172a2ddc5a88ba1167a2c2c5778ef919be1a2c467906b03e6105445c495b8ab620845d087c59616337c4fa40a78d7a1f1437886db0b8613d40a4834d06b230244f79435014e45543a4912486af0d243c387ed102601f400d83bf117e1bf4032835709d247fa1abc7ed0692204c03e801b0a3a170c1ab837e909b1ee405086f10dfa1474460942314e226fc053895b12be27044c389d10e92466a409c6270c52204c5548341877a0d0403548138fda18a4313861300fa0d2437e86f10f0e019c28e88131d1a00340328c091c8e27bc4d78ad50e9237aca1189869027019c28e8f0100d621bc3dc82cb029247540508683094e508c3e9434986922784033881306931fb428e83490cf24a3a1a4c07d0692288c05043498c52189c8f380670c2614741de90af109a01ac0a483491aea14fa426ceb90bca16bc126942d110501f63f6851d00fa282488893b70c4e18a442687871d8610a403581491c2d282633c8bf8909b01f43f686270c524164228855d0cf230949a0407d8fda01f445f884d0f0e21941df8ec30cae3b0c28e83511d710b1641082c486a301b40a485c309c213a4369820105721f4413e8350909b01f442689e18bbe457a409c51d1025213628e807d00ce204e3f68edd0f3628223b2c1471559193e0d58e9a80fb1fb403386270c52184c03e878716823b0c42881b50c9d19de28987d08c9f14748d4853f0b4202fc035446b97622e7c3a48bbc872f2e8496e93e485371ba43758ada852b337c16b422786ea30720daceb90bca16bc12682af0a2619dc1b0409f8fda19e426a408f83fe488a03ec07d011e019c309851d235214fc2d080bf001d023e1db87ed0c4e2b9c3f082cb036901f603387ed0c4e18a4309888316821e74554406780fa023c03386231129019e04790d526161f9c047858b00fa1bfc40a886921aa294c28e809f052a22fc14d80710f36112c764806704021f84327806d1c9a089c0a480f5092614f4051429b8a3a107401680331a350a5604f851d00fa1f9c047858b0dfe2054313862910a22134761806b05960524573923f0a7d023e3f3808f0c4633ac89a89e110ce4c2c03e8623226a113c2ba87e70a3a027c20e8c36811f01f414a87e7011e19f43c8809f08d6189c314839700ca114414d902302fa1cfa235c7910cfa1f9c91a81d708a20aa4367829d25f90e5e047807d0a3a2ffc3c8867d0fce189c3148a6300ca151c04a806a813f01f428e8bff0f2219f43f382cb14e1023e03e82950fce147404786790de61f941cb84d503ae2ab42288a8d013e1b54037846b04011356313862915190e5e3f3851d00fa19e43f286f317e1023e03e82950fce135458883970a3a4edc04783970eca1354888807d052a1f9c3138629184a10a491f942900b620449d8879d1879135603e881309aa0e5c28e93b7072e1d94409807d2222189c2288c2523aa1f9c40a884d00621b4a612c5e50851204e03e83972222023c3f38811102614dc53593a323aa46cc5a0439780fa0a543f38c4d072e2c4643386f90f0e30f47674397989a023c14a87e70a3a0e5c29f85451f82171461281a5067202fc69989d113822c444c34c25989a314c6124c6383fe1b4a1cbcc4d18a60a542c78396987b216c42e862907820a7461e4c4d80fa1f9c934886715da1be43c393a316812f9e0d083d496833bfc7614469858e445c1c5826d06c5023e03e87e70a3a11a404786790de626743f28537247e027c334408f88d201f461d808f052a2f9c2c78b4118760e5a5f3c7e70eca206a234c46900fa30ec14a8be7011e0e5a0ebc79b03ad30ee3f388672039309614a8396979b2c3c4128b3c88d301f414a87e70a3a2d0433c86f3133a1f9432e86a3102e163c165903d08d2219c4268043244601b431481ff18752d0603e8bcd0c4e)) (q (ReplayFast.packedGroup 6 0x1abc358843103da044a03bc135036a3ae400d802903e2019c2e28bab172a2d445d98b3d16161b8c18b87fd138a272c4e18cf5198e305c5ed840302f6071c5d0807703be3ef457783cd1a6d05ee59e8b0b062e2d4400d8bab0dc61ff44e6899113862f6c4e58c17138a33d44cb8a6f155e28d42a5825b107a169420181c700ee1a2c6e88373082a22b445589830e4e1abc21c8f0522ca05ec306440380362eac5a886e316162cf403380390fde1474201839d1f7a3be429982b903da0364705936c8807006c5d587ef00ce1474054885f0ede1ed435786b11b8210c40f68aef022715bc2b2936d022608f20f8c7ef00ce14744418edd26d2217c51e8c2f21c613b42b785770ee1054615c81dd048900a69738067003604d40da8eb90bca00a408fd269076e00e443782bb10c2217c3c687dd0a264be43eb4029836a179475c85e700ce054429b853d00520b1c471848108d2445c17583bf249e07740de80451ce900a60da80670bca3ae409a801b0a3a20f4014803903e20e745e2811f0ff61a344e18bdb08063fac2c2c149083a27c42e184e10fa209ac13a83ea88072ddc59e8b0b1382272456082cb02922b4406c806283e304d432393208053006c29481f1073a0ef41df802883e304d49ae415180ce06d42f28eb90bce04d400d9269007205441ce81f111c6100c34685850d4d100e16384030ff6204c17e90428807272c60b8899062a20845b88b4b1736258c21d840310a63c5a44ccbab16ee2d4459e8ba108760c2c6bc8f1715de214e0f682b927aa077411f832d008507c600d8067007204d441e811f0d1a1a9c53381df04da0fac348411f978a1fec4e58953023d054600d8067007204d43238151058e238c240835d01960934136826b0086472c8254151978a1fec4e58953107a05443ec86a3023f047c20583150e4607c4a178bc50ff6272c60b8a7d138628745ed882116e22c148358c611f02076a268c9bd0ef9102e5d58a35155e2ddc5a88bb317421c8c205415190be21943d3876f023e1a9c0e389c113a20eb44c3411f9396305c08f831510422dc45a592731735047e5d58b7716a21c8c4b4402996722f1426887fb005227144e189cf19ea2f6c44e8b9117722c1c8518ba706ea485c56091e703f60b547c281510336022c266905a813321bc28e85bd10c21e340bf8413235214fc09d90db023e02620dac1b525cd1dce3ec8bfa8b43147499f41b5836a1682391c6dd0dc62d1a35ec78d266d168628e81350b7a051c46084fb80da4cda268c7fb13862f6c77c8b06864304fc98c41b58a3a04d42dd80731f1e01bc6e98412826b019c9d492690036019c01c86130c4e04d42f285131d72179c3118629036a21bc15d83211e1e1f5c04391eb001a4ab43b7876712be1b8c21d8eae836b49a400d80670072184c31381350bca144c75c825b0bce171431185f509a20a043c782af036a1f44026876704f613ec3fb87fb05fa293440980cb05e113463148627155106d630986270f1e0ef40da4135826a4b9a1f9cc1f1d7504d6033813527510c863c7886f056a3c3a09ad2690036019c01c86130c52189c09a884910a63c3c1f98321056a2aa21f9c85310921f6493486130c4e147481d87cd0ec213443b34321a4d2189c309801b00ce00e409a884910a63c3c31186290bea0c8420383f30566021c95686e325ed04d693486230c52189c00d85a110de0edc780885d010e47ac956876f087604d22d0cf870b410fce1f98b448b4349a400d80670072184c311851d28460c848d4853f014a168406480bf0ece1a7c35387e114ce27044c9897b13a2261c5e386e3044d134631381411b8d0c86309862300ce1474a119269003600e431486270bea46a429f85a10192047c08e832109a2144c02f86bd1fb60ae486384d48d7b13442898bc50ff6272c60b8899058a135615c824504f61f42268c05d18ce0fcc1624403974a2dc45a58ded15d10c865d58a35155e2ddc5a88bb317422cf458586dd1b7e10ec7918317138641f478b8a1d0ee64eba0ebc32d1d1104d63718e6881330feca0783fe812b20845cd401b8fda006c3118095246a026409a832103ae100c29b90f28643006c04a863f026a21bc33e851d059a21b4311923501320e743c887ed00ce4edc19085e71d7217944b985130e7e4b1c135880723d21f447cf81830db61bf419e8d2525924d4c1e8c7f7139e227410c835706930d243978825106a2aac78e4357972a2c9459e90e516150c861d59234826b006c04a80990c4604d40eb85df0e45075e91a867d0fda14745eb85bd075606240508808826b025400d8623246a02643f6851d276e2b6c2ef93b9194215c40c6832081331e4433e8623117e08cc5f591e8812b006c04a92e70fda19e428e87e50c460f4204ac01b0c46147404c878715aa006c31184d501321e1c0548a7126be179475c8b5910de02543f680670a3a075c8f480530a26134414988070fa22ab4049827b04fa04d4720936d06ad075e31187ed03ad13462f284d10d7a129c71c44d18bce188c28e8aad1d3e1342538c09909aa006c3c380a90c4614742dd91110755135604c801b0f0e2d6443780a9073a019c31187ed0a3a22fc5f591e9089e15bc2b280d90aee02c44d385bd1a0e17941a884690db61bf49d492a713862f6c1628b3d15822c2a0a2cba1161637ac57740a7828a) (ReplayFast.packedGroup 6 0x1fb42dd93d7279a3e3c7e183c110b601b48a883e50bdb0b24175459f958e2cca2c4c6f50cf21a8a2bbc4e9155914de1998f5a836b147461c81b489570ef43004463803615cc2c686c088ab0efc0a3916e8857068c18485ec882b37fc59e437f8cf20dfa205c2c715cd100e006834125cd0f4625884ab0c850eb63218b948437016c20f8028826b2734676910d18ad00a628e853f143e46a200dc06700362ef4014936481330ee43cc88608053006c014806726e62af4040d3692869006e04c80290036019c28e80810bbe32845eb85bb094204d43c0886d0072121c42d87d9041615dc3ab87bb0855082e47b8154826b4c2c04080290bbe211c0074081813200a400d806701021e0401c8403026a086c105867b0eae18ec4d589c70d421cfc68387bb13fd086e28e8071090e179c75c85e512e6144c3e8827504e63904034420b826a020420180290f0202642bb85e71d7225cc2c48073094601b43a08fd9018a27fc9e441358102100c00d8067007200a43c083ad026a02a410d8453041606346d2421b8f0214745eb84a30bce3ae471c897309c605ea105c02901321e04054801b0fde147429b820a826b00a404087810036019c01c8403075a026428e821b00e20f4443287d9090e179c75c85e512e6144c09a873e87a300a404087810036019c01c8403075a102c391821b00e202641ce83bb030606240c68415178a0114348833d07a202fc09343ad8cf61d5c31d903b0d421cfc3e889ff056628da10dc21b00520204201801b0a3a102c39187f7138a272c65b89530b122f5c16685c50fb211545768a0110de13dc98e9363104a2bcc58a8b0f08760eb43bc868508c5162604084030036019c01c8029013215dc2f38eb912e64e3c0148781013214dc43287d927b915de28e93b7082514de28e8293276e0eac2f385e512e619da205c21b0102100c00d93328437019c01480810806006c01c878117562d445bb86e308761fdc4e58c17081601bc10d867b09031d5c215d2f10d41086e040801b17562d44371806700721ad410d80710052026400d8bab0f0210540fb8aee84370204201802901321e0428e818902762194430897324721f64437873d0b6a086a20ac51d0b86341c865875b05721f42205c06700520264040801b17562d4437187f7139a26444e18bdb1396305c4a989c519ea100c5928b9500721e0428e840b174219ec3ab863b20761a8439f89ef230628da205cb5108761b8c5378aaf0e4a20f493986b503da0a2c20589ef099a2f5c166877d0b8a1f644dd8aed00c221bc4628b3c88172d443718a6f155e28d45858555167a360c0e38cdf056608fc01a8db321ae36da201c01b00ce00e401480990f02055455e805d0eb623dc28987d10fb20ae45a788648103020498543cd815239ec1dd8882846719ec35140818102026401481550716497400741b58a3a37642de4081a6160f3404c80290036019c28e815500ba02041db83870d26191c7568abd14be1f7404392ad060a3b7410581b513b21fec3b78c78810300a41e6801b00ce220c04081b504661dbc3cb9369151e42b495687f71396305c4b491ea8467019c014809902aa220c02c801b1dba1f1c43087d91b4209dc13d83bf04661c645068909047e2d3a040c0290036100c3cb8080880700a404c801b00ce3b7443087d9077e08cc04343cd805207c69b9930a8133019c014809906fa4d4a04cc3cd005217d4311801b080607c404c9444879b188c2fa80290036100c0f880990799100e00d8bab00524ccc04cc6290c4e188c2fa9373255a021c04c91ea879b026498141f196a202645bb417b8e8204d613587d0823f2cd4581820d1639026637191fc805304d400d851d0052177c2dd819901321fbc8b340998052047c438851d026a177c2dd8ca10036019c0bd80390aaa07c41e6878d279a05fc2cf84130a1e1edc09d83bb00be0ff41c78098879b21c428e85df0b7621f4430842b1f1d07c62aa8871076e05240a386bd10c105ee0148135023e006c0bd930a836b1b8c5a6417b90e214742ef85bb076e21842768dd30f3d047e03393a90a3a04d401485df0b76006c08f817b28a606d45a68b21174e1b8c3fb89c317b62ce45b98db1159905ee08f851d026a00a42ef85bb194207c4436817b0a123e3c43e878f02fe19c42c4910e83e34c2c08fc1350052047c28e85df0b7606d60bd850f0a12129a0bdc86d1942177c94f86730b1251a208fcbaf1042019c09a80291942050428e85df0b76006c5d58b5116ee2ee4371886d00721fdc2d089cb182e25a43b7885b0ee6102a089c067140e1f744378555076e21843c6884080ef0f049eb40298052019c9d44029a5ce01dc01487ef036a3ae42f3813502260edc925848126d2292a089c02900ee0b1c0da85e511c61fbc75c81350036019c0f8803902f610a49128d3d0a72445c17581dd068501de01487ef026a006c28e80770226047c984855510de217c57683bb0415047e5dc886f2132217a089c07700ce06d42f28eb9026a006c08f4077a5ce019c0da80290fde179475c85c5026a006c0f8803900ee044c0bdc51d0d1a16144034113978a1fec4e18bdb1396305c4a989c5196e006c03380390fde04d428e83150e4620845a58b9b160a2cdc162893b075a0ae43a3868502f6071c089417b8ede02a43e8839d09ee3be435684628227))) (q (q (ReplayFast.packedGroup 6 0x445c3b882730fa106d605285390682125a03bc0f30052019c00d879f0b5e14742dd85bd231206d47c7807100e60e5c7868543090a0f9403b8f0d1f1e01c400d841f08461e7c0338321068608e45308a0286433e3c039832100be077415c91ca87cb3c3428e801b0b763e3c039841f07c90e5e28e8029267e06d628e80f30036462401485bd0f3e46a488180a5036a1e3c3c692e706a3019c0a38f11010a50d48ad91eb085633bc5e441b5a5ce03cc00d910328be147401485bd0b76019c3cf85af058e051c0da806d06fe01ac22b8a0d12923bc20dac02901e60b1c8d480a50a3a006c8818e71231216ec033879f0b5e06d4283849d09d2124402f88e3068301049ea82fd0f7506d628e85bd028e46a4052801b220646240338341077a3b0c0da43418a3a16f40a391a9014a006c881918900ce21943f68dd3036b3c440428c09286a456c8f580871b7e33bc21540f3805203cc0da811325cd0b1643793cd1f1e141c69587cd05761daa089c79f10de155400d841f0846101c28e907f02260edc901886127f61e342dd85c31d72051c15d8c0913de359c9fe8f9c837700fc50b41b5a5ce03cc014879f0a3a06d49e6878f0f1a170c20e8147266d06d600d80f3083e108c20380670f3e00a42d781bb0bce3ae429e82c50682102c20a8397073a0ef41a881b527510d463cf851d06a23b0a1cbc01b083e0b14323806b09f50d063cf801b0a3a086c1de8a8f085e493c07b82cb0cde161210dc647015203da0ddc0290b4203ca0dacbc5102627144e1899717b626b494c83150dba3f144da41778ff61fdc50583051a8104ae3cf886f0036147439484130bce3ae42f282bb1a56215a092c0a710ad045e2bb85c281e74b9c10d802900ce006c3cf85af022e03cc43783b70216218442f878d0fba06d42f38eb905760e1c22a83fd07f228340dd8033024a124a08bc0670f3e006c2d7851d0d1a06d40bb86a71a223ae42f2826d03be09e43f0858528860d72079c21b0052019c00d879f0b5e04ac08b85e7082a042c1a0878d01e64cda1a0c06700361e7c2d78029022e042c09585e504360b141a0410b8f3e006c28e846302150d0619f8eb90b5e4cdc2838341008200cc24843418a0e0ae43e8827b006208f2095c21b0052019c00d879f0b5e14742c6846b0bca042c0958147077e0b142e18eeb10be15dc3d9848c821710740a4810b0b8504ae014879f0036019c2d7821b0b1a11ac2f385c50a3a04aa162c147077e3bac432412b8b1a06f499b8507092e123401f843108960b14217833d014a03dc09542c586822f143fd89c519ea0e5c7ed82c516162eac66f8c4315dd11ae28e85bb0b7a23040a3810b094e00cc506850d1f5d042e283810a8437086c973441580361fbc2b98af8881706f42c687c4875b204c4e18bdb04323f5434b421b8f3e045c75c82af0bce171401485550f1e019c00d85af0a3a22fc1de824d10ca0a8c3ec87dd03da1a8c2558367009a299c3e884f704360cfc596848b048a0eb45c98b09177a11ac59d8acf034639221d6cfdb12b5086e2c68545014a086c1a0cb09177a11ac59d914d1601086e5e287fb0436271401f8cf509260e5c2188684822f19dc014c06700361e7c2d786270c5200a4006878f0682416408b82c9018a1ed475c83ad055e1dc443787ce875b019c00d879f0052189c314800d06821e3c82c81170f6a102c2e285f5075a10523dac41f247e4754a14813f00be0abc3da8fec875b00a408b80c50592019c3cf801b0682107c3138629001a1e3c2fa85af0a3a46242e28eb908160abc3b880030fa20bf41d6440384e21f4208bc1170052189c31484028e3300fc11f45af8df600e21a0c0290c46006c28e83410592517c062945b0b5e463a1a0c79f0c4e18a4014800d0f1e006c033851d022e179c75c82af0682213443783b900721f3c02683fd0e323f821a0c6270c5200a40068117068217142fa801b00ce147438c8414822f189c0148629001a4b9c3cf801b0292475416583bd06be129c28684bd27061f4a014c6290c4e1e7c00d8067108200a44d786270c52045a09ac7870df61b4a014c0291ce218a400d945b0376019c2fa879f026a171475c82af0816105443783b9071e0ff21d6c4f7075a1fec46743ad939a26447ea83ac882b233c10c8fd5082a2e52205c3bd081504d60148e710c52006ca2d81bb0f3e46a409a886f056a0ee41ff82e507f904d601491a90036516c3118067014a4ea409a8812805318a4313879f0036019c0148841880e108c0358e8d13de359c60486db0dba262404347c78256285c01f833c805318a4313933700524b9a3e2d26d067a04aa014c34100511a1678b8a6c8ab708f40f582a284373f6c94e89c519ea156c1cb88210f8900a6313801b0a3a00a410d91a902ba371a08fd353023e1a1436e859e8f774ea440989cd19da315a3dac27d04f639023cfd269001e4c2c9b98726848308fc12082b7067d1de69888d0687e70fcc3fb477395922cd234bc69716491dc60268e908e4f2af49b4800c8e33163422f46c180e2128c55146bd93c22192356c33f047919de0da801a8c6745345e28b08846b2f1433b82350c663332348c51d0a7e16346f08f108d0b1a145c98b2316762dd48398ace8d0b1fdc4e68ced138628745e282350cee08349f8467795fe2ae457d842b15e9180601f820087cb) (ReplayFast.packedGroup 6 0xe3cf80290f02006c03385af00f6179c75c8973000621bc095400380f61e7c01487810bce25cc00180770a3a042c0bd811300d24efc16480c50146063443287d904de1cfc4ff8e40822705ec00d879f00521e0403385af00f63ae42f389730226000c9c7417b8216006c3cf80290f02019c2d7807b1d72179c4b9811300061c849b48727036a2834019853d0a72124a085c07b1d721e7c01487810bce25cc001807700ce006c2d7851d021605ec03493bf03764d4c0df87ef0ae603bc2b441bf837e21941ce8183154e2f140f48813139e2f7444e821901c24b020f4c58d017e1f1a0dfc7d90fba344439f8207178a27fc13587fb139e2274031833f047a0d249ab406381d2018a0ddc7810fda48d433e905703062a9c691873f040227fc13587d108f2091419f80bf037505ee014806700361e7c2d78077000601ec08587811d72179c4b9938f0227141c251817a82173ae43cf87810bce25cc0338abd04164da41288ec30fb21f844848a0d0e8221942da8b4f06c60ae4533823e80f7000c03b806700361e7c2d780290e421e0428e8bd70b7a121c7619435010e01ec8c48f41021621bc8a88ca310c2391c1ce9390821714740148077090e000c5eb938f0a3a006c03d9189005201dc3cf848700063cdc5eb8a8f006636942de872102aa05041a880a5036901ee28e802917ae000c03b879f0f02121c4f7807b10de2184079c3b7121901ee28e802917ae000c03b848713de243428e802917ae019c00180770f3e1e04243943513de430c042831706ea3cdc5478d1f138a33d416a80a505a6071c0168909003616bc76185bd02aa082c0a087d9081621941208b4e800701dc033801b0f3e16bc01487210f02147403793730aaa049407985c50bce3ae44b981bd02162a4412782af0fb21f8433d85b50fa201ac43284f7073a06fc08980c50146036407a889700064d5c17e936501121fec7ed89c5138627344cb8bdb13224ccc9b1916315be344c321864b0bfe17ec03d875482270e4c13f811303d106fe2b98e830ad211b4a1d41138226163405f80631422036417e8bdd0ff64d4a089d35301ea204c05189c5139a029467a8ced046903ce00d81130f3e147403b85bd00521e049b9806f25d21c8428e854301e605fe09f806a824b01bc03987ed246a19f4404411380524dcc037851d04c601de033801b0f3e16bc01487810bea188c313862900ee21bc0898e8d23d604942f38eb912e604ae15d87ce824b1e7c033801b0b5e044c3c0851d024a430c8c48e051e2104963cf8067003616bc761808710de0c143fd89c51386265c50e8125080e108c60486dd1d761a2c3a381d5210a391a092c6910035044e3cf886f00361c843c0851d056a0ee408987d50bce27ec8d4847f0a8501de31486270c4617d4033801b0f3e16bc01487810a3a01dc0928e8d1d862a3c8ad89ef010a28347e7812b1e22032c2c689b7025104ae5068ec3010e0c8c6ff81a30ff627144e689cf132e264444e864909ee12448a984070846302475d874710723fb415283d8824b00a43cf81250a3a01dc00d91890c4600a43cf87210f02102403582c9018a150c079813f231d03ce4b9805f055e3fb203bc0290f3e03cc03b81259d72047e2d68a9081e703cc3148627271d044e4b9805f055e1f3a085c973152501de3cf80f30726006c03b86290c4600a4033810b023e06fc0928b9316462dd40958113137d04ae00d879f023e019c5678b3b0f0214744b98fed0a86029483941258c52006c3cf8029023e06fc079839302160494089806a824b188c00d879f005201dc08f80f30726108c20387210f0214744b9805f1fda093c9ee854304fe19f405281c70b3e1dcc36e85f0823f4044035410b8e420abc02f806b106e06fc08940f3803601dc21184070c52189c31185f500ce1e7c2d780290f021c9428e85a506fa4dcc3939379116a3b0c8ad89ef23d6021c042892f004624fc6ee88e5178a0dd44e189cd07e630744fa8a1d13221d3c3a891072176073c4558959110a10fc24d40778c52189c033801b0f3e16bc014878100ee03cc2f38eb90f5a16b44b98a910e823a3448489ef141a27fc135823f06dd03ce03b80670c52189c28e80f31d1a430c6e6820d010903ce3cf80770c4617d400d80290e42019c28e80f3021625cc02f93dd0cfa19ec2a380a5023d044e09f90d282171474959854681e7006c28e8c3880ef18a431385f500ce006c3cf85af00520df49b9872722b602145068033178a1fec2488493139a13dc2c689911b123c42014c79f0036019c28e85af005203cc03b855510de042c211841f0226454416285bb0b86179c75c82bb1a5604940bf87a907f9042e3cf807710de03cc00d945b02163ae415d92e7071e0b1c1db845513ee0ff2085c0290f3e01dc437801b01e6516c20a8e710aaa019c2d7851d0b7616f47a0810b02560eac3c3834122a244f21a0c50d097a252c3eb8491057a0102085c01b28b61e7c43783b7070a31bc901886107fa01043c687b71b9101de07980770bce3ae42f2810b0a7a06d497343219fb61fe20dac01b00ce0b1c471911708d2115417581dd029206f41a1802d005e285a085c0670216006c079945b005210541d688ce8217006c079945b00ee179475c802900ce1e7c2d782c711c61154255810b082a4cdc3c682c711c612ac99b8507036a)) (q (ReplayFast.packedGroup 6 0x1d840a088f880974dcc1068a6d0dba012a106d3730036155414080030fee27144e589c3139a321c65b8c17143a26445368a7d18c208345528b8f283a2a745d98b9b166e105c20c88c506ee224c51489650342110a106c01b0aaa083411ac821167908369b98a6d10421fdc4e18a1d1396305c6308a7d138a321c6588997077a006c3c7806f04364dcc1408aaf172a2e840de8893179e22dc4b281f1161607cc2e28dd283e71fdc4e2899717421d2c5578c87196227344c88e870a5e105c05291b909fa192c0ca81a1034622ac568880315de0cb47b741f18e96239c05a88ac83d31fdc4e28c871962475c455826904ca37420e1d373037f000c52841bd8bfe477209ac54b0036282445f92e71ac60a7403780730cfa04946918ad6822717fc2a680e30d6a3054208849a810f1fdc4e18a1d223e27146438cb117b6272c60b8b8d15322c64089854f0ada3184241408586161ffc4e589c3182e2f6c4548db680fb2a0c910407b887e110460d855080930dac1e9825d068d00a645888cd0ff6271467a8c870092173c7009097016e070c6c1401b8006189c314801b001a00a45d480d6805b1bcc33c855c805318a4313801b001a456c31191eb000617d4746802913de4adc04380031cb20034019802d121201ec042800f007221bc03e8c09026a1fdc3fd86e5060a391c86182bd18f904d64e689910c8613dc7f5878109ad01f636e8dbf1c1a3a1c4e692ad080e2644820849080f7021c0068033005a2f244e289c3139a321c50e8991007635843218407255a13dc4a784908053006c74680030c4e18a472c800d0066242415489ef001e04d43c392ad00fa3b0c36d86791812105c6b3401b837a006c9b980290fce01ec95d9308837b006c01487e700f64aec5dc41bb8cfa1c043ca407b8006035c33e87e70c52189c311829d101201de76982a88053006c9b98623047606f400d93730c46000c0dd8b1300ee0ee41e58799050217d46da930b10de0ad401c8f350f9e1f5403d84f705fa1fec4e189cd143a26442a78551223e190c2e88028837b000c00d9373281906ee00d8077109a07c203bc0030c4601dc2fa801b26e62c4c095d40d04762f34140812b151206d40158441087e2f244e289c3139a321c5ed8991196250246db41b5836a2f22095cb1914922a0458e8b25282e2f244e289cd036a321c4c88441087600ec462864311260f446b9411380562e34220843f1b6d01de00d937300ee4d4c00d811308621fb433e85cd26e6188c2fa81b513da1fea089c67d0fda1e6431486270c46415c7eb8ad68217000ca064077976e006c33e87ed00ee1fec3fb86db0f2a27b203bc01b0c464dcc2fa89c317b6287459c8b2114ca10c415481ed27ea019e18582f48037000c033801b01ae21ac1b6401b80ce0ee431386230006006c03b8b13176e1e3c43782b50072281c79a87cf0fba41fc97c9325070101de311809b0036000c03383b9050217d4934878f10de0ad401c8f350f9e1f5427b8a5100f60bf43fd89cd00ee26445c78a9d0c8501ee1fc83ff20fe454413e8165073101de1e589c3139a28744c88551223e153c410802997562e5422086430c92378407285d3109d006e3118067109a2dcc00d8067109a20ba00dc067109a2edc03383b925ca1e7442687ed0c4e188c00d87fb0fee0bf436d802900d6034c0a48297051e2f546aa855b1ff100a636d81f31a663fe4163837e803701dc033879d109a188c1dc85f5138628742a78431003600a403582dd0da500a62fa89c3143a153c21880290dea3f0493c8ab517a9006e4e68991138628744e28c8717222ee42e8801b007501de0018067109a2d82033c627000649a43c7806701ae1f9c95d88670df20a741498cfb0da63c3c23a8d4480cf4b9c9d48623013649a403d80770072019c095806a80cf300400185f514a201ec22c8281138a270c4e68c87143a26442a78551223e502452e80670ba200ec321864507a2133c27e817317b1019e03b80030bea29444e28c871962270c50e854f223e27344c8940914ba15445ed828117662c2c59e8bab188e110421f80e301ca306c033407ba5ce01ec9d4409b854e2dc203dc09b077a000c934862300ee00e431485f5021636043fd82fd00f6034c035407b877a0a5c147881318f601ea085cd810fee1c8c5a486e91731026e9d48c010bea188c03b89c3143a4bd431185f510424f0a03bc6290c4e1fb404d811300ee042a089c6270c4618a4934809b0de21fb433c8a8c813749a4089809b0b5e01ac09592e6836b270c50e854f047505ee1858b3c82571e3c1de814901a6334c14788e30a1a1f4402684bd23a9026e97392690c46189c04d80030bea29440958b9f16da2ccc5c58ae5168e2e843778dbd0ba23a1c4e189cd143a2644782854e8257000c311862724d2026c528812b17622d2c54e829b082e1462095c623054e000c31181130c4e49a404d8a51274e0a6c16392e50bea1fdc4e18a1d0aa2036403581490146029427f84172371044e313810b80d64b9c00181490596196c341407b808a16648b881bd02b6058c0b2919700f60d7a04dc6fd03e501ee04d8fac80ef19e437a855d25ca48ca033c07701fe2f3c124806680ef11046438c4720d6038c07f8bcf11860734033d053115a476c32140298e06318a00dcb4d1e0a2992001c01b0f3e000c309886d28c9) (ReplayFast.packedGroup 6 0xedc03f8b7310de217c43087db0f1a1d948f5407f8006006c002809501360edc3238029015602dc933803910de217c43087d90fb61e3407e807f041a1a7a03fc3b710de21843b7885f0fba000c03f838517aa0d740a08939192503f60018f8f0b8616ec0a08a7a80ff17440bb89c51396270c4e68c87182e28744c88ca900760c54015807f10422e6c58281bd0dba1ac4208830520f6305205bc3b70052006c5c8886f10be21843ed878d0eca456a055c3b70052006c5dc886f10be21843ed878d0eca27ba04dc3b716ba236c5b08add10de0c3c37288610ff61dbc71a4095812a001400d804b24cd025600d80051772012e3f6878710de216a002c005275100665c68dbf17150016973809b009649a401c81bf01560254934883d06161fec4e289c3139a321c50e8991004e001452e85d1007606f47008407014a01fc4108ba5005600643728ae9222a2c140f086a70ec2445a00cc30b1c0202943fd89c5190e32c44e18bdb1396305c4d98b05003201de1d1800680330c2c3408bcf1176224c4a289bd0efa22a470a888d01c649f417c801903ee12a457481e1222d001618587fb13862874013801b155e2e545d5807701fa0e74095830b0ff6270c5ed8e01000a001e0fd82f4800b0c2c3fd89c5190e273c44e91d9138628740de802b19622f6c67a8bcf1192369c6078005000e02dc1e790888257171432b4095812a02aea178b3c812b29b42d2830b0ff6270c50e8027025602ac36e809481570c2c3fd89c5190e32c44e7889d139a26444e18a1d17b6272c60b8cb718c229742e8803b1c0220845528b9b13663ff41bb8417002a02ac089d1d9026902ae18587fb138a321c65b85d106ee3ff45528e01138628740de8bdb1396305c4e683a3217e28a449380ab022504ae18587fb1386287401389c5190e32c44e7889d1396305c4cb8a6d068a49a400d8aaf172a2ecc5d0802b037a1b743a58775179e22dc0f881e9161601dc3c6812b073a47641e9820304be1d346e8412b80e225845d086dd17662abc432821b0fb607cc2e290530b7a16ec12d8125828210ca03bc02926f9012e973809b0fda006c03b878710ca0e740df804b0db604ac088812503da054e5e28ca4825700a43c387ed003621941df86db1d860e740958821171e2cdc5cd8bc91f161bac37489c515962ba45a58c87007e112c2838491080e00ea095c6db0fda006c3c38865073a000c5d08f951f161ba45688b5125da00fc225850714fe1242025c00300ee06fc3f6801b0f0e21941ce87f7009627144e189cf190e2f6c44e8cb102562a945c78a9d17662cdc4b1852f13664764582813517361bc40924135996e321c7fe83771122233417b8c0f01c602da095c2350fee270c5ed81bf0fda006c3c38865073a00a409586f10222208409a41258cf21fb4092413583da19e47c58ef915a22c2c6b281d7040104ae3f6801b0f0e21941df83450052297441087f7138a321c65889cf113a270c50e8bdb132e0e745578ba113de0c2c0de874b099a47640958e870be21a1c27f826720a622445e7892b1e960f4c1688382825727bc1ce8407082e2d442d78ecb0896141c7c584910c022b42092c88727b101de441801b0fda341401493a323cd00ae2208076804f00ac013855314a901de2fd854e809700ac013856d14a900a600d80030052035c11687e71ac61e7414c8c2d10b601dc290804b0cfa049496387450de6203496784bd0eda15a42de8059153501de00d80030052035c6b1829d00e6012c03b81248097000c014822d25cd00a6014804b1dce4a340258bbd003600a4773812b077a4d92095c85f10ca1e3c441404b825604d43cc80290096006c2aa823b01524a9473d81b51512090400d804b02561e6409a8029047602a473d81b51512054c41289c317b627144cb8799015239ec0da848905260a741ce87ef0a4215540398ba1167a4d5c36e830b05ee03646d2856908a611f423a823f1afe460a0a9c9cd1322270c5ed89c5196e265c00d87990aaa02a41ce810b1cf606d40018a8909121fbc5028a4915022c94a0b8b0f16360c2c36e89b106ee26cc0e1874702a6374445988f506f20bd20e1cb190526148403993450fa201ac86584f71a5e192c0758aba836b19f409287b9258d04d600d812b0f3200a435e87ef16e504ae02592e6822319e46af408d872a2a0c03e8d190919021658c839f1661012e0149373077a0d6c3c780a9013500a6001854b026a00a45899373275100a609a8003003616940258489010a50340e18555151200a48ae88250aaa2c3c5e489c5190e00ec20388211c5e2c7a014c54b05022abc51a8a6f172a2c9459e830b073e1fec4e289c3139e321c4778bdb143a22746d88f0b05ee06f48ec81f901c603fc0da85fb116e22c401488e1115601260468048810b04d400d804b0a96000c140883d0b4a04440e1855525ce1c940958a89010a076e0ed86dd26c5076e8ae93630bba1fdc4e28c870076106420b85d10a5e270c50e911f0bfe17ec65889cd13222f6c4e58c17196e20941bb8a81114a224c18580ab12ba044e0898754810b2abc51a8a6f172a2c945d08b3d0bf617fc36e81db010909264dd877c848336fc3fd830b1665070e025930a8223042c025c135000601cc00d9373077a070c1ad878f007221943ec87db0096374c106869f1f1e1314088420d8ece))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c03987970216019c42d40278046007400286130076026401380870f02012439480f2810f001430980270132479c9b493088077008c00e803b000a184c07e808709124c243c0885b23e621843ec80a90f924e14a1583c102fe16f2054c75b1f2e1f3a01dc0050c26008c00e80fd0006021c244803b0c7220f42d28bb9155e29bc5d58b2516ee2cf49ab87810616216c3fd87d91396270c0fa8457182e2f6c50e8ba11b6236bc7d386dd15a203940fd8c611842182c9e14087800a184c043878110b647cc3ec88f7151500ee00286130a421fbc66a80a9007606340c489011b4a170c2bc819881fb1fb4708401d8046001443880fd00e201cc3cb810b00ce0f0400e410b8946001430983b081fb008c002886d010e4c2a05bc6f722d5021e9b98d8480ff21b45db402380464b9a032c5e3270a00e60ef8be08047008c032807f016e021c5358baf000a184c01c850915da1e343e687d50fb609dc9c286730b7616f40ad8432810f00344d740239042008a032c06500474b9c03f8023010e00143098bb9007202dc4f7850915da1e343ea87cd0fb609dc9c285bb024a16f205bc0050c260efc0a393a311f21f6c2f085bc810f001430987ed2006216a03fc08700fe3f52054ccd5054239ea03fc07f000a184c1de88610f1e499c043c08725cd02563f6879d10b5021e03f80050c260ef4430878f177102163578c771b7901fe0118065800a21b49334023800a21b45dc401b860a37744e289c3132e321c67a8a1d1d9a02d47fe802b037a22e2002c003000a006c06b8c23004500a63808dda804708b4985400580464d4c0118005005201940408159198901969d480238036008c00280850f7a14840018065010e33145eb867b0d8204fc03f40658036001401180850f7a39ec032886f01521484001808709462f5c54f8cf31b89021e9738085804600143f7801b010e02143cb863b1db902160118005012a00140118521010902ae33c86f10d9d021e0118005010e026e91e8cc4812b0edc054878d24d1021e00285210fde008c04384b500d9021e0028521004645641db80858052006c001806d11822a7c12b943d147501963de815f0151008e002801b005214843f7803b00464da40328023010a19ec04a801b0052001429087ef00764da4025839d031a06246d285bd08a648cc2e280870216204c4e289cf190e227410c83571ad61cba042c0050046148400d80290fde00ec9b4808500cb0eec032408580060014290801b00521fbc01d8023009606242de85c3094217cc0a79369012a06346d28453010e44340858813151211642e2843101562c6c04d86dd010902ae00287ef00361484014803b0046012c0c69369012a369422980870006204c0c485bd0432170c25085f302d6273c44e8189031a46841ce8521271620941ab409b939a33b44fc89c5196e08644c88b1914922a045878b1b164a202c3018f1706ee137414588a4812b008c00d8029000a14843f7803b000648d43c8867d073a0eec0c6818303120f3484d85690b8616f42d184a10be605ac9c581531dde07b4232408781da4652042cb1b1d5e2c7203cd2032615008e01192e6807700344034023800a006c290841d0fde201a002c023000a4d4a003c4a30cfa111c3d08fb703fa1b42002c0050046001c00d803b00521e5c033885b10de4c2a033c4a30fb21e8412a874480771e5c0af801d10c21f643ed82cd1105001e01480050046001c01d871f000a008c003803b003620940248b208077006c013c54100922ee2003c005000e000c011801b0b4a08eca06806709122a2401d8b95167a009c592403b904a2c645878bc9138a321c01d84071c5e2c82033c0050046001c33d802900361fb43c8885b11061bc4240404b90ca23cc42f40078006008c0028725005220f42d2804b000e019c1dd890d0a81019e0258003003600142d2883d00521c94011800700cb4c2c024c86f13c9001e11d8a89281a001c5e6940d00ca009e18587fb138a270c4e78c8711de2f6c50e889d1962009c01581bd073e3c2c85191d905ee07ec0fc8bcf01c6237c0249088800f2e2c36e800680cb2c645028a4915022c94a0b8dcd16360c2c5e481710dba38044e289c3139a3a1c65b8a1d132210641bb802b222a01e41d18bcf115a076c76f404b80460014014801b0fda48d43c8867d00ca216c1ce83bb1106012c3688bcd03da2f244e18bdb00cd01e658c8a0515022c94a0b8b1b17920c2c4e289c3139e38046438bdb113a044a025c6fb0dfa114410082a8800f1fdc4e18bdb171a2cc404280870616001a011c0050052006c011808109464bb484e4023800a00a400d8023100a128c97685c302922762011c0050036008c25183b0804701e41df8003003600a4002804b13de00348ad92b726560efc4f78003236a0edc9b08bc9138a321c01d840706160e744e7889d23b2270c5ed8e01001a24fc011892f0072445409a8e2f26f101e600280790fb21f6c3ee80950f2e210c5eb804d0c823ab204ac0790036191c0028003005225bc34989ef0fba1f6c3ec8c2b04a2450c74c807f8c8217ca03cc01b0c8e00144b7886480971fb491a87910cfa0efc42d806509461e8403c40058006006c002807f012a012c589409580fe0014014801b076e2edc503886f0fb621843c687652869012e0258bb680ff4b9c00280290036) (ReplayFast.packedGroup 6 0x495c002402f8666031c0d88a10800b00bc002889701963ac40d58545231203dc2628134800b013c0028717003e1c5436d802f01b20ccc01f805522e206540db80e9972203a45aa8b6316ae38c403a40e9972203a45c28b751efe17dc4ea807481d31fdc07489c2803f000c00f4055805e0ccc02a40e9943a057a046c1530a5d00160178333000a01560d593f314210016027802f01b20ccc01f93f3142200140928131036e336402a8a8f08923fc4278820704860af41fa83e710c2056202ac02f024a00140278333007e0ac4121808d01d6157c2b08806809f00bc199803f0e0604ac0748a8f08964fcc092402f81d200fc199804f0e0604ac02a8109000a04342c685930b2e2a3c225802f22a205cc178821d0daa1f843284173a2a21c0c0958a8f089601e421684010922141c43d402f809e1c0c01f802f013904ae0ff82b1048502762258501092100be084804f00aa0ccc01f810d0b26165c263802f0592042c1758703070a027412181ff07920ffc43d920b1fd901e603c924280ab013c38181090666015417889df070a027615e930a80f310846444055809e1c0c199803f013a0e148a880790562087402a40798e06090c0ff812b0776063c03c415f97062e4403a8b7282572a3c8ce844b0a02124426387d126150276027870302120ccc01f810d0b0204ac02a821d02be0fda02acec901d22a3a027c581009e015404e83b7249e334a04ec04f021a015404e40fd97562e845de8b6516ee2e545c38dbf0b8e17dc07e409d800602746cc415f877617b407b409d90de328a02ac04f000600fc1998131021a16042c9859701b20e1404e8055057a21bc69589dd10c60eec02940559786015204ec0030db61c5402ad039138628749848b77172a01d45c3404f807e0ccc08481310b02164c2cb80d900aa02741788385009d04c638790ce809f2f0c5c88bb70fee270c50e8fb5009d027606c85970b26160402a81e102b101560868109066600fc15e871513be0784098915107220154286802f0cfe042c4b990170fa101560f085810b1a04242c9859701b20ccc01f81590e2a143402a809c82b32f0c5b98bb70fee270c50e92870aa102760f08491080e0e5426384c5005e02740ac82bd0fa2090c14f820682b32f0c5b08b91176e4b447438e4f02a7172c2e38b86826b0b243284131863a04ae039806f0562090c02983f6824b0ccc01f8a11092a124c0d884bf02274544913805e80ab495c199803f00aa090c046c20700e6115a02ac43101b202341fa8c9124620152046c0d9000a0ccc01f8ddb00aa0b2487580f705be06340d583fa80ab0af40eb8112800b0ccc01f8239000a090c1f783ed1eea28442c0808d0fe600fc1998239000a090c1f6812705621f7432883db07de284404680e9151e160407b812b1f9e0152074c0e9005d044e5e18bb70ada2dca046c333007e001412182bd0fda38f4089400586661f741768239070a194401f821d000a3244508859302621fb40ff86c90d9a049408583c912120ffc280887b0922131c7f6400586661f74176821d0472194401f81b703560f741f88f75026a04b42c08005040e01cc14f87f3000618c44304005807e0ccc3ee865105da08740db81ab04720fc409a812d0b020e4493687d91d123dd41c7838503fa1fb40ff86c90d9a24245198f35011a140427a80050c5d04d601f810d026a07fc36689090a02125209ac20700e60a7c79a8d1b0ac6115a098c33304720e3c1c281fd07221f64103829f14664b9a095c333021608e43ee87d91d1200fc15e82b107de0fb40068f75112e28442808bc30b261244203927e824b0ccc01f802f00623dbc1f68242822726e419982c905d62f041c28fb4821703a40d58f6e81fb27144e189cd190e28744c8852d0422190c20381968153139c2798674810f021c2c5842302323e82043c087019a01645a980fd15a6044c59f917f01520c2408582ef0d722bc401b81250b8a17a475c8161172e068c08c8fa10d2a1a6c34e89b9102a028c44080d9020a234c46b898f0c8a192c2fa8ff509ee159407784311cde2eb490591f905221f42092c5430233147c4dc410b80b6238c98d40a98232021c07e8ad30a5234d40708113167e0c242c38b97034645fc5a9805900b61474054832f15e200dc08288d317b636c45938477134902a68bf8e710142161c5cb85291a6a044c59f80cd05da1a7408580a88233161c5cb85291a6a044c59f808701fa2b4c0408bc08227021c0f78bba810f1f643ee88a101e6021c1958fe881e71c2c2c58e56810f03cc04340a982322eb402c80a90fb203f40898ad2823334442c584230fbe3e82089c0f9175a2d4c0218c5515422bc2085c7e90cf23e7c4dc410181062c9a07ec2c301e7011404c40a996a610ec34f916b080e1094578804500be45fc4dc86e7019a147c04c8ad303460c7c01b846712a2255c50e88dd050604145c480d91f55026606683310b1e3aa409840878fd21fac79840818c72152c5c48ff50b9238da03fc0a500ce0404897807480cf2e2408c80c5137100ee586873115a6247c49a8f84804f05d40b982f6804719e437b832d1d121f742ae401d96ce30645d14005a5a6000e0018005003a035c116926f25cd007600286130046007401380730f2e042c033807f10b5009e00e9353003a008c9b98080803b008c0028613003a)) (q (ReplayFast.packedGroup 6 0x1be433c86690592228409a814b102a3234098859b08de11d457181530402348c9684153852235120a5c679235602aa09ac6f90cf21fa433482c90fca219c704402d8fd202ac3c4802c82631be433c87e90cd2148c558412b8e263212092c0e908a601c44d34113a2de29e41af40cf8c22141433640918aea146c048854326be1512048c5750a36044c2fa8ceb01224864067805b0851044e86d85750fd6206c19a82fd0256049448b899102622f045ca8ad116162cf40d183a702260f52098c125122e26446768915182215d43f5881b05fa0cd409580a5103e28e45398ab3167e2e5c5d18b5315a62c341ba81a31f0a40fc3248645020e0e941d184f90bae118445b8bd1115504962ba87eb10360bf419a80a5021a04942ba87eb10360bf419a80a5025604349de90db00860b541ba8b9515a2068c1d382d707ae071c152823f03da19344918991022504ae0528935122604349de80a5126a244c08689371322436c16a8113024b207c59e41138aea146c1ba8b9515a2068c3228df925a2171452b90ee821b2cfc586911b178103f607e89a682170da467c8d8682134f5402f40e98aea146c3f580e881fb01c40c78453226903ae28d87eb0a8a486404880e9a28233aa04ec58f0a3e117a03ec5290b1e45cc69a407990ea33a202ac5cb170e2e542e38b64805f185c8c340239392368c215400f831e013a006c03f066604ac00282bd18b2277c48481ab001a09ec136827903be087c20086990776163470e800f0d9611d426a400f89221ecc0078019a0ae4b42007c7d90e7e4b42006c03f000a0af41998c5913be003402f8031066602ec085400d80b601742868f9108421d9c4cd8490800b0ccc01f800502960064381812b00aa017c00682bd18b2003c48481ab024e02f4017400f8a1a02743c484c70fa10036011858d0296015402f8005003200fc19987030256164c00782c9017a042c00680791ede112c04e807d098e03a412180eb070a07f4084803f00321c0c199812b001e02f4085800d0f361e4c96840eb8666003c05e85ec81d30fb4175405580321c0c09240198046165c2c0858d0b2600141998019014a3dbc0ca80eb0592044c02a82bd13ba03a417540558032029419980050046165c2c9858d0b0200fc0988f6f032a044c02a81c7178604345d08bbd16ca2e5407e87f7000627342f89289132214ac322410d807e0ccc00c80a50262008c2cb8bc30b2600147b781950b1a1604086800316c22edc5c887f70ba227344c892870c89043601f83330032029409880230b2e2f0c2c980050b1a16047b7819517222edc3fb89cd13220432075c005066600640528f6f032a008c2c685970b02164c07581138db61c5400f8b91176e1fdc4e68991021a2d945bb8b870b8e333a086c5cb0c8a2e0c2fb8b7281d700141998019014a3dbc0d5803f0062090c15e82b100da479a074c019014a015410e800506663dbc0d5814b0226008c2c08593070a0f741f880c100e60a7c0278f3510c24ae202ac00506663dbc17883ed13bd0066199803f0262001401f83330032065409380bd004616342cb8593005e043200cc0230b0216342c98597066600fc02a843108f611d409880e9057a27740f6801910de3bf4060401980322dd45b780eb16d9006600c8b63177a2e4c93d85d11459006600c8b5b16ba03ae36e8f151b7d00660758135003204d40a98975190e14bca0185d10dba2e820a9c5bf0a9e36fc2fe8bac826b27144e18c87143a14bc2df86dd280503ae3fb89c51396321c60b852f0d6a500a074c0e91786000c5b08bb716e62e443fb89c51386321c50e852f0a9e17449444055829604d402a8073004616042c685930b2e0ccc01f813101d5052e0028333018e06c47b74135866600fc098806f004616042c685930b2e03ae07580c1057a04365e18b61176e1fdc4e28c8726ea14ba060c333007e0c7202ac0230b0216342c98597066600fc02a80bd001a04c408982b1018203ae38a801f01d10306006804f0486014c4aa8297018214343e884c709210306074807d0c8e4b9c0a5874080ab003c017c333057a00c44ee4023800a0ccc01f812d1a5200bc29b80a5019602f40ca805501d6464c0868023026a000c060801f02a5008e08680eb000a14dc0d5803f066604b40658703004627a209ac13502a7454c2498d1b097e054402f41358e1e1c5438b80e8821b001401f8333025a02f401941098e824b9a075c055000a461c09a803f0666001409680bd019602940178d29021a000c060801f021203ac15b805f0a02125c2038421176e2f0c89f40eb826a001401f8d29066604b406580030182007c05e80ea826b00bc01f870308961254280805f024b077415b89de821b01cc0028537066600fc08687171eea0fd418e410d800a14dc0ca803f066604b405e80cb014a34a40868109219e03a2084c333007e0af4075c031048503a65c88bc3021203ac074410d8db61c540748b91021203ae3fb89c5138603ac6438a1d011a2d545ab854d042104265b18b8516ea3dfc04685f723790156002803f066604b406580a500aa3fc427784e50db61c5438b848f080e3f1a075c9c5139a321c4c8808d0c8a172c5b24055800a00fc199812d017a00cc01f80050a6e06ac694804f007e0ccc002812d017a032c362803118b6067486789e8809f18c40018634800b) (ReplayFast.packedGroup 6 0x10ec5e086390fb237e496891cf0bb63ae43b788f6843f05642c780f916ee18e410f823b1eea220438b825684772eac2948bc10bfa2cf45578a6f047609041b8898b220e248c48f88eb13ce42ec75083a901722fbc46481bd179d095e2c7803f1c9a3dd419c87db179601c403791530f96081c4ee424196162cf417f8aef0476243c5dc87111d8e147496882d710b2436211dcb3d1782278c5ed8ea117ca0dc4968876f03da1bfc3f490b0846b37e49688eb90cfa1dfc47b421f93820cc406582c9202202747b282ed098a05b4730415982b22dda10dc44d13d108665b385d11781072678781c9240d08363f58e3284071fac79781b716be4cb4038880083fb454c0388ff10cda19d40fac167037107ce3f587e90b221c2c288887325b64b34039832b1ef6481c278849483e3275c3fb41e9a0ee150a0eec8750b1e0cdc82892d5210e20742228b7916a62eb436d870515e210ec49e8ba283b72a540018ab283af146c7768545084a17ba050c0a118a504be0c7812e837f146c3f5858f013206949129169098a17ba03fc587225501f60cc915d103e005c198832f05fa066409886f90fd2317403e85f5184606c459f8ad3037e43e40d180e10a963fd40cb807f0cba19f44dc8c65287a017488b41c98a26017415f41bf839201f42fa881f002e0cbc17e81310df21fa462e81b1167e2bc45bc851b034615d444a8e7d19d62d4c69f843101b200dc08288d912a620842338bb5080e19f46bb854480fb207c03e81d703622de428d882510422c9c0df8bb483af01f4001886710462da431f8fca80fb01f40e4c0170662207c569800310462b0a03ec81f0df21fa462e807d167e000c4118b2e80fb01f471b41ab858e031428f81ab0a8a150c4a084c5038701642f741bf8cfa19720d5cc651c81054e5e085f9170d040682b877f1ade1cf200bc017187604045e0882b03562c92080c0171876019e40f81ab0339005e0cc8db5210e294c02186f902a6054488c85750fd230ec0cc8c5d002e17d47fa92890b4a3ae4033882503862c52033c5f50bfa2cfc56980670201005e88c8575210e1be43f48c3b00fa317400b8159103e2cfc71b8ad282b3056456841b5972e2cfc5e08b7901022b4a0a9c6f9187604c40a9877f25a105660ac8b3c832f065c5cb8b3f17822de45698b271f523d8a0a9ca6100d201ac5f9414b8a3a30c203ec19900fa1fa437c8c85029615d402a822d282e140c854414b8fd201f437c8c850a0606640a5858f00aa08b40da414b8df21fa462e819900fa140c6da814b02a606fc1168054837f171439b81c903ae06fc59e85c9165e23044e841d78b8a2b442e48ac3118225fa0e4c5c516ee17245b481c3918227620dfc5c502b2172440f80678232019c5c49343235105666fd8bc082a7066403e8db50fd21be42818c5d02a6473c5e08b7902022b4a0a9cb3f10562c3a0a5c6f90fd2317403e85030296072459e414b9fa21be43f48c5d033201f42818db502a62f045bc8ad30ba20c245b3814b032e3d8c59341538a06066431791cf045a052e317851d058e3124664407d833204c437c87e918ba070c03e80031876219c767878721aa0bf419890470296054c5988ac516d605644be89251b622c6432a8cbb185a481c1df84e5009d05666f085f51845054e00187f50bae17542e48ee114b228645be8a9515862cbc5708b690dda00dc0d180e1020a235446c88d311ae265c4a98bdb126a435c5e891651155052e5688aef172a2cf45c38b5116ee068c731803701c244c203ec5c503861be43f48c5d00fa4464198814b02b22b4459e8153178237ec5bb41598b8a070c03e814b0b921fa40cc81590a3a150c29f80c5037e1c6c99f8f0c82b3207c5c441539dda146c0628c36829706646da407d8df21fa462e81990386163c2ba858b0296054c0ac915d0b16163c294881f167e2bc469a8ad316a601f47d481a3006e04144698bdb1b622c9c03f8d7c82b32b445778b95167a2f045bb8b511206068c184803701c230fc7a14153838615d42c586f90fd2066409885c502a61f7c33e81e700ba10a42a380c51382332477891e482a7079c139827b1e4246b20a5c131029620440a982e705be296a0a9c1c30262052c4088a610aea163c37c87e918ba06640ac80a51bfa2b4459e8bc10612054a0acd22f0cd1052e1b381c30b16066409886f90fd2317440b82e505b60b8c0a58a2303b60174601910a82971be43f4881705fa070c2c5857518ba06642e28547235243e40a59057185215d42c787f503ba17245c4815903ad07765688b3d17822ddc4818cdc83b7211425f842883af3b845b48ac3165e2b847d18037187e068c7a141c3833206c40018054837f1be43f490570cfa2ac401941b5a152505a0d8d2bf035708b46fc419d904a2c9a0ccc7e90df221cc6ed8c5d193a20542c88199029711448d180730295066637c87e910e6376c82b819925a21be43c3865504021b4a0ccc7e90df221cc62e81990f0e30b442e86d30c3e0a741e041998fd21be482b92ea832f45e48ab934682ff3f245e0417796fa2e1c3a48b8082eb3e8c5b4417381ce14c40afcb51082e2e820acc3a7165d054e568890316ee333461f88d282971e249034135a2ae0bd2098c6790df21fa433482c9114204c409a88150296054c2c5859102b1054e8d1845102a6080415641598fd2))) (q (q (ReplayFast.packedGroup 6 0x4ec2e041018efe19f43e886610cb2142412e8101110e121a080c67d020103be5df825510f22cfc1858bc10dfa1dfc33e87db01de198432c86670f7e1424288873f0e7a1fec4e28c87026a121c2de917d04ba093c02f41359712284c717853f16ce00746f140ef8fb62efc12a803117821bf43bf87d10eb60dc44128b2701de0b846fc40ef84aa2f045df80310efe1bf43e88879167e0c2c3ed87f10eb61fec4e28825164e0dc467a867d01de09740ff826f04a628c46b7898108a22c3416683751ea903be3ad87db06e2039ea008df8806321e459f830b17821bf433e87cb0f820ae4159803101ce017c0d481b302ca056c12e83c715a633445bc80e10ff647c44e1843117b6415c6d787dd06be2c9a073c2b90efe19f402d9255230100c615982b90efe19f41a8805f0062246c12e403185721dfc33e835100be2cfc18586fd00e200c413786d108621fc439e8b79097211441b591f1007e45ca018c2b90efe19f41a892551712017c15982a5167e0c2c5e086fd03da088c10e8225026a1cf459384b90062050c165835b0d9e00c403887fb138a321c1b5920d0c3603bc2b480a30ae20294073436b88622de422884970b2645cc8f8435b83da2cfc1858bc10fe22de43fd89c51386321c67a8bdb06da0bb405280c501cf039c5b3435185721bf43bf867d00b60d6c39e83510dfa1dfc33e826f0da21f6c1a3435b856609746818df884ab1bf43bf8bbf04aa0a9415e82b905662cfc185836f00be0d6c12e83c70a122f044128b2706e21fec4e7889d06d619cc3088df886d72cfc0ca81b323da51a41ec8cd314890d6e12a82b90efe1bf41b7867d06b609bc36887db068e2f044128b2706d60dc69c28df886df1d6428787cc86b7095415e82b305721bf4111821d044a2efc1528b3f061607b43bf8bc1026a2c9c5e489c5138632dc67a8bdb06b61d1c3ac89730f8606a41b78b0d06da24ec5bc85c50c3619ca1b7c1a9071a3c9c94b89290ce50db608682f9014a0364070812715a50d6e3bf867d0e7a1f3425b8350826b3fbc672813484ab1bf43bf8bbf0f9e3cd43ea875b0a1214441ad825d04aa0db43ad877f0cfa1d141a8c35120ae1f6c6b68df886a31b341a8436d8dfa1dfc33e826f0da21f6c1a3874484ab1dfc37e87cf0e6625cc3ea85090e8e14443ab8ba306b609740d48b530dd21d6c79a835704aa2cfc6de89c5132e35a45b385e906d74e1c6fc435b8cfa07fc2e6826f0fe211421abc06f069209521a8c67d1ade221c1a34349a0fe0ed41fe43479ada35ba18ec7130b1e010c18e43418b2a011a18fccc50946188429085bb02c21e4c33e8d031486055c679431588963f5a16fc67d22890b76415883116f2000c5b442db80e6464457b8b2a85af4d545de42cd8e321ab2160c26b058107d60fa866c858b3ae48c442c38dd21fda15fc003057e1cfc39e8d9b00ba35ba15fc0030eba1d7c6b78f1e856b18b4315825c85631c3475542af8fce215443492e104ba187452042ad865621dc40e42a78ad215fc229429d9bf62b3213dc27b03cd0a6e163814d0d060f1c66942959fe2346a148c30f20550a2e02e81e4850307dc4e58c170dca1ac213fc6e3194e39aa139c5c71ab509be37e88d084d317dc71b4263800606c212ed25900062a5c41189ee84b71c4c64f42418fd21be482b423b8b1601e2081c5910205087e0798a4682071c448594023865e005a00cc1b1172a056428d821f00462ee437c91190032040c2a1421f972a05643f5821f065e04ac96b421f843e2e540ac87eb167a2f041d38b0b1cf2483c44087051ea60cec120823b123e2b0406c92d10e0a146c42c80e884772c2c3f58ad1074e24d47c28829104e0d9c5c38bb304c6096a10fc21f17561fa46c78701067220541208880843f2e545e086a904ba1f643ed87eb16ee056410f882916a22e1c4138bb3177208ec2a1853f019244440ab85bb283218d212ec25d0672413c40d87131101097659e8b9517822b440ac81a31cf209740f68df925a2146c5d086a916162cf417f83a704c6096c1b387d31d3a0f5449a89991226247c16a8ac1014a03642a2924d0ad603a4836847300be09d411f4263878a1894349425b8a36096c12f89ef04a60fac61b425f89de112469e425d967a2c2c5ca81591cf22b445e083a717ca247c49a8f851052209c1b38b87176627041f5883f04a60f141e3425b8aca15ac312862101622a3c6a6868280472eac5ca81590aea1fac5688b3d17822bbc0fb802316160cec1b88bb91036248436d87110e0a331c5a88ba1006e4922011cbab15de07dc5ca81590aea1fac28d8b3d15a2068c1848022835715142628eec80472f041d392d1239e0bd4163891f08ee24d44e083d506ce06aa00ccb9502b21fac2ba881b0a360904011833b0a8a04c42628429089a0062120c6f90482146c2ba80231d9e150c11a8e7884831fa451782fd15a22ddc120858710222e540ac8003170e398c4be8925238e32ea120c6f90481008e37c80230aea3b3c73c85750a364bfa011c103065e2c2c3f48a2f014a19e49f980230aea32746288ecf0121008e01182419d9e33ec0ac88731729008e5bb8b3d15a21fa42c38811172a056401187871c89040e17e8ad1014a1fa457789c1018a2c2c19d8875208e20545bb858b01c22d4401b9209020607b446a902519ea19e414a8ba08477) (ReplayFast.packedGroup 6 0xb2401842c38c3a0b0a172c7d90fba2282170c7e710d2205216dc877195d0b2e33d875720590b0e30f825c85670a6c34142a78b0e21cc9874119859e02bc5d18119054b11dc14dc2cb00610a6640d88190e222202148c7830f0a0972137d001164d097e3798559111d06263f4901c82bb0c04137414d9112103c45640db8e2a0b32063c75712e61d1c3b787850e5a1e0c3bf87a50f4e1eac395878104ba06240c88183018e05745d08bab04be036c0a683c281b72c2c5d58ba103060e7420082fd04de2bbc06d83351779036e1ce8ba117562c2c17e826f15de0ccc56886dd052214cc94c82f501b607b463986dd14de2abc0a78ebb0d12498c20381c716ca08fc28d80430ae63e82148cbab17421b7472f426f9866317c602425f978209541e18b2519462bbc3708dc1182e1004195892105222ef212ac2c706c505763c08fb50f0a1cb43c0878304ba062439580c7032205361b187e30b8637e2063c04d257a37e2034c2c7018e01a433e82251861031e06387eb058e01cc129868306ba0a84058814d05de0bac12a815d03ce09ec2ba805d1fe608b425242558fbe1484117c73f0e8a12f4252415d80e615ac0f3827b045e01742528ff2829b0b1c341825306ba02c41de806f0fd6024c0ae8e5b0536146c2ba8ceb0c1e1c6a034c2c700d20ba417592f306ba0d8c0c4814d04b901a606387eb058e095497982ef044a00c49f9809306be097c12e8191054e01a212fc7eb00e20f1c3158a4f102215a212ac7eb06ba0d8c0ad8189016209743158797149e20442b485670fbe13a43a2414d8fd6024c0ae8e5b029a15d43108d08818f1fac1638f93070a0cac97982eb06ba031c1b183b304ba024c0ae8e5b0162053428d85750ad60c7c12f42258a4600c2110c85b10ba3c040c8825c843b153c2a985f71f4507fe3ef88e305ca150c2628544825b163c19880cb025907ae5b3858f033e2eea0d4c96d008505961168dd482b70d8c1ae8189078d04ee3c59152826b179c06b40f18b0e03c42a180c3818600c208bc1a507160b1c05887e50b860d8c39d81168213230401841018a3e00c2078c5e9238903be350869f03c6109402f40d3819a17ac2a1400d8cfa12f46b7800c818f0ed41ae40ad8d9e088436c409f9b360a64036c3b504b901ae292803080d30644774406395a638145bc403180d200c2019c3271fd24544084403180da01ac12e400d8e561b3a003cbc11f6a018c3ab8ba3000e00c45df8033001a0b0c04f810116a5003637e877f057a1f5427b875920fe2f044b98b970cfa270c4e68bdb1322208c5c48141015a34b43998c8b001a494c1b0909b073a1cc2056cbc110462e2405685c5043214742e040ad9782208c5c48e0901e2170a019c063178225cc3ac874700621bf43bf867d177e082459f830b013e271465b88231712050401980c70e8a094c0568375161a51b406983c6818f2f043a38b970eae19f43bf8ba3177e0c2c04f89c5196e208c5c489c317b625cc0a78ab314721ccc9298b0d127610347a585d5111500ce031897317821d1c018867d0efe2efc59f830b013e271465b88231712273c44e8cf50eb2001c37e80ef0faa00cc3998c8b018e494c0ff8653161a3d5c166403397822e5c4118b8902822cfc3a28253015a0dd4586946d078e00cc0388f0e81df018c4b98bc10e8e00c433e8bbf167e0c2c04f89c5196e208c5c481410eb2001c37e82b30f86031c0568375161a51b42d580d38322170c3ed8886815b20ec70480ac818f19f43bf809f139e22744e28cb7178225cc3a38b970e664604251814124a60974586837512760f4c2e28219073a353c06986251991027e3fd8bbe80c7001c37e877f0cfa1f345e0819d01ce1dfc37e80070f9e0ae402f8bc1177e421459f830b05660a943e68031172e19f45598a730e7a1384645825d02722f244e289cf19ea2274019809f06be0d9c1c683d9161a04340d1911515a62d9c0318068813f0b2c0344033873a06340c183d307ae0dd40d18b0d15a60cb40638f6e800f00c45cb8bbf178221fc04f87470eae25cc3ad80070fb61f743f8803301de27143fd810186224c540028ad281df1bf415e80ef1782321c65b8823171204045b382190a5e20ec0528fb506ce19440a08363161a07ac4ef89d282032de437e82bd01de3ae441b8ad3062203843fd89c317b6040409a854308de0be40f6826e826b030c4dc41019ce21cc4412839d026900ce5d18bbf16a60b0c37489c5132e321c4118b8902763ae434384070f61001e5e0803110fe027c3ab875b0dfa0af4077877f0cfa2efc2e686cf0202208c5c4888700660b6c8e8800680672e8c5a982c3138a208c5c48c8704ba1144019862520d21de42e28c0d16cd04ee00e928082031bf43bf867d0d9e10c45df83150201027e37e82bd01de00c43bf867d177e1f4404f86cf0862138c2898101801a426c5698b79062203848f8409f806204040f682bd0efe1bf43e8867d177e1fc439e8b7909c2432c0068ad30622038404f4135a4e22c9a080c2bd0efe1bf43e880ef0cfa09bc27185130e7e11e42368c59047e38bc19381ea81df1dfc33e87590fa2039e25b873c80631bf43bf8bbf04aa00c407387590a1e1f42073cbbf04aa00c437e867d01de1734080875b1c120dc437e80310cfa1734080875b12e61dfc367813501ce097209ac3471bf2)) (q (ReplayFast.packedGroup 6 0x2a42528ef50f461eac135874283fb115c03984f1240d07ce28888730e2216440208497075207cc216845b208e07f20f9c8730e22164422681f32661111e43b8cbc843f03cc223821f101e2202145c32f1f19087e223821f11020cac19a804105151206039806f009e22fa228c58b02024872227c337083910a65128b7888431b3c227856910ca063440443e386563aaa094c58f136e02fc09443df8efe1cfa1edc6810fea3f8c36e800717590ee61dc86830b7a17041ddc4eb04b90ee60a38c1285db0bb40f18ccb06220baa176c31105d90a2e211870b0b16125c24984e30515052e0a5822c86ff1474a3684a10bca0dae0a485c086c30a6c1bf431f8fde39ec42e83bd056909c6138882316150b8616183da84e32bf40019348846f269c101c4290a8906e62bd87eb012a37e430781b883eb19f497f41b98d6e177c06b418384e20d8204ac183012a1f9c22683c083070ee4101809510d206e43c3879d0f361204161825d00e2060a0dcc203012a21a4170831f200a0a840dc878d0f5e08dc12e41b990d21f9c04a881905c20ee410184210e3a0cd40dc807103e90c7e10182c30f320e0a16ec2a127350b267098ad084070ee443487e7012a206417082c9063e0cd438e82dd04050c7e43487e7012a0b841a8836b0e260c7a1b5c3b910d21f9c04a82e105920d44001871d077618641b543bb9f360f7a1dcc09505c21c441e0435190ba216c1de82c285bb0ee41dd825d0586025428483e31b15025604a82c9a4de0e0a157c78708a2408a04ac095082a15ec16e85950b2202542428003055e0d4463685f50591121604a831f80063662157c97d124a025420a859500060d4441882af158636c4597409584060efc1de825d10d21f9c161885b0f1a02542bd85910b2a0c7c4d488eb1f490c7e10183bf077a097443487e70586216c3c6876f09ce02541ce85910b2a161c2bd8b73174e2d845668b4d1542229c9398aeb160e0c7c5ce448384024092101c2030705120643490af0586401204ac869012a23ec16143818f1a0e04802447f90e6161c40e43e590ce19541be83e48753016c28784c521f5024638983a90c0e024223ec7eb0aea3b1223dc01f0f9911e63f392c506fa3f7c12e434990da3c04161885a835f06bc43c87b70a1e0d22236c003250505fe236817e88eb13bc27485ba88e71894310825c82ff207c0bf418990ea0622237c2c310c111b6001837088d721bc3c383b717f9118e3b18e8088c3190c32284af09b1117e37b801e864f13ac193425f8fd221d412f445b8b0e011a22ac587196903be35080ef03c603c2226c70518950a2e21192930a2e0a2c353444781e6313a221c58f033d10ce2e485f713aa0a0a217c1f706d910863f38869195910762c7881a882b2c94209d2bf00063e6a14ac9471db5086e2bf87eb19b201048078e270dfe113414a821b0cb2146c8d3440f814a028a205cda101dd10262b98d908803116c29643fb82021f921fbc0032399045e08b822c84af4b5412b408d8a52023206ec83d01b90b262a582c887eb000c4bb43f3800645221f8c0031c9d0d6e376835a8103207c040410b85fe042a0f8c5d103e103c608080f0846b08d495f403d828600f2064c51d01910b1628e82c4842b000c10a40d180060342062c7911c3100c60628030827b04f40184143828600c205dc0bb006102fe05f8030817b02f40184149829200c204bc0970061024e04980308113022401843ef970e2e542fb8b768233046498d43ed970e4a64568860516ed0faea268bc087cf2d944118b568547094c15143e58fce0f7615a83dba74209721ebc86b0fce4b8442d885f0f2e0eec12e42c9a69615446b08abe81e317ac07842198eae0f02101c8690fce401442e8799058506de10c8b96830317446b5413f827e00c2097c7570006375c833412d8a7a1ddc75c40f79d0a1fea017c579005d032606485e70a8502763f58337036e4cb409782028133032c198858f008a0264725812d030202740df80f717c60b242128e931cc20bb20dfc51b037e083204ec12d0662163c7258181013a489407b43cd86021b8482243c983ee0c043709126878701bc0ad43c19772375c1e08bb8837f0cc42c19169037e199472543c18006208c5c143b18a3a3ae429f8543247e107c36b43ad874a486a1d5c713066a111443a82bd0b160c740398f0e834b0cbc28e81a50b1e032c8b487dd260e4fac17643a98fd615d4095439f800637921ccc00317750e5e4c68f9100ba442a0acc1591729029e28e80a70b864c6490c41938786064a107c58f0672363a076c5210b0603b4107439581ae0e4e3f48a2e8723164402342238da2088c3ea40a78a4a01c4053438f8fd2422a1c1c37100064b4204ad0051a0a02541c0c3bf04b90dc67e6837117650cb65cb8b67171209cc56941f58152139c0fa41b98372060e0c185148373145419681b886fb18ac3c68e7a86e320b45c3436f967a2b445858b9516ca2884592413982720d920d4c70d19c2315419781a886db10ec2ab8d6086d731b41a8435b9242305c663891d132e07dc6bc81d52492117485e426f9fee09ba051c0a300610d468708f07163d0d1e3f3886b14550cb628a805b02ce31fa13bc7d107de1f3205bc679065e078405b824504ee07848384295852a346c2b2856700e23952193c191009d0c7e3868dda8623) (ReplayFast.packedGroup 6 0x41840f5c12f25a1005e75c85e7070e2f84136814905360d8a003c67900061bdc0038eb90bce077c5f08bba800f005c0018399000e4b4200bc003048100060018001161a005c98a830305fe2efc5698b3f0e1a07ac2948241872a2eea10bc70d003d005e0168af106362efa000c2fd0006000400b81e1005a2bc41878bbe802f48bc178804d050d000617e8003042e2efc016870d05ca205c145865f0a72005c00042178006085c0f08af1064a02f4569421782d60bf4001821705d21f8410dc2870ece2eea10bc7f5000601341438679003e02f43538ad3098a0c8c8a88b3e84271bc400f41ff8c7636340fec25d03eb0ed4494869283bb1bf400f41d787664fa42509270837f321c05a411b8cf6046c14341b5a1be013c2dd41ab8dea007a0cbc06b02d2028a0b2c5df028e18546a7415b817e15120a5c27902d2017a08dc1df00be04fc68341178f0a1cfc127925481d7207c0ac406982ca4afa016cbbb178201a401680670e16108c717838280d300b40348b0d01d6021c2c58117167e2eec3888bc1006b0dd45d18bad15e21b840ea824b190624542038cc7182e0f247df80350862124a08bc02d00d22c34043858b17761c4443a930e81d72f04033838301d614746fc40eb8fd219f498d809d85361f92034c02d00d21fa437f80eb013a31745dd40eb8556086c03e8bc0813b01a41c1809d005a0aac0da83110cfa052c0cb4069805a027407580690fba0b1c08b81970b2e056a08bc57f233101a60758b3f175a00b404e8af1060e045c0d5806911362f02034c11b013a00b40758117035615fc3f582990706146c3f5806903fe4f620d5c57f0fd6056e1988298822f00b408b81251bf104b60658e930a8a107c47141258662035c16280cb142a3a4a08bcb7901d62cfc5788307175a07dc016809d172e010456981a301c206d406b858b0a3a065c5dd811709ee143428388e3024a0e7417d892319da26442158ad90c950496756835d06be0ec4126814704b9045e38880d70a3a162c1099153092a107c03992ab08ea13c4471889f02b6100c75c40eb805a03ac77b8bba81d700b407592d5177503ae1958bad15e200b404e8ad3061a07dc075858b240a2eea075cb7901c2035c7fa8fb2802f005c5dd402d824a2c340758ad316a600b4578811704d604c45dd411797820494586811700fa2eea08bc02d15e234fc0758ad3022e2d4a092c3831776049433d8af101d62b4c167802d16a61d5c1658a370e7e1dfc135412596a62bc469f80eb15a600b45d18bbb022e2bc40ea80eb15a60c645a98037005a1fa437c82df03da085c47e8bdb08510466218843b04822eb208bc1fd175903ae0168b5315e2021c2c78099161a0c045dd8bc101d61bb40ea8117167e0dd41258915182e37e4641851d080e14fc11a8bad03ee343208bc58f066e077443a892c81d70e0c0438bbb17461c142218b3f01322c34578802d1782163c5bc8b53023219ec3ab82cb175a071c51b86e703ee10ec075824a820f0fd435d8eb881d71cfc79989148153032c176402d97824c6c075802d01522d9c28d8583104207d45da40eb808a00b40548b67037e2c3457883010a36160c5a98bad0dce03ac5d183c103aa0f340ee88ff13462cfc1e48fbf06ea117464140eb81522d9c98d851b0fd60a941c140a98a52021e0338bc0805b06c428d8575015200b42a2803101d500b6054802d010e049477640a9815215d45dd899d02623afc19d4087815210940168af115a60c3428d85750fd602748998bbb272e2f0440a881b10ea0cec0988087175a114c07481d700be226c2778116805b02a45dd851b0aea1fac2b59135031e269c2a284251dda4e245788ad3061a02749cb802d1782205440d8bad10ea0cec44d808711c604b40eb40a98a3615d43f580a9020e44d42b5818f134e06aa083c0a915e234fc569830d16a600dc04e810720c617946fc42618aea3afc23e80ea820f10c42ba8b9716a62b4c20384c508ce3bb44ab80a5024a237408381a3167e3afc5dd40a9815208de28d85750fd644d42b5818f046d02a65dd843115e234fc5d1851b0aea02a4586826106763afc5d68fbf079a268a130c5750fd64464659912d01d502a65e08af115a60c3404e847d00fa2eb444d88e300d2447204ecaf101522d4c5dd81b108b62eb4373809d01322b4c0dc81fc813b02a45a98af1177606c422d8bad0dce2f044398045161a0a9c3828ba303aa09845bc843b055a2b4c04e8fbf167e268c67a824a855b2eec22d826a84c32bc45868bbb03620a9c3828ba303aa116c5d6858710e602a45a987eb10320bf41568ad301d600dc20381f704c10ab60d8851b0fd62eec22d8bad054e1c145d18af103aa02a45a986e70b0e2f044399007167e0dd41e68c8311fe268c1e4845d1f7d09ae5d686e703f904665868ba30232267204ec58716a602748038aa115a507f65f68b788153406c05441f3858e07fc01882ee815307f45d6859101520ab479781f3161907f61c88bba83e72b4c0208af117761c4443982a70206407c5b3843119b62e8a090c73f0e8613b425240a98782011e2c880a9012a011c08dc0d71bf102a60f985910e2221cc40e85110a4e1f6c05485450236084a054c8730a4e1f6c3ec8711208e116c0f98591103a144404a841f03fa040c08d812100fe467c33a80a900e601bc31b40a9a40e)))) (q (q (q (ReplayFast.packedGroup 6 0x18e5dd8df900b60fd470485f30a1a018c14883b5028e4dac34940638fa21f3413b83e902920d7a02dc4a120fe0fcc02f4059800218ec6c683f524220a6c25083b524e101469418df900122eec7da8bbf071201441ed8ba3053607fa028c3cb250637e4854802d16ce2e5c0048bbb036e00e45df8e87080e014433d82130d3d014601681b716ce00245df8b970fee2714643852f014a3a1c9418fb51bf2016c1c48059079642a45dd803914e62acc5d1801d00762c341638d4328da07d404f82910a0e4d6a01dc7f7138a265c3a98689106a27d201cc009177e28e45398ab30e8e04bc4b98ba3029e0f6c6e88e8703e210641328e1b039e018a016cdf925063ed428e802d177625cc2f38141071204ea016c02d029200e41fa8e171d7241fc1f9403982921f8439d84a120fe0d8a016c29b03ae041c25084a320fe07f2015c67b025e06ac6884009810e00245dd40238d3e1a8421281df01e2017a004c0090b0e00b44398713102a00ac40e4009977606c49688df9005a008c2228b3f172e002428e8543014a00ec5939429094202fc56981a302162c34066805f071e0cbc02880388077008c004851d0a8600ec05f8ad280770024011851d0a8602940168445167e2f045cb830900761f643f58b790856235467a911b161a033439b837f02aa36b492a403b805a008c2228b3f061203e4052800917822e5c0958b0d21b604241ba85c1021a33d404e893303a23a92011cb97005a021c294858f0b1634d45698b5300761fa438080c1167e008c5868bbb1782020c0408b2700120e0c08482df023217d48e04023805a00ec0118bba8183093c01dc0870b16163c021802d00760cd45dd82bd04b60eac14f831c8077021c2c780c100762c32060cbbb178200b438980870b16163c021832f02a22e5c2948d3516a62b4c59f81a3175a10cc5c4851d001215d41c18083164e450c1bf8fbb19ad019619a8875057a1c4c7848397048900ee5d68ad30a5215d42c58d3516a6047c4c58931121e234c01d80c1167e092c5e0403b95a60c0c5cb82cf005a08245398ab3038e019459f81a30856365c85c82d100760f641d183ac80cb00b40328bba82770a6c1dc40c1827614a42c58d3501822d4a09dcad30606035c19640c18a962eb45698303005a0cd422c859b023e243c1698367177621d415e83ab01820fe208fc43b143a3672060c2a1063902d633d82868163108c057c1010a8d024633e83de80cb11143898335057a163c2c58c2680c71fdc4e28c87214e3a1c05a91a48013000c0048bba802f1c5c01f80c100e604ea004c263000600b4389851d1d72179c2ef800907061dfc120820f0fd219f452187a114c607043ca87e511ee16d412e93890325002600185df172e179c75c8bc1005a00242c58445167e014417e8339065e2b4c58681a3002e2de495f80031d720a6c031839d078a0f1c59480d90706047c67540639d722b9c8b780b119d5005e2f380090b16000c0168eb90bbe014419c832f088a2cfc5e08b0d06ea2e5c569854b0106005c01d4051800600b42c58445167e2e5c5e08713103638945bc825715a60384184808303462c9c39b8b0d16520e740a491768013000c0008ba3175a00b475c82b90bbe179428e8bc10e262d4c04886df16f200243ec802b00722c34028858f08862cfc17f8821033a2ed447b876f12d2080c4d180a519ea0432028cb7915a6010c18180e1048607b42a48d0c80731c4c0d2804302a100ae016832f015d002600185df005a00040488b79172e3ae45e08a2f167e002417e8339065e2b4c586808301c2068c5948017964e0e7414d80168013000c0168a2f167e0ae45e08713083a2b4c0218083048a2c9c13c83f325a1001e0a483628003000c003800900022f0200bc14922dd0026001801f042e00b2000c003000219ec941400180062eec0018007175a000400b8bbf00122c344d593851d722e5c5b3821b13fa1a7c57884070dca0142004c003000e005c0048bbe802f000c016803901ad0026032800300122d9c00b931a8013000c03281af172e0f2c0038bad00021a042e28a3914e616940ed8529104a1fec83d8b27138a272c4e189cd190e06fc50e8991043611b46c6863b04ba05c41da86930bea16b423986430c8a018c3a18b792502476c07c8247005635846f480091ffe30540e681c4835f000c9c285e110f20aec3b187cf0fae3cac331819d035e228c12e406580060b3c00380010b4a076c59f837503c62d9c06b8bbf03d62e5c2f18003000e2eb40328be115e2071c37289f483c7000c0038bad1d72179c231803917c22d4c0168af1038e2efc37389f4800f000c00085a503b6001c1358bbf03c62e5c5dd824d03d608d45b341eb961a2f0459f8a730ff6271467a91150219078e001800704d62efc59f80010b8a28e453985a503b64e142ef81e317822d9c58681eb15e20a645a98589080e03da14ccdf30dde1a3a0f5d38503be000c33c81eb050d09ae001802d0cf21c341cc81b100733ae42f38038800f000c003824d049f09045dd424d80062efc0f1867900022f045dd86f113563ae43fd89c5190e086c34f84072501086e00181ea83c719e400193850bc6078c10d4241872600b2003c0031776000c003802d0cf2084c12093850bbe21e435182bb0ec61f5c2888d488483000c01682130cf24c6c00b8a9f03ca) (ReplayFast.packedGroup 6 0x5c5dd40d5828e029c6a78d0700060a6c8b783b502ca063428e8009014614e405f881f0031029e01e829b0a3a06440c78ae701aa437a01ec0710a3a1d940c8803c800f051c28e8007014e0a6c8b78eb91a0e437c0c7803d01ab051c1af916f0942065c02f4007828e147400380d51a0e06440c1c2a50079035600381470a3a035414d82a51f8645ba06ac147035a45bc3f082c70d461c3406a86a504fa060a0d6c003001214740c881ad0e0a38f2053c0a7028e063428e81ab8536028a053c147076a06446a78d070356147429c853d035a007c37a80a708be011419e8698814f14740a38d071a9e14f40d68539014e0a9435f87ac835b01c41198764835717940188468833b01ac1b541939c2a037435741878fce001c6fc408196f60204597415d879a2472034c21f00d105365bf8d61168505061b98be6827f207c5c34139819e008a09ad30d0349046e08d8aee824b1aac1bc868a82372ddc5a88aa115a1015e02b8ffe821b043402b8460820f015c086814c8207043402b91a480f7015c03d401b821a015c00d40ff80ae4982079c10d00ae369a077c10d00ae072a075c10d00ae1d4a06ec05701fd034e0868057212d03460868057179d033e02b810d116d031e0868057112501fe086805711610186086805700c100ee02b88b28067015c457402d80ae22b2011c0571155008602b8c1a800f0e0c00387e90fd6034403f8031000e00843f487eb033a1f6ca0080d118a601fc3f380090fba20ac20a816504ba094c92f8023098e017c13e8ab50075008e3f487eb033a1f6ca0080d102ca097403f87dd0fb24b1c0eb8093022500863f587e901a2314c3ec8021025e028421282cb004603bc51b81aa80431fac3f480d10b0e008408a871308fe033c197916080431fac3f480d10b0e314c01080c9008e064c91c40218fd61fa40688c53033a1f6ca0084570b0e1f64020810322c2444406994190522323a00bcb9116720a745b940078fd61fa401080170fce001c00487dd024a03aa00bc39f0fd61fa406880171d720e0c3f390a9082a094400380090fba1f6c3ec88f7018e0a442da8187014602fc07540178fce002471e87db0fd61fa406880210b16150c003838301e61f9c3ee90a9082a0504148814725b2044a003c7eb0fd20344010858b005a0e0c07987e70fba1f6c00390a9082a41fc00b8543036e0ee486d87110885005e1c187eb0fd20344010858b005a001c07987e7002e42a420a907f0fba07d475683b304ba128c1ce80090fb204d475c81570d762c1c3a3881f17562e840ae8aee802f001c3f587e901a200842c5802d07061f9c00487dd0fb206bc6c98b73172217f40198eb9056e005c566882b082a41fc0fa8ead073a0ecc4e4825d123e1e844f3918a80671f9c00487e90fd6034401080f3070606bc0db931e800f1fac3f480d10042162c01687dd0066001a016c7db0bca339a003c7e700424afc3f587e901a203cc3ee83851f264bcc0034021870600b43f587e901a21f743ed87d9025e037475c8021036a128402f811b019a041c09f800f1a0d046e3f587e901a200b43ed812f0fb2037475c8021036a128405a811b03c90376016812f016a1f9c3ee826d04f2001c95f402d8fce1f6409c8383035a1d6c6f38139070606ec148876f0fce00243f587e90fba1ce40e0802d103e2eac5bb8ba116a20374710927283831f9c8e78008835b04e41c181bb05221fac3f480d10fce00243ee8eb92832128439c81ad00be497c8e741bb870604e43f392bf02831fac3f480d10fba1f6c3ec820b11ee298c92a81410b820ee40b481ac836f1fac3f480d10fb61f640db84a11c2e0fc42638093235106de3f387eb0fd21f743ed87d924e20ecc1da825d0c12128ca0341398fce3792063c7dd0fb21d0c3a28973018e04e414841af8756111419a82bd0f0a162c18e41ad8fb646a42a1858b2221046e3ee87db0236077c00785b900be030c05141ab8fd61fa43ed87d902421cfc0ce94050521064e3f481930521011e08a92d5008d06965778bab16a2512c78141938b2a21cc3f58095035a064c3388df9033b177c06841938c2a37e20b1c43b13da4aba0aac715091904ae437837d025505461948385058e02f417540f1851e0b02060c0c101e104ee6ae8b648257155412e410d821a29ba08cc85d1cf64b1c15a410d821a207c539410d8006208c52c40cf90e6035c2ef807f0b0e144420280cf02c6142c87d410b8a9e2da2083c06b027e028a078cb2510462c5a060cf9b10622e1a04fc8230d5e2dfa012c025067230ec1e04025812a1c043c88fb90cfa1fa436784310da207b40dd80250006027c561882315a1027e0608823013e0c2459740c196ee2cf41f780e106123eca04fc82322ba2da40ba8fb10439009633e87e90f221b3c04a8225056a47e491a842117d60f142c18415271620941b7401380ae004c01288b8813b0bfc59440878fda018e43683491e021e34170405b857a0ccc4ee4059827a017a02bca8503b6208c557405180ae191201cc3db177500b61da92a2803b3ed49418df9003a00e402d83f5005a4e1201dc12f14d209441b140399bf2178c0a083891c1204ea016c38707e500760168b67215237e49418fb5079600245df8a7315662e5c5dd81b70072014402c8ba307b61fdc74389c5003a321c2d7852f014a018c163803b1619)) (q (ReplayFast.packedGroup 6 0x2f040c380790b2e203c5dc804710522e1c10a80c90ece01f203ccb770e1600940c38ad1012a02cc94480690b16035c5b280911be22c2c0f78bb880d31c2c059818700f201a2059c18710ee0b6204ac025030e05642c8844d177102462e2812f00a9009601280950006037c56880910afe162c1f78b7700aa02cc5b2409181223b3c5dc40df804a4a6c5dc40b7800619f43c886d10d9e112c1178297040102ce0488095172a000c00982691be22cf41f18b0a81234234012c09516a202cc5bb800307de2ee44338187016e037c0488503174200945d593c328961b7c40b897d1d2a0ce4492876f1c8a4a62012c0df004a0e0a06fc0b71772219c06f80e9184632ec61d854107c23cb2074c0b31772219c0c38bab102e0cdc08d40df816e0254059800307de2ee406f8bab278625e460b80b316a22bbc373944b1b51037e04a8787184601bc0b240b7812a2d440598b7700060fbc5dc86db0e261be4577842f175502ce5dc80b30f020e0a059cbb910ce000c18f80c0813b000c1de8253144e1d0425d85ee8123069c0598091161604c405b40918e1a02446708ad1034e2cf405983090cf2000c009809d16ca02545ca8273038e30d2059c70d01223384568809d16ca025400181a7167a2e5400981a9161640dc4b8891917720f9467b84148123000c04e809500aa061c1f78091278625d46438bb90a06219c95480fa813b000c009809d16ee02541f7870d022a069c59e82c9164a073c4168bb2813b1c34543904681231c340488bb8810307b416f838280fb108c74087df02b5019e18d81d5192a451a032cdf906e20d440db8029875e11ba009cb830706004c570806515fa00a4597831302322df40ea8b871bf2219c0c3878118da209420a8f0104421394903824b0df2243c5bf8bdb028d00a65c38df9030e00a45c08bf5082500a60328afd00262b840338ac3063204645be81d5170e37e40148905132a267c6208919188a105423583471b862dfa033c11916fa4b545a18df901be2d5c20b809500aa004c570806515fa07540148ed480cb2e1c6fc8867012a04645be806516fe019c1f18711168601f456180df041a2d5c02a8b691aa638340bf85f507ad01f66fc806707c61c445a1806516fe004c57081bb1bf2019c433847880cf2cbc040841500fa1c445a1806516fe2e1c6fc8867012a2dec0098ae100ce0814561843b041a2da2040c07d0e222d0c0328b7f1bf2219c0098ae1030e0d1478081cb0bea0ad40e4407d80ca2dfc5c38df910ce02545bd801315c2061c3fa8c8d102a2b0c033841503960f942fa8b690392286c0e2406784b2241a032c07d170d00a60098ae102322df43708b8316fe2e1c014807d15f900a608c8013170637e45708b7d0dda2d0c3708b7f25362b0c61d82fd21aa025402a8b5703aa356a009c01300ca015404a8067170d004e0098ac303ae0452009c18703a202cc57e8b8300522dfc181811916fa061c0e885b316861b7c04080f900ca1c4c5178b87208e2cbc2ea85d716d205d40d1811f013a26544c5893111a60e8c1d28bd12172004c0824029830e074404080f900521c0465f8afd208e2cbc5b48175034637ec0048b83170e15f404e408381d23bb2040cb7b039a161c0c381d7102901965c1818700ca2d5c0e889eb15861c4c5178b87208e20545978b690b0e02045bd8083039617d471b4115830e0ce420e4065830e07440328afd01673c245c14065823202cc56181d11eea045419c8187027e00240bb8b2f1706394403282bd02460ffc1db80c082ef02cc56181d102ee160c7288b8282ef2e1c09f800902322df40598ac303a23dd45a1841716d214b44b3896b143a276c49d8825170605dc0e580250bea053208ac0b3158604545c140b381662bf45c185031bf1075e3898b8281672e1c059852f030e25c448c8b83145e2adc59740b7830e078414580b7008604741888534823304640e8c13f0012219c5c141cf8cf6061c14d83fa816f0784386832f016e43aa0e6c873170504666fc81190705072e0c384150caa0e0442d41c996d207dc373836c838b3b845ab4119843219ec0c381c5038604620e2d0090432025433d81870382070e3c08b8283832174193873c83772a845b441b79bf20dc47cd83bf077a09743cb84cd10460edc597839d143220846f787d9030e1fb43f7884b170a2dfc5b4939115c206d45be83c10eae1c2439e84e10f9906d618586dd1b7a272c4e18c1717b60bdc17a80f301ca07ec45481af818e13420d6c8650fb230aa037c07300de013a0d3c335056103f60558bb881d303f40744197898a44b411b416590ce30b40e484e5240d051e0fb8187180a19341ce81a7001102a62c78331015104be08090f081b7146c880405d80ba070a05ac12f016902a608080a881ab01cc0378a8c8157061c2c3844c814f061c40a88731d9e0062048c679030e30ec4338787055e02ac2718222807b132c02f40358e0e42d200bc2512859001e01e8147014e341c1288d4f00060a6c8b783b50786013400b87d90e7e0354003838b04ea09e40b2818d073a01bc28e80a30a7202fc04892ff07ee007c1038cff01b609c47de881f006a2cfa048c0030fe605640488dd6802f051c0538d4f02ca0a6c683916f076a000c06a887f007a09441e18275009a063428e85c30fca028c33e87350a7202fc00f87cf0ad2) (ReplayFast.packedGroup 6 0x26444e18a1d17b6272c60b8b69076e015c5ab86a901da2bf45bd8a1906e201245fa87810bea01bc3ec87dd1bc206f40a686430a9e154461582071586016c267843f01c6091c57080ff001a22f46e0828d01b9015e5c18013008a02845c280ed15fa0f2c5bd8a190ff617444e289c3139a321c67a81bf143a264407c8df906e2060429780e9076e01240758b690bea0b4c0de864506f6015a07cc013170a02840228b7b0ff627344c889c5190e17445c18df906e214b41db80490bea0f42076cb8301822e1c0098b8501421fec4e18a1d01da2e046fc80e9076e2da402481510bea378456140f184aa1d0409e897281db1c941b840e98fde21bc07482b50f1e3f4a074c86f0fde3f7409540e78ed22b0a04ec31f10a20ad4129809d144e3202065c0a5019610ac561407d814201f206fc46b1705035e29782890a6212c469d802281ab109447140af91c6109435282e7015d0336129867b18550326768812081670a84056c19109e60972055c87910c2302c23740a98142004c3fe8b84808b01145c1405984a609440a1825d093e0162053c4c301cd01b61d9806c808b01145c3400d80262e1437786e50dd62d0c5bf800d16f902860098b8501420c3c57040a180262e141858b2f01420bf45c182bd1f3637e41c283b710de0fe2050cafd00260c145c2409981c6037204ac2c31105023e4128b86808b01147cd407d80261fec5c240418bb20c5c07b87fb09664e544e2402b96fa000c5d1400d8dea19e42118d39020236442c5804100fa00ac0068df90fda1e441b082bf0159003637a867900fa04046c8858b001a00ac6fc400d8dea19e4688807d020236442c5802b00821fb45ff8791001a023c83c81831fb101f608092e706c24b42020c6f50cf2344402087570ece04046c8858d0b1648dc2048423207a0c440668e710a8e01340b082eb068601f4488826e80831bd433c81011b221634020858b246e102421185891a22026418880a117fe102c3ae887b019a151c026816702c20bac05180a7012a03c41a1835701e9029e77d916d07fa0d0a050c6f5084604042c486791a221324018854681331bd433c84232079025637a8679020236442c592370846344401580950da6112c11740958f261f9494986c709210246080853f0a86107c061805e81072ef46e58ad0810319f49ec407d8fda1e1c0888efb040201bc90140798fde0df478083dc80cb2b840018af0808f00b44118a18804f273c44e89c317b60e9401383d4808b37e47e6886d0f020192021c30b138a33d416a89cf113a270c5ed83cf0a663e14019808b21d100de04582f6804b2d9402a8c0c803300940d88043004a01145dc803700fa2d4402385750372020c03c801880fb2ee402281870b1608ec38880a680f315d40c3887504c2065c40a4047806e2eac0228ad116ee011c5508aee808f2ee40228025030e28bc38980a70b0e056201bcbb9008a010c5d081870df2011c57780370dda2d442c5823b014d011e5dc8187145e011a034c0c712c900de5dc86f9030e011c62e80371615011e5dc845b0df2011401280a70aea056201bc043174207540228ad1061a2ee437c818710ea08ec8238b5116ee00dc070808119e1011602281150e262ee2022c187008a43b48034045808e0114034908d013101a659e8aef175607dc0128bc100862e845858bb90d661c441ad8b50808f404c022c187083a0cc458580430b1e0bf4012844f07d62bbc5d08bc110522e1c28e8045175605746024045830e163c0128bc1177242a45928829170e03241c182df12e610f4100404380f203f45dc8069004a0fac021807906822b440cc8b0b16ca01a459e804516ee01f403c804306820664022802507da2f02021c07900d22cf40128bc1008a011c0c383eb17721134055859501ae010c4858c5507d901e60348045004a05640129033012201e457781150361024601280a9036101e61049033008a011c0c38079175619e406a848280f301a459e8307041200945e083a7008a011c3548bb9034a04d43b7867b20ce283c1654069804a37e45dc8091175619e4034818700f240cc2278ad1008a2ddc02380252512062481282fd01c207b47d9409180d2061c819844f008a011c5dc8a2f023501e60c380a108a901a60228b77008e2d440c38b6501ae1bcc33c8069088e21dc16d8f2f15de205c585902515a20bf40f680e1147d01a6023804501ae097c5dc4045808e2ee43828069012219e409880451d7e15d4213404597720244098804515a22c2c0c38705193a2e540598095167a00945e0807916c902ce012818717721c1464e8b3d008a2b44048813116162e540a980b316ca01548df40b39772011438280958aea029a022cbb90122011c03480251bf2160c75f87050cf204c40228187193a148407692570252109a048c06915de061c5dc8705193a011c5a8802517822eac37380910b0634040cf8b0b167a16dc4148bb3170e19ec3ab863b042a0324076811704b902460128bb90e0a024443a9047036102465dc8705012101a60c38bb90e0a181c517806901230094053857501ae3b1a034c025030e2ee43828c9d145e181c09880a70aea0dbc1168ec6808f2ee4023870b004a15fc03480a70122146c211815a812300940d84047804a011c0d8407d93e608b41b48414808f11440234079845a0e8420a4047804a))) (q (q (ReplayFast.packedGroup 6 0x19140ca814d0b1a462444b812d00ba079c0f9402d805a38fa019c4cd00262e1402b8b2f00222dfc0058afd1f9a3e6c7478b7d0dba02a44e18bdb058e37e4410881f014228648ef839d05ee06d406c8b690ade028c274834d06b203c2011c03300460972019c057165e01145bd80a100262e143fd89cd1322271465b8c871c023e6c0058afd058e37e47e68a1904a60ef406681ad16fa17d41bb8ffd0112441c6ff86c30065008e266802316d2015c597804516f602840098b850ff627344c888c513862f6c4e58c1700222dfc0058afd10423f3440f807700c226ec3be828115c200d43ef803700832df401dc75713f900de067896101a2015c597804516f602840098b850ff627344c889c5196e321c60683771ffa01440d08046806b00445bf800b15fa3f347cd8013170a28647478b7d0dba02240c940238142004c5c287fb13862f6c4e28c8700162bf46fc8fcd1f3618ac8ef839d05ee089406c8e8f0ade2df42248c0d168500460118225006a004c5c28df900ae2cbc022801116ae2f244e28c8700aa3f343c887ed1f36120412e8b830a5a101c33e8315168630345be86f11c5d00d60098b851bf2015c597804516f600445ab8bc9139a26444e18a1d138a321c02a8fcd0f2219f43f68f9b17d60efc02584350bea220c321810b086210047eb8b42804737e47e687ed1f36002c0408afc80233f3433e8df90fda002c57e8f9b02024f62005cdf91f9a3e6c0508013170a01145bd8057165e28641ba87fb1e3a27144e181c719ea287416a80a50022171402a85d10bae1754080800b099a00d401187ed00860e7402584350bea220c01d8033119600dc5f58b692176378405c40378cfa09740278253087a29d42a3905f02f9008e0058045002201542e28057165e0dd40508013170a2dec3fd89c519ea0b5405289cd1322270c50e89cb182e2dfc01b8c6100462da426984dd0c92068c06d8ac2806f004c5c286e30dba2d0c0588b7c80472dfc0058045002201542e28057165e0dd40508013170a1fec4e28cf505aa02944e18a1d1396305c630809f16d210e45a1857303d1002e0098b850142015c59787fb139e22741ba80370046002c1ec9217050a009c067400b943201145bd80110baa175c01b803b0066232c01185d100ae2cbc1ba80a100262e143fd89c519ea0b544e7889d13862f6c0cd81a3019e02e4005808b05f100ee022801100aa04042e28057165e0dd40508013170a2dec3fd89c519ea0b5405289cf113a270c50e8f1d1bf23e6c2068d9716fa068c0588ac301b62da41b0814c804701145bd80110baa175c2e880550b8a015c59783750142004c5c287fb138a33d416a80a5139e22744e18a1d1e3a286446380231b2e068c56180b901b642ec5b44037808a2dec00885d50bae004c5c280a100ae2cbc3fd89cf113a270c5ed83751e3a286431e83d9242e365c7a583a5027100460098b850142015c59787fb13862f6c4e58c17138a32dc1ba82cf1bf220847e6881f12761d1c01a805b00222d0c01b8041152e00ec2fa802700fe2dfc91a80c5073a13a477c81ed055101fe371807700fe01844c289bb0c1a1df44b4403b806a0b3c02b8b2f00262e140228b7b01421fec4e28cb712761d1c02d8011168600dc1ba8f1d04ce33d416a89cd1322270c5ed8821103e286481f9107021a03ac03b803a808300d41678057165e004c5c2804516f602843fd89c5196e24ec3a3805b00222d0c01b837519ea0b544e68991138628746438df910423e6c40f8beb16d201042fa903f220e190c2a78d61080200ea020cdf91f362fac5b483bf02e2270c5ed89cb182e20847e6881f0142015c5978013170a48d45bf80770dc601841248968806f004c5c280a1008a2dec3fd89cd132237e47cd84cd09f209743218beb0bf62da201acdf903863f32008c057165e0dd40508013170a01145bd8f1d0ff6271465b893b04ce1d1c67a82d5139e22744e18bdb190e0b3c6fc8f9b1432016c01a839d077e485c0a083d31f0a2a5c0cd8f4b1df200dc266801101a6033c8134035859e015c5978013170a011405087fb138a32dc49d874700b637e47e6803516d21fbc15a804a806b3f347cd8057165e004c5c2804516f602843fd89c5196e24ec3a38459059e016c048873f0e7a01641ba8f1d04ce33d416a89cd1322270c50e8bdb038e37e450c88c501ba1fb48bb8b7f029e01dc06f85f50bf621840678883004601043a78b57006a2df206fc6430a9e133c08640dd809617d4321854f095e38a2048c057165e0dd40508013170a01145bd8f1d0ff6271465b893b04ce33d416a89cd1322270c50e8df91f9a1f6433d804b16fa17d415a874f0c862da478c801480b737e47e68f9b00ae016a006c10100ae004c5c2823905de07845708343001a058c5a1858d21ed023e3a78b8680b701cc12983bd129a1d043e984a48077004c5c2804516f6015c59783170ff6271467a874719c62e041ba808f162e2e2450c8b7f0fda031421e84990496010c0138267073a0e8c01d802d009603444dd85f5056a13e45b484370ef6137a02bcb8700ae2dfc6f78b89104a037c58b4057970e3e646fc8013170a02845c180e90ff6270c50e8b69076e015c5ab86a900b617144108b8100922fd43c085f50fb205342a888f702ea01be2c6809080b7004c0228b8501422e0c07487fb139a) (ReplayFast.packedGroup 6 0x7ec0fc8997182e2f6c50e889d0d121a1c17b813701b200341de83bf04ba133400a8b7701ca038c0114015829e28d4112829b011204f4051810301862d92006c001018237e4008800d00271fbc03c88650f820a8c15a400d8016208c5bb83ef1bd20032008c86d0052018a006ca3516ee3184010400790de0edc1c482bd01564ff46034005801200040058823177a03046fc81ed1a2a081c1d78bf5167a000e1858bdf1b79000600192bf0292000c95f829b000e00441af836304a201ac1dc800d000a207c00e8000801b01ac0c8818d0b86452c051400180064afc14d801106c6094403583b9270a297475c85c506be0acc40f800d00022d9c59f8ba300721fdc74389c5139a105c20c8c87196e26442978377014a028c0c6825d099a128c2d88014802300240038003257e004c40f803b00220e2c47184a1033a01349c284c10c8221fc5dd867d08f5004600192bf000e004c40f803b0fa600dc008800914ee04240358003103e2c3459f800d06ce0a6c2d2801f00be05a405180d9031e09741298365073a2b0448e892519ea273c1699335038e00e405a802a803f002453b806b0006207c5868b3f001a0a6c2d2825122de09d413c827d0e7e0e748db80530cfa19ec00f8bad17464e4401c8065044e08f411f80a5067e043c051401180d6000c009881f161a4afc01d8037001a0d9c14d8011000200b48b78ba3014a0e7401c80a30ff20364759403b8006007201bc0030026207c00693150006004c40f800d257e0e141858b3e802700245de8013167a0c2c004800300262ef400392bf053600dc47184a11c2e06745b2806b0b8a170c0028e01031e103a01bcb3d1616001c00192bf05360fac00b8009177a000c95f829b00d6028c019c0d918d62b0200bc0090fa62c2c5de8367014a05a40a58113183a017c238834b0db609d439f867d0cf634547de8bab059a1c8a003c00900064afc14d80170942128c39a87390e560d941b192c700da0b74059836711c60974003863300d616f42e280a3014a00b440f8b0b21022d92016c003001a00045868ba30072307200bc01700d6170a00bc00900064afc14d801709e601ac0ce85c5270a3ae4059836506be094c23982d7001e028c0528033103e00745b38f61167e380405e832315a5005e128916f06c60a8413e87430fbe02b42e140059772002400192bf0536005c4b981490026001412e8253087a405400f82930f9e1f44330887e802f4afc0b681610d06001412e401380064afc009801700d629dc2e0806d09420a6c938401780064afc00b806d000a2ee200bc00900064afc14d80d900d62ef45ea836524e22c2c12984bb0b8617d42398b77060a44da009c003257e00b4009803b006d004e75c80130bca005a01dc5c5006500de035800303564afa019c00916ca2ef4052852f190e27147008033017a020a019c00927ee2ef2016c00900d6000c95f8bbd0b82128414d80a3077202941b3907f11c62cf45858317193100160048df900d64afc5e092a1177a28d426687830c76128c04d8a77000a2e842e18b770b8a3e5457785f50c222e543fb89c5138627344cb8c87143a26442a8864301b200cc0ab943114c6053c3a38b651ba235a414a81d3005900ce0048bbd0fc2028c052852f00ce2d940188b0a800b00245de8bc125424afc6fc809b00d6128c2e1861109ca17d45bb863b174229dc00287e10cfa2eac01b8dbf138628742a88de101b22b4405180bf1a8e00ca002c00917824a846fc8bbd257e01cc04d806b0946170c3088b9500e217d45bb863b174229dc0ab94310c82298c0b6874716ca0a6c756803b19ae036407a9095226e25d41828997161635a40028b50807737e45e092a114ee055c0b5806b014500de0048bbd16ee4a242a780359bea36fa019c00900d60774218944b02aa1244051811d0b39008e08380d08033129450984bb0a8d0026004800b10460062009c51d00da29dc25185e51d72170c83f825101660d8c3f087a08013000c004881f003100460b6839a801b00245df400b970e004c5c2804501423e6c6fc800b15fa0b1c0088b7f00461f6c3f78b690ff627144cb80330b8a015441980350a8e101c75d8b7d01aa003201ac045006601540098b8501422dec02b8b2f1bf2008c3f787fb139a33b45b4800b01962bf2019c0230fb200445bf800b15fa3f340098b85170600cc37286dd00822b82019cb831bf2008c3f78b69008a2dec0098b850142015c59787fb138628740de801116fe2f6c03b89cb182e271465b89970fb2002c57e88211f9a207c63080cf00c223c44a189bb0efa0a0470a80850d6222a44b48ae100762df41bb803703b20494344808f0835008e6fc8fcd038600cc0088b7f1f36002c57e82c71bf23f340508013170a01145bd8057165e008c0b88beb077e2da402587fb0bea24a44e189cd11c62f6c50e8991095235842a78643088213f403b8068806700445bf8f9b00162bf47e6804500262e142e28055106601f408089c51d1e265c0188b7d1b563aea011cb831f36002c57e82c71bf23f3402b8b2f008a2dec0098b8500462d5c0198a9704a60ef40d685f5009e37fc04e80e680673e6c0058afd1f9a00c408093d91d1e37e403980330bea0ad45b48057165e01145bd8013170a37fc561801116fe2df436e80a9139a26444e18a1d0202002c57e8f9b058e)) (q (ReplayFast.packedGroup 6 0x2c4118b77018229744e289c3190e287404693c31bc22d9461c8ad0802712b41b28741077e0eea006c009000617d4000800b1046001c5d08005177a03046fc813300261f7c33e809317561b74006862b056a186412987410932006402a87f711da16a2006c0090002002c4118bbd000e2e840608005002619f45d587d900062ddc00685f5006a1542009c73f00b21cf2006c003031600040058823018237e4006804f00c62ee2006c00901260004060813d0536002c4118b770006062c2fa8007174200145de8df9099a13ac30e80c50e822eac1a98dbf138628749e1800d05fa0c141758b0a801b00240608a5d0016208c5de89c3143a084421f828317b6036451a8de101fe03bc0108ad115de2684983926d051a2c2c00d83e680070024000800b1046001c5d08005177a03046fc80130fb219f4432885b17560e741de83bf076e1b7412e8b3d061636f44e18bdb143a000c1ac874109d2003400f8b7680070024000800b104637e406080130fb221941ce8bbd076e2cf41858007174219f45d586dd1b7a270c5ed82f701b2271467a8c87000607ec1de83bf04ba13343f087df000a28d405180a5002a2c2c00b836304a21cec00e8b772532039405f80cf01ae0f9a00ec0a5104615bc2b4844909c605cc5b280c30a7214ec01e401580120294000800b104637e406080130fb221941ce8bbd076e2cf41858007174219f45d586dd1b7a270c5ed82f701b2271464383bd077e097405e803115a20f9c070914f02e62ddc0178be880270024000800b104637e40608005177a1cfc39e805900260c2c1828b3d19562c2a009c001002a37e40058823003a004c59e401d801200040058823000e2e846fc801510ca1fbc00889c3143a2f6c4e58c170182001439f873d00b21f741af8367177a48d45d586dd16ee28d46f78725004e01dc00e8a5d07de0844630807b018e13444d0401d800237e400a801d10c1007e0058823146a37e417a82f703f207ec072809904222fa400ec86d0781005600480050e7e0004060873d00b2094c00588231bf2001c5d08bbd073a0efc1db835504ba2cf424f830b019200743ed87ef0fda2ddc5d586dd1cbe0bdc60780d9002a2b4200ec0090002001439e80c10e7e094c6fc83bf04ba127c064800b10462ef41db8b3d061613a42668355073a016424c8007174228d40068b77002227144e18bdb05ea0bdc60781ed01b2039456882a901762eac051807701e607e404c810111d210441f340118012002c41187fb17790036112856f01b22f4a003c009000a00040058823177a03046fc867b0e7e1cf41298011167a001c185800d0fde08945f588651d1e09741ce8b0b09d200cc2b7400d80120004005882300222cf45de8df90182001c18580050cf61cfc39e805904a22ddc0068407142612e4038829b01920074432923506be1f6c7758bab02d2028c06c80f504fe2d4403783e701ee169c89b401d8002001433d873d001a284c27080111bf21cfc00e80090002001433d873d01821cfc12980110016208c006834b073a12e4064829b142613a42038b3d177a0c2c02c8477245a040404b8bab07ce42449c887fb01ee2bbc4e285c500aa1c3c643816f22d606cc9f1400d80120004002867b0e7a030439f82531bf200341df825d09c213a42668355073a002c4118b7700222cf424c8bbd146a1a7c36d801f08ee48b40808bab07ce1fdc9c889c513862bbc5ed870f01e62d44a259338803f37e400ec84b24760f0200ac0bb0145003600480010016208c0088b3d177a37e406080070616001433d873f0e7a016443292350fb61f745d586a50d3e0d7c0e386db06ce27d46de8b0b138607841738bdb15de430405140078022000406080050cf61cfc129873d1bf20b0c27582b5009e284c1df800d0fba0b1c352869f000e1c2451b400d801200046fc80c1000a19ec39f8253056a0b0c39e84eb009e0efc509800f14ba17d4005882300222cf402c8bbd06be0d9c0068b0b071a238c5fd86a50976078417382e3015e028c02a87db1bfe07040038ad10e0e19aa006c0090016208c5de8b3d062e0032008c0010182001433d873f04a637e400a82b5002100560008df901820edc009c0490781004600480010016208c5bb8bbd018237e4002867b0e7e1cf402c8cab1616094c18283b7058613ac52e804f14261fec4e18a1d1cc62b44008834f0d4a1a7c51b82310c9d004633d892906ce00365fb8f1c800b0004005882320ce00141e040078012217404a8864800b00243ad87590002002c4118bbd018237e400287ed010e11ac33e8a5d167a0c2c0038aef08ca3c942e69057086231a40f680010016208c6fc8bdb143a0bd4108839d16ee487c91a4007801200040058823018237e42358b3d0fda1d645d08747177a08243758e6d028a09ec4e282c711c6412c4cb83e70d0e057c37d80b6800b0024000800b10462e845de8def0e4a2eac002800704120c3c0fb83211e2e26844e184db051a1df45ed89bb05f205e40304007801200040058823177a1b744b980c11bf237bc3928aef000e2cf41858dbd07460e944e18a1d001a3c5c4d084db035d003600080c11bf20e740088a5d0016208c0f682f3002601d45bb4005801200040058823177a2eac36e8973029e1d1c51a80c11bf24e445778005000e2cf41858dbd000627144e589c3139e) (q (ReplayFast.packedGroup 3 0x1b746df89c3143a0024005882316ee2ef4060829b0aa2378406c8ad10146029405f80bd00aa2c2c182813a801f00240008df901820014001800d0536004c0058823095a0ad45bb8bbd058629742fa8007174228d439d84eb14261294027800f0976029c1df8185002a212400889c51386321c50e82110862005c5d593c3050610fc6f08ad100322bbc01f84910e2a0f0200cc30f01dd005e005821108620a6c25686cf055237841008ad104521c0c1158b51024e02fc01240118012000c0008df91092002c4118bbd018200445dc8bf502f50056004800b10462ef4060829b1bf221745fe87db1756028c36e80a50fee) (ReplayFast.packedGroup 1 0x70600046fc80030f020f02001c009001a000c2fa80010016208c0038ba1000a2ef40608df9053612b416182b5001e031439e8bab0fbe))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  intro h27 h44 h56 h58 h59 h61 h64 h81 h91 h97 h122 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3083,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z945 u81 81) u91 91),Z3907,(R (R Z945 u81 81) u91 91),(R (R Z945 u81 81) u91 91)⟩,Z1639,Z2390⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3314 u126 126),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1110,Z3987,Z1110,Z1110⟩,Z1837,Z2541⟩,⟨⟨(R Z550 u44 44),Z3512,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u27 Z1377 27),Z4056,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2038,Z2682⟩,⟨⟨(R u71 Z717 71),Z3749,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1505,Z4135,Z1505,Z1505⟩,Z2258,Z2834⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u61 (R u57 Z3110 57) 61),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z981,Z3925,Z981,Z981⟩,Z1731,Z2419⟩,⟨⟨(R u65 Z412 65),Z3351,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1156 71),Z4003,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1886,(R Z2589 u122 122)⟩,⟨⟨Z570,Z3577,Z570,Z570⟩,⟨Z1393,(R Z4086 u56 56),Z1393,Z1393⟩,(R u121 Z2102 121),Z2698⟩,⟨⟨Z755,Z3784,Z755,Z755⟩,⟨Z1538,(R Z4151 u126 126),Z1538,Z1538⟩,Z2274,Z2857⟩⟩,⟨⟨⟨Z188,(R u61 Z3226 61),Z188,Z188⟩,⟨Z1001,Z3942,Z1001,Z1001⟩,Z1763,Z2450⟩,⟨⟨Z453,Z3390,Z453,Z453⟩,⟨Z1212,Z4021,Z1212,Z1212⟩,(R u70 Z1946 70),Z2626⟩,⟨⟨Z616,Z3629,Z616,Z616⟩,⟨(R Z1425 u91 91),Z4102,(R Z1425 u91 91),(R Z1425 u91 91)⟩,Z2165,(R Z2750 u125 125)⟩,⟨⟨Z791,Z3854,Z791,Z791⟩,⟨(R Z1581 u91 91),(R Z4167 u126 126),(R Z1581 u91 91),(R Z1581 u91 91)⟩,(R Z2327 u125 125),Z2900⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3261 u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1071 6),Z3966,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1818,Z2475⟩,⟨⟨(R u27 Z484 27),Z3446,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1303,Z4039,Z1303,Z1303⟩,(R u71 Z1988 71),Z2651⟩,⟨⟨(R u70 Z668 70),Z3689,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1478 u125 125),(R Z4119 u56 56),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2214,Z2791⟩,⟨⟨Z886,Z3879,Z886,Z886⟩,Z1618,Z2357,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3087,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z951,Z3913,Z951,Z951⟩,Z1695,Z2401⟩,⟨⟨Z368,Z3319,Z368,Z368⟩,⟨(R u7 Z1127 7),Z3991,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1842,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z557,Z3546,Z557,Z557⟩,⟨(R u27 Z1381 27),Z4060,(R u27 Z1381 27),(R u27 Z1381 27)⟩,Z2045,Z2686⟩,⟨⟨(R u71 Z726 71),Z3757,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1510,Z4139,Z1510,Z1510⟩,Z2262,Z2838⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u61 (R u57 Z3117 57) 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z986,Z3929,Z986,Z986⟩,(R Z1742 u97 97),Z2424⟩,⟨⟨Z425,Z3359,Z425,Z425⟩,⟨Z1174,(R Z4007 u56 56),Z1174,Z1174⟩,Z1905,Z2594⟩,⟨⟨Z575,Z3598,Z575,Z575⟩,⟨Z1413,Z4090,Z1413,Z1413⟩,Z2117,Z2727⟩,⟨⟨Z769,Z3791,Z769,Z769⟩,⟨Z1543,Z4155,Z1543,Z1543⟩,(R Z2298 u41 41),Z2888⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3243,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1011,Z3951,Z1011,Z1011⟩,Z1777,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z460,Z3413,Z460,Z460⟩,⟨(R u121 Z1252 121),Z4026,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1951 70),Z2638⟩,⟨⟨Z625,Z3641,Z625,Z625⟩,⟨Z1455,Z4107,Z1455,Z1455⟩,(R Z2169 u122 122),Z2758⟩,⟨⟨Z847,Z3861,Z847,Z847⟩,(R Z1586 u91 91),Z2332,Z2904⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3296,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1077 6),(R Z3971 u56 56),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1824 u44 44),Z2479⟩,⟨⟨Z501,Z3477,Z501,Z501⟩,⟨(R Z1317 u122 122),Z4043,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1997 71),Z2661⟩,⟨⟨(R u70 Z676 70),Z3708,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1482,Z4123,Z1482,Z1482⟩,Z2219,(R Z2803 u126 126)⟩,⟨⟨(R Z895 u81 81),Z3895,(R Z895 u81 81),(R Z895 u81 81)⟩,Z1622,Z2366,(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3097,Z35,Z35⟩,⟨Z958,Z3917,Z958,Z958⟩,Z1701,Z2410⟩,⟨⟨(R u65 Z396 65),Z3327,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1142 71),Z3995,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1848,Z2570⟩,⟨⟨Z562,Z3564,Z562,Z562⟩,⟨(R u27 Z1385 27),Z4078,(R u27 Z1385 27),(R u27 Z1385 27)⟩,Z2054,Z2690⟩,⟨⟨(R u71 Z732 71),Z3762,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1519,(R Z4143 u56 56),Z1519,Z1519⟩,Z2266,Z2843⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u61 (R u57 Z3124 57) 61),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z990,Z3933,Z990,Z990⟩,Z1746,Z2430⟩,⟨⟨Z434,Z3376,Z434,Z434⟩,⟨Z1194,(R Z4012 u126 126),Z1194,Z1194⟩,(R u6 Z1923 6),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z579,Z3614,Z579,Z579⟩,⟨Z1417,Z4094,Z1417,Z1417⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2733⟩,⟨⟨Z777,Z3816,Z777,Z777⟩,⟨Z1558,Z4159,Z1558,Z1558⟩,Z2307,Z2892⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3247,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1039,Z3957,Z1039,Z1039⟩,(R Z1794 u97 97),Z2464⟩,⟨⟨Z469,Z3427,Z469,Z469⟩,⟨Z1286,(R Z4030 u126 126),Z1286,Z1286⟩,(R u7 Z1967 7),Z2642⟩,⟨⟨(R u6 Z644 6),Z3652,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1460,(R Z4111 u126 126),Z1460,Z1460⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2771⟩,⟨⟨Z856,Z3866,Z856,Z856⟩,Z1595,Z2341,Z2908⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3300,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1093 70),(R Z3976 u126 126),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1828,Z2484⟩,⟨⟨(R Z521 u91 91),Z3488,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R Z1321 u122 122),Z4047,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2003 71),Z2674⟩,⟨⟨Z686,Z3715,Z686,Z686⟩,⟨Z1492,Z4127,Z1492,Z1492⟩,Z2250,Z2817⟩,⟨⟨Z902,Z3899,Z902,Z902⟩,Z1629,(R Z2380 u126 126),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3101 u122 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z976,Z3921,Z976,Z976⟩,Z1710,Z2414⟩,⟨⟨(R u65 Z405 65),Z3335,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1150 71),Z3999,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1852,Z2580⟩,⟨⟨Z566,Z3570,Z566,Z566⟩,⟨Z1389,Z4082,Z1389,Z1389⟩,Z2063,Z2694⟩,⟨⟨Z746,Z3778,Z746,Z746⟩,⟨(R Z1532 u126 126),Z4147,(R Z1532 u126 126),(R Z1532 u126 126)⟩,Z2270,Z2847⟩⟩,⟨⟨⟨Z162,Z3178,Z162,Z162⟩,⟨Z997,Z3937,Z997,Z997⟩,Z1752,Z2435⟩,⟨⟨Z443,Z3384,Z443,Z443⟩,⟨Z1202,Z4016,Z1202,Z1202⟩,(R u70 Z1938 70),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z609,Z3619,Z609,Z609⟩,⟨Z1421,(R Z4098 u56 56),Z1421,Z1421⟩,Z2156,Z2742⟩,⟨⟨Z786,Z3823,Z786,Z786⟩,⟨Z1569,(R (R Z4163 u56 56) u126 126),Z1569,Z1569⟩,Z2317,Z2896⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3257,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z1056 u69 69) u81 81),Z3961,(R (R Z1056 u69 69) u81 81),(R (R Z1056 u69 69) u81 81)⟩,Z1799,Z2469⟩,⟨⟨Z474,Z3436,Z474,Z474⟩,⟨(R Z1295 u58 58),Z4035,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1976 7),Z2646⟩,⟨⟨(R u6 Z653 6),Z3661,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1468,Z4115,Z1468,Z1468⟩,Z2201,Z2782⟩,⟨⟨Z866,Z3875,Z866,Z866⟩,(R Z1613 u64 64),Z2346,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3310,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1100 70),Z3980,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1832,(R u121 Z2516 121)⟩,⟨⟨Z527,Z3500,Z527,Z527⟩,⟨(R (R u27 (R Z1346 u25 25) 27) u59 59),Z4052,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R (R u27 (R Z1346 u25 25) 27) u59 59)⟩,Z2016,Z2678⟩,⟨⟨(R u7 Z703 7),Z3721,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1497,Z4131,Z1497,Z1497⟩,Z2254,Z2824⟩,⟨⟨(R u27 Z913 27),Z3903,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1635,Z2385,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3084,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z947 u81 81),Z3908,(R Z947 u81 81),(R Z947 u81 81)⟩,(R u1 Z1644 1),Z2392⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3316 u126 126),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1116 7),Z3988,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1839,Z2554⟩,⟨⟨(R Z551 u44 44),Z3515,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u27 Z1378 27),Z4057,(R u27 Z1378 27),(R u27 Z1378 27)⟩,Z2040,Z2683⟩,⟨⟨(R u71 Z720 71),Z3752,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1506,(R Z4136 u56 56),Z1506,Z1506⟩,Z2259,Z2835⟩⟩,⟨⟨⟨Z88,(R u61 (R u57 Z3111 57) 61),Z88,Z88⟩,⟨Z982,Z3926,Z982,Z982⟩,Z1733,Z2420⟩,⟨⟨Z417,Z3352,Z417,Z417⟩,⟨Z1158,Z4004,Z1158,Z1158⟩,Z1892,(R Z2591 u122 122)⟩,⟨⟨Z571,Z3578,Z571,Z571⟩,⟨Z1394,Z4087,Z1394,Z1394⟩,(R u121 Z2106 121),Z2699⟩,⟨⟨Z758,Z3786,Z758,Z758⟩,⟨(R u27 Z1539 27),Z4152,(R u27 Z1539 27),(R u27 Z1539 27)⟩,Z2275,Z2858⟩⟩,⟨⟨⟨Z189,(R u61 Z3227 61),Z189,Z189⟩,⟨Z1002,Z3944,Z1002,Z1002⟩,Z1768,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z454,Z3408,Z454,Z454⟩,⟨Z1213,Z4023,Z1213,Z1213⟩,(R u70 Z1947 70),Z2632⟩,⟨⟨Z618,Z3632,Z618,Z618⟩,⟨(R Z1426 u91 91),Z4104,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R Z2166 u122 122),(R Z2751 u125 125)⟩,⟨⟨(R u1 Z795 1),Z3858,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1582 u91 91),(R Z2328 u125 125),Z2901⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3262,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1073 6),Z3968,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1820 u44 44),Z2476⟩,⟨⟨(R u27 Z490 27),Z3470,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1306,Z4040,Z1306,Z1306⟩,(R u71 Z1991 71),Z2655⟩,⟨⟨(R u70 Z670 70),Z3690,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1479 u125 125),Z4120,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2216,Z2792⟩,⟨⟨Z889,Z3880,Z889,Z889⟩,Z1619,Z2359,(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3088,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z952,Z3914,Z952,Z952⟩,Z1696,Z2406⟩,⟨⟨(R u1 Z370 1),Z3320,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1129 7),Z3992,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1843,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z559,Z3547,Z559,Z559⟩,⟨(R u27 Z1382 27),(R Z4061 u126 126),(R u27 Z1382 27),(R u27 Z1382 27)⟩,Z2048,Z2687⟩,⟨⟨(R u71 Z727 71),Z3758,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1512,Z4140,Z1512,Z1512⟩,Z2263,Z2839⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u61 (R u57 Z3118 57) 61),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z987,Z3930,Z987,Z987⟩,(R Z1743 u97 97),Z2425⟩,⟨⟨Z428,Z3372,Z428,Z428⟩,⟨(R Z1186 u56 56),(R Z4008 u56 56),(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u6 Z1918 6),Z2604⟩,⟨⟨Z576,Z3602,Z576,Z576⟩,⟨Z1414,Z4091,Z1414,Z1414⟩,Z2135,Z2729⟩,⟨⟨Z771,Z3792,Z771,Z771⟩,⟨Z1544,(R Z4156 u126 126),Z1544,Z1544⟩,Z2303,Z2889⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3244,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1028 u5 5),Z3952,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1778,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z463,Z3415,Z463,Z463⟩,⟨(R u121 Z1261 121),Z4027,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1952,Z2639⟩,⟨⟨(R Z627 u69 69),Z3642,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1456,Z4108,Z1456,Z1456⟩,Z2170,Z2759⟩,⟨⟨Z849,Z3862,Z849,Z849⟩,Z1587,Z2335,Z2905⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3297,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1086 70),(R Z3972 u56 56),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1825 u44 44),Z2480⟩,⟨⟨Z504,Z3479,Z504,Z504⟩,⟨(R Z1318 u122 122),(R Z4044 u56 56),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z1999 71),Z2662⟩,⟨⟨(R u70 Z677 70),Z3710,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1483,Z4124,Z1483,Z1483⟩,Z2220,(R Z2804 u126 126)⟩,⟨⟨(R Z896 u81 81),Z3896,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1626,Z2368,(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3098,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z972,Z3918,Z972,Z972⟩,Z1704,Z2411⟩,⟨⟨(R u65 Z399 65),Z3328,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1144 71),Z3996,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1849,Z2573⟩,⟨⟨Z563,Z3566,Z563,Z563⟩,⟨Z1386,Z4079,Z1386,Z1386⟩,Z2059,Z2691⟩,⟨⟨Z735,Z3763,Z735,Z735⟩,⟨(R Z1529 u126 126),Z4144,(R Z1529 u126 126),(R Z1529 u126 126)⟩,Z2267,Z2844⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u61 Z3166 61),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z992,Z3934,Z992,Z992⟩,Z1748,Z2431⟩,⟨⟨Z437,Z3378,Z437,Z437⟩,⟨Z1196,Z4013,Z1196,Z1196⟩,(R u6 Z1924 6),(R Z2617 u49 49)⟩,⟨⟨Z580,Z3615,Z580,Z580⟩,⟨Z1418,Z4095,Z1418,Z1418⟩,(R (R Z2143 u44 44) u58 58),Z2736⟩,⟨⟨Z778,Z3817,Z778,Z778⟩,⟨Z1562,(R Z4160 u126 126),Z1562,Z1562⟩,Z2309,Z2893⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3254,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1045,Z3958,Z1045,Z1045⟩,(R Z1795 u97 97),Z2466⟩,⟨⟨Z471,Z3432,Z471,Z471⟩,⟨(R (R Z1291 u25 25) u58 58),Z4031,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u7 Z1968 7),Z2643⟩,⟨⟨(R u6 Z648 6),Z3656,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1462,Z4112,Z1462,Z1462⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z2776 u56 56)⟩,⟨⟨Z858,Z3868,Z858,Z858⟩,(R Z1609 u64 64),Z2342,Z2909⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3307,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1095 70),Z3977,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1829,Z2485⟩,⟨⟨(R Z524 u91 91),Z3489,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u27 Z1339 27),Z4049,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u71 Z2004 71),Z2675⟩,⟨⟨(R u7 Z691 7),Z3716,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1493,(R Z4128 u56 56),Z1493,Z1493⟩,Z2251,Z2818⟩,⟨⟨(R u27 Z903 27),Z3900,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1630,(R Z2381 u126 126),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3102 u122 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z977,Z3922,Z977,Z977⟩,Z1715,Z2415⟩,⟨⟨(R u65 Z408 65),Z3337,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1152 71),Z4000,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1876 u5 5),Z2583⟩,⟨⟨Z567,Z3572,Z567,Z567⟩,⟨Z1390,Z4083,Z1390,Z1390⟩,(R u121 Z2093 121),Z2695⟩,⟨⟨Z749,Z3780,Z749,Z749⟩,⟨(R Z1533 u126 126),Z4148,(R Z1533 u126 126),(R Z1533 u126 126)⟩,Z2271,Z2849⟩⟩,⟨⟨⟨Z163,(R (R Z3184 u58 58) u64 64),Z163,Z163⟩,⟨Z998,Z3938,Z998,Z998⟩,Z1754,Z2437⟩,⟨⟨Z448,Z3385,Z448,Z448⟩,⟨Z1204,Z4018,Z1204,Z1204⟩,(R u70 Z1940 70),Z2621⟩,⟨⟨Z610,Z3620,Z610,Z610⟩,⟨(R Z1422 u91 91),Z4099,(R Z1422 u91 91),(R Z1422 u91 91)⟩,Z2158,Z2745⟩,⟨⟨Z787,Z3824,Z787,Z787⟩,⟨Z1570,(R Z4164 u56 56),Z1570,Z1570⟩,(R Z2323 u125 125),Z2897⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3258 u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1057,Z3962,Z1057,Z1057⟩,Z1800,Z2470⟩,⟨⟨(R u27 Z477 27),Z3437,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1296,Z4036,Z1296,Z1296⟩,(R u7 Z1977 7),Z2647⟩,⟨⟨(R u70 Z661 70),Z3663,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1471,Z4116,Z1471,Z1471⟩,Z2202,Z2783⟩,⟨⟨Z868,Z3876,Z868,Z868⟩,Z1615,Z2348,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3311 u126 126),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1102 70),Z3982,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1833,(R u121 Z2519 121)⟩,⟨⟨Z528,Z3501,Z528,Z528⟩,⟨(R (R u27 Z1347 27) u59 59),Z4053,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,Z2022,Z2679⟩,⟨⟨(R u7 Z704 7),Z3722,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1499,Z4132,Z1499,Z1499⟩,Z2255,(R Z2828 u56 56)⟩,⟨⟨(R u27 Z916 27),Z3904,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1636,Z2387,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3085,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z948 u81 81) u91 91),Z3911,(R (R Z948 u81 81) u91 91),(R (R Z948 u81 81) u91 91)⟩,(R (R Z1661 u41 41) u49 49),Z2394⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3317,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1118 7),Z3989,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1840,Z2560⟩,⟨⟨(R Z552 u44 44),Z3517,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u27 Z1379 27),Z4058,(R u27 Z1379 27),(R u27 Z1379 27)⟩,Z2042,Z2684⟩,⟨⟨(R u71 Z721 71),Z3754,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1508,Z4137,Z1508,Z1508⟩,Z2260,Z2836⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u61 (R u57 Z3112 57) 61),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z983,Z3927,Z983,Z983⟩,Z1736,Z2421⟩,⟨⟨Z421,Z3353,Z421,Z421⟩,⟨Z1163,Z4005,Z1163,Z1163⟩,(R (R Z1900 u69 69) u97 97),(R Z2592 u122 122)⟩,⟨⟨Z572,Z3579,Z572,Z572⟩,⟨Z1395,(R Z4088 u126 126),Z1395,Z1395⟩,(R u121 Z2109 121),Z2700⟩,⟨⟨Z760,Z3787,Z760,Z760⟩,⟨(R u27 Z1540 27),Z4153,(R u27 Z1540 27),(R u27 Z1540 27)⟩,Z2276,Z2886⟩⟩,⟨⟨⟨Z190,(R (R Z3236 u59 59) u64 64),Z190,Z190⟩,⟨Z1003,Z3946,Z1003,Z1003⟩,Z1769,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z457,Z3410,Z457,Z457⟩,⟨Z1214,Z4024,Z1214,Z1214⟩,(R u70 Z1949 70),Z2633⟩,⟨⟨Z619,Z3633,Z619,Z619⟩,⟨Z1428,Z4105,Z1428,Z1428⟩,(R Z2167 u122 122),(R Z2752 u125 125)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3859,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R Z1583 u91 91),Z2329,Z2902⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3263 u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1074 6),Z3969,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1821 u44 44),Z2477⟩,⟨⟨(R u27 Z493 27),Z3471,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1307,Z4041,Z1307,Z1307⟩,(R u71 Z1993 71),Z2656⟩,⟨⟨(R u70 Z673 70),Z3696,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1480 u125 125),(R Z4121 u126 126),(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2217,(R Z2800 u126 126)⟩,⟨⟨(R Z892 u81 81),Z3881,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1620,Z2360,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3095,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z954,Z3915,Z954,Z954⟩,Z1698,Z2408⟩,⟨⟨(R u1 Z379 1),Z3321,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1130 7),Z3993,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1846,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z560,Z3548,Z560,Z560⟩,⟨(R u27 Z1383 27),Z4062,(R u27 Z1383 27),(R u27 Z1383 27)⟩,Z2049,Z2688⟩,⟨⟨(R u71 Z729 71),Z3759,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1513,Z4141,Z1513,Z1513⟩,Z2264,Z2840⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u61 (R u57 Z3122 57) 61),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z988,(R Z3931 u56 56),Z988,Z988⟩,(R Z1744 u97 97),Z2427⟩,⟨⟨Z431,Z3373,Z431,Z431⟩,⟨Z1191,Z4010,Z1191,Z1191⟩,(R u6 Z1920 6),Z2613⟩,⟨⟨Z577,Z3610,Z577,Z577⟩,⟨Z1415,Z4092,Z1415,Z1415⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2730⟩,⟨⟨Z772,Z3810,Z772,Z772⟩,⟨(R u27 Z1545 27),Z4157,(R u27 Z1545 27),(R u27 Z1545 27)⟩,Z2304,Z2890⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3245,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1032,Z3954,Z1032,Z1032⟩,Z1780,Z2462⟩,⟨⟨Z466,Z3417,Z466,Z466⟩,⟨(R (R Z1263 u81 81) u91 91),(R Z4028 u56 56),(R (R Z1263 u81 81) u91 91),(R (R Z1263 u81 81) u91 91)⟩,Z1958,Z2640⟩,⟨⟨(R Z628 u69 69),Z3645,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1457,(R Z4109 u56 56),Z1457,Z1457⟩,Z2188,Z2760⟩,⟨⟨Z850,Z3863,Z850,Z850⟩,Z1589,Z2339,Z2906⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3298,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1089 70),Z3974,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1826,Z2482⟩,⟨⟨Z507,Z3483,Z507,Z507⟩,⟨(R Z1319 u122 122),Z4045,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z2000 71),Z2663⟩,⟨⟨(R u70 Z679 70),Z3712,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1485,Z4125,Z1485,Z1485⟩,Z2221,(R Z2805 u126 126)⟩,⟨⟨Z898,Z3897,Z898,Z898⟩,Z1627,Z2377,(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3099 u122 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z973,Z3919,Z973,Z973⟩,Z1705,Z2412⟩,⟨⟨(R u65 Z402 65),Z3331,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1146 71),Z3997,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1850,Z2577⟩,⟨⟨Z564,Z3568,Z564,Z564⟩,⟨Z1387,Z4080,Z1387,Z1387⟩,Z2060,Z2692⟩,⟨⟨Z739,Z3775,Z739,Z739⟩,⟨(R Z1530 u126 126),(R Z4145 u126 126),(R Z1530 u126 126),(R Z1530 u126 126)⟩,Z2268,Z2845⟩⟩,⟨⟨⟨Z141,(R u61 Z3167 61),Z141,Z141⟩,⟨Z993,(R Z3935 u126 126),Z993,Z993⟩,Z1749,Z2433⟩,⟨⟨Z440,Z3380,Z440,Z440⟩,⟨Z1198,Z4014,Z1198,Z1198⟩,(R u6 Z1925 6),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R Z602 u5 5),Z3616,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1419,Z4096,Z1419,Z1419⟩,Z2145,Z2738⟩,⟨⟨Z781,Z3818,Z781,Z781⟩,⟨Z1563,Z4161,Z1563,Z1563⟩,Z2311,Z2894⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3255,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z1051 u69 69) u81 81),Z3959,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,(R Z1796 u97 97),Z2467⟩,⟨⟨Z472,Z3433,Z472,Z472⟩,⟨(R (R Z1292 u25 25) u58 58),Z4032,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u7 Z1973 7),Z2644⟩,⟨⟨(R u6 Z650 6),Z3658,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1465,Z4113,Z1465,Z1465⟩,(R (R Z2195 u44 44) u59 59),(R Z2777 u56 56)⟩,⟨⟨Z860,Z3873,Z860,Z860⟩,(R Z1610 u64 64),Z2343,Z2910⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3308,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1097 70),Z3978,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1830,Z2486⟩,⟨⟨(R Z525 u91 91),Z3495,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),Z4050,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R (R u27 (R Z1344 u25 25) 27) u59 59)⟩,Z2005,Z2676⟩,⟨⟨(R u7 Z694 7),Z3718,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1494,Z4129,Z1494,Z1494⟩,Z2252,Z2819⟩,⟨⟨Z905,Z3901,Z905,Z905⟩,Z1633,Z2382,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3104 u122 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z978,Z3923,Z978,Z978⟩,Z1716,Z2416⟩,⟨⟨(R u65 Z409 65),Z3339,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1153 71),Z4001,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1880,Z2586⟩,⟨⟨Z568,Z3574,Z568,Z568⟩,⟨Z1391,Z4084,Z1391,Z1391⟩,(R u121 Z2096 121),Z2696⟩,⟨⟨Z751,Z3782,Z751,Z751⟩,⟨Z1534,(R Z4149 u56 56),Z1534,Z1534⟩,Z2272,Z2850⟩⟩,⟨⟨⟨Z164,Z3211,Z164,Z164⟩,⟨Z999,Z3940,Z999,Z999⟩,Z1757,Z2439⟩,⟨⟨Z450,Z3386,Z450,Z450⟩,⟨Z1207,Z4019,Z1207,Z1207⟩,(R u70 Z1941 70),Z2623⟩,⟨⟨Z612,Z3623,Z612,Z612⟩,⟨(R Z1423 u91 91),(R Z4100 u126 126),(R Z1423 u91 91),(R Z1423 u91 91)⟩,Z2161,(R Z2747 u125 125)⟩,⟨⟨Z789,Z3825,Z789,Z789⟩,⟨Z1575,(R Z4165 u126 126),Z1575,Z1575⟩,(R Z2325 u125 125),Z2898⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3259 u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1060 6),Z3964,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1803,Z2472⟩,⟨⟨Z478,Z3439,Z478,Z478⟩,⟨Z1297,Z4037,Z1297,Z1297⟩,(R u7 Z1978 7),Z2649⟩,⟨⟨(R u70 Z664 70),Z3670,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1476 u125 125),Z4117,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2203,Z2785⟩,⟨⟨Z882,Z3877,Z882,Z882⟩,Z1616,Z2353,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3312 u126 126),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1103 70),Z3983,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1834,(R u121 Z2525 121)⟩,⟨⟨Z532,Z3508,Z532,Z532⟩,⟨Z1375,Z4054,Z1375,Z1375⟩,(R Z2034 u56 56),Z2680⟩,⟨⟨(R u7 Z706 7),Z3724,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1500,Z4133,Z1500,Z1500⟩,Z2256,(R Z2830 u56 56)⟩,⟨⟨Z921,Z3905,Z921,Z921⟩,Z1637,Z2388,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3086,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z950 u81 81) u91 91),Z3912,(R (R Z950 u81 81) u91 91),(R (R Z950 u81 81) u91 91)⟩,Z1693,Z2399⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3318,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1120 7),Z3990,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1841,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R Z553 u44 44),Z3545,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u27 Z1380 27),(R Z4059 u56 56),(R u27 Z1380 27),(R u27 Z1380 27)⟩,Z2043,Z2685⟩,⟨⟨(R u71 Z723 71),Z3756,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1509,(R Z4138 u126 126),Z1509,Z1509⟩,Z2261,Z2837⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u61 (R u57 Z3116 57) 61),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z985,Z3928,Z985,Z985⟩,(R Z1741 u97 97),Z2422⟩,⟨⟨Z424,Z3355,Z424,Z424⟩,⟨Z1168,Z4006,Z1168,Z1168⟩,(R (R Z1901 u69 69) u97 97),(R Z2593 u122 122)⟩,⟨⟨Z574,Z3591,Z574,Z574⟩,⟨Z1412,Z4089,Z1412,Z1412⟩,(R Z2112 u97 97),(R u61 Z2702 61)⟩,⟨⟨Z761,Z3789,Z761,Z761⟩,⟨(R u27 Z1541 27),(R Z4154 u56 56),(R u27 Z1541 27),(R u27 Z1541 27)⟩,(R u61 Z2279 61),Z2887⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3242,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1004,Z3948,Z1004,Z1004⟩,Z1772,(R Z2459 u64 64)⟩,⟨⟨Z459,Z3412,Z459,Z459⟩,⟨(R u121 Z1249 121),Z4025,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1950 70),Z2637⟩,⟨⟨Z622,Z3635,Z622,Z622⟩,⟨(R Z1449 u25 25),Z4106,(R Z1449 u25 25),(R Z1449 u25 25)⟩,(R Z2168 u122 122),Z2753⟩,⟨⟨Z845,Z3860,Z845,Z845⟩,(R Z1585 u91 91),Z2330,Z2903⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3295,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1076 6),Z3970,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1823 u44 44),Z2478⟩,⟨⟨Z496,Z3472,Z496,Z496⟩,⟨Z1312,Z4042,Z1312,Z1312⟩,(R u71 Z1994 71),Z2657⟩,⟨⟨(R u70 Z674 70),Z3707,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1481,Z4122,Z1481,Z1481⟩,Z2218,(R Z2801 u126 126)⟩,⟨⟨(R Z894 u81 81),Z3883,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1621,Z2362,(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3096,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z957,Z3916,Z957,Z957⟩,Z1699,Z2409⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3322,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u71 Z1139 71),Z3994,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1847,(R Z2567 u58 58)⟩,⟨⟨Z561,Z3563,Z561,Z561⟩,⟨(R u27 Z1384 27),Z4077,(R u27 Z1384 27),(R u27 Z1384 27)⟩,Z2051,Z2689⟩,⟨⟨(R u71 Z730 71),Z3760,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1518,Z4142,Z1518,Z1518⟩,Z2265,Z2841⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u61 (R u57 Z3123 57) 61),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z989,(R Z3932 u56 56),Z989,Z989⟩,Z1745,Z2429⟩,⟨⟨Z433,Z3375,Z433,Z433⟩,⟨Z1193,(R Z4011 u126 126),Z1193,Z1193⟩,(R u6 Z1921 6),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z578,Z3613,Z578,Z578⟩,⟨Z1416,Z4093,Z1416,Z1416⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2732⟩,⟨⟨Z775,Z3811,Z775,Z775⟩,⟨(R u27 Z1547 27),(R Z4158 u56 56),(R u27 Z1547 27),(R u27 Z1547 27)⟩,Z2306,Z2891⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3246,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1034,Z3956,Z1034,Z1034⟩,Z1789,Z2463⟩,⟨⟨Z468,Z3424,Z468,Z468⟩,⟨Z1269,Z4029,Z1269,Z1269⟩,(R u7 Z1965 7),Z2641⟩,⟨⟨Z633,Z3647,Z633,Z633⟩,⟨Z1459,Z4110,Z1459,Z1459⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2770⟩,⟨⟨Z854,Z3864,Z854,Z854⟩,Z1590,Z2340,Z2907⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3299,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1091 70),(R Z3975 u126 126),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1827,Z2483⟩,⟨⟨Z513,Z3486,Z513,Z513⟩,⟨(R Z1320 u122 122),(R Z4046 u126 126),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z2002 71),Z2667⟩,⟨⟨Z682,Z3713,Z682,Z682⟩,⟨Z1488,Z4126,Z1488,Z1488⟩,Z2222,Z2806⟩,⟨⟨(R u27 Z900 27),Z3898,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1628,(R Z2379 u126 126),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3100 u122 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z975,Z3920,Z975,Z975⟩,Z1707,Z2413⟩,⟨⟨(R u65 Z403 65),Z3333,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1148 71),Z3998,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1851,Z2579⟩,⟨⟨Z565,Z3569,Z565,Z565⟩,⟨Z1388,Z4081,Z1388,Z1388⟩,Z2061,Z2693⟩,⟨⟨Z745,Z3776,Z745,Z745⟩,⟨(R Z1531 u126 126),Z4146,(R Z1531 u126 126),(R Z1531 u126 126)⟩,Z2269,Z2846⟩⟩,⟨⟨⟨Z161,(R u61 Z3168 61),Z161,Z161⟩,⟨Z994,(R Z3936 u126 126),Z994,Z994⟩,Z1751,Z2434⟩,⟨⟨Z442,Z3382,Z442,Z442⟩,⟨Z1200,Z4015,Z1200,Z1200⟩,(R u70 Z1935 70),(R Z2619 u59 59)⟩,⟨⟨(R Z604 u5 5),Z3618,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1420,Z4097,Z1420,Z1420⟩,Z2154,Z2739⟩,⟨⟨Z784,Z3820,Z784,Z784⟩,⟨Z1564,(R Z4162 u56 56),Z1564,Z1564⟩,Z2313,Z2895⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3256,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z1053 u69 69) u81 81),Z3960,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,(R Z1798 u97 97),Z2468⟩,⟨⟨Z473,Z3434,Z473,Z473⟩,⟨(R (R Z1293 u25 25) u58 58),Z4034,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u7 Z1974 7),Z2645⟩,⟨⟨(R u6 Z651 6),Z3660,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1466,Z4114,Z1466,Z1466⟩,(R (R Z2196 u41 41) u59 59),Z2780⟩,⟨⟨Z863,Z3874,Z863,Z863⟩,(R Z1612 u64 64),Z2345,Z2911⟩⟩,⟨⟨⟨Z315,Z3309,Z315,Z315⟩,⟨(R u70 Z1099 70),Z3979,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1831,Z2487⟩,⟨⟨(R Z526 u91 91),Z3496,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R (R u27 (R Z1345 u25 25) 27) u59 59),Z4051,(R (R u27 (R Z1345 u25 25) 27) u59 59),(R (R u27 (R Z1345 u25 25) 27) u59 59)⟩,Z2011,Z2677⟩,⟨⟨(R u7 Z697 7),Z3719,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1496,(R Z4130 u126 126),Z1496,Z1496⟩,Z2253,Z2823⟩,⟨⟨(R u27 Z907 27),Z3902,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1634,Z2383,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u61 (R u57 Z3106 57) 61),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z979,Z3924,Z979,Z979⟩,Z1730,Z2418⟩,⟨⟨(R u65 Z411 65),Z3341,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1155 71),Z4002,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1881,(R Z2588 u122 122)⟩,⟨⟨Z569,Z3575,Z569,Z569⟩,⟨Z1392,Z4085,Z1392,Z1392⟩,(R u121 Z2100 121),Z2697⟩,⟨⟨Z752,Z3783,Z752,Z752⟩,⟨(R u27 Z1535 27),Z4150,(R u27 Z1535 27),(R u27 Z1535 27)⟩,Z2273,Z2855⟩⟩,⟨⟨⟨Z187,(R u61 Z3225 61),Z187,Z187⟩,⟨Z1000,Z3941,Z1000,Z1000⟩,Z1760,Z2444⟩,⟨⟨Z451,Z3388,Z451,Z451⟩,⟨Z1210,Z4020,Z1210,Z1210⟩,(R u70 Z1944 70),Z2625⟩,⟨⟨Z613,Z3627,Z613,Z613⟩,⟨(R Z1424 u91 91),Z4101,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R Z2164 u122 122),(R Z2748 u125 125)⟩,⟨⟨Z790,Z3830,Z790,Z790⟩,⟨Z1576,Z4166,Z1576,Z1576⟩,(R Z2326 u125 125),Z2899⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3260 u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1069 6),Z3965,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1806,Z2473⟩,⟨⟨(R u27 Z480 27),Z3443,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1300,Z4038,Z1300,Z1300⟩,Z1979,Z2650⟩,⟨⟨(R u70 Z667 70),Z3683,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1477 u125 125),Z4118,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2211,Z2786⟩,⟨⟨Z884,Z3878,Z884,Z884⟩,Z1617,Z2356,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3313 u126 126),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1105,Z3984,Z1105,Z1105⟩,Z1836,(R (R Z2537 u81 81) u97 97)⟩,⟨⟨Z548,Z3509,Z548,Z548⟩,⟨(R u27 Z1376 27),Z4055,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R Z2035 u56 56),Z2681⟩,⟨⟨(R u71 Z714 71),Z3733,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1502,Z4134,Z1502,Z1502⟩,Z2257,Z2833⟩,⟨⟨Z931,Z3906,Z931,Z931⟩,Z1638,Z2389,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
